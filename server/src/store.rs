//! Notes on disk plus every operation. Each operation takes the calling token and checks
//! grants before touching anything.
//!
//! Grant rules:
//! - A path is readable if some grant covers it; writable if a readwrite grant covers it.
//! - Checks run on the normalized path first, so outside-grant calls are always `forbidden`,
//!   whether or not the file exists (no existence leak).
//! - Inside a grant, a missing file is `not_found`.
//! - Symlinks are followed only if the resolved path (inside the root) is also granted.
//!   Symlinks are never listed or searched.
//!
//! Deletes move notes to `<data>/.trash/`, which is outside the notes root and therefore
//! unreachable by any path. If the notes root is a separate mount (EXDEV), the move falls
//! back to copy + fsync + rename + remove (`move_file`).

use std::{
    collections::{BTreeMap, HashMap},
    fs,
    io::{Read, Write},
    os::unix::fs::MetadataExt,
    path::{Component, Path, PathBuf},
    sync::{
        atomic::{AtomicU64, Ordering},
        Arc, Mutex, MutexGuard,
    },
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

use serde::Serialize;

use crate::{
    config::{sha256_hex, Access, Grant, Token},
    error::{Result, VaultError},
    note, paths, status,
};

/// Largest note Vault will write or serve (2 MiB). Larger files made outside Vault are
/// reported as `too_large` by `read` and skipped by search and link resolution.
pub const MAX_NOTE_BYTES: usize = 2 * 1024 * 1024;
/// Message shared by every "this path cannot be used" case reached through a symlink, so a
/// caller cannot tell a missing target from an ungranted one (security review finding 3).
const NOT_ACCESSIBLE: &str = "path is not accessible";
const CACHE_LIMIT: usize = 100_000;
/// Approximate heap the parsed link cache may hold (SR6 #7); the cache is cleared beyond it.
const CACHE_BYTES: usize = 64 * 1024 * 1024;
/// How long a measured per-user usage figure is reused (writes add their growth to it).
const USAGE_TTL: Duration = Duration::from_secs(30);
/// Entries looked at when measuring a user's usage.
const USAGE_MAX_ENTRIES: usize = 500_000;

/// Limits that depend on the config (`vault.toml`), set by the server on every config load
/// and defaulted for a bare `Store` (SR6 #6, #8).
#[derive(Debug, Clone)]
pub struct Limits {
    /// Trash is purged oldest first beyond this many bytes (the entry just trashed is kept).
    pub trash_max_bytes: u64,
    pub trash_keep_secs: u64,
    pub trash_max_files: usize,
    /// Per-user notes quota in bytes; 0 means no limit.
    pub default_quota_bytes: u64,
    pub quotas: HashMap<String, u64>,
    /// A `search` or link-index build stops at these and says so (`limited_by`).
    pub search_max_files: usize,
    pub search_max_bytes: u64,
    pub search_time: Duration,
    /// Hard size limit of one note, bytes (`max_note_kb`).
    pub max_note_bytes: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            trash_max_bytes: crate::config::DEFAULT_TRASH_MAX_MB * 1024 * 1024,
            trash_keep_secs: crate::config::DEFAULT_TRASH_KEEP_DAYS * 86_400,
            trash_max_files: 20_000,
            default_quota_bytes: crate::config::DEFAULT_QUOTA_MB * 1024 * 1024,
            quotas: HashMap::new(),
            search_max_files: 50_000,
            search_max_bytes: 512 * 1024 * 1024,
            search_time: Duration::from_secs(10),
            max_note_bytes: MAX_NOTE_BYTES,
        }
    }
}

impl Limits {
    pub fn from_config(cfg: &crate::config::Config) -> Limits {
        Limits {
            trash_max_bytes: cfg.trash_max_mb.saturating_mul(1024 * 1024),
            trash_keep_secs: cfg.trash_keep_days.saturating_mul(86_400),
            default_quota_bytes: cfg.default_quota_mb.saturating_mul(1024 * 1024),
            quotas: cfg
                .users
                .iter()
                .filter_map(|u| u.quota_mb.map(|q| (u.name.clone(), q.saturating_mul(1024 * 1024))))
                .collect(),
            max_note_bytes: (cfg.max_note_kb as usize).saturating_mul(1024),
            ..Limits::default()
        }
    }
}

/// Stops a directory walk that has run too long or found too many files.
struct WalkBudget {
    deadline: Instant,
    max_files: usize,
    files: usize,
    reason: Option<&'static str>,
}

impl WalkBudget {
    fn new(time: Duration, max_files: usize) -> WalkBudget {
        WalkBudget { deadline: Instant::now() + time, max_files, files: 0, reason: None }
    }
    fn exhausted(&mut self) -> bool {
        if self.reason.is_none() {
            if self.files >= self.max_files {
                self.reason = Some("files");
            } else if Instant::now() >= self.deadline {
                self.reason = Some("time");
            }
        }
        self.reason.is_some()
    }
}
const MAX_HITS: usize = 200;
const MAX_SNIPPET_CHARS: usize = 300;

pub struct Store {
    data_dir: PathBuf,
    root: PathBuf,
    trash_dir: PathBuf,
    write_lock: Mutex<()>,
    /// Parsed link data per file, keyed by absolute path and validated by (mtime, ctime, size, inode).
    cache: Mutex<LinkCache>,
    limits: Mutex<Arc<Limits>>,
    /// Measured notes usage per user (when, bytes), see `Store::check_quota`.
    usage: Mutex<HashMap<String, (Instant, u64)>>,
}

#[derive(Default)]
struct LinkCache {
    map: HashMap<PathBuf, Cached>,
    /// Estimated heap of `map`.
    bytes: usize,
}

fn cached_cost(path: &Path, c: &Cached) -> usize {
    let links = c.parsed.as_ref().map_or(0, |(title, links)| {
        title.as_ref().map_or(0, String::len)
            + links
                .iter()
                .map(|l| 120 + l.target.len() + l.alias.as_ref().map_or(0, String::len) + l.heading.as_ref().map_or(0, String::len))
                .sum::<usize>()
    });
    200 + path.as_os_str().len() + links
}

#[derive(Clone)]
struct Cached {
    key: (i64, i64, i64, i64, u64, u64),
    /// None when the file is unusable for linking (not UTF-8, or too large).
    parsed: Option<(Option<String>, Arc<Vec<note::WikiLink>>)>,
}

fn file_key(m: &fs::Metadata) -> (i64, i64, i64, i64, u64, u64) {
    (m.mtime(), m.mtime_nsec(), m.ctime(), m.ctime_nsec(), m.size(), m.ino())
}

/// Read a note file, refusing anything over `max` bytes (`max_note_kb`).
fn read_capped(max: usize, abs: &Path, rel: &str) -> Result<Vec<u8>> {
    let f = fs::File::open(abs)?;
    let mut buf = Vec::new();
    f.take(max as u64 + 1).read_to_end(&mut buf)?;
    if buf.len() > max {
        return Err(too_large(max, rel));
    }
    Ok(buf)
}

fn too_large(max: usize, rel: &str) -> VaultError {
    VaultError::too_large(format!("note '{rel}' is larger than {}", fmt_limit(max)))
}

/// `2 MiB` for whole MiB, else `N KiB`.
fn fmt_limit(max: usize) -> String {
    if max % (1024 * 1024) == 0 {
        format!("{} MiB", max / 1024 / 1024)
    } else {
        format!("{} KiB", max / 1024)
    }
}

#[derive(Debug, Serialize)]
pub struct Entry {
    pub name: String,
    pub path: String,
    pub kind: &'static str,
}

#[derive(Debug, Serialize)]
pub struct ListResult {
    pub folder: String,
    pub entries: Vec<Entry>,
}

#[derive(Debug, Serialize)]
pub struct LinkInfo {
    pub target: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub alias: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub heading: Option<String>,
    /// resolved | ambiguous | unresolved (missing, or not readable by this token)
    pub status: &'static str,
    /// The matching note when resolved.
    pub path: Option<String>,
    /// All matching notes when ambiguous.
    pub candidates: Vec<String>,
}

#[derive(Debug, Serialize)]
pub struct Backlink {
    pub path: String,
    pub target: String,
    /// True when the link name matches more than one readable note (this note is one candidate).
    pub ambiguous: bool,
}

#[derive(Debug, Serialize)]
pub struct BacklinksResult {
    pub path: String,
    pub backlinks: Vec<Backlink>,
}

/// A readable note as far as link resolution cares: path, lowercase title and its wikilinks.
pub struct IndexEntry {
    pub rel: String,
    pub title: Option<String>,
    pub links: Arc<Vec<note::WikiLink>>,
}

/// Lookup maps over the notes one caller can read, built once per request. A link target
/// matches a note whose filename stem, path (without .md), or frontmatter title equals it
/// (case-insensitive). Only entries in the caller's view are passed in, so nothing leaks.
pub struct LinkIndex {
    pub entries: Vec<IndexEntry>,
    by_stem: HashMap<String, Vec<usize>>,
    by_path: HashMap<String, Vec<usize>>,
    by_title: HashMap<String, Vec<usize>>,
}

/// Lowercased link target without a trailing `.md`. Safe on any UTF-8 text.
fn clean_target(target: &str) -> String {
    let mut t = target.trim();
    if t.len() >= 3 && t.get(t.len() - 3..).is_some_and(|s| s.eq_ignore_ascii_case(".md")) {
        t = &t[..t.len() - 3];
    }
    t.trim().to_lowercase()
}

impl LinkIndex {
    pub fn new(entries: Vec<IndexEntry>) -> LinkIndex {
        let mut by_stem: HashMap<String, Vec<usize>> = HashMap::new();
        let mut by_path: HashMap<String, Vec<usize>> = HashMap::new();
        let mut by_title: HashMap<String, Vec<usize>> = HashMap::new();
        for (i, e) in entries.iter().enumerate() {
            let noext = e.rel.strip_suffix(".md").unwrap_or(&e.rel).to_lowercase();
            let stem = noext.rsplit('/').next().unwrap_or("").to_string();
            by_stem.entry(stem).or_default().push(i);
            by_path.entry(noext).or_default().push(i);
            if let Some(t) = &e.title {
                by_title.entry(t.clone()).or_default().push(i);
            }
        }
        LinkIndex { entries, by_stem, by_path, by_title }
    }

    /// Paths of the notes `target` refers to, in index order.
    pub fn resolve(&self, target: &str) -> Vec<String> {
        let t = clean_target(target);
        if t.is_empty() {
            return vec![];
        }
        let mut idx: Vec<usize> = Vec::new();
        for m in [&self.by_stem, &self.by_path, &self.by_title] {
            if let Some(v) = m.get(&t) {
                idx.extend(v);
            }
        }
        idx.sort_unstable();
        idx.dedup();
        idx.into_iter().map(|i| self.entries[i].rel.clone()).collect()
    }
}

#[derive(Debug, Serialize)]
pub struct ReadResult {
    /// True when the note has more wikilinks than `note::MAX_LINKS_PER_NOTE`; `links` holds the first ones.
    #[serde(skip_serializing_if = "is_false")]
    pub links_truncated: bool,
    pub path: String,
    /// Full stored text, exactly as written.
    pub content: String,
    pub checksum: String,
    /// Best-effort key/value pairs from a leading `---` block.
    pub frontmatter: BTreeMap<String, String>,
    /// Content after the frontmatter block (equal to `content` when there is none).
    pub body: String,
    /// Wikilinks in the note, each resolved among notes this token can read.
    pub links: Vec<LinkInfo>,
}

#[derive(Debug, Serialize)]
pub struct Hit {
    pub path: String,
    pub line: usize,
    pub text: String,
}

#[derive(Debug, Serialize)]
pub struct SearchResult {
    pub query: String,
    pub hits: Vec<Hit>,
    pub truncated: bool,
    /// How the hits matched: `phrase` (the whole query as one substring), or, when that found
    /// nothing for a multi-word query, `all_words` (lines with any query word, from notes that
    /// contain every word) or `any_word` (lines with any query word).
    pub match_mode: &'static str,
    /// Set when there are no hits: what to try next.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub hint: Option<&'static str>,
    /// Why the scan stopped early (`time`, `files` or `bytes`): later notes were not searched.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub limited_by: Option<&'static str>,
    /// How many readable notes were not searched because they are over `max_note_kb`
    /// (`too_large`) or not valid UTF-8 (`not_utf8`).
    #[serde(skip_serializing_if = "is_zero")]
    pub skipped_count: usize,
    /// The first `MAX_SKIPPED_LISTED` of them.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub skipped: Vec<Skipped>,
}

/// A note `search` could not look into.
#[derive(Debug, Serialize, Clone)]
pub struct Skipped {
    pub path: String,
    /// `too_large` or `not_utf8`.
    pub reason: &'static str,
}

/// Most skipped notes named in one search result (the count is always exact).
pub const MAX_SKIPPED_LISTED: usize = 20;

fn skip(list: &mut Vec<Skipped>, count: &mut usize, rel: &str, reason: &'static str) {
    *count += 1;
    if list.len() < MAX_SKIPPED_LISTED {
        list.push(Skipped { path: rel.to_string(), reason });
    }
}

fn is_zero(n: &usize) -> bool {
    *n == 0
}

fn is_false(b: &bool) -> bool {
    !*b
}

#[derive(Debug, Serialize)]
pub struct WriteResult {
    pub path: String,
    pub checksum: String,
    pub created: bool,
    pub appended: bool,
}

#[derive(Debug, Serialize)]
pub struct EditResult {
    pub path: String,
    pub checksum: String,
    pub replacements: usize,
}

#[derive(Debug, Serialize)]
pub struct DeleteResult {
    pub path: String,
    pub deleted: bool,
}

#[derive(Debug, Serialize)]
pub struct MoveResult {
    pub from: String,
    pub to: String,
    pub overwritten: bool,
}

#[derive(Debug, Serialize)]
pub struct WhoAmI {
    pub user: String,
    pub token: String,
    pub grants: Vec<Grant>,
}

/// Highest access any grant gives to `rel`, if any covers it.
///
/// Private homes: a path inside another user's home has no access whatever the grants say
/// (`Private::blocks`). Every read, list, search, find and write check goes through here.
pub(crate) fn access_for(token: &Token, rel: &str) -> Option<Access> {
    if token.private.blocks(rel) {
        return None;
    }
    token
        .grants
        .iter()
        .filter(|g| paths::covers(&g.folder, rel))
        .map(|g| g.access)
        .max()
}

fn require(token: &Token, rel: &str, need: Access) -> Result<()> {
    match access_for(token, rel) {
        Some(have) if have >= need => Ok(()),
        Some(_) => Err(VaultError::forbidden(format!(
            "token '{}' is read-only for '{rel}'",
            token.label
        ))),
        None => Err(VaultError::forbidden(format!(
            "token '{}' has no grant covering '{rel}'",
            token.label
        ))),
    }
}

/// A folder is visible if it is inside a grant or is an ancestor of one.
pub(crate) fn visible_dir(token: &Token, rel: &str) -> bool {
    !token.private.hides_dir(rel)
        && token.grants.iter().any(|g| paths::related(rel, &g.folder))
}

/// `create_dir_all` with mode 0700 for every folder it creates (SR6 #12). Existing folders keep
/// their mode.
pub(crate) fn create_private_dirs(p: &Path) -> std::io::Result<()> {
    use std::os::unix::fs::DirBuilderExt;
    fs::DirBuilder::new().recursive(true).mode(0o700).create(p)
}

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Atomic replace: write a uniquely named temp file in the same folder, fsync it, rename it
/// over the target, then fsync the folder so the rename survives a crash.
pub(crate) fn write_atomic(abs: &Path, bytes: &[u8]) -> Result<()> {
    let parent = abs
        .parent()
        .ok_or_else(|| VaultError::internal("note has no parent folder"))?;
    create_private_dirs(parent)?;
    let name = abs
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| VaultError::internal("note name is not UTF-8"))?;
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp = parent.join(format!(".{name}.{}.{n}.vault-tmp", std::process::id()));
    let result = (|| -> std::io::Result<()> {
        use std::os::unix::fs::OpenOptionsExt;
        let mut f = fs::OpenOptions::new().write(true).create_new(true).mode(0o600).open(&tmp)?;
        f.write_all(bytes)?;
        f.sync_all()?;
        drop(f);
        fs::rename(&tmp, abs)?;
        if let Ok(dir) = fs::File::open(parent) {
            let _ = dir.sync_all();
        }
        Ok(())
    })();
    if let Err(e) = result {
        let _ = fs::remove_file(&tmp);
        return Err(e.into());
    }
    Ok(())
}

/// Total size of regular files under `dir` (no symlinks, no dot-names), looking at no more
/// than `USAGE_MAX_ENTRIES` entries in all.
fn dir_bytes(dir: &Path, rel: &str, private: &crate::config::Private, seen: &mut usize) -> u64 {
    let Ok(rd) = fs::read_dir(dir) else { return 0 };
    let mut total = 0;
    for ent in rd.flatten() {
        *seen += 1;
        if *seen > USAGE_MAX_ENTRIES {
            break;
        }
        if ent.file_name().to_str().is_none_or(|n| n.starts_with('.')) {
            continue;
        }
        let Ok(ft) = ent.file_type() else { continue };
        if ft.is_dir() {
            // Other users' private homes do not count against this principal (and are not read).
            let child = paths::join(rel, ent.file_name().to_str().unwrap_or(""));
            if private.hides_dir(&child) {
                continue;
            }
            total += dir_bytes(&ent.path(), &child, private, seen);
        } else if ft.is_file() {
            total += ent.metadata().map(|m| m.len()).unwrap_or(0);
        }
    }
    total
}

/// Move a file (or symlink) to `dst`, which may be on another filesystem (the notes root
/// can be its own bind mount, so `rename` fails with EXDEV).
pub(crate) fn move_file(src: &Path, dst: &Path) -> std::io::Result<()> {
    move_file_with(src, dst, |a, b| fs::rename(a, b))
}

/// `rename` is injectable so tests can simulate EXDEV. On EXDEV: copy to `<dst>.part` next to
/// the destination, fsync, rename within that filesystem, then remove the original. If any
/// step fails the original is left in place and the partial copy is removed.
pub(crate) fn move_file_with(
    src: &Path,
    dst: &Path,
    rename: impl Fn(&Path, &Path) -> std::io::Result<()>,
) -> std::io::Result<()> {
    match rename(src, dst) {
        Err(e) if e.raw_os_error() == Some(18) => {}
        other => return other,
    }
    let mut tmp = dst.as_os_str().to_owned();
    tmp.push(".part");
    let tmp = PathBuf::from(tmp);
    let res = (|| -> std::io::Result<()> {
        let meta = fs::symlink_metadata(src)?;
        if meta.file_type().is_symlink() {
            let _ = fs::remove_file(&tmp);
            std::os::unix::fs::symlink(fs::read_link(src)?, &tmp)?;
        } else {
            let mut from = fs::File::open(src)?;
            let mut to = fs::OpenOptions::new().write(true).create_new(true).open(&tmp)?;
            std::io::copy(&mut from, &mut to)?;
            to.sync_all()?;
            let _ = fs::set_permissions(&tmp, meta.permissions());
        }
        fs::rename(&tmp, dst)
    })();
    if let Err(e) = res {
        let _ = fs::remove_file(&tmp);
        return Err(e);
    }
    if let Some(dir) = dst.parent() {
        if let Ok(d) = fs::File::open(dir) {
            let _ = d.sync_all();
        }
    }
    fs::remove_file(src)
}

impl Store {
    /// Notes live in `<data_dir>/notes`; trash lives in `<data_dir>/.trash`.
    pub fn open(data_dir: &Path) -> Result<Store> {
        let root = data_dir.join("notes");
        create_private_dirs(data_dir)?;
        create_private_dirs(&root)?;
        Ok(Store {
            data_dir: data_dir.to_path_buf(),
            root: fs::canonicalize(&root)?,
            trash_dir: data_dir.join(".trash"),
            write_lock: Mutex::new(()),
            cache: Mutex::new(LinkCache::default()),
            limits: Mutex::new(Arc::new(Limits::default())),
            usage: Mutex::new(HashMap::new()),
        })
    }

    /// Replace the config-dependent limits (the server calls this after every config load).
    pub fn set_limits(&self, l: Limits) {
        *self.limits.lock().unwrap_or_else(|e| e.into_inner()) = Arc::new(l);
    }

    pub fn limits(&self) -> Arc<Limits> {
        self.limits.lock().unwrap_or_else(|e| e.into_inner()).clone()
    }

    /// Bytes of notes under the readwrite grants of `token` (what its user can fill). Measured
    /// from the files, and reused for `USAGE_TTL`; writes add their growth meanwhile.
    fn usage_of(&self, token: &Token) -> u64 {
        {
            let g = self.usage.lock().unwrap_or_else(|e| e.into_inner());
            if let Some((at, n)) = g.get(&token.user) {
                if at.elapsed() < USAGE_TTL {
                    return *n;
                }
            }
        }
        let mut folders: Vec<&str> = token
            .grants
            .iter()
            .filter(|g| g.access == Access::ReadWrite)
            .map(|g| g.folder.as_str())
            .collect();
        folders.sort_unstable();
        folders.dedup();
        let roots = folders.clone();
        folders.retain(|f| !roots.iter().any(|o| o != f && paths::covers(o, f)));
        let mut seen = 0usize;
        let total: u64 = folders
            .iter()
            .map(|f| dir_bytes(&if f.is_empty() { self.root.clone() } else { self.root.join(f) }, f, &token.private, &mut seen))
            .sum();
        self.usage.lock().unwrap_or_else(|e| e.into_inner()).insert(token.user.clone(), (Instant::now(), total));
        total
    }

    /// Refuse a write that grows the user's notes beyond the quota.
    fn check_quota(&self, token: &Token, growth: u64) -> Result<()> {
        if growth == 0 {
            return Ok(());
        }
        let lim = self.limits();
        let quota = lim.quotas.get(&token.user).copied().unwrap_or(lim.default_quota_bytes);
        if quota == 0 {
            return Ok(());
        }
        let used = self.usage_of(token);
        if used.saturating_add(growth) > quota {
            return Err(VaultError::quota_exceeded(format!(
                "storage quota reached for user '{}': {} KiB used of {} KiB; delete notes or ask the admin to raise quota_mb",
                token.user,
                used / 1024,
                quota / 1024
            )));
        }
        Ok(())
    }

    fn note_growth(&self, user: &str, growth: u64) {
        if let Some(e) = self.usage.lock().unwrap_or_else(|e| e.into_inner()).get_mut(user) {
            e.1 = e.1.saturating_add(growth);
        }
    }

    fn forget_usage(&self, user: &str) {
        self.usage.lock().unwrap_or_else(|e| e.into_inner()).remove(user);
    }

    pub fn data_dir(&self) -> &Path {
        &self.data_dir
    }

    fn lock(&self) -> MutexGuard<'_, ()> {
        self.write_lock.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn is_symlink(&self, rel: &str) -> bool {
        fs::symlink_metadata(self.root.join(rel))
            .map(|m| m.file_type().is_symlink())
            .unwrap_or(false)
    }

    /// Relative path (components joined by '/') of an absolute path under the root.
    fn rel_of(&self, abs: &Path) -> Result<String> {
        let rest = abs
            .strip_prefix(&self.root)
            .map_err(|_| VaultError::forbidden(NOT_ACCESSIBLE))?;
        let mut parts: Vec<&str> = Vec::new();
        for c in rest.components() {
            match c {
                Component::Normal(s) => parts.push(
                    s.to_str().ok_or_else(|| VaultError::forbidden(NOT_ACCESSIBLE))?,
                ),
                _ => return Err(VaultError::internal("unexpected path component")),
            }
        }
        Ok(parts.join("/"))
    }

    /// Map a normalized relative path to (absolute target, canonical relative path).
    /// Resolves the deepest existing ancestor and requires it to stay inside the root.
    fn locate(&self, rel: &str) -> Result<(PathBuf, String)> {
        let lexical = if rel.is_empty() { self.root.clone() } else { self.root.join(rel) };
        let mut probe = lexical.clone();
        while fs::symlink_metadata(&probe).is_err() {
            if !probe.pop() || !probe.starts_with(&self.root) {
                return Err(VaultError::internal("cannot resolve path under notes root"));
            }
        }
        let anchor = fs::canonicalize(&probe)
            .map_err(|_| VaultError::forbidden(NOT_ACCESSIBLE))?;
        if !anchor.starts_with(&self.root) {
            return Err(VaultError::forbidden(NOT_ACCESSIBLE));
        }
        let target = match lexical.strip_prefix(&probe) {
            Ok(rest) if !rest.as_os_str().is_empty() => anchor.join(rest),
            _ => anchor,
        };
        let canon = self.rel_of(&target)?;
        Ok((target, canon))
    }

    /// Checked target for a file operation.
    fn file_target(&self, token: &Token, rel: &str, need: Access) -> Result<PathBuf> {
        require(token, rel, need)?;
        let (abs, canon) = self.locate(rel)?;
        if canon != rel {
            require(token, &canon, need).map_err(|_| VaultError::forbidden(NOT_ACCESSIBLE))?;
        }
        Ok(abs)
    }

    /// Checked target for a folder operation (list, search).
    pub(crate) fn dir_target(&self, token: &Token, rel: &str) -> Result<PathBuf> {
        if !visible_dir(token, rel) {
            return Err(VaultError::forbidden(format!(
                "token '{}' has no grant covering folder '{rel}'",
                token.label
            )));
        }
        let (abs, canon) = self.locate(rel)?;
        if !visible_dir(token, &canon) {
            return Err(VaultError::forbidden(NOT_ACCESSIBLE));
        }
        Ok(abs)
    }

    /// Move a file into `.trash/` under a timestamped name. Never deletes data outright.
    fn move_to_trash(&self, victim: &Path) -> Result<()> {
        let name = victim
            .file_name()
            .and_then(|n| n.to_str())
            .ok_or_else(|| VaultError::internal("note name is not UTF-8"))?;
        create_private_dirs(&self.trash_dir)?;
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_millis())
            .unwrap_or(0);
        let mut dest = self.trash_dir.join(format!("{stamp}-{name}"));
        let mut n = 1u32;
        while dest.exists() {
            dest = self.trash_dir.join(format!("{stamp}-{n}-{name}"));
            n += 1;
        }
        move_file(victim, &dest)?;
        let now_ms = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_millis()).unwrap_or(0);
        self.purge_trash_at(now_ms, Some(&dest));
        Ok(())
    }

    /// Enforce trash retention (SR6 #8): entries older than `trash_keep_secs` go, then the
    /// oldest ones until the total is within `trash_max_bytes` and `trash_max_files`. The entry
    /// named by `keep` (the one just trashed) is never removed. Names start with the unix time
    /// in ms. Returns the number removed. `now_ms` is a parameter so tests need no sleeps.
    pub fn purge_trash_at(&self, now_ms: u128, keep: Option<&Path>) -> usize {
        let lim = self.limits();
        let Ok(rd) = fs::read_dir(&self.trash_dir) else { return 0 };
        let mut items: Vec<(u128, u64, PathBuf)> = Vec::new();
        for ent in rd.flatten() {
            let path = ent.path();
            // In-flight cross-device copies (`*.part`) are not trash entries yet.
            if path.extension().is_some_and(|e| e == "part") {
                continue;
            }
            let Ok(meta) = fs::symlink_metadata(&path) else { continue };
            let stamp = ent
                .file_name()
                .to_str()
                .and_then(|n| n.split('-').next())
                .and_then(|d| d.parse::<u128>().ok())
                .unwrap_or(0);
            items.push((stamp, meta.len(), path));
        }
        items.sort();
        let keep_age_ms = lim.trash_keep_secs as u128 * 1000;
        let mut total: u64 = items.iter().map(|i| i.1).sum();
        let mut count = items.len();
        let mut removed = 0;
        for (stamp, size, path) in &items {
            if keep.is_some_and(|k| k == path) {
                continue;
            }
            let too_old = now_ms.saturating_sub(*stamp) > keep_age_ms;
            let too_big = total > lim.trash_max_bytes || count > lim.trash_max_files;
            if !(too_old || too_big) {
                break;
            }
            if fs::remove_file(path).is_ok() {
                removed += 1;
                total = total.saturating_sub(*size);
                count -= 1;
            }
        }
        removed
    }

    /// Share target check: a note (`.md` path, readable by the token) or a folder the token
    /// fully covers (a grant covers the folder itself, not just some of its contents).
    /// Returns the normalized path and its kind. The root is not shareable.
    pub fn share_target(&self, token: &Token, path: &str) -> Result<(String, &'static str)> {
        let rel = paths::normalize(path)?;
        if rel.is_empty() {
            return Err(VaultError::bad_request("a share target path is required"));
        }
        if rel.ends_with(".md") {
            let abs = self.file_target(token, &rel, Access::Read)?;
            if !abs.is_file() {
                return Err(VaultError::not_found(format!("no note '{rel}'")));
            }
            return Ok((rel, "note"));
        }
        let abs = self.dir_target(token, &rel)?;
        if !abs.is_dir() {
            return Err(VaultError::not_found(format!("no folder '{rel}'")));
        }
        if !token.grants.iter().any(|g| paths::covers(&g.folder, &rel)) {
            return Err(VaultError::forbidden(format!(
                "folder '{rel}' is not fully inside your grants; share a note or a smaller folder"
            )));
        }
        Ok((rel, "folder"))
    }

    pub fn whoami(&self, token: &Token) -> WhoAmI {
        WhoAmI {
            user: token.user.clone(),
            token: token.label.clone(),
            grants: token.grants.clone(),
        }
    }

    pub fn list(&self, token: &Token, folder: &str) -> Result<ListResult> {
        let folder = paths::normalize(folder)?;
        let dir = self.dir_target(token, &folder)?;
        if !dir.is_dir() {
            return Err(VaultError::not_found(format!("no folder '{folder}'")));
        }
        let mut entries = Vec::new();
        for ent in fs::read_dir(&dir)? {
            let ent = ent?;
            let Ok(name) = ent.file_name().into_string() else { continue }; // non-UTF-8: skipped everywhere
            if name.starts_with('.') {
                continue;
            }
            let ft = ent.file_type()?; // does not follow symlinks: they are skipped
            let rel = paths::join(&folder, &name);
            if ft.is_dir() {
                if visible_dir(token, &rel) {
                    entries.push(Entry { name, path: rel, kind: "dir" });
                }
            } else if ft.is_file()
                && name.ends_with(".md")
                && access_for(token, &rel).is_some()
            {
                entries.push(Entry { name, path: rel, kind: "file" });
            }
        }
        entries.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(ListResult { folder, entries })
    }

    pub fn read(&self, token: &Token, path: &str) -> Result<ReadResult> {
        let rel = paths::note_path(path)?;
        let abs = self.file_target(token, &rel, Access::Read)?;
        if !abs.is_file() {
            return Err(VaultError::not_found(format!("no note '{rel}'")));
        }
        let bytes = read_capped(self.limits().max_note_bytes, &abs, &rel)?;
        let checksum = sha256_hex(&bytes);
        let content = String::from_utf8(bytes)
            .map_err(|_| VaultError::bad_request(format!("note '{rel}' is not valid UTF-8")))?;
        let (frontmatter, body) = note::split_frontmatter(&content);
        let body = body.to_string();
        let links = self.resolve_links(token, &content)?;
        let links_truncated = links.len() >= note::MAX_LINKS_PER_NOTE;
        Ok(ReadResult { links_truncated, path: rel, content, checksum, frontmatter, body, links })
    }

    /// Readable notes, parsed for link resolution (maps built once per call). Notes that are
    /// not UTF-8 or are over the size cap cannot be linked. Parsed data is cached per file
    /// and revalidated by (mtime, ctime, size, inode), so only changed files are re-read.
    pub fn visible_index(&self, token: &Token) -> Result<LinkIndex> {
        let mut files = Vec::new();
        let lim = self.limits();
        // Past the budget the index is partial (links to later notes show as unresolved).
        let mut budget = WalkBudget::new(lim.search_time * 2, CACHE_LIMIT);
        self.walk(token, "", &self.root, &mut files, &mut budget)?;
        let mut out = Vec::new();
        for (rel, abs) in files {
            let Ok(meta) = fs::metadata(&abs) else { continue };
            let key = file_key(&meta);
            let hit = self
                .cache
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .map
                .get(&abs)
                .filter(|c| c.key == key)
                .cloned();
            let cached = match hit {
                Some(c) => c,
                None => {
                    let parsed = if meta.len() as usize > self.limits().max_note_bytes {
                        None
                    } else {
                        fs::read(&abs).ok().and_then(|b| String::from_utf8(b).ok()).map(|content| {
                            let title = note::split_frontmatter(&content)
                                .0
                                .get("title")
                                .map(|t| t.trim().to_lowercase());
                            (title, Arc::new(note::wikilinks(&content)))
                        })
                    };
                    let c = Cached { key, parsed };
                    let cost = cached_cost(&abs, &c);
                    let mut cache = self.cache.lock().unwrap_or_else(|e| e.into_inner());
                    if cache.map.len() >= CACHE_LIMIT || cache.bytes + cost > CACHE_BYTES {
                        cache.map.clear();
                        cache.bytes = 0;
                    }
                    if let Some(old) = cache.map.insert(abs.clone(), c.clone()) {
                        cache.bytes = cache.bytes.saturating_sub(cached_cost(&abs, &old));
                    }
                    cache.bytes += cost;
                    c
                }
            };
            if let Some((title, links)) = cached.parsed {
                out.push(IndexEntry { rel, title, links });
            }
        }
        Ok(LinkIndex::new(out))
    }

    fn resolve_links(&self, token: &Token, content: &str) -> Result<Vec<LinkInfo>> {
        let links = note::wikilinks(content);
        if links.is_empty() {
            return Ok(vec![]);
        }
        let index = self.visible_index(token)?;
        Ok(links
            .into_iter()
            .map(|l| {
                let cands = index.resolve(&l.target);
                let (status, path, candidates) = match cands.len() {
                    0 => ("unresolved", None, vec![]),
                    1 => ("resolved", Some(cands[0].clone()), vec![]),
                    _ => ("ambiguous", None, cands),
                };
                LinkInfo {
                    target: l.target,
                    alias: l.alias,
                    heading: l.heading,
                    status,
                    path,
                    candidates,
                }
            })
            .collect())
    }

    /// Readable notes that link to `path` (by any wikilink that resolves to it). For a
    /// symlinked note the links to its real target are reported.
    pub fn backlinks(&self, token: &Token, path: &str) -> Result<BacklinksResult> {
        let rel = paths::note_path(path)?;
        let abs = self.file_target(token, &rel, Access::Read)?;
        if !abs.is_file() {
            return Err(VaultError::not_found(format!("no note '{rel}'")));
        }
        let bytes = read_capped(self.limits().max_note_bytes, &abs, &rel)?;
        if std::str::from_utf8(&bytes).is_err() {
            return Err(VaultError::bad_request(format!("note '{rel}' is not valid UTF-8")));
        }
        let (_, canon) = self.locate(&rel)?;
        let index = self.visible_index(token)?;
        let mut backlinks = Vec::new();
        for entry in &index.entries {
            if entry.rel == canon {
                continue;
            }
            for link in entry.links.iter() {
                let cands = index.resolve(&link.target);
                if cands.iter().any(|c| *c == canon) {
                    backlinks.push(Backlink {
                        path: entry.rel.clone(),
                        target: link.target.clone(),
                        ambiguous: cands.len() > 1,
                    });
                    break; // one row per source note
                }
            }
        }
        Ok(BacklinksResult { path: rel, backlinks })
    }

    /// Collect readable, non-symlink `.md` files under `abs_dir` (pruned to visible folders).
    fn walk(
        &self,
        token: &Token,
        rel_dir: &str,
        abs_dir: &Path,
        out: &mut Vec<(String, PathBuf)>,
        budget: &mut WalkBudget,
    ) -> Result<()> {
        let mut ents: Vec<fs::DirEntry> = fs::read_dir(abs_dir)?.collect::<std::io::Result<_>>()?;
        ents.sort_by_key(|e| e.file_name());
        for ent in ents {
            if budget.exhausted() {
                return Ok(());
            }
            let Ok(name) = ent.file_name().into_string() else { continue };
            if name.starts_with('.') {
                continue;
            }
            let ft = ent.file_type()?;
            let rel = paths::join(rel_dir, &name);
            if ft.is_dir() {
                if visible_dir(token, &rel) {
                    self.walk(token, &rel, &ent.path(), out, budget)?;
                }
            } else if ft.is_file() && name.ends_with(".md") && access_for(token, &rel).is_some()
            {
                budget.files += 1;
                out.push((rel, ent.path()));
            }
        }
        Ok(())
    }

    pub fn search(&self, token: &Token, query: &str, folder: Option<&str>) -> Result<SearchResult> {
        let q = query.trim();
        if q.is_empty() {
            return Err(VaultError::bad_request("query is required"));
        }
        let folder = paths::normalize(folder.unwrap_or(""))?;
        let base = self.dir_target(token, &folder)?;
        if !base.is_dir() {
            return Err(VaultError::not_found(format!("no folder '{folder}'")));
        }
        let mut files = Vec::new();
        let lim = self.limits();
        let started = Instant::now();
        let mut budget = WalkBudget::new(lim.search_time, lim.search_max_files);
        self.walk(token, &folder, &base, &mut files, &mut budget)?;
        let mut limited_by = budget.reason;

        let needle = q.to_lowercase();
        let words: Vec<String> = needle.split_whitespace().map(str::to_string).collect();
        let multi = words.len() > 1;
        let mut hits = Vec::new();
        let mut truncated = false;
        let mut all_hits: Vec<Hit> = Vec::new();
        let mut any_hits: Vec<Hit> = Vec::new();
        let (mut all_trunc, mut any_trunc) = (false, false);
        let mut scanned: u64 = 0;
        let mut skipped: Vec<Skipped> = Vec::new();
        let mut skipped_count = 0usize;
        'files: for (rel, abs) in files {
            if scanned >= lim.search_max_bytes {
                limited_by = Some("bytes");
                break;
            }
            if started.elapsed() >= lim.search_time {
                limited_by = Some("time");
                break;
            }
            let bytes = match read_capped(self.limits().max_note_bytes, &abs, &rel) {
                Ok(b) => b,
                Err(e) if e.kind == crate::error::Kind::TooLarge => {
                    skip(&mut skipped, &mut skipped_count, &rel, "too_large");
                    continue;
                }
                Err(_) => continue,
            };
            scanned += bytes.len() as u64;
            // Non-UTF-8 and oversized notes are skipped by search, and counted in the result.
            let Ok(text) = String::from_utf8(bytes) else {
                skip(&mut skipped, &mut skipped_count, &rel, "not_utf8");
                continue;
            };
            let lower_note = if multi { text.to_lowercase() } else { String::new() };
            let has_all = multi && words.iter().all(|w| lower_note.contains(w.as_str()));
            for (i, line) in text.lines().enumerate() {
                let lower = line.to_lowercase();
                if lower.contains(&needle) {
                    if hits.len() == MAX_HITS {
                        truncated = true;
                        break 'files;
                    }
                    hits.push(Hit {
                        path: rel.clone(),
                        line: i + 1,
                        text: line.chars().take(MAX_SNIPPET_CHARS).collect(),
                    });
                } else if multi && words.iter().any(|w| lower.contains(w.as_str())) {
                    let hit = || Hit {
                        path: rel.clone(),
                        line: i + 1,
                        text: line.chars().take(MAX_SNIPPET_CHARS).collect(),
                    };
                    if has_all {
                        if all_hits.len() < MAX_HITS { all_hits.push(hit()); } else { all_trunc = true; }
                    }
                    if any_hits.len() < MAX_HITS { any_hits.push(hit()); } else { any_trunc = true; }
                }
            }
        }
        let mut match_mode = "phrase";
        if hits.is_empty() && multi {
            if !all_hits.is_empty() {
                hits = all_hits;
                truncated = all_trunc;
                match_mode = "all_words";
            } else if !any_hits.is_empty() {
                hits = any_hits;
                truncated = any_trunc;
                match_mode = "any_word";
            }
        }
        let hint = if hits.is_empty() {
            Some("No matches. search is keyword text matching, not a question: try one or two distinctive words (not a sentence), or use find for names and frontmatter. Check skipped_count for notes that could not be searched.")
        } else {
            None
        };
        let truncated = truncated || limited_by.is_some();
        Ok(SearchResult { query: q.to_string(), hits, truncated, match_mode, hint, limited_by, skipped_count, skipped })
    }

    pub fn write(
        &self,
        token: &Token,
        path: &str,
        content: &str,
        append: bool,
        expected: Option<&str>,
    ) -> Result<WriteResult> {
        self.write_cond(token, path, content, append, expected, false)
    }

    /// Like `write`, with `must_be_absent` checked under the same lock as the write itself: a
    /// note that exists (even one created a moment ago) is a conflict (SR5 #7).
    pub fn write_cond(
        &self,
        token: &Token,
        path: &str,
        content: &str,
        append: bool,
        expected: Option<&str>,
        must_be_absent: bool,
    ) -> Result<WriteResult> {
        let rel = paths::note_path(path)?;
        if content.len() > self.limits().max_note_bytes {
            return Err(too_large(self.limits().max_note_bytes, &rel));
        }
        let _guard = self.lock();
        let abs = self.file_target(token, &rel, Access::ReadWrite)?;
        if abs.is_dir() {
            return Err(VaultError::bad_request(format!("'{rel}' is a folder")));
        }
        let exists = abs.is_file();
        if must_be_absent && (exists || abs.symlink_metadata().is_ok()) {
            return Err(VaultError::conflict(format!("the note '{rel}' already exists")));
        }
        // The old content is only needed to append or to check a checksum.
        let existing = if exists && (append || expected.is_some()) {
            Some(read_capped(self.limits().max_note_bytes, &abs, &rel)?)
        } else {
            None
        };
        if let Some(exp) = expected {
            match &existing {
                Some(b) if sha256_hex(b) == exp => {}
                Some(b) => {
                    return Err(VaultError::conflict(format!(
                        "checksum mismatch for '{rel}': current is {}",
                        sha256_hex(b)
                    )))
                }
                None => {
                    return Err(VaultError::conflict(format!(
                        "expected a checksum for '{rel}', but the note does not exist"
                    )))
                }
            }
        }
        let created = !exists;
        let old_len = if exists { abs.metadata().map(|m| m.len()).unwrap_or(0) } else { 0 };
        let mut bytes = if append { existing.unwrap_or_default() } else { Vec::new() };
        // An append starts on its own line, or a log entry would run into the one before it.
        let own_line = content.is_empty() || content.starts_with('\n') || content.starts_with("\r\n");
        if !own_line && !bytes.is_empty() && !bytes.ends_with(b"\n") {
            bytes.push(b'\n');
        }
        bytes.extend_from_slice(content.as_bytes());
        if bytes.len() > self.limits().max_note_bytes {
            return Err(too_large(self.limits().max_note_bytes, &rel));
        }
        let growth = (bytes.len() as u64).saturating_sub(old_len);
        self.check_quota(token, growth)?;
        if let Ok(text) = std::str::from_utf8(&bytes) {
            if let Some(replaced) = status::check_write_in(&self.data_dir, &rel, text, &token.user)? {
                bytes = replaced.into_bytes();
            }
        }
        write_atomic(&abs, &bytes)?;
        self.note_growth(&token.user, growth);
        Ok(WriteResult { path: rel, checksum: sha256_hex(&bytes), created, appended: append })
    }

    pub fn edit(
        &self,
        token: &Token,
        path: &str,
        old: &str,
        new: &str,
        expected: Option<&str>,
    ) -> Result<EditResult> {
        let rel = paths::note_path(path)?;
        let _guard = self.lock();
        let abs = self.file_target(token, &rel, Access::ReadWrite)?;
        if !abs.is_file() {
            return Err(VaultError::not_found(format!("no note '{rel}'")));
        }
        let bytes = read_capped(self.limits().max_note_bytes, &abs, &rel)?;
        if let Some(exp) = expected {
            let current = sha256_hex(&bytes);
            if current != exp {
                return Err(VaultError::conflict(format!(
                    "checksum mismatch for '{rel}': current is {current}"
                )));
            }
        }
        if old.is_empty() {
            return Err(VaultError::bad_request("old must not be empty"));
        }
        let text = String::from_utf8(bytes)
            .map_err(|_| VaultError::bad_request(format!("note '{rel}' is not valid UTF-8")))?;
        let count = text.matches(old).count();
        if count == 0 {
            return Err(VaultError::bad_request("old text not found in note"));
        }
        if count > 1 {
            return Err(VaultError::bad_request(format!(
                "old text matches {count} places; include more surrounding context"
            )));
        }
        let updated = text.replacen(old, new, 1);
        if updated.len() > self.limits().max_note_bytes {
            return Err(too_large(self.limits().max_note_bytes, &rel));
        }
        let updated = status::check_write_in(&self.data_dir, &rel, &updated, &token.user)?.unwrap_or(updated);
        let growth = (updated.len() as u64).saturating_sub(text.len() as u64);
        self.check_quota(token, growth)?;
        write_atomic(&abs, updated.as_bytes())?;
        self.note_growth(&token.user, growth);
        Ok(EditResult {
            path: rel,
            checksum: sha256_hex(updated.as_bytes()),
            replacements: 1,
        })
    }

    /// Soft delete: the note moves to `.trash/`. Needs a readwrite grant on the note.
    pub fn delete(&self, token: &Token, path: &str) -> Result<DeleteResult> {
        self.delete_if(token, path, None)
    }

    /// `delete` with an optional checksum compared under the lock, so a change between the
    /// caller's check and the delete cannot be lost (SR5 #7).
    pub fn delete_if(&self, token: &Token, path: &str, expected: Option<&str>) -> Result<DeleteResult> {
        let rel = paths::note_path(path)?;
        let _guard = self.lock();
        let abs = self.file_target(token, &rel, Access::ReadWrite)?;
        if !abs.is_file() {
            return Err(VaultError::not_found(format!("no note '{rel}'")));
        }
        if let Some(exp) = expected {
            let cur = sha256_hex(&read_capped(self.limits().max_note_bytes, &abs, &rel)?);
            if cur != exp {
                return Err(VaultError::conflict(format!("checksum mismatch for '{rel}': current is {cur}")));
            }
        }
        // A symlinked note: trash the link itself, not its (granted) target.
        let victim = if self.is_symlink(&rel) { self.root.join(&rel) } else { abs };
        self.move_to_trash(&victim)?;
        self.forget_usage(&token.user);
        Ok(DeleteResult { path: rel, deleted: true })
    }

    /// Move (rename) a note. Needs readwrite on source and destination. Content is kept as-is.
    /// An existing destination is refused unless `overwrite`; the old destination goes to trash.
    pub fn move_note(&self, token: &Token, from: &str, to: &str, overwrite: bool) -> Result<MoveResult> {
        self.move_note_if(token, from, to, overwrite, None)
    }

    /// `move_note` with an optional source checksum compared under the lock (SR5 #7).
    pub fn move_note_if(&self, token: &Token, from: &str, to: &str, overwrite: bool, expected: Option<&str>) -> Result<MoveResult> {
        let from_rel = paths::note_path(from)?;
        let to_rel = paths::note_path(to)?;
        if from_rel == to_rel {
            return Err(VaultError::bad_request("source and destination are the same note"));
        }
        let _guard = self.lock();
        let src = self.file_target(token, &from_rel, Access::ReadWrite)?;
        if !src.is_file() {
            return Err(VaultError::not_found(format!("no note '{from_rel}'")));
        }
        if self.is_symlink(&from_rel) {
            return Err(VaultError::bad_request("cannot move a symlink"));
        }
        if let Some(exp) = expected {
            let cur = sha256_hex(&read_capped(self.limits().max_note_bytes, &src, &from_rel)?);
            if cur != exp {
                return Err(VaultError::conflict(format!("checksum mismatch for '{from_rel}': current is {cur}")));
            }
        }
        let dst = self.file_target(token, &to_rel, Access::ReadWrite)?;
        if dst.is_dir() {
            return Err(VaultError::bad_request(format!("destination '{to_rel}' is a folder")));
        }
        if self.is_symlink(&to_rel) {
            return Err(VaultError::bad_request("destination is a symlink"));
        }
        let overwritten = dst.is_file();
        if overwritten {
            if !overwrite {
                return Err(VaultError::conflict(format!(
                    "destination '{to_rel}' exists; pass overwrite=true to replace it (the old note goes to trash)"
                )));
            }
            self.move_to_trash(&dst)?;
            self.forget_usage(&token.user);
        }
        if let Some(parent) = dst.parent() {
            create_private_dirs(parent)?;
        }
        fs::rename(&src, &dst)?;
        Ok(MoveResult { from: from_rel, to: to_rel, overwritten })
    }
}

#[cfg(test)]
mod move_file_tests {
    use super::*;

    fn dir(n: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("vault-mv-{n}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        d
    }
    fn exdev(_: &Path, _: &Path) -> std::io::Result<()> {
        Err(std::io::Error::from_raw_os_error(18))
    }

    #[test]
    fn same_fs_move_renames() {
        let d = dir("same");
        fs::write(d.join("a.md"), "hi").unwrap();
        move_file(&d.join("a.md"), &d.join("b.md")).unwrap();
        assert!(!d.join("a.md").exists());
        assert_eq!(fs::read_to_string(d.join("b.md")).unwrap(), "hi");
    }

    #[test]
    fn exdev_falls_back_to_copy_and_remove() {
        let d = dir("exdev");
        fs::write(d.join("a.md"), "hello").unwrap();
        move_file_with(&d.join("a.md"), &d.join("b.md"), exdev).unwrap();
        assert!(!d.join("a.md").exists());
        assert_eq!(fs::read_to_string(d.join("b.md")).unwrap(), "hello");
        assert!(!d.join("b.md.part").exists());
    }

    #[test]
    fn exdev_symlink_is_recreated() {
        let d = dir("exdev-link");
        std::os::unix::fs::symlink("target.md", d.join("l.md")).unwrap();
        move_file_with(&d.join("l.md"), &d.join("m.md"), exdev).unwrap();
        assert!(fs::symlink_metadata(d.join("l.md")).is_err());
        assert_eq!(fs::read_link(d.join("m.md")).unwrap(), PathBuf::from("target.md"));
    }

    #[test]
    fn exdev_copy_failure_keeps_original() {
        let d = dir("exdev-fail");
        fs::write(d.join("a.md"), "keep").unwrap();
        // destination directory does not exist: the copy cannot start
        let r = move_file_with(&d.join("a.md"), &d.join("nodir/b.md"), exdev);
        assert!(r.is_err());
        assert_eq!(fs::read_to_string(d.join("a.md")).unwrap(), "keep");
    }

    #[test]
    fn other_errors_pass_through() {
        let d = dir("other");
        let r = move_file_with(&d.join("nope"), &d.join("x"), |a, b| fs::rename(a, b));
        assert_eq!(r.unwrap_err().kind(), std::io::ErrorKind::NotFound);
    }
}

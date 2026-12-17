mod common;

use common::{open, read_raw, seed, setup, token};
use vault::config::sha256_hex;
use vault::error::Kind;

// --- grant enforcement -------------------------------------------------------

#[test]
fn read_only_token_cannot_write_edit_or_delete() {
    let dir = setup("grant_readonly");
    seed(&dir, "shared/a.md", "hello");
    let (store, cfg) = open(&dir);
    let bob = token(&cfg, "bob-ro");

    assert_eq!(store.read(bob, "shared/a.md").unwrap().content, "hello");

    let e = store.write(bob, "shared/a.md", "x", false, None).unwrap_err();
    assert_eq!(e.kind, Kind::Forbidden, "{e}");
    let e = store.write(bob, "shared/new.md", "x", false, None).unwrap_err();
    assert_eq!(e.kind, Kind::Forbidden, "{e}");
    let e = store.edit(bob, "shared/a.md", "hello", "bye", None).unwrap_err();
    assert_eq!(e.kind, Kind::Forbidden, "{e}");
    let e = store.delete(bob, "shared/a.md").unwrap_err();
    assert_eq!(e.kind, Kind::Forbidden, "{e}");

    // Nothing changed, and the refused write did not create anything.
    assert_eq!(read_raw(&dir, "shared/a.md"), "hello");
    assert!(!dir.join("notes/shared/new.md").exists());
}

#[test]
fn outside_grant_is_forbidden_whether_or_not_file_exists() {
    let dir = setup("grant_outside");
    seed(&dir, "secret/s.md", "top secret");
    let (store, cfg) = open(&dir);
    let alice = token(&cfg, "alice-rw");
    let carol = token(&cfg, "carol-none");

    // Existing and missing files give the same error kind (no existence leak).
    assert_eq!(store.read(alice, "secret/s.md").unwrap_err().kind, Kind::Forbidden);
    assert_eq!(store.read(alice, "secret/missing.md").unwrap_err().kind, Kind::Forbidden);
    assert_eq!(store.write(alice, "secret/x.md", "x", false, None).unwrap_err().kind, Kind::Forbidden);
    assert_eq!(store.delete(alice, "secret/s.md").unwrap_err().kind, Kind::Forbidden);
    assert_eq!(store.list(alice, "secret").unwrap_err().kind, Kind::Forbidden);
    assert_eq!(store.read(carol, "projects/a.md").unwrap_err().kind, Kind::Forbidden);
    assert_eq!(store.search(carol, "a", None).unwrap_err().kind, Kind::Forbidden);

    assert_eq!(read_raw(&dir, "secret/s.md"), "top secret");
    assert!(!dir.join("notes/secret/x.md").exists());
}

// --- path traversal ----------------------------------------------------------

#[test]
fn traversal_and_absolute_paths_are_rejected_and_stay_inside_root() {
    let dir = setup("path_traversal");
    seed(&dir, "shared/s.md", "shared");
    let (store, cfg) = open(&dir);
    let alice = token(&cfg, "alice-rw");

    let bad = [
        "../escape.md",
        "projects/../../escape.md",
        "projects/../shared/s.md",
        "/etc/passwd",
        "projects\\..\\escape.md",
        "projects/.hidden.md",
        "projects/a\0.md",
    ];
    for p in bad {
        let e = store.write(alice, p, "pwned", false, None).unwrap_err();
        assert_eq!(e.kind, Kind::BadRequest, "write {p:?}: {e}");
        let e = store.read(alice, p).unwrap_err();
        assert_eq!(e.kind, Kind::BadRequest, "read {p:?}: {e}");
    }
    assert_eq!(store.list(alice, "../").unwrap_err().kind, Kind::BadRequest);

    assert!(!dir.join("escape.md").exists());
    assert!(!dir.join("notes/escape.md").exists());
    assert!(!dir.join("etc").exists());
    assert_eq!(read_raw(&dir, "shared/s.md"), "shared");
}

#[test]
fn symlinks_cannot_escape_root_or_grants() {
    use std::os::unix::fs::symlink;
    let dir = setup("symlink_escape");
    seed(&dir, "shared/s.md", "shared note");
    fs::create_dir_all(dir.join("outside")).unwrap();
    fs::create_dir_all(dir.join("notes/projects")).unwrap();
    fs::write(dir.join("outside/o.md"), "outside secret").unwrap();
    // notes/projects/* are alice's; these links point outside the root or into a
    // folder alice has no grant for.
    symlink("../../outside/o.md", dir.join("notes/projects/leak.md")).unwrap();
    symlink("../../outside", dir.join("notes/projects/dirlink")).unwrap();
    symlink("../shared/s.md", dir.join("notes/projects/peek.md")).unwrap();

    let (store, cfg) = open(&dir);
    let alice = token(&cfg, "alice-rw");

    assert_eq!(store.read(alice, "projects/leak.md").unwrap_err().kind, Kind::Forbidden);
    assert_eq!(store.write(alice, "projects/leak.md", "pwned", false, None).unwrap_err().kind, Kind::Forbidden);
    assert_eq!(store.delete(alice, "projects/leak.md").unwrap_err().kind, Kind::Forbidden);
    assert_eq!(store.write(alice, "projects/dirlink/new.md", "x", false, None).unwrap_err().kind, Kind::Forbidden);
    assert_eq!(store.read(alice, "projects/peek.md").unwrap_err().kind, Kind::Forbidden);

    assert_eq!(fs::read_to_string(dir.join("outside/o.md")).unwrap(), "outside secret");
    assert!(!dir.join("outside/new.md").exists());
    assert_eq!(read_raw(&dir, "shared/s.md"), "shared note");
}

use std::fs;

// --- checksum conflicts ------------------------------------------------------

#[test]
fn stale_checksum_returns_conflict_and_leaves_file_unchanged() {
    let dir = setup("checksum_conflict");
    let (store, cfg) = open(&dir);
    let alice = token(&cfg, "alice-rw");

    let w1 = store.write(alice, "projects/c.md", "v1", false, None).unwrap();
    assert_eq!(w1.checksum, sha256_hex(b"v1"));
    assert!(w1.created);

    let e = store.write(alice, "projects/c.md", "v2", false, Some("deadbeef")).unwrap_err();
    assert_eq!(e.kind, Kind::Conflict, "{e}");
    assert_eq!(read_raw(&dir, "projects/c.md"), "v1");

    let w2 = store.write(alice, "projects/c.md", "v2", false, Some(&w1.checksum)).unwrap();
    assert!(!w2.created);

    // Edit with the now-stale checksum conflicts.
    let e = store.edit(alice, "projects/c.md", "v2", "v3", Some(&w1.checksum)).unwrap_err();
    assert_eq!(e.kind, Kind::Conflict, "{e}");
    assert_eq!(read_raw(&dir, "projects/c.md"), "v2");

    // Edit with the current checksum succeeds, and reads report the same checksum.
    let ed = store.edit(alice, "projects/c.md", "v2", "v3", Some(&w2.checksum)).unwrap();
    assert_eq!(read_raw(&dir, "projects/c.md"), "v3");
    assert_eq!(store.read(alice, "projects/c.md").unwrap().checksum, ed.checksum);

    // A checksum on a note that does not exist is a conflict, not a silent create.
    let e = store.write(alice, "projects/nope.md", "x", false, Some(&w1.checksum)).unwrap_err();
    assert_eq!(e.kind, Kind::Conflict, "{e}");
    assert!(!dir.join("notes/projects/nope.md").exists());
}

#[test]
fn edit_requires_unique_match() {
    let dir = setup("edit_unique");
    seed(&dir, "projects/e.md", "x x");
    let (store, cfg) = open(&dir);
    let alice = token(&cfg, "alice-rw");
    assert_eq!(store.edit(alice, "projects/e.md", "x", "y", None).unwrap_err().kind, Kind::BadRequest);
    assert_eq!(store.edit(alice, "projects/e.md", "zzz", "y", None).unwrap_err().kind, Kind::BadRequest);
    assert_eq!(read_raw(&dir, "projects/e.md"), "x x");
}

// --- append-create -----------------------------------------------------------

#[test]
fn append_creates_missing_note_then_appends() {
    let dir = setup("append_create");
    let (store, cfg) = open(&dir);
    let alice = token(&cfg, "alice-rw");

    let a1 = store.write(alice, "projects/log", "one\n", true, None).unwrap();
    assert!(a1.created && a1.appended);
    assert_eq!(a1.path, "projects/log.md", "missing .md is added");
    assert_eq!(read_raw(&dir, "projects/log.md"), "one\n");

    let a2 = store.write(alice, "projects/log.md", "two\n", true, None).unwrap();
    assert!(!a2.created);
    assert_eq!(read_raw(&dir, "projects/log.md"), "one\ntwo\n");
    assert_eq!(a2.checksum, sha256_hex(b"one\ntwo\n"));

    // Plain write replaces; append into a nested missing folder also works.
    store.write(alice, "projects/log.md", "fresh", false, None).unwrap();
    assert_eq!(read_raw(&dir, "projects/log.md"), "fresh");
    store.write(alice, "projects/deep/er/n.md", "n", true, None).unwrap();
    assert_eq!(read_raw(&dir, "projects/deep/er/n.md"), "n");
}

#[test]
fn append_starts_on_a_new_line() {
    let dir = setup("append_newline");
    let (store, cfg) = open(&dir);
    let alice = token(&cfg, "alice-rw");
    let path = "projects/log.md";

    // No trailing newline on the note: one is inserted, and the checksum covers it.
    store.write(alice, path, "- one", false, None).unwrap();
    let a = store.write(alice, path, "- two", true, None).unwrap();
    assert_eq!(read_raw(&dir, path), "- one\n- two");
    assert_eq!(a.checksum, sha256_hex(b"- one\n- two"));

    // Nothing is added when the note or the appended text already has the newline.
    store.write(alice, path, "\n- three\n", true, None).unwrap();
    store.write(alice, path, "- four", true, None).unwrap();
    assert_eq!(read_raw(&dir, path), "- one\n- two\n- three\n- four");
    store.write(alice, path, "\r\n- five", true, None).unwrap();
    store.write(alice, path, "", true, None).unwrap();
    assert_eq!(read_raw(&dir, path), "- one\n- two\n- three\n- four\r\n- five");

    // An empty note does not start with a blank line.
    store.write(alice, path, "", false, None).unwrap();
    store.write(alice, path, "first", true, None).unwrap();
    assert_eq!(read_raw(&dir, path), "first");
}

// --- scoped search and listing -----------------------------------------------

#[test]
fn search_and_list_only_cover_granted_folders() {
    let dir = setup("search_scoped");
    seed(&dir, "projects/p.md", "alpha NEEDLE here");
    seed(&dir, "shared/s.md", "needle shared");
    seed(&dir, "secret/s.md", "needle secret");
    seed(&dir, "projects/notes/n.md", "needle nested");
    use std::os::unix::fs::symlink;
    symlink("../secret/s.md", dir.join("notes/projects/peek.md")).unwrap();
    let (store, cfg) = open(&dir);
    let alice = token(&cfg, "alice-rw");
    let bob = token(&cfg, "bob-ro");
    let carol = token(&cfg, "carol-none");

    let r = store.search(alice, "needle", None).unwrap();
    let paths: Vec<&str> = r.hits.iter().map(|h| h.path.as_str()).collect();
    assert_eq!(paths, vec!["projects/notes/n.md", "projects/p.md"], "{paths:?}");
    assert!(!r.truncated);

    let r = store.search(bob, "NEEDLE", None).unwrap();
    assert_eq!(r.hits.len(), 1);
    assert_eq!(r.hits[0].path, "shared/s.md");

    // Asking for a folder outside the grant is forbidden, not an empty result.
    assert_eq!(store.search(alice, "needle", Some("secret")).unwrap_err().kind, Kind::Forbidden);
    assert_eq!(store.search(carol, "needle", None).unwrap_err().kind, Kind::Forbidden);

    // Root listing shows only the granted top folder; symlinks are never listed.
    let names = |l: vault::store::ListResult| -> Vec<String> {
        l.entries.into_iter().map(|e| e.name).collect()
    };
    assert_eq!(names(store.list(alice, "").unwrap()), vec!["projects"]);
    assert_eq!(names(store.list(alice, "projects").unwrap()), vec!["notes", "p.md"]);
    assert_eq!(names(store.list(bob, "").unwrap()), vec!["shared"]);
    assert_eq!(names(store.list(bob, "shared").unwrap()), vec!["s.md"]);
    assert_eq!(store.list(alice, "secret").unwrap_err().kind, Kind::Forbidden);
}

// --- multi-word search falls back instead of returning nothing ----------------

#[test]
fn multi_word_search_falls_back_to_words() {
    let dir = setup("search_fallback");
    seed(&dir, "projects/p.md", "Projects I work on\nsecond line about vault");
    seed(&dir, "shared/s.md", "unrelated");
    let (store, cfg) = open(&dir);
    let alice = token(&cfg, "alice-rw");

    let r = store.search(alice, "work on", None).unwrap();
    assert_eq!(r.match_mode, "phrase");
    assert_eq!(r.hits.len(), 1);

    // Not a phrase anywhere; all words are in the note, so its lines with any word come back.
    let r = store.search(alice, "what vault WORK", None).unwrap();
    assert_eq!(r.match_mode, "any_word");
    let r = store.search(alice, "vault work", None).unwrap();
    assert_eq!(r.match_mode, "all_words");
    assert_eq!(r.hits.len(), 2);

    let r = store.search(alice, "second zzzz", None).unwrap();
    assert_eq!(r.match_mode, "any_word");
    assert_eq!(r.hits[0].path, "projects/p.md");

    let r = store.search(alice, "qqq zzzz", None).unwrap();
    assert!(r.hits.is_empty() && r.hint.is_some());
}

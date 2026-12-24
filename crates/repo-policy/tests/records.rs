// SPDX-License-Identifier: GPL-3.0-or-later
//! The records of the proofs name the sources they were made from; `scripts/check-records.py`
//! refuses a record of other sources without running a proof.

use repo_policy::needs::have;
use repo_policy::repo_root;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// `sourceSha256` of the crate below, as engkani computes it.
const CRATE: &str = "3d4fe43f68bca820f05ffc72c9b152f5a93d9a3484c21f151ff07f1d33b14df0";
/// The SHA-256 of the model `machine M`.
const MODEL: &str = "311636f9bf580a2571f45f37f7cbdf1bed42f2701bc9c914358741a1f8a6e237";

const FILES: &[(&str, &str)] = &[
    ("crates/a/Cargo.toml", "[package]\nname = \"a\"\n"),
    ("crates/a/src/lib.rs", "pub fn one() {}\n"),
    ("crates/a/tests/one.rs", "#[test]\nfn one() {}\n"),
    ("crates/a/README.md", "text\n"),
    ("crates/a/fuzz/Cargo.toml", "[package]\nname = \"b\"\n"),
    ("crates/a/fuzz/src/lib.rs", "pub fn two() {}\n"),
    ("model/generated/quint/m.qnt", "machine M\n"),
];

fn write(root: &Path, file: &str, text: &str) {
    let path = root.join(file);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

/// A repository with one crate, one model and their records.
fn repository(name: &str) -> PathBuf {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&root);
    for (file, text) in FILES {
        write(&root, file, text);
    }
    let rows = [
        (
            "generated/kani/results.json",
            "harnesses",
            format!("\"crateDir\": \"../crates/a\", \"sourceSha256\": \"{CRATE}\""),
        ),
        ("generated/quint/results.json", "modules", model_row()),
        ("test-results/quint-formal.json", "results", model_row()),
    ];
    for (file, key, row) in rows {
        write(
            &root,
            &format!("model/{file}"),
            &format!("{{\"{key}\": [{{{row}}}]}}\n"),
        );
    }
    let script = "scripts/check-records.py";
    write(
        &root,
        script,
        &fs::read_to_string(repo_root().join(script)).unwrap(),
    );
    for args in [["init", "-q"], ["add", "."]] {
        let git = Command::new("git").args(args).current_dir(&root).status();
        assert!(git.unwrap().success());
    }
    root
}

fn model_row() -> String {
    format!("\"qntFile\": \"generated/quint/m.qnt\", \"qntSha256\": \"{MODEL}\"")
}

/// What the check prints for `root`, and whether it passes.
fn checked(root: &Path) -> (bool, String) {
    let run = Command::new("python3")
        .arg(root.join("scripts/check-records.py"))
        .output()
        .unwrap();
    assert!(run.stderr.is_empty(), "{run:?}");
    (run.status.success(), String::from_utf8(run.stdout).unwrap())
}

// TRLC-LINKS: REQ-TC-1617
#[test]
fn a_record_of_other_sources_is_refused() {
    if !have(
        Command::new("python3").arg("--version").output().is_ok(),
        "python3",
    ) {
        return;
    }
    let changes = [
        ("crates/a/src/lib.rs", vec!["crates/a"]),
        ("crates/a/tests/one.rs", vec!["crates/a"]),
        ("crates/a/Cargo.toml", vec!["crates/a"]),
        (
            "model/generated/quint/m.qnt",
            vec!["generated/quint/results", "quint-formal"],
        ),
        // not part of the crate that was proved
        ("crates/a/README.md", vec![]),
        ("crates/a/fuzz/src/lib.rs", vec![]),
        // not known to git
        ("crates/a/src/new.rs", vec![]),
    ];
    for (k, (file, named)) in changes.iter().enumerate() {
        let root = repository(&format!("records-{k}"));
        assert!(checked(&root).0, "{}", checked(&root).1);
        write(&root, file, "changed\n");
        let (passes, text) = checked(&root);
        assert_eq!(passes, named.is_empty(), "{file}: {text}");
        for part in named {
            assert!(text.contains(part), "{file}: {text}");
        }
    }
}

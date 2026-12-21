//! The release workflow (`.github/workflows/release.yml`, docs/ci.md Releases): only its release
//! job may write, it builds with the Rust of ci.yml, and every tool it packages is a binary of
//! this workspace, so a renamed or removed tool fails here instead of at the tag.

use repo_policy::repo_root;
use std::fs;
use yaml_rust2::{Yaml, YamlLoader};

fn load(rel: &str) -> Yaml {
    let text = fs::read_to_string(repo_root().join(rel)).expect("read workflow");
    YamlLoader::load_from_str(&text)
        .expect("workflow parses")
        .into_iter()
        .next()
        .expect("one document")
}

// TRLC-LINKS: REQ-TC-1410
/// `contents: write` on the release job alone; read for the rest.
#[test]
fn only_the_release_job_writes() {
    let w = load(".github/workflows/release.yml");
    assert_eq!(w["permissions"]["contents"].as_str(), Some("read"));
    let jobs = w["jobs"].as_hash().expect("jobs");
    for (name, job) in jobs {
        let name = name.as_str().expect("job name");
        let contents = job["permissions"]["contents"].as_str();
        if name == "release" {
            assert_eq!(contents, Some("write"), "job release");
        } else {
            assert_ne!(contents, Some("write"), "job {name} may not write");
        }
    }
}

// TRLC-LINKS: REQ-TC-1410
/// The release is built with the Rust version CI tests with.
#[test]
fn release_rust_is_ci_rust() {
    let ci = load(".github/workflows/ci.yml");
    let rel = load(".github/workflows/release.yml");
    let v = ci["env"]["RUST_VERSION"].as_str().expect("ci RUST_VERSION");
    assert_eq!(rel["env"]["RUST_VERSION"].as_str(), Some(v));
}

// TRLC-LINKS: REQ-TC-1410
/// Every tool of the package step's `for b in ...; do` list is a binary of a workspace crate
/// (`crates/<b>/src/main.rs` or `crates/*/src/bin/<b>.rs`), and the archive's INSTALL exists.
#[test]
fn packaged_tools_exist() {
    let w = load(".github/workflows/release.yml");
    let steps = w["jobs"]["build"]["steps"].as_vec().expect("build steps");
    let run = steps
        .iter()
        .find(|s| s["name"].as_str() == Some("package"))
        .and_then(|s| s["run"].as_str())
        .expect("package step");
    let list = run
        .split_once("for b in ")
        .and_then(|(_, rest)| rest.split_once("; do"))
        .map(|(l, _)| l)
        .expect("for b in ...; do");
    let root = repo_root();
    let tools: Vec<&str> = list.split_whitespace().filter(|w| *w != "\\").collect();
    assert!(tools.contains(&"sharc-build") && tools.contains(&"sharc-cc"));
    let crates: Vec<_> = fs::read_dir(root.join("crates"))
        .expect("crates")
        .map(|e| e.expect("entry").path())
        .collect();
    for t in &tools {
        let found = root.join("crates").join(t).join("src/main.rs").exists()
            || crates
                .iter()
                .any(|c| c.join("src/bin").join(format!("{t}.rs")).exists());
        assert!(found, "release.yml packages {t}, which no crate builds");
    }
    assert!(root.join("docs/releases/INSTALL").exists());
}

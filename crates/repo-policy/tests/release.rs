//! The release workflow (`.github/workflows/release.yml`, docs/ci.md Releases): only its release
//! job may write, it builds with the Rust of ci.yml, every tool it packages is a binary of this
//! workspace, so a renamed or removed tool fails here instead of at the tag, and it packages no
//! file that holds a directory of the computer it was built on.

use repo_policy::repo_root;
use std::fs;
use std::path::Path;
use std::process::Command;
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

/// The script of the step `name` of the release's build job.
fn build_step(name: &str) -> String {
    let w = load(".github/workflows/release.yml");
    let steps = w["jobs"]["build"]["steps"].as_vec().expect("build steps");
    let step = steps.iter().find(|s| s["name"].as_str() == Some(name));
    let run = step.and_then(|s| s["run"].as_str());
    run.unwrap_or_else(|| panic!("no step {name}")).to_string()
}

// TRLC-LINKS: REQ-TC-1410
/// `scripts/build-paths.sh check` accepts `text` in a file.
fn paths_accepted(name: &str, text: &str) -> bool {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    fs::create_dir_all(&dir).expect("directory");
    fs::write(dir.join("tool"), text).expect("write");
    let script = repo_root().join("scripts/build-paths.sh");
    let mut check = Command::new("bash");
    check.arg(script).arg("check").arg(&dir);
    check.env("HOME", "/home/builder").env_remove("CARGO_HOME");
    check.output().expect("bash").status.success()
}

// TRLC-LINKS: REQ-TC-1410
/// The check finds the home directory, cargo's and the checkout's, also between other bytes; the
/// workflow maps them away in the build and runs the check before it packs.
#[test]
fn no_directory_of_the_build_computer_is_packed() {
    let checkout = repo_root().join("crates/sir/src/lib.rs");
    assert!(!paths_accepted(
        "checkout",
        checkout.to_str().expect("text")
    ));
    assert!(!paths_accepted(
        "home",
        "\0/home/builder/.cargo/registry/src/x.rs\0"
    ));
    assert!(paths_accepted(
        "mapped",
        "\0/cargo/registry/src/x.rs /src/a.rs\0"
    ));
    assert!(build_step("build").contains("scripts/build-paths.sh flags"));
    let package = build_step("package");
    let check = package.find("scripts/build-paths.sh check").expect("check");
    assert!(check < package.find("tar -C").expect("tar"));
}

// TRLC-LINKS: REQ-TC-1410
/// Every tool of the package step's `for b in ...; do` list is a binary of a workspace crate
/// (`crates/<b>/src/main.rs` or `crates/*/src/bin/<b>.rs`), and the archive's INSTALL exists.
#[test]
fn packaged_tools_exist() {
    let run = build_step("package");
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

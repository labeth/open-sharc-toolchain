//! No test may pass because it could not run (`repo_policy::needs`): the helper names what is
//! missing and fails a complete run, the tests leave early only through it, and CI's runs are
//! complete ones.

use repo_policy::needs::{have, REQUIRE};
use repo_policy::{repo_root, tracked_files};
use std::collections::BTreeSet;
use std::fs;
use std::panic::catch_unwind;
use std::process::Command;
use yaml_rust2::YamlLoader;

/// Early returns that skip nothing: the file, how the condition begins, and the reason.
const NOT_A_SKIP: &[(&str, &str, &str)] = &[
    (
        "crates/sharc-bench/tests/golden_2146x.rs",
        "if std::env::var_os(\"SHARC_GOLDEN_UPDATE\")",
        "writes the golden file instead of comparing with it",
    ),
    (
        "crates/sharc-ksyn/tests/cache_file.rs",
        "if let (Some(p), Some(w)) = (",
        "the test's own child process, one of its writers",
    ),
    (
        "crates/sharc-ldr/tests/boot_sim.rs",
        "let Ok(path) = std::env::var(\"SHARC_LDR\")",
        "an ignored test, a debug aid that boots the named file",
    ),
];

// TRLC-LINKS: REQ-TC-1603, REQ-TC-1604
/// The one test of this file that asks [`have`]: no other sees the variable change.
#[test]
fn a_missing_tool_is_named_and_fails_a_complete_run() {
    let ask = |found| catch_unwind(|| have(found, "a tool nobody has"));
    for (value, complete) in [(None, false), (Some("0"), false), (Some("1"), true)] {
        match value {
            Some(v) => std::env::set_var(REQUIRE, v),
            None => std::env::remove_var(REQUIRE),
        }
        assert!(ask(true).unwrap(), "{value:?}");
        let failure = ask(false).map_err(|e| *e.downcast::<String>().unwrap());
        let want = if complete {
            Err(format!(
                "{REQUIRE}=1, but this test needs a tool nobody has"
            ))
        } else {
            Ok(false)
        };
        assert_eq!(failure, want, "{value:?}");
    }
}

/// The early returns of the tests in a source file, line by line (the layout is rustfmt's).
#[derive(Default)]
struct Scan {
    /// A `#[test]` was read, its function not yet.
    marked: bool,
    /// The indentation of the test the line is in.
    test: Option<usize>,
    /// The text from the start of the latest `if`, `let` or `match` of the test's own block.
    cond: String,
    /// The conditions of the returns.
    exits: Vec<String>,
}

impl Scan {
    fn of(text: &str) -> Vec<String> {
        let mut s = Self::default();
        text.lines().for_each(|l| s.line(l));
        s.exits
    }

    fn line(&mut self, l: &str) {
        let t = l.trim();
        let indent = l.len() - l.trim_start().len();
        match self.test {
            Some(at) => self.body(indent.saturating_sub(at), t),
            None if t == "#[test]" => self.marked = true,
            None if self.marked && t.starts_with("fn ") => {
                (self.marked, self.test) = (false, Some(indent));
            }
            None => {}
        }
    }

    /// Line `t` of a test, `depth` columns inside it.
    fn body(&mut self, depth: usize, t: &str) {
        let begins = ["if ", "let ", "match "].iter().any(|k| t.starts_with(k));
        match (depth, t) {
            (0, "}") => self.test = None,
            (8, "return;") => self.exits.push(self.cond.clone()),
            (4, _) if begins && t.ends_with("{ return };") => self.exits.push(t.into()),
            (4, _) if begins => self.cond = t.into(),
            _ => self.cond += t,
        }
    }
}

/// The functions of `text` that ask [`have`], and `have` itself.
fn askers(text: &str) -> BTreeSet<String> {
    let mut found = BTreeSet::from(["have".to_string()]);
    let mut name = "";
    for l in text.lines() {
        if let Some((_, rest)) = l.split_once("fn ") {
            name = rest.split(['(', '<']).next().unwrap_or("");
        }
        if l.contains("have(") {
            found.insert(name.to_string());
        }
    }
    found
}

/// The tracked Rust files with tests or their helpers, with their text.
fn test_sources() -> Vec<(String, String)> {
    let read = |f: String| fs::read_to_string(repo_root().join(&f)).map(|t| (f, t));
    tracked_files()
        .into_iter()
        .filter(|f| f.starts_with("crates/") && f.ends_with(".rs"))
        .filter_map(|f| read(f).ok())
        .filter(|(f, t)| f.contains("/tests/") || t.contains("#[test]"))
        .collect()
}

// TRLC-LINKS: REQ-TC-1603, REQ-TC-1604
#[test]
fn tests_leave_early_only_through_the_helper() {
    let sources = test_sources();
    let crate_of = |f: &str| f.split('/').nth(1).unwrap_or("").to_string();
    let asks: BTreeSet<(String, String)> = sources
        .iter()
        .flat_map(|(f, t)| askers(t).into_iter().map(|a| (crate_of(f), a)))
        .collect();
    let excused = |f: &str, cond: &str| {
        let through =
            |(c, a): &(String, String)| *c == crate_of(f) && cond.contains(&format!("{a}("));
        let listed = |x: &&(&str, &str, &str)| x.0 == f && cond.starts_with(x.1);
        asks.iter().any(through) || NOT_A_SKIP.iter().any(|x| listed(&x))
    };
    let bad: Vec<String> = sources
        .iter()
        .flat_map(|(f, t)| Scan::of(t).into_iter().map(move |cond| (f, cond)))
        .filter(|(f, cond)| !excused(f, cond))
        .map(|(f, cond)| format!("{f}: {cond}"))
        .collect();
    assert!(
        bad.is_empty(),
        "tests that return early without repo_policy::needs::have: {bad:#?}"
    );
}

// TRLC-LINKS: REQ-TC-1603, REQ-TC-1604
/// A part of a test that runs only with a solver asks the helper, and nothing else says that
/// it skips.
#[test]
fn no_test_looks_for_a_solver_or_skips_by_itself() {
    let in_a_name = |c: char| c.is_alphanumeric() || c == '_';
    let asks_itself = |l: &str| {
        let mut before = l.rsplit("available(").skip(1);
        before.any(|b| !b.ends_with(in_a_name)) && !l.contains("have(")
    };
    let silent = |l: &&str| asks_itself(l) || l.contains("println!(") && l.contains("skipped");
    let bad: Vec<String> = test_sources()
        .iter()
        .filter(|(f, _)| f.contains("/tests/") && !f.ends_with("tests/needs.rs"))
        .flat_map(|(f, t)| t.lines().filter(silent).map(move |l| format!("{f}: {l}")))
        .collect();
    assert!(bad.is_empty(), "{bad:#?}");
}

// TRLC-LINKS: REQ-TC-1603, REQ-TC-1604
/// scripts/lint.sh keeps to the same switch: cargo-machete is not in the system's directories.
#[test]
fn a_missing_lint_tool_is_named_and_fails_a_complete_run() {
    let lint = |complete| {
        let out = Command::new("bash")
            .args(["scripts/lint.sh", "machete"])
            .current_dir(repo_root())
            .env("PATH", "/usr/bin:/bin")
            .env(REQUIRE, complete)
            .output()
            .expect("lint.sh runs");
        let text = [out.stdout, out.stderr].concat();
        let named = String::from_utf8_lossy(&text).contains("cargo-machete");
        (out.status.success(), named)
    };
    assert_eq!([lint("0"), lint("1")], [(true, true), (false, true)]);
}

// TRLC-LINKS: REQ-TC-1604
#[test]
fn a_silent_skip_is_found() {
    let test =
        |cond: &str| format!("#[test]\nfn t() {{\n    {cond} {{\n        return;\n    }}\n}}\n");
    let found = Scan::of(&test("let Some(faust) = faust() else"));
    assert_eq!(found, ["let Some(faust) = faust() else {"]);
    assert_eq!(Scan::of(&test("if x").replace("#[test]\n", "")), [""; 0]);
    let short = "#[test]\nfn t() {\n    let Some(x) = x() else { return };\n}\n";
    assert_eq!(Scan::of(short), ["let Some(x) = x() else { return };"]);
    let text = "fn tool() -> bool {\n    have(false, \"x\")\n}\nfn other() {}\n";
    assert_eq!(askers(text), ["have", "tool"].map(String::from).into());
}

// TRLC-LINKS: REQ-TC-1604
#[test]
fn ci_runs_are_complete() {
    let file = repo_root().join(".github/workflows/ci.yml");
    let text = fs::read_to_string(file).expect("ci.yml");
    let doc = &YamlLoader::load_from_str(&text).expect("YAML")[0];
    assert_eq!(
        doc["env"][REQUIRE].as_str(),
        Some("1"),
        "{REQUIRE} for every job"
    );
}

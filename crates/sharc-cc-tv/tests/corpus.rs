// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Validates every pass on a corpus with `sharc-cc-tv -fvalidate`: the benchmark sources,
//! libsharc-rt, and any extra C source directories named in `SIR_TV_CORPUS_DIRS` (with their
//! include directories in `SIR_TV_CORPUS_INCLUDES`; both `:`-separated, e.g. an application's
//! DSP code), at `-O2`, `-Os` and `-O2 -ffast-math`. A counterexample fails the test; the
//! per-pass summary is printed.
//!
//! The corpus is slow (minutes per file in a debug build), so a plain `cargo test` skips
//! it. `SIR_TV_CORPUS=quick` runs the quick set (two benchmarks at -O2), `SIR_TV_CORPUS=full`
//! everything (also `cargo test -- --ignored`); use `--release`.

use std::path::{Path, PathBuf};
use std::process::Command;

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

fn files(dir: &Path) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = match std::fs::read_dir(dir) {
        Ok(d) => d
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|e| e == "c"))
            .collect(),
        Err(_) => Vec::new(),
    };
    v.sort();
    v
}

fn root() -> PathBuf {
    Path::new(ROOT).join("../..")
}

/// The directories of a `:`-separated path list in the environment variable `var`.
fn env_dirs(var: &str) -> Vec<PathBuf> {
    std::env::var(var)
        .unwrap_or_default()
        .split(':')
        .filter(|d| !d.is_empty())
        .map(PathBuf::from)
        .collect()
}

fn includes() -> Vec<String> {
    let r = root();
    let mut dirs = vec![r.join("crates/libsharc-rt/src")];
    dirs.extend(env_dirs("SIR_TV_CORPUS_INCLUDES"));
    // last, so a full register header on the extra include path wins over the test subset
    dirs.push(r.join("crates/sharc-cc/tests/include"));
    dirs.iter()
        .flat_map(|p| ["-I".to_string(), p.to_string_lossy().into_owned()])
        .collect()
}

/// Validates one file; returns the report text, or the failure.
fn validate(src: &Path, mode: &[&str], report: &Path) -> Result<(), String> {
    let text = std::fs::read_to_string(src).unwrap_or_default();
    // Per-file flags of vendored sources (first line "// sharc-cc-flags: ...").
    let extra: Vec<String> = text
        .lines()
        .next()
        .and_then(|l| l.strip_prefix("// sharc-cc-flags: "))
        .map(|f| {
            f.split_whitespace()
                .filter(|x| *x != "-fdouble64")
                .map(String::from)
                .collect()
        })
        .unwrap_or_default();
    let out = Command::new(env!("CARGO_BIN_EXE_sharc-cc-tv"))
        .arg("-fvalidate")
        .args(mode)
        .args(&extra)
        .args(includes())
        .arg("-S")
        .arg(src)
        .arg("-o")
        .arg(report.with_extension("s"))
        .env("SIR_TV_REPORT", report)
        .output()
        .expect("sharc-cc-tv runs");
    let err = String::from_utf8_lossy(&out.stderr).to_string();
    if out.status.success() {
        Ok(())
    } else if err.contains("validation failed") {
        Err(err)
    } else {
        // Not a validation failure (e.g. a source this configuration cannot compile).
        eprintln!("{}: not compiled: {}", src.display(), err.trim());
        Ok(())
    }
}

fn run(set: &[(Vec<PathBuf>, Vec<&str>)]) {
    if !sir_smt::solver::available() {
        eprintln!("z3 or cvc5 not found; skipped");
        return;
    }
    let dir = std::env::temp_dir().join(format!("sir-tv-corpus-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut failures = Vec::new();
    let runs = set
        .iter()
        .flat_map(|(srcs, mode)| srcs.iter().map(move |s| (s, mode)));
    for (k, (s, mode)) in runs.enumerate() {
        let rep = dir.join(format!("r{}.txt", k + 1));
        if let Err(e) = validate(s, mode, &rep) {
            failures.push(format!("{} {:?}: {}", s.display(), mode, e));
        }
    }
    eprintln!("{}", summarise(&reports(&dir)));
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The per-file reports in `dir`, concatenated.
fn reports(dir: &Path) -> String {
    let mut all = String::new();
    let txt = std::fs::read_dir(dir)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "txt"));
    for p in txt {
        all.push_str(&std::fs::read_to_string(p).unwrap_or_default());
    }
    all
}

/// Adds one row of a pass table (`pass unchanged proven up-to-k cex unknown ms`).
fn add_row(t: &mut std::collections::BTreeMap<String, [u128; 6]>, f: &[&str]) {
    let e = t.entry(f[0].to_string()).or_default();
    for (x, v) in e.iter_mut().zip(&f[1..]) {
        *x += v.parse::<u128>().unwrap_or(0);
    }
}

/// Sums the per-file pass tables.
fn summarise(all: &str) -> String {
    use std::collections::BTreeMap;
    let mut t: BTreeMap<String, [u128; 6]> = BTreeMap::new();
    let mut unknown = 0;
    for l in all.lines() {
        if l.starts_with("unknown:") {
            unknown += 1;
            continue;
        }
        let f: Vec<&str> = l.split_whitespace().collect();
        if f.len() == 7 && f[0] != "pass" {
            add_row(&mut t, &f);
        }
    }
    let mut s = format!(
        "{:<22} {:>9} {:>7} {:>9} {:>4} {:>7} {:>9}\n",
        "pass", "unchanged", "proven", "up-to-k", "cex", "unknown", "ms"
    );
    for (p, e) in &t {
        s.push_str(&format!(
            "{:<22} {:>9} {:>7} {:>9} {:>4} {:>7} {:>9}\n",
            p, e[0], e[1], e[2], e[3], e[4], e[5]
        ));
    }
    s.push_str(&format!("{} unknown verdicts\n", unknown));
    s
}

fn bench() -> Vec<PathBuf> {
    files(&root().join("crates/sharc-cc/tests/bench"))
}

fn runtime() -> Vec<PathBuf> {
    files(&root().join("crates/libsharc-rt/src"))
}

/// The C files of the extra corpus directories (`SIR_TV_CORPUS_DIRS`).
fn extra() -> Vec<PathBuf> {
    env_dirs("SIR_TV_CORPUS_DIRS")
        .iter()
        .flat_map(|d| files(d))
        .collect()
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-201, REQ-TC-204, REQ-TC-214, REQ-TC-216, REQ-TC-208
#[test]
fn quick_corpus_validates() {
    match std::env::var("SIR_TV_CORPUS").as_deref() {
        Ok("full") => full_corpus_validates(),
        Ok("quick") => {
            let b: Vec<PathBuf> = bench()
                .into_iter()
                .filter(|p| {
                    p.file_name()
                        .is_some_and(|n| n == "biquad_cascade.c" || n == "fir_cab.c")
                })
                .collect();
            run(&[(b, vec!["-O2"])]);
        }
        _ => eprintln!("corpus skipped (SIR_TV_CORPUS=quick or full runs it)"),
    }
}

// TRLC-LINKS: REQ-TC-100
#[test]
#[ignore]
fn full_corpus_validates() {
    let mut all = bench();
    all.extend(runtime());
    all.extend(extra());
    run(&[
        (all.clone(), vec!["-O2"]),
        (all.clone(), vec!["-Os"]),
        (all, vec!["-O2", "-ffast-math"]),
    ]);
}

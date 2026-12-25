// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Validates every pass on a corpus with `sharc-cc-tv -fvalidate`: the benchmark sources,
//! libsharc-rt, and any extra C source directories named in `SIR_TV_CORPUS_DIRS` (with their
//! include directories in `SIR_TV_CORPUS_INCLUDES`; both `:`-separated, e.g. an application's
//! DSP code), at `-O2`, `-Os` and `-O2 -ffast-math`. A counterexample fails the test, and
//! so do a difference that nothing confirmed, a source that does not compile and more unknown
//! verdicts than recorded; the verdicts are printed for each file and each pass.
//!
//! The corpus is slow (up to half an hour for a file), so a plain `cargo test` takes one
//! benchmark at `-O2`; `cargo test -- --ignored` everything, use `--release`.

use repo_policy::needs::{have, SOLVERS};
use std::collections::BTreeMap;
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

/// The verdicts on a file that are neither a proof nor a counterexample, at most: the file, the
/// options and their number, 0 where none is given. All are of the machine stages `postsched`
/// and `branch_layout`, whose check stops at a number of states or of branches.
const UNKNOWN: &[(&str, &str, u32)] = &[("biquad_cascade.c", "-O2", 104), ("fir_cab.c", "-O2", 8)];

/// Validates one file and returns its report, or the compiler's error.
fn validate(src: &Path, mode: &[&str]) -> Result<String, String> {
    let text = std::fs::read_to_string(src).map_err(|e| e.to_string())?;
    // Per-file flags of vendored sources (first line "// sharc-cc-flags: ...").
    let first = text.lines().next().unwrap_or("");
    let flags = first.strip_prefix("// sharc-cc-flags: ").unwrap_or("");
    let extra = flags.split_whitespace().filter(|x| *x != "-fdouble64");
    let name = format!("sir-tv-corpus-{}.txt", std::process::id());
    let report = std::env::temp_dir().join(name);
    let _ = std::fs::remove_file(&report);
    let out = Command::new(env!("CARGO_BIN_EXE_sharc-cc-tv"))
        .arg("-fvalidate")
        .args(mode)
        .args(extra)
        .args(includes())
        .arg("-S")
        .arg(src)
        .args(["-o", "/dev/null"])
        .env("SIR_TV_REPORT", &report)
        // the report names every unconfirmed difference; an error would stop at the first
        .env_remove("SIR_TV_STRICT")
        .output()
        .expect("sharc-cc-tv runs");
    let table = std::fs::read_to_string(&report);
    let _ = std::fs::remove_file(&report);
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).into_owned());
    }
    table.map_err(|e| e.to_string())
}

/// The verdicts of one pass or of all: unchanged, proven, proven up to k, refuted, unconfirmed,
/// unknown; and the time in ms.
type Row = [u32; 7];

/// The rows of a report (`pass unchanged proven up-to-k cex unconfirmed unknown ms`), by pass.
fn rows(report: &str) -> impl Iterator<Item = (&str, Row)> {
    report.lines().filter_map(|l| {
        let (pass, numbers) = l.split_once(' ')?;
        let v: Result<Vec<u32>, _> = numbers.split_whitespace().map(str::parse).collect();
        Some((pass, v.ok()?.try_into().ok()?))
    })
}

fn add(sum: &mut Row, row: Row) {
    sum.iter_mut().zip(row).for_each(|(s, x)| *s += x);
}

fn line(name: &str, [same, proven, up_to_k, refuted, unconfirmed, unknown, ms]: Row) -> String {
    format!(
        "{name:<36} unchanged {same:>4} proven {proven:>4} up-to-k {up_to_k:>4} refuted \
         {refuted} unconfirmed {unconfirmed} unknown {unknown:>4} {ms:>8} ms"
    )
}

/// Prints the verdicts of a file and checks that something was proven, that no difference is
/// left unconfirmed and that no more is unknown than [`UNKNOWN`] says.
fn check(src: &Path, mode: &str, report: &str) -> Result<(), String> {
    let mut sum = Row::default();
    rows(report).for_each(|(_, r)| add(&mut sum, r));
    let name = src.file_name().unwrap_or_default().to_string_lossy();
    println!("{}", line(&format!("{name} {mode}"), sum));
    let known = UNKNOWN.iter().find(|u| u.0 == name && u.1 == mode);
    let most = known.map_or(0, |u| u.2);
    match sum {
        [_, 0, ..] => Err(format!("{name} {mode}: nothing was proven")),
        [.., unconfirmed, _, _] if unconfirmed > 0 => Err(format!(
            "{name} {mode}: {}",
            report
                .lines()
                .filter_map(|l| l.strip_prefix("unconfirmed: "))
                .collect::<Vec<_>>()
                .join("\n")
        )),
        [.., unknown, _] if unknown > most => Err(format!(
            "{name} {mode}: {unknown} unknown verdicts, recorded are {most}"
        )),
        _ => Ok(()),
    }
}

fn run(srcs: &[PathBuf], modes: &[&[&str]]) {
    if !have(sir_smt::solver::available(), SOLVERS) {
        return;
    }
    let mut passes: BTreeMap<String, Row> = BTreeMap::new();
    let mut failures = Vec::new();
    for (mode, src) in modes.iter().flat_map(|m| srcs.iter().map(move |s| (m, s))) {
        let options = mode.join(" ");
        let checked = validate(src, mode).and_then(|report| {
            rows(&report).for_each(|(p, r)| add(passes.entry(p.into()).or_default(), r));
            check(src, &options, &report)
        });
        failures.extend(
            checked
                .err()
                .map(|e| format!("{} {options}: {e}", src.display())),
        );
    }
    passes.iter().for_each(|(p, r)| println!("{}", line(p, *r)));
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-201, REQ-TC-204, REQ-TC-214, REQ-TC-216, REQ-TC-208
#[test]
fn quick_corpus_validates() {
    let fir = root().join("crates/sharc-cc/tests/bench/fir_cab.c");
    run(&[fir], &[&["-O2"]]);
}

// TRLC-LINKS: REQ-TC-100
/// The check that fails on too many unknown verdicts, on an unconfirmed difference, and on a
/// report that proves nothing.
#[test]
fn unknown_verdicts_do_not_vanish() {
    let table = |proven, unconfirmed, unknown| {
        format!(
            "pass unchanged proven up-to-k cex unconfirmed unknown ms\n\
             mir:pack 1 {proven} 0 0 {unconfirmed} {unknown} 5\n"
        )
    };
    let report = |proven, unknown| table(proven, 0, unknown);
    let of = |file: &str, r: String| check(Path::new(file), "-O2", &r);
    assert_eq!(of("fir_cab.c", report(3, 8)), Ok(()));
    let more = "fir_cab.c -O2: 9 unknown verdicts, recorded are 8";
    assert_eq!(of("fir_cab.c", report(3, 9)), Err(more.into()));
    let unlisted = "new.c -O2: 1 unknown verdicts, recorded are 0";
    assert_eq!(of("new.c", report(3, 1)), Err(unlisted.into()));
    let differs = "unconfirmed: mir:pack _f: R0 differs";
    let unconfirmed = format!("new.c -O2: {}", &differs["unconfirmed: ".len()..]);
    assert_eq!(of("new.c", table(3, 1, 0) + differs), Err(unconfirmed));
    let empty = "new.c -O2: nothing was proven";
    assert_eq!(of("new.c", report(0, 0)), Err(empty.into()));
}

/// One test for each source of the full corpus, so that they can run apart: all option sets.
macro_rules! full_corpus {
    ($($source:ident)*) => {
        const FULL: &[&str] = &[$(concat!(stringify!($source), ".c")),*];
        $(
            #[test]
            #[ignore = "minutes to hours: a source of the full corpus at three option sets"]
            fn $source() {
                full(stringify!($source));
            }
        )*
    };
}

const FULL_MODES: &[&[&str]] = &[&["-O2"], &["-Os"], &["-O2", "-ffast-math"]];

full_corpus! {
    biquad_cascade bq_block conv_cmac fir_cab fir_cab_pm lstm_cell node_mix svf_voices
    wavenet_layers wn1x1 wn1x1_io wn1x1_pair accel dsp rt rt40 softdouble string
}

// TRLC-LINKS: REQ-TC-100
/// Validates the source `name` (without its extension) of the full corpus.
fn full(name: &str) {
    let is_it = |p: &PathBuf| p.file_stem().is_some_and(|n| n == name);
    let srcs: Vec<PathBuf> = corpus().into_iter().filter(is_it).collect();
    assert_eq!(srcs.len(), 1, "{name}");
    run(&srcs, FULL_MODES);
}

/// The benchmarks and libsharc-rt.
fn corpus() -> Vec<PathBuf> {
    let dirs = ["crates/sharc-cc/tests/bench", "crates/libsharc-rt/src"];
    dirs.iter().flat_map(|d| files(&root().join(d))).collect()
}

// TRLC-LINKS: REQ-TC-100
#[test]
fn full_corpus_has_a_test_for_every_source() {
    let names = corpus()
        .into_iter()
        .filter_map(|p| p.file_name()?.to_str().map(String::from));
    assert_eq!(names.collect::<Vec<_>>(), FULL);
}

// TRLC-LINKS: REQ-TC-100
#[test]
#[ignore = "for the sources of an application: the directories in SIR_TV_CORPUS_DIRS"]
fn extra_corpus_validates() {
    let extra = env_dirs("SIR_TV_CORPUS_DIRS");
    let srcs: Vec<PathBuf> = extra.iter().flat_map(|d| files(d)).collect();
    assert!(!srcs.is_empty(), "no source in SIR_TV_CORPUS_DIRS");
    run(&srcs, FULL_MODES);
}

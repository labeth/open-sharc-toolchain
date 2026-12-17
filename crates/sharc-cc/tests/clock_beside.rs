// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Clocking profiles by default (docs/design/clocking.md 4.35, REQ-TC-1090..1093): the band
//! program of the clocking tests (clock_profile.rs) as two modules in a directory, one
//! whose harness runs its busy patterns and one its quiet one. sharc-bench's profile run
//! (`sim::profile_written`, what `sharc-bench FILE` does by default) writes each module's
//! profile beside it (`X.sir.clockprof`) and compiles with it: the busy profile refuses the
//! kernel, the quiet one keeps it. The driver then picks the file up by itself (the same
//! listings), `-fno-clock-profile` ignores it, a stale file decides nothing, and a second
//! processor's profile run adds its lines to the same file. The decision before the search:
//! with a bound the kernel cannot meet, the loop is refused without a search
//! (`SIR_CLOCK_KSD_DIR` logs none) and the listing is the one the search gave; where the
//! kernel is kept, the listing is the same with the check on or off. One test: the settings
//! are environment variables of the process.

mod clockk_bands;
mod simrun;
use clockk_bands::{module, BLOCK};
use sharc_cc::clockprof::Profile;
use sharc_cc::driver::Opts;
use std::path::{Path, PathBuf};

// TRLC-LINKS: REQ-TC-1090
/// The band program with a harness: `bench_run` runs `f` in calls of 32 samples over the
/// input patterns `pats` (clockk_bands::EVENTS), each pattern twice (clock_profile.rs).
fn program(pats: &[usize]) -> String {
    let mut run = String::from(
        "func @_bench_init() export {\nbb0():\n  ret\n}\nfunc @_bench_run() export {\nbb0():\n\
         \x20 %0: ptr.dm = addr @d\n  %1: ptr.pm = addr @x\n  %2: ptr.dm = addr @y\n\
         \x20 %3: i32 = const 32\n",
    );
    let starts = pats
        .iter()
        .chain(pats)
        .flat_map(|p| [p * BLOCK, p * BLOCK + 32]);
    for (k, at) in starts.enumerate() {
        let v = 4 + 2 * k;
        run.push_str(&format!(
            "  %{v}: i32 = const {at}\n  %{}: ptr.pm = ptradd %1, %{v}\n  \
             call @f(%0, %3, %{}, %2)\n",
            v + 1,
            v + 1
        ));
    }
    run.push_str("  ret\n}\n");
    module("pm").to_string() + &run
}

// TRLC-LINKS: REQ-TC-1091
/// The listing of `src` (named `f.sir`) with options `o`.
fn listing(src: &str, o: &Opts) -> String {
    sharc_cc::driver::to_asm(src, "f.sir", o).unwrap_or_else(|e| panic!("{e}"))
}

// TRLC-LINKS: REQ-TC-1091
/// The listing of `src` with setting `name` at `value` (and unset after).
fn listing_with(src: &str, o: &Opts, (name, value): (&str, &str)) -> String {
    std::env::set_var(name, value);
    let l = listing(src, o);
    std::env::remove_var(name);
    l
}

// TRLC-LINKS: REQ-TC-1091
/// The listing the driver writes for `path` with the arguments `args` (`-S`).
fn driver(path: &Path, args: &[&str]) -> String {
    let out = path.with_extension("s");
    let mut all: Vec<String> = args.iter().map(|a| a.to_string()).collect();
    all.extend(["-S".into(), path.display().to_string(), "-o".into()]);
    all.push(out.display().to_string());
    sharc_cc::driver::run(&all).unwrap_or_else(|e| panic!("{e}"));
    std::fs::read_to_string(out).unwrap()
}

// TRLC-LINKS: REQ-TC-1022
/// Profile `p` with every key changed: lines measured on other code.
fn stale(p: &Profile) -> String {
    let text = p.text();
    let lines = text.lines().map(|l| {
        let w: Vec<&str> = l.split(' ').collect();
        match u64::from_str_radix(w.get(1).unwrap_or(&""), 16) {
            Ok(k) if !l.starts_with('#') => {
                format!("{} {:016x} {}\n", w[0], k ^ 1, w[2..].join(" "))
            }
            _ => format!("{l}\n"),
        }
    });
    lines.collect()
}

/// A module in the test's directory: its path, its text, and its listings without the pass
/// and with every kernel kept.
struct Module {
    path: PathBuf,
    src: String,
    plain: String,
    kept: String,
}

// TRLC-LINKS: REQ-TC-1090
/// The program over `pats` written to `path` and its listings with `o`.
fn write(path: PathBuf, pats: &[usize], o: &Opts) -> Module {
    let src = program(pats);
    std::fs::write(&path, &src).unwrap();
    let plain = listing_with(&src, o, ("SIR_CLOCK", "0"));
    let kept = listing_with(&src, o, ("SIR_CLOCK_GAIN", "0"));
    assert!(kept.contains("_ckf_1:"), "the loop is bound");
    Module {
        path,
        src,
        plain,
        kept,
    }
}

// TRLC-LINKS: REQ-TC-1090
/// sharc-bench's default profile run of module `m` (written beside it); the listing of its
/// measurement and the file's profile.
fn bench(m: &Module, o: &Opts) -> (String, Profile) {
    let path = m.path.display().to_string();
    let (p, built) =
        sharc_bench::sim::profile_written((&[(&m.src, "f.sir")], &[&path]), o, None).unwrap();
    assert!(built.is_none(), "a clocked loop: profiled");
    let measured = Opts {
        clock_profile: p,
        ..o.clone()
    };
    let file = std::fs::read_to_string(format!("{path}.clockprof")).unwrap();
    (listing(&m.src, &measured), Profile::parse(&file).unwrap())
}

// TRLC-LINKS: REQ-TC-1090, REQ-TC-1091, REQ-TC-1022
/// sharc-bench's default on the busy and quiet modules, then the driver with the files.
fn beside((busy, quiet): (&Module, &Module), o: &Opts, mcpu: &str) -> Profile {
    let (b, _) = bench(busy, o);
    let (q, pq) = bench(quiet, o);
    assert_eq!(b, busy.plain, "{mcpu}: the busy profile refuses the kernel");
    assert_eq!(q, quiet.kept, "{mcpu}: the quiet profile keeps it");
    // The same profile run again replaces its lines, it does not add to them.
    assert_eq!(bench(quiet, o).1, pq, "{mcpu}: a second run");
    // The driver picks each file up by itself.
    let args = ["-O2", mcpu];
    assert_eq!(driver(&busy.path, &args), busy.plain, "{mcpu}: busy beside");
    assert_eq!(
        driver(&quiet.path, &args),
        quiet.kept,
        "{mcpu}: quiet beside"
    );
    // -fno-clock-profile: no profile, and the unprofiled bound refuses the kernel.
    let no = ["-O2", mcpu, "-fno-clock-profile"];
    assert_eq!(driver(&quiet.path, &no), quiet.plain, "{mcpu}: ignored");
    pq
}

// TRLC-LINKS: REQ-TC-1091, REQ-TC-1022
/// A stale file beside the quiet module decides nothing: the loop is weighed unprofiled.
fn stale_beside(quiet: &Module, pq: &Profile, mcpu: &str) {
    let f = format!("{}.clockprof", quiet.path.display());
    std::fs::write(&f, stale(pq)).unwrap();
    assert_eq!(
        driver(&quiet.path, &["-O2", mcpu]),
        quiet.plain,
        "{mcpu}: stale"
    );
    std::fs::write(&f, pq.text()).unwrap();
}

// TRLC-LINKS: REQ-TC-1092, REQ-TC-1093
/// Before the search: with a bound no kernel can meet (every sample firing at most a tenth
/// of the plain loop) the loop is refused and no description reaches the engine, with the
/// listing the search gave; where the kernel is kept (no bound), the listing is the same
/// with the check on and off.
fn before_the_search(m: &Module, o: &Opts, (dir, mcpu): (&Path, &str)) {
    let log = dir.join(format!("ksd{mcpu}"));
    std::env::set_var("SIR_CLOCK_UNPROFILED", "0.1");
    std::env::set_var("SIR_CLOCK_KSD_DIR", &log);
    let early = listing(&m.src, o);
    assert!(!log.join("log.txt").exists(), "{mcpu}: no search");
    std::env::set_var("SIR_CLOCK_PRESEARCH", "0");
    let searched = listing(&m.src, o);
    std::env::remove_var("SIR_CLOCK_KSD_DIR");
    assert!(log.join("log.txt").exists(), "{mcpu}: searched");
    assert_eq!(early, searched, "{mcpu}: the same listing");
    assert_eq!(early, m.plain, "{mcpu}: plain");
    std::env::set_var("SIR_CLOCK_UNPROFILED", "call");
    let off = listing(&m.src, o);
    std::env::remove_var("SIR_CLOCK_PRESEARCH");
    let on = listing(&m.src, o);
    std::env::remove_var("SIR_CLOCK_UNPROFILED");
    assert_eq!(on, off, "{mcpu}: kept, the same listing");
    assert_eq!(on, m.kept, "{mcpu}: kept");
}

// TRLC-LINKS: REQ-TC-1090, REQ-TC-1091, REQ-TC-1092, REQ-TC-1093, REQ-TC-1022
#[test]
fn profiles_beside_the_source_and_decisions_before_the_search() {
    let set: Vec<String> = std::env::vars()
        .map(|(k, _)| k)
        .filter(|k| k.starts_with("SIR_CLOCK") || k.starts_with("SIR_PROOFS"))
        .collect();
    for k in &set {
        std::env::remove_var(k);
    }
    let dir = std::env::temp_dir().join(format!("sharc-cc-beside-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut lines = 0;
    for mcpu in ["-mcpu=adsp-2146x", "-mcpu=adsp-2156x"] {
        let o = sharc_cc::driver::parse_args(&["-O2".into(), mcpu.into(), "f.sir".into()]).unwrap();
        // Busy: events at samples 0, 1 and 2; quiet: no event.
        let busy = write(dir.join("busy.sir"), &[1, 2, 3], &o);
        let quiet = write(dir.join("quiet.sir"), &[0], &o);
        let pq = beside((&busy, &quiet), &o, mcpu);
        stale_beside(&quiet, &pq, mcpu);
        // Each processor's run adds its lines (other code) and keeps the other's.
        let n = pq.text().lines().filter(|l| !l.starts_with('#')).count();
        assert!(n > lines, "{mcpu}: lines {n}\n{}", pq.text());
        lines = n;
        before_the_search(&busy, &o, (&dir, mcpu));
    }
    // With both processors' lines in the file, each still finds its own.
    for mcpu in ["-mcpu=adsp-2146x", "-mcpu=adsp-2156x"] {
        let o = sharc_cc::driver::parse_args(&["-O2".into(), mcpu.into(), "f.sir".into()]).unwrap();
        let quiet = program(&[0]);
        let kept = listing_with(&quiet, &o, ("SIR_CLOCK_GAIN", "0"));
        assert_eq!(
            driver(&dir.join("quiet.sir"), &["-O2", mcpu]),
            kept,
            "{mcpu}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

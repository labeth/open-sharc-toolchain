// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Clocking profiles (docs/design/clocking.md 4.30, REQ-TC-1020..1026): the band program of
//! the clocking tests run as a profile run in the simulator on a busy input (events early in
//! the patterns: the guard fires on most samples) and on a quiet one (no event). With
//! `-fclock-profile-use` the gain decision weighs what the run measured: the busy profile
//! refuses the kernel and the quiet one keeps it, whichever harness the program is built
//! with (the profile is keyed by the loop's code, not the file); a line measured on other
//! code is stale and ignored; with no profile the unprofiled bound refuses the kernel (its
//! every-sample-fires cost is about three times the plain loop's). One test: the settings
//! are environment variables of the process.

mod clockk_bands;
mod simrun;
use clockk_bands::{module, BLOCK};
use sharc_cc::clockprof::{Found, Profile};
use sharc_cc::driver::Opts;

// TRLC-LINKS: REQ-TC-1024
/// The band program with a harness: `bench_run` runs `f` in calls of 32 samples over the
/// input patterns `pats` (clockk_bands::EVENTS), each pattern twice.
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

// TRLC-LINKS: REQ-TC-1021
/// The listing of `src` with options `o`.
fn listing(src: &str, o: &Opts) -> String {
    sharc_cc::driver::to_asm(src, "f.sir", o).unwrap_or_else(|e| panic!("{e}"))
}

// TRLC-LINKS: REQ-TC-1021
/// `o` with clocking profile `p`.
fn with(o: &Opts, p: &Profile) -> Opts {
    Opts {
        clock_profile: Some(p.clone()),
        ..o.clone()
    }
}

// TRLC-LINKS: REQ-TC-1021
/// The listing of `src` with setting `name` at `value` (and unset after).
fn listing_with(src: &str, o: &Opts, (name, value): (&str, &str)) -> String {
    std::env::set_var(name, value);
    let l = listing(src, o);
    std::env::remove_var(name);
    l
}

// TRLC-LINKS: REQ-TC-1020, REQ-TC-1024
/// The profile run of `src` and the one loop it measured: (profile, fires a sample).
fn measured(src: &str, o: &Opts) -> (Profile, f64) {
    let p = sharc_bench::sim::clock_profile(&[(src, "f.sir")], o).unwrap();
    sharc_cc::clockprof::take_loops();
    let generate = Opts {
        clock_profile_generate: true,
        ..o.clone()
    };
    listing(src, &generate);
    let loops = sharc_cc::clockprof::take_loops();
    assert_eq!(loops.len(), 1, "one bound loop: {loops:?}");
    let Found::Measured(e) = p.find(&loops[0].func, loops[0].key) else {
        panic!("no line for {loops:?} in\n{}", p.text());
    };
    (p, e.fires as f64 / e.samples as f64)
}

// TRLC-LINKS: REQ-TC-1022
/// Profile `p` with every key changed: lines measured on other code.
fn stale(p: &Profile) -> Profile {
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
    Profile::parse(&lines.collect::<String>()).unwrap()
}

/// One input's program and its listings: plain (the switch off) and every kernel kept.
struct Input {
    src: String,
    plain: String,
    kept: String,
}

// TRLC-LINKS: REQ-TC-1021
/// The program over patterns `pats` and its listings with `o`.
fn input(pats: &[usize], o: &Opts) -> Input {
    let src = program(pats);
    let plain = listing_with(&src, o, ("SIR_CLOCK", "0"));
    std::env::set_var("SIR_CLOCK", "1");
    let kept = listing_with(&src, o, ("SIR_CLOCK_GAIN", "0"));
    Input { src, plain, kept }
}

// TRLC-LINKS: REQ-TC-1021, REQ-TC-1024
/// The profile runs on `busy` and `quiet`; each profile decides both programs.
fn profiles_decide((busy, quiet): (&Input, &Input), o: &Opts, cpu: &str) -> Profile {
    assert!(quiet.kept.contains("_ckf_1:"), "{cpu}: the loop is bound");
    assert_ne!(quiet.kept, quiet.plain, "{cpu}");
    let (pb, rb) = measured(&busy.src, o);
    let (pq, rq) = measured(&quiet.src, o);
    assert!(
        rb > 0.5 && rq < 0.05,
        "{cpu}: rates {rb} {rq}\n{}{}",
        pb.text(),
        pq.text()
    );
    for x in [busy, quiet] {
        assert_eq!(
            listing(&x.src, &with(o, &pb)),
            x.plain,
            "{cpu}: busy profile"
        );
        assert_eq!(
            listing(&x.src, &with(o, &pq)),
            x.kept,
            "{cpu}: quiet profile"
        );
    }
    pb
}

// TRLC-LINKS: REQ-TC-1022, REQ-TC-1023
/// Without a profile the unprofiled bound refuses the kernel, without the bound it is kept
/// at one fire a call, and busy profile `pb` with its keys changed decides nothing.
fn unprofiled_and_stale((busy, pb): (&Input, &Profile), o: &Opts, cpu: &str) {
    assert_eq!(listing(&busy.src, o), busy.plain, "{cpu}: unprofiled");
    let call = ("SIR_CLOCK_UNPROFILED", "call");
    assert_eq!(
        listing_with(&busy.src, o, call),
        busy.kept,
        "{cpu}: one fire a call"
    );
    let s = with(o, &stale(pb));
    assert_eq!(listing_with(&busy.src, &s, call), busy.kept, "{cpu}: stale");
}

// TRLC-LINKS: REQ-TC-1021
/// The driver reads profile `p` from a file.
fn the_driver_reads(p: &Profile, mcpu: &str) {
    let dir = std::env::temp_dir().join(format!("sharc-cc-clockprof-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("busy.txt");
    std::fs::write(&file, p.text()).unwrap();
    let use_ = format!("-fclock-profile-use={}", file.display());
    let o = sharc_cc::driver::parse_args(&["-O2".into(), mcpu.into(), use_, "f.sir".into()]);
    assert_eq!(o.unwrap().clock_profile.as_ref(), Some(p));
}

// TRLC-LINKS: REQ-TC-1020, REQ-TC-1021, REQ-TC-1022, REQ-TC-1023, REQ-TC-1024, REQ-TC-1026
#[test]
fn a_measured_rate_decides_the_band_program() {
    let set: Vec<String> = std::env::vars()
        .map(|(k, _)| k)
        .filter(|k| k.starts_with("SIR_CLOCK") || k.starts_with("SIR_PROOFS"))
        .collect();
    for k in &set {
        std::env::remove_var(k);
    }
    std::env::set_var("SIR_CLOCK_KERNEL", "1");
    for mcpu in ["-mcpu=adsp-2146x", "-mcpu=adsp-2156x"] {
        let o = sharc_cc::driver::parse_args(&["-O2".into(), mcpu.into(), "f.sir".into()]).unwrap();
        // Busy: events at samples 0, 1 and 2; quiet: no event.
        let (busy, quiet) = (input(&[1, 2, 3], &o), input(&[0], &o));
        let pb = profiles_decide((&busy, &quiet), &o, mcpu);
        unprofiled_and_stale((&busy, &pb), &o, mcpu);
        the_driver_reads(&pb, mcpu);
    }
    for k in ["SIR_CLOCK", "SIR_CLOCK_KERNEL"] {
        std::env::remove_var(k);
    }
}

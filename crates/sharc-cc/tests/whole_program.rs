// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Whole-program compilation (crate::wp): small exported functions of one file are inlined
//! into the others; each file keeps its options, symbols and output; the program computes
//! the same as the per-file build, in fewer cycles.

mod simrun;

use sharc_cc::driver::{self, parse_args, Opts};
use sharc_cc::wp::{self, Unit};
use std::path::{Path, PathBuf};

const LIB_C: &str = r#"
#include <stdint.h>
float gain = 2.0f;
static int calls;
int32_t dm_ifloor(float x) { int32_t i = (int32_t)x; if ((float)i > x) i--; return i; }
float dm_floor(float x) { return (float)dm_ifloor(x); }
float dm_fabs(float x) { return x < 0.0f ? -x : x; }
float dm_clamp(float x, float lo, float hi) { return x < lo ? lo : (x > hi ? hi : x); }
float scaled(float x) { return x * gain; }
int counted(int x) { calls++; return x + calls; }
float poly(float x) { return (((x * 0.5f + 1.0f) * x + 2.0f) * x + 3.0f) * x + dm_fabs(x - 4.0f); }
"#;

const MAIN_C: &str = r#"
#include <stdint.h>
int32_t dm_ifloor(float x);
float dm_floor(float x);
float dm_fabs(float x);
float dm_clamp(float x, float lo, float hi);
float scaled(float x);
int counted(int x);
float poly(float x);
float buf[64];
static float tab[8] = {0.5f, -1.25f, 3.75f, -0.5f, 7.0f, -9.5f, 0.0f, 2.5f};
float run(int n) {
    float s = 0.0f;
    for (int k = 0; k < n; k++) {
        float x = tab[k & 7] * (float)(k - 20);
        int i = dm_ifloor(x);
        s += dm_fabs(x) + dm_clamp(x, -4.0f, 4.0f) + (float)(i & 15) + dm_floor(x * 0.25f);
        buf[k] = scaled(s) + poly(x);
    }
    return s;
}
int main(void) {
    float s = run(48);
    int c = counted(3) + counted(4);
    return (int)(s * 16.0f) + c * 100000;
}
"#;

// TRLC-LINKS: REQ-TC-457
fn tmp(name: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("sharc-cc-wp-{}-{}", std::process::id(), name));
    std::fs::create_dir_all(&d).unwrap();
    d
}

// TRLC-LINKS: REQ-TC-457
fn units(dir: &Path, files: &[(&str, &str, &[&str])]) -> Vec<Unit> {
    files
        .iter()
        .map(|(n, src, extra)| {
            let p = dir.join(n);
            std::fs::write(&p, src).unwrap();
            let mut a: Vec<String> = extra.iter().map(|s| s.to_string()).collect();
            a.push(p.to_string_lossy().into_owned());
            let opts = parse_args(&a).unwrap();
            Unit {
                input: p.to_string_lossy().into_owned(),
                output: None,
                opts,
            }
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-457
fn run_asm(asms: &[(String, String)]) -> (u32, u64) {
    let o = Opts::default();
    let mut objs = Vec::new();
    for (n, a) in asms {
        objs.push((n.clone(), driver::assemble(a, n, &o).unwrap()));
    }
    let exe = driver::link(objs, &o).unwrap().exe;
    let mut s = simrun::load(&exe).unwrap();
    let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
    s.core.pc = sym("_start");
    let mut bus = sharc::NullBus;
    let mut cycles = 0u64;
    while !s.core.idle {
        cycles += s.step(&mut bus).unwrap() as u64;
        assert!(cycles < 50_000_000);
    }
    (s.read_dm32(sym("__sharc_exit_code")).unwrap(), cycles)
}

// TRLC-LINKS: REQ-TC-457
fn per_file(us: &[Unit]) -> Vec<(String, String)> {
    us.iter()
        .map(|u| {
            let src = std::fs::read_to_string(&u.input).unwrap();
            (
                u.input.clone(),
                driver::to_asm(&src, &u.input, &u.opts).unwrap(),
            )
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-457
fn whole(us: &[Unit]) -> Vec<(String, String)> {
    us.iter()
        .map(|u| u.input.clone())
        .zip(wp::to_asm(us).unwrap())
        .collect()
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-457
#[test]
fn inlines_across_files_same_result() {
    let d = tmp("same");
    let us = units(&d, &[("lib.c", LIB_C, &[]), ("main.c", MAIN_C, &[])]);
    let pf = per_file(&us);
    let wpa = whole(&us);
    let main_s = &wpa[1].1;
    for f in [
        "_dm_fabs",
        "_dm_clamp",
        "_dm_ifloor",
        "_dm_floor",
        "_scaled",
        "_poly",
    ] {
        assert!(
            pf[1].1.contains(&format!("CJUMP {} (DB)", f)),
            "per-file calls {}",
            f
        );
        assert!(
            !main_s.contains(&format!("CJUMP {} (DB)", f)),
            "{} inlined:\n{}",
            f,
            main_s
        );
    }
    // A function that refers to a static of its own file stays a call.
    assert!(main_s.contains("CJUMP _counted (DB)"));
    // The exported global the inlined `scaled` reads is declared.
    assert!(main_s.contains(".extern _gain;"), "{}", main_s);
    // The library file itself is compiled as before.
    assert_eq!(pf[0].1, wpa[0].1);
    let (a, ca) = run_asm(&pf);
    let (b, cb) = run_asm(&wpa);
    assert_eq!(a, b, "same result");
    assert!(cb < ca, "fewer cycles: {} vs {}", cb, ca);
    let _ = std::fs::remove_dir_all(&d);
}

// TRLC-LINKS: REQ-TC-457
/// Each unit keeps its options: an -Os caller inlines only callees no larger than a call.
#[test]
fn units_keep_their_options() {
    let d = tmp("opts");
    let us = units(&d, &[("lib.c", LIB_C, &[]), ("main.c", MAIN_C, &["-Os"])]);
    let wpa = whole(&us);
    let main_s = &wpa[1].1;
    assert!(!main_s.contains("CJUMP _dm_fabs (DB)"), "{}", main_s);
    assert!(
        main_s.contains("CJUMP _poly (DB)"),
        "larger than a call: stays a call"
    );
    let (a, _) = run_asm(&per_file(&us));
    let (b, _) = run_asm(&wpa);
    assert_eq!(a, b);
    let _ = std::fs::remove_dir_all(&d);
}

// TRLC-LINKS: REQ-TC-457
/// A declaration with another signature than the definition is not inlined (the call
/// stays as the per-file build has it).
#[test]
fn signature_mismatch_not_imported() {
    let d = tmp("sig");
    let main = "int dm_fabs(int x);\nint main(void) { return dm_fabs(-3); }\n";
    let us = units(&d, &[("lib.c", LIB_C, &[]), ("main.c", main, &[])]);
    let wpa = whole(&us);
    assert!(wpa[1].1.contains("CJUMP _dm_fabs (DB)"));
    let _ = std::fs::remove_dir_all(&d);
}

// TRLC-LINKS: REQ-TC-457
/// The driver: `--whole-program -S` writes one assembly file per input; `--units` takes
/// per-unit options; without the flag nothing changes.
// TRLC-LINKS: REQ-TC-226
#[test]
fn driver_units_file() {
    let d = tmp("driver");
    std::fs::write(d.join("lib.c"), LIB_C).unwrap();
    std::fs::write(d.join("main.c"), MAIN_C).unwrap();
    let list = d.join("units.txt");
    let out_main = d.join("out-main.s");
    std::fs::write(
        &list,
        format!(
            "# lib first\n{}\n-Os {} -o {}\n",
            d.join("lib.c").display(),
            d.join("main.c").display(),
            out_main.display()
        ),
    )
    .unwrap();
    driver::run(&[
        "-S".into(),
        "--units".into(),
        list.to_string_lossy().into_owned(),
    ])
    .unwrap();
    let lib_s = std::fs::read_to_string(d.join("lib.s")).unwrap();
    let main_s = std::fs::read_to_string(&out_main).unwrap();
    assert!(lib_s.contains("_dm_fabs:"));
    assert!(!main_s.contains("CJUMP _dm_fabs (DB)"));
    // Linking straight from the sources.
    let elf = d.join("prog.elf");
    driver::run(&[
        "--whole-program".into(),
        d.join("lib.c").to_string_lossy().into_owned(),
        d.join("main.c").to_string_lossy().into_owned(),
        "-o".into(),
        elf.to_string_lossy().into_owned(),
    ])
    .unwrap();
    assert!(elf.exists());
    let _ = std::fs::remove_dir_all(&d);
}

// TRLC-LINKS: REQ-TC-457
/// Per-callee clobber sets across files (crate::ipra, on by default here): with inlining
/// off, the callers in main.c know what lib.c's functions write; same result, fewer
/// cycles, no more code than with `-fno-ipa-ra`.
#[test]
fn clobber_sets_across_files() {
    let d = tmp("ipra");
    let no = ["-fwhole-program-inline=0"];
    let off = ["-fwhole-program-inline=0", "-fno-ipa-ra"];
    let on = units(&d, &[("lib.c", LIB_C, &no), ("main.c", MAIN_C, &no)]);
    let plain = units(&d, &[("lib.c", LIB_C, &off), ("main.c", MAIN_C, &off)]);
    let (wa, wb) = (whole(&plain), whole(&on));
    assert!(wb[1].1.contains("CJUMP _dm_fabs (DB)"), "not inlined");
    let (a, ca) = run_asm(&wa);
    let (b, cb) = run_asm(&wb);
    assert_eq!(a, b, "same result");
    assert!(cb < ca, "fewer cycles: {} vs {}", cb, ca);
    let lines = |v: &[(String, String)]| v.iter().map(|x| x.1.lines().count()).sum::<usize>();
    assert!(lines(&wb) <= lines(&wa), "{} vs {}", lines(&wb), lines(&wa));
    let _ = std::fs::remove_dir_all(&d);
}

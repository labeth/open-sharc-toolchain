// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `-O0` leaves the optimiser out, and `SIR_PASSES_OFF` any of its passes.

use sharc_cc::driver::{parse_args, to_asm, to_sir};
use std::process::Command;

/// A loop with a call that the optimiser inlines.
const SOURCE: &str = "
static int twice(int x) { return x + x; }
int f(const int *p)
{
    int sum = 0;
    for (int k = 0; k < 4; k++)
        sum += twice(p[k]);
    return sum;
}
";

fn options(flags: &[&str]) -> sharc_cc::driver::Opts {
    parse_args(&flags.iter().map(|s| s.to_string()).collect::<Vec<_>>()).unwrap()
}

// TRLC-LINKS: REQ-TC-1620
#[test]
fn the_functions_stay_as_lowered() {
    let plain = options(&["-S", "x.c", "-O0"]);
    let lowered = sharc_cc::c_lower(SOURCE, "x.c", &plain).unwrap();
    let left = to_sir(SOURCE, "x.c", &plain).unwrap();
    assert_eq!(left.to_string(), lowered.to_string());
    let assembly = to_asm(SOURCE, "x.c", &plain).unwrap();
    assert!(assembly.contains("_twice"), "{assembly}");
}

// TRLC-LINKS: REQ-TC-1620
#[test]
fn the_last_level_given_counts() {
    let asm = |flags: &[&str]| to_asm(SOURCE, "x.c", &options(flags)).unwrap();
    let speed = asm(&["-S", "x.c"]);
    let size = asm(&["-S", "x.c", "-Os"]);
    assert_ne!(asm(&["-S", "x.c", "-O0"]), speed);
    assert_eq!(asm(&["-S", "x.c", "-O0", "-O2"]), speed);
    assert_eq!(asm(&["-S", "x.c", "-O0", "-Os"]), size);
}

// TRLC-LINKS: REQ-TC-1619
#[test]
fn a_pass_is_switched_off_by_name() {
    let at = |name: &str| std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let (source, sir) = (at("passes_off.c"), at("passes_off.sir"));
    std::fs::write(&source, "int f(const int *p) { return p[1] * p[1]; }").unwrap();
    let loads = |off: &str| {
        let mut run = Command::new(env!("CARGO_BIN_EXE_sharc-cc"));
        run.args(["--emit-sir", "-o"]).args([&sir, &source]);
        let out = run.env("SIR_PASSES_OFF", off).output().unwrap();
        assert!(out.status.success(), "{out:?}");
        let text = std::fs::read_to_string(&sir).unwrap();
        text.matches("= load").count()
    };
    assert_eq!(loads(""), 1);
    assert_eq!(loads("licm,load_cse"), 2);
}

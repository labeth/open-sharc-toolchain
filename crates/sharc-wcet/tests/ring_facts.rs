// SPDX-License-Identifier: GPL-3.0-or-later
//! Ring facts (README "Ring facts"): a reverb's diffuser (an application kernel,
//! `rv_allpass_ring`) compiled by sharc-cc runs its ring version after the entry
//! test `p < len` and the pipeliner's ring checks; under the fact `pos < len` the analysis
//! decides those tests and leaves both fallbacks out. Every bound covers the simulator's
//! cycles of calls that keep the fact; a call that breaks it (seeded) runs the fallback and
//! exceeds the bound, so the fact is load-bearing and must be checked where it is stated.

mod common;

use sharc_cc::driver::{assemble, link, to_asm, Opts};
use sharc_wcet::Config;

/// The diffuser and calls at positions `CALLS` (`len` 107, 32 samples; the ring has room
/// past its end so that a seeded position beyond the length stays in the array).
const ALLPASS: &str = r#"
#include <stdint.h>
__attribute__((noinline)) void rv_allpass_ring(float *buf, uint32_t len, uint32_t p, float *x,
                                               uint32_t n, const float *gp)
{
    float g = gp[0], a, d;
    uint32_t i;
    for (i = 0; i < n; i++) {
        d = buf[p];
        a = x[i] + g * d;
        x[i] = d - g * a;
        buf[p] = a;
        p = p + 1u < len ? p + 1u : 0u;
    }
}
static float ring[256], x[32], g = 0.6f;
int main(void)
{
    for (int k = 0; k < 256; k++) ring[k] = (float)(k & 7) - 3.5f;
    for (int k = 0; k < 32; k++) x[k] = (float)(k & 3) - 1.5f;
    CALLS
    return 0;
}
"#;

/// The calls of an application block: positions below the length, wrapping inside the block.
const KEEP: &str = "rv_allpass_ring(ring, 107, 0, x, 32, &g); \
                    rv_allpass_ring(ring, 107, 90, x, 32, &g); \
                    rv_allpass_ring(ring, 107, 106, x, 32, &g);";

const ANN: &str = "entry _rv_allpass_ring
  arg 0 = obj internal
  arg 3 = obj internal
  arg 4 = 32
  arg 5 = obj internal
end
";

const FACT: &str = "ring _rv_allpass_ring buf=0 len=1 pos=2 lens=32..4096\n";

// TRLC-LINKS: REQ-TC-110, REQ-TC-696
/// The assembly of `src`, compiled without call-site specialisation (`SIR_NO_SPECIALIZE`):
/// these programs call the measured function with the same globals from one caller, so the
/// specialised copy would take every call, leave the original uncalled and drop the guards
/// under test.
fn compile(src: &str, name: &str, o: &Opts) -> String {
    std::env::set_var("SIR_NO_SPECIALIZE", "1");
    to_asm(src, name, o).unwrap()
}

/// The linked program with `calls`.
fn image(calls: &str) -> sharc_obj::Object {
    let o = Opts::default();
    let src = ALLPASS.replace("CALLS", calls);
    let asm = compile(&src, "r.c", &o);
    assert!(
        asm.contains(".wcet.guards"),
        "no versioned ring loop:\n{asm}"
    );
    let obj = assemble(&asm, "r.c", &o).unwrap();
    link(vec![("r.o".into(), obj)], &o).unwrap().exe
}

/// The simulator's cycles of every call and the report.
fn measure(exe: &sharc_obj::Object, ann: &str) -> (Vec<u64>, sharc_wcet::Report) {
    let mut s = common::load(exe);
    let f = common::sym(exe, "_rv_allpass_ring");
    let calls = common::measure_calls(&mut s, (common::sym(exe, "_start"), f), 20_000_000);
    let r = common::bound(exe, ("_rv_allpass_ring", ann), &Config::default());
    (calls, r)
}

// TRLC-LINKS: REQ-TC-490, REQ-TC-491
#[test]
fn ring_fact_leaves_the_fallbacks_out() {
    let exe = image(KEEP);
    let (calls, plain) = measure(&exe, ANN);
    let (kept, _) = common::check("allpass, no fact", &plain, &calls);
    assert!(
        plain
            .guards
            .iter()
            .any(|g| g.contains("ring") && g.contains("kept")),
        "{:?}",
        plain.guards
    );
    let (calls, fact) = measure(&exe, &format!("{FACT}{ANN}"));
    let (fast, _) = common::check("allpass, fact", &fact, &calls);
    assert!(
        !fact.guards.iter().any(|g| g.contains("kept")),
        "{:?}",
        fact.guards
    );
    assert!(
        fact.assumptions.iter().any(|a| a.starts_with("ring ")),
        "the fact is printed"
    );
    // the fallback is the unpipelined loop with the position's compare and select
    assert!(fast + 100 < kept, "fallbacks left out: {fast} vs {kept}");
}

// TRLC-LINKS: REQ-TC-490
#[test]
fn unknown_ring_pointer_is_an_object_of_its_own() {
    // the ring pointer read from memory (an application's loop over its diffusers): unknown,
    // so the alias checks against x stay charged without the fact
    let exe = image(KEEP);
    let ann = ANN.replace("  arg 0 = obj internal\n", "");
    let (calls, plain) = measure(&exe, &ann);
    common::check("allpass, unknown ring, no fact", &plain, &calls);
    let kept = |r: &sharc_wcet::Report| r.guards.iter().any(|g| g.contains("kept"));
    assert!(kept(&plain), "{:?}", plain.guards);
    let (calls, fact) = measure(&exe, &format!("{FACT}{ann}"));
    common::check("allpass, unknown ring, fact", &fact, &calls);
    assert!(!kept(&fact), "{:?}", fact.guards);
}

// TRLC-LINKS: REQ-TC-490, REQ-TC-491
#[test]
fn seeded_wrong_fact_is_exceeded() {
    // p = 120 >= len = 107: the entry test fails and the original loop runs; the fact says it
    // cannot, so the bound it gives is below the measured call
    let exe = image("rv_allpass_ring(ring, 107, 120, x, 32, &g);");
    let (calls, plain) = measure(&exe, ANN);
    common::check("allpass, fallback run, no fact", &plain, &calls);
    let (calls, fact) = measure(&exe, &format!("{FACT}{ANN}"));
    let b = fact.wcet.expect("bounded");
    let m = calls.iter().copied().max().unwrap();
    assert!(m > b, "a broken fact must show: measured {m}, bound {b}");
}

// TRLC-LINKS: REQ-TC-490
#[test]
fn fact_lengths_outside_the_call_leave_it_unused() {
    // the entry annotation fixes len = 107 but the fact admits only 200..400: contradicted,
    // so it is not used (the fallbacks stay charged)
    let exe = image(KEEP);
    let ann = ANN.replace("  arg 4 = 32", "  arg 1 = 107\n  arg 4 = 32");
    let fact = "ring _rv_allpass_ring buf=0 len=1 pos=2 lens=200..400\n";
    let (calls, r) = measure(&exe, &format!("{fact}{ann}"));
    common::check("allpass, contradicted fact", &r, &calls);
    assert!(
        r.guards
            .iter()
            .any(|g| g.contains("ring") && g.contains("kept")),
        "{:?}",
        r.guards
    );
}

// TRLC-LINKS: REQ-TC-490
#[test]
fn malformed_ring_lines_are_refused() {
    let exe = image(KEEP);
    let im = sharc_wcet::image::Image::from_object(&exe).unwrap();
    for bad in [
        "ring _rv_allpass_ring buf=0 len=1",
        "ring _rv_allpass_ring buf=0 len=1 pos=1",
        "ring _rv_allpass_ring buf=0 len=1 pos=3",
        "ring _rv_allpass_ring buf=0 len=1 pos=2 lens=0..10",
        "ring _rv_allpass_ring buf=0 len=1 pos=2 lens=2..2000000000",
    ] {
        assert!(
            sharc_wcet::annot::Annotations::parse(bad, &im).is_err(),
            "{bad}"
        );
    }
    let ok = sharc_wcet::annot::Annotations::parse("ring _nothing buf=0 len=1 pos=2", &im);
    assert!(ok.unwrap().global.rings.is_empty());
}

/// Calls `_f(_ring, 10, 9)` through the ABI call sequence, then idles.
const STUB: &str = r#"
    .section .data;
_ring: .space 16;
    .section .text;
    .global _start;
_start:
    M5 = 0; M6 = 1; M7 = -1; M13 = 0; M14 = 1; M15 = -1;
    L0 = 0; L1 = 0; L2 = 0; L3 = 0; L4 = 0; L5 = 0; L6 = 0; L7 = 0;
    L8 = 0; L9 = 0; L10 = 0; L11 = 0; L12 = 0; L13 = 0; L14 = 0; L15 = 0;
    I7 = __stack_end;
    MODIFY(I7, -17);
    I6 = I7;
    R4 = _ring; R8 = 10; R12 = 9;
    CJUMP _f (DB);
    DM(I7, M7) = R2;
    DM(I7, M7) = PC;
.Lh:
    IDLE;
    JUMP .Lh;
"#;

/// `p < len`, which the fact decides, then comparisons it must not decide: `p + 1` against
/// `len` (equal here) and the position reloaded from memory (`p + 20` here); each failed test
/// runs a long loop.
const UNDECIDED: &str = r#"
    .section .data;
_cell: .space 1;
    .section .text;
    .global _f;
_f:
    COMPU(R12, R8);
    IF LT JUMP .L0;
    LCNTR = 40, DO .Ls0 UNTIL LCE;
    NOP; NOP;
.Ls0: NOP;
.L0:
    R0 = R12 + 1;
    COMPU(R0, R8);
    IF LT JUMP .La;
    LCNTR = 40, DO .Ls1 UNTIL LCE;
    NOP; NOP;
.Ls1: NOP;
.La:
    R0 = 20;
    R0 = R12 + R0;
    DM(_cell) = R0;
    R12 = DM(_cell);
    COMPU(R12, R8);
    IF LT JUMP .Lb;
    LCNTR = 40, DO .Ls2 UNTIL LCE;
    NOP; NOP;
.Ls2: NOP;
.Lb:
    I12 = DM(-1, I6);
    JUMP (M14, I12) (DB);
    NOP;
    RFRAME;
"#;

// TRLC-LINKS: REQ-TC-491
#[test]
fn fact_decides_only_exact_comparisons() {
    let exe = common::link_asm(&[("f.s", UNDECIDED), ("stub.s", STUB)]);
    let mut s = common::load(&exe);
    let f = common::sym(&exe, "_f");
    let calls = common::measure_calls(&mut s, (common::sym(&exe, "_start"), f), 1_000_000);
    let ann = "ring _f buf=0 len=1 pos=2 lens=2..64\nentry _f\n  arg 0 = obj internal\nend\n";
    let r = common::bound(&exe, ("_f", ann), &Config::default());
    let (b, m) = common::check("undecided compares", &r, &calls);
    // the last two long loops ran and are charged; the first is left out
    assert!(m > 240 && b < m + 100, "measured {m}, bound {b}");
}

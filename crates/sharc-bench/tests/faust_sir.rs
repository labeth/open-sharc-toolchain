// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Faust programs through the SIR backend (tools/faust-sir) compute what Faust's C output
//! computes. The test data is generated and committed, so this test needs no Faust:
//! `faust/hold.dsp` (sample-and-hold, modelled on the pitch tracker's bands) through
//! `scripts/faust/faust2sharc.py --bench --sir`, once with the event rewrite (`hold.sir`, the
//! default) and once without it (`hold_plain.sir`, `FAUST_SIR_EVENTS=0`).

use sharc_bench::{sim, Set};

const C: &str = include_str!("data/faust_sir/hold.c");
const HARNESS: &str = include_str!("data/faust_sir/hold_h.c");
const SIR_EVENTS: &str = include_str!("data/faust_sir/hold.sir");
const SIR_PLAIN: &str = include_str!("data/faust_sir/hold_plain.sir");
/// 8 blocks of 32 frames, 2 outputs.
const WORDS: u32 = 512;

/// The simulator's words of the C path in `set`.
fn c_words(set: Set) -> Vec<u32> {
    sim::run((C, "hold.c"), (WORDS, 0), &set.opts())
        .expect("C path")
        .out
}

/// The simulator's words of the SIR path (harness + module) in `set`.
fn sir_words(sir: &str, set: Set) -> Vec<u32> {
    let sources = [(HARNESS, "hold_h.c"), (sir, "hold.sir")];
    sim::run_sources(&sources, (WORDS, 0), (&set.opts(), &|_, x| x))
        .expect("SIR path")
        .out
}

// TRLC-LINKS: REQ-TC-151, REQ-TC-055, REQ-TC-478
#[test]
fn sir_path_equals_the_c_path() {
    for set in [Set::O2, Set::Fast] {
        assert_eq!(sir_words(SIR_PLAIN, set), c_words(set), "{:?}", set);
    }
}

// TRLC-LINKS: REQ-TC-152
#[test]
fn event_rewrite_keeps_every_output_word() {
    assert!(
        SIR_EVENTS.contains("; faust-sir event regions 3 caches 1"),
        "the test data no longer exercises the rewrite"
    );
    assert!(
        SIR_EVENTS.contains("cbr.p"),
        "event branches carry a probability"
    );
    for set in [Set::O2, Set::Os, Set::Fast] {
        assert_eq!(sir_words(SIR_EVENTS, set), c_words(set), "{:?}", set);
    }
}

// TRLC-LINKS: REQ-TC-435, REQ-TC-150, REQ-TC-152, REQ-TC-055, REQ-TC-477
#[test]
fn backend_facts_hold_in_the_checking_interpreter() {
    let sources = [(HARNESS, "hold_h.c"), (SIR_EVENTS, "hold.sir")];
    let w = sharc_bench::interp_checked(&sources, WORDS, false).expect("no broken promise");
    assert_eq!(w, c_words(Set::O2));
}

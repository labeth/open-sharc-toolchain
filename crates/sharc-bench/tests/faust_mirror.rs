// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Mirrored delay lines of the Faust SIR backend (tools/faust-sir guard words) and their taps
//! (sir `ring::delay_taps`): the backend gives the line of `faust/mirror_taps.dsp` 3 guard
//! words, the SIR path reads the four adjacent modulated taps and the two fixed taps from one
//! anchor each, computes what Faust's C output computes, and keeps the guard promise in the
//! checking interpreter. The test data is generated and committed (no Faust needed):
//! `scripts/faust/faust2sharc.py mirror_taps faust/mirror_taps.dsp -o tests/data/faust_sir/mirror_taps.c --bench --sir FAUST_SIR`.

use sharc_bench::{sim, Set};

const C: &str = include_str!("data/faust_sir/mirror_taps.c");
const HARNESS: &str = include_str!("data/faust_sir/mirror_taps_h.c");
const SIR: &str = include_str!("data/faust_sir/mirror_taps.sir");

/// Output words of 8 blocks of 32 frames, one output.
const WORDS: u32 = 256;

// TRLC-LINKS: REQ-TC-363
#[test]
fn the_line_gets_guard_words() {
    assert!(SIR.contains("; faust-sir mirrored lines 1 extra words 4"));
    assert!(SIR.contains("; faust-sir class mirror_taps words 266 "));
    assert!(SIR.contains(" ring %0 1 256 3 "));
}

// TRLC-LINKS: REQ-TC-151, REQ-TC-360, REQ-TC-361, REQ-TC-363
#[test]
fn mirrored_taps_keep_every_output_word() {
    for set in [Set::O2, Set::Fast] {
        let c = sim::run((C, "p.c"), (WORDS, 0), &set.opts()).expect("C path");
        let sources = [(HARNESS, "p_h.c"), (SIR, "p.sir")];
        let s = sim::run_sources(&sources, (WORDS, 0), (&set.opts(), &|_, x| x)).expect("SIR");
        assert_eq!(s.out, c.out, "{set:?}");
    }
}

// TRLC-LINKS: REQ-TC-362, REQ-TC-363
#[test]
fn the_guard_promise_holds_in_the_checking_interpreter() {
    let sources = [(HARNESS, "p_h.c"), (SIR, "p.sir")];
    let w = sharc_bench::interp_checked(&sources, WORDS, false).unwrap_or_else(|e| panic!("{e}"));
    let c = sim::run((C, "p.c"), (WORDS, 0), &Set::O2.opts()).expect("C path");
    assert_eq!(w, c.out);
}

// TRLC-LINKS: REQ-TC-361, REQ-TC-364
#[test]
fn taps_read_from_one_anchor_each() {
    let asm = sharc_cc::driver::to_asm(SIR, "p.sir", &Set::O2.opts()).expect("compile");
    let start = asm.find("_computemirror_taps:").unwrap();
    let body = asm[start..].split(".size").next().unwrap();
    // two anchors: the modulated group and the fixed pair, each an index register set by a
    // MODIFY; the fourth modulated tap three words after its anchor
    let anchors = body.lines().filter(|l| l.contains("= MODIFY(I")).count();
    assert_eq!(anchors, 2, "{body}");
    assert!(body.contains("(3, I"), "{body}");
}

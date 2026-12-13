// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Held subexpressions of the Faust SIR backend (tools/faust-sir/src/sir_event.cpp, REQ-TC-311):
//! `1.6 * select2(ok, per, per + p1)` inside a per-sample comparison reads only the crossing's
//! hold words, so the backend computes it on crossings only (one more event cache), and the
//! program still computes what Faust's C output computes. The test data is generated and
//! committed (no Faust needed): `faust/held_split.dsp` through
//! `scripts/faust/faust2sharc.py held_split faust/held_split.dsp -o tests/data/faust_sir/held_split.c --bench --sir FAUST_SIR`.

use sharc_bench::{sim, Set};

const C: &str = include_str!("data/faust_sir/held_split.c");
const HARNESS: &str = include_str!("data/faust_sir/held_split_h.c");
const SIR: &str = include_str!("data/faust_sir/held_split.sir");
/// 8 blocks of 32 frames, 2 outputs.
const WORDS: u32 = 512;

// TRLC-LINKS: REQ-TC-311
#[test]
fn held_subexpressions_keep_every_output_word() {
    assert!(
        SIR.contains("; faust-sir event regions 3 caches 1"),
        "the test data no longer exercises the held subexpression"
    );
    for set in [Set::O2, Set::Os, Set::Fast] {
        let c = sim::run((C, "held_split.c"), (WORDS, 0), &set.opts())
            .expect("C path")
            .out;
        let sources = [(HARNESS, "held_split_h.c"), (SIR, "held_split.sir")];
        let s = sim::run_sources(&sources, (WORDS, 0), (&set.opts(), &|_, x| x))
            .expect("SIR path")
            .out;
        assert_eq!(s, c, "{:?}", set);
    }
    let sources = [(HARNESS, "held_split_h.c"), (SIR, "held_split.sir")];
    let w = sharc_bench::interp_checked(&sources, WORDS, false).expect("no broken promise");
    assert!(!w.is_empty());
}

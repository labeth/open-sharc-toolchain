// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Value-range facts of the Faust SIR backend (tools/faust-sir/src/sir_ranges.cpp, REQ-TC-410):
//! the armed flag of a crossing detector gets a `range 0 1` fact, its counter none; the fact
//! checks of the interpreter hold over the run; and the SIR path computes what Faust's C output
//! computes, with the flag rewrites (sir boolrange, REQ-TC-412) applied. The test data is
//! generated and committed (no Faust needed): `faust/flag_ranges.dsp` through
//! `scripts/faust/faust2sharc.py flag_ranges faust/flag_ranges.dsp -o tests/data/faust_sir/flag_ranges.c --bench --sir FAUST_SIR`.

use sharc_bench::{sim, Set};

const C: &str = include_str!("data/faust_sir/flag_ranges.c");
const HARNESS: &str = include_str!("data/faust_sir/flag_ranges_h.c");
const SIR: &str = include_str!("data/faust_sir/flag_ranges.sir");
/// 8 blocks of 32 frames, 2 outputs.
const WORDS: u32 = 512;

// TRLC-LINKS: REQ-TC-410, REQ-TC-412
#[test]
fn flag_ranges_keep_every_output_word() {
    assert!(
        SIR.contains("; faust-sir ranges fields 1") && SIR.contains(" range %0 4 2 0 1"),
        "the test data no longer states the armed flag's range"
    );
    for set in [Set::O2, Set::Os, Set::Fast] {
        let c = sim::run((C, "flag_ranges.c"), (WORDS, 0), &set.opts())
            .expect("C path")
            .out;
        let sources = [(HARNESS, "flag_ranges_h.c"), (SIR, "flag_ranges.sir")];
        let s = sim::run_sources(&sources, (WORDS, 0), (&set.opts(), &|_, x| x))
            .expect("SIR path")
            .out;
        assert_eq!(s, c, "{:?}", set);
    }
    let sources = [(HARNESS, "flag_ranges_h.c"), (SIR, "flag_ranges.sir")];
    let w = sharc_bench::interp_checked(&sources, WORDS, false).expect("no broken promise");
    assert!(!w.is_empty());
}

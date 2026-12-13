// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Lane groups of the Faust SIR backend (tools/faust-sir/src/sir_lanes.hh): the backend states
//! `lanes` for independent, identical channels, lays each lane out as one block, computes what
//! Faust's C output computes, and the checking interpreter confirms that no lane's values reach
//! another lane. The test data is generated and committed (no Faust needed):
//! `faust/lanes_{stereo,bank,mixed,hold,svf}.dsp` through
//! `scripts/faust/faust2sharc.py NAME faust/NAME.dsp -o tests/data/faust_sir/NAME.c --bench --sir FAUST_SIR`.

use sharc_bench::{sim, Set};

/// The stereo strip: L and R alike (a ring-buffer comb between two smoothers).
const STEREO: Prog = Prog {
    name: "lanes_stereo",
    c: include_str!("data/faust_sir/lanes_stereo.c"),
    harness: include_str!("data/faust_sir/lanes_stereo_h.c"),
    sir: include_str!("data/faust_sir/lanes_stereo.sir"),
    outputs: 2,
};
/// A bank of four resonators on one input, summed.
const BANK: Prog = Prog {
    name: "lanes_bank",
    c: include_str!("data/faust_sir/lanes_bank.c"),
    harness: include_str!("data/faust_sir/lanes_bank_h.c"),
    sir: include_str!("data/faust_sir/lanes_bank.sir"),
    outputs: 1,
};
/// Four bands of two cascaded SVFs on one input, summed: lane pairs in PEx/PEy.
const SVF: Prog = Prog {
    name: "lanes_svf",
    c: include_str!("data/faust_sir/lanes_svf.c"),
    harness: include_str!("data/faust_sir/lanes_svf_h.c"),
    sir: include_str!("data/faust_sir/lanes_svf.sir"),
    outputs: 1,
};
/// Two channels of different structure and two identical channels that feed each other.
const MIXED: Prog = Prog {
    name: "lanes_mixed",
    c: include_str!("data/faust_sir/lanes_mixed.c"),
    harness: include_str!("data/faust_sir/lanes_mixed_h.c"),
    sir: include_str!("data/faust_sir/lanes_mixed.sir"),
    outputs: 4,
};

/// Two channels alike, each with sample-and-hold words on its own clock (event regions).
const HOLD: Prog = Prog {
    name: "lanes_hold",
    c: include_str!("data/faust_sir/lanes_hold.c"),
    harness: include_str!("data/faust_sir/lanes_hold_h.c"),
    sir: include_str!("data/faust_sir/lanes_hold.sir"),
    outputs: 2,
};

/// A generated program: Faust's C output, the SIR path's harness and module.
struct Prog {
    name: &'static str,
    c: &'static str,
    harness: &'static str,
    sir: &'static str,
    outputs: u32,
}

impl Prog {
    /// Output words of 8 blocks of 32 frames.
    fn words(&self) -> u32 {
        256 * self.outputs
    }

    /// The C path's and the SIR path's output words in the simulator in `set`.
    fn both(&self, set: Set) -> (Vec<u32>, Vec<u32>) {
        let c = sim::run((self.c, "p.c"), (self.words(), 0), &set.opts()).expect("C path");
        let sources = [(self.harness, "p_h.c"), (self.sir, "p.sir")];
        let s = sim::run_sources(&sources, (self.words(), 0), (&set.opts(), &|_, x| x))
            .expect("SIR path");
        (c.out, s.out)
    }

    /// The SIR path in the checking interpreter, with module text `sir`.
    fn checked(&self, sir: &str) -> Result<Vec<u32>, String> {
        let sources = [(self.harness, "p_h.c"), (sir, "p.sir")];
        sharc_bench::interp_checked(&sources, self.words(), false)
    }

    /// The `lanes` facts of the compute function.
    fn lanes(&self) -> Vec<sir::ir::Lanes> {
        let m = sir::parse_module(self.sir).expect("module");
        let f = m.func(&format!("_compute{}", self.name)).expect("compute");
        f.attrs.lanes.clone()
    }
}

// TRLC-LINKS: REQ-TC-153, REQ-TC-176
#[test]
fn identical_channels_become_lanes_with_their_channels() {
    assert!(STEREO.sir.contains("; faust-sir lanes groups 1 lanes 2"));
    let l = &STEREO.lanes()[0];
    assert_eq!(l.offs.len(), 2);
    assert_eq!((l.ins.clone(), l.outs.clone()), (vec![0, 1], vec![0, 1]));
    // the pair is interleaved word by word, its delay lines included (no ring fact is stated
    // for an interleaved array: its words are two apart)
    assert_eq!(l.strides, vec![2, 2]);
    assert_eq!(l.offs[1], l.offs[0] + 1);
    let m = sir::parse_module(STEREO.sir).unwrap();
    let f = m.func("_computelanes_stereo").unwrap();
    let rings = f
        .attrs
        .regions
        .iter()
        .filter(|r| matches!(r.kind, sir::ir::RegionKind::Ring { .. }))
        .count();
    assert_eq!(rings, 0, "{:?}", f.attrs.regions);
    assert!(l.width >= 64);
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-176
#[test]
fn filter_bank_band_pairs_run_in_both_processing_elements() {
    let o = sharc_cc::driver::Opts {
        fast_math: true,
        ..Default::default()
    };
    let asm = sharc_cc::driver::to_asm(SVF.sir, "p.sir", &o).expect("compile");
    let start = asm.find("_computelanes_svf:").unwrap();
    let body = asm[start..].split(".size").next().unwrap();
    // the band pairs in a SIMD region (or one per pair) inside the sample loop
    let lcntr = body.find("LCNTR").expect("sample loop");
    let on: Vec<usize> = body
        .match_indices("BIT SET MODE1 0x200000")
        .map(|m| m.0)
        .collect();
    assert!(!on.is_empty() && on[0] > lcntr, "{body}");
}

// TRLC-LINKS: REQ-TC-153
#[test]
fn filter_bank_bands_become_lanes() {
    assert!(BANK.sir.contains("; faust-sir lanes groups 1 lanes 4"));
    let l = &BANK.lanes()[0];
    // two words of state and one coefficient of the band's own per lane; one shared input,
    // one shared output: no channel map
    assert_eq!(l.offs.len(), 4);
    assert!(l.ins.is_empty() && l.outs.is_empty());
}

// TRLC-LINKS: REQ-TC-153
#[test]
fn different_or_coupled_channels_are_not_lanes() {
    assert!(MIXED.sir.contains("; faust-sir lanes groups 0 lanes 0"));
    assert!(MIXED.lanes().is_empty());
}

// TRLC-LINKS: REQ-TC-152, REQ-TC-153
#[test]
fn lanes_and_event_regions_together() {
    assert!(HOLD.sir.contains("; faust-sir lanes groups 1 lanes 2"));
    assert!(HOLD.sir.contains("; faust-sir event regions 4"));
    assert!(HOLD.sir.contains("cbr.p"));
}

// TRLC-LINKS: REQ-TC-151, REQ-TC-153
#[test]
fn lane_layout_keeps_every_output_word() {
    for p in [&STEREO, &BANK, &MIXED, &HOLD, &SVF] {
        for set in [Set::O2, Set::Fast] {
            let (c, s) = p.both(set);
            assert_eq!(s, c, "{} {:?}", p.name, set);
        }
    }
}

// TRLC-LINKS: REQ-TC-435, REQ-TC-436
#[test]
fn lanes_hold_in_the_checking_interpreter() {
    for p in [&STEREO, &BANK, &MIXED, &HOLD, &SVF] {
        let w = p
            .checked(p.sir)
            .unwrap_or_else(|e| panic!("{}: {}", p.name, e));
        assert_eq!(w, p.both(Set::O2).0, "{}", p.name);
    }
    // claiming the coupled channels of lanes_mixed (fRec2, fRec3: words 6 and 8) as lanes
    let wrong = MIXED.sir.replacen(
        "export ronly %0 0 1",
        "export lanes %0 2 [6 8] ronly %0 0 1",
        1,
    );
    assert_ne!(wrong, MIXED.sir, "the compute facts changed");
    let e = MIXED
        .checked(&wrong)
        .expect_err("a wrong lanes fact is caught");
    assert!(e.contains("lanes"), "{}", e);
}

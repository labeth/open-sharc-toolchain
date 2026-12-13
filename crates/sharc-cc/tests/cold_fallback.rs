// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The execution estimate of versioned loops (`sharc_cc::regalloc::frequencies`): the
//! fallback of an alias or ring guard runs only when the versioning pass's expectation fails,
//! so its loop counts a sixteenth of the versioned copy's executions. So does the fallback of
//! a software-pipelined loop's trip-count test, which runs only for fewer passes than the
//! pipeline has stages.

use sharc_cc::mir::{Cc, MFunc, Reg, MI};
use sharc_cc::regalloc::{cfg, cold_blocks, frequencies};

fn inc(r: u8) -> MI {
    MI::Modify(Reg::I(r), Reg::I(r), 1)
}

/// `IF LT JUMP 7; DO 1 (versioned copy); ...; JUMP 9; 7: DO 2 (fallback); 9: RTS` with the
/// fallback label 7 recorded as a guard of kind `kind`.
fn versioned(kind: u32) -> MFunc {
    MFunc {
        name: "f".into(),
        insts: vec![
            MI::Jump(Some(Cc::Lt), 7, false),
            MI::Do(Reg::R(0), 1),
            inc(0),
            MI::LoopEnd(1),
            MI::Jump(None, 9, false),
            MI::Label(7),
            MI::Do(Reg::R(0), 2),
            inc(1),
            MI::LoopEnd(2),
            MI::Label(9),
            MI::Ret,
        ],
        guards: vec![(7, kind)],
        ..Default::default()
    }
}

// TRLC-LINKS: REQ-TC-465
/// A disjoint-ranges guard's fallback loop counts 1/16 of the copy's executions; the code
/// after the join counts as before.
#[test]
fn alias_fallback_loop_counts_a_sixteenth() {
    let mf = versioned(2);
    let f = frequencies(&mf);
    assert_eq!(f[2], 10, "versioned copy: ten iterations");
    assert_eq!(f[7], 1, "fallback: 10 / 16, at least one");
    assert_eq!(f[10], 1);
    let g = cfg(&mf);
    let cold: Vec<usize> = cold_blocks(&mf, &g).into_iter().collect();
    assert!(cold.iter().all(|b| (5..9).contains(&g.blocks[*b].0)));
    assert!(!cold.is_empty());
}

// TRLC-LINKS: REQ-TC-465
/// An unswitching guard's fallback is an ordinary path: it keeps its weight.
#[test]
fn unswitch_fallback_keeps_its_weight() {
    let mf = versioned(4);
    assert_eq!(frequencies(&mf)[7], 10);
    assert!(cold_blocks(&mf, &cfg(&mf)).is_empty());
}

// TRLC-LINKS: REQ-TC-553
/// The fallback of a pipelined loop's trip-count test (a range guard recorded in
/// `MFunc::short_fallbacks`) counts 1/16 of the pipelined copy's executions.
#[test]
fn short_trip_fallback_counts_a_sixteenth() {
    let mf = MFunc {
        short_fallbacks: vec![7],
        ..versioned(3)
    };
    let f = frequencies(&mf);
    assert_eq!(f[2], 10, "pipelined copy: ten iterations");
    assert_eq!(f[7], 1, "fallback: 10 / 16, at least one");
    assert!(!cold_blocks(&mf, &cfg(&mf)).is_empty());
}

// TRLC-LINKS: REQ-TC-553
/// A sir range guard (zero-trip or bound test) is an ordinary path: it keeps its weight.
#[test]
fn range_fallback_keeps_its_weight() {
    let mf = versioned(3);
    assert_eq!(frequencies(&mf)[7], 10);
    assert!(cold_blocks(&mf, &cfg(&mf)).is_empty());
}

/// A one-pole filter over an array with a run-time count (the recursion keeps it out of SIMD,
/// and no store can meet a load): the pipeliner's only test before it is the trip count.
const PIPE: &str = r#"
float xs[64];
float st;
__attribute__((noinline)) void scale(int n, float g, float c)
{
    float s = st;
    for (int i = 0; i < n; i++) {
        float x = xs[i];
        s = s * g + (x * c + 1.0f) * x;
    }
    st = s;
}
"#;

// TRLC-LINKS: REQ-TC-553
/// The pipeliner records the fallback of its trip-count test (a range guard, code 3) as a
/// short fallback.
#[test]
fn pipeliner_records_its_trip_fallback() {
    let opts = sharc_cc::driver::Opts::default();
    let m = sharc_cc::c_to_sir(PIPE, "pipe.c", &opts).unwrap();
    let (_, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let f = funcs.iter().find(|f| f.name == "_scale").unwrap();
    assert!(!f.short_fallbacks.is_empty(), "{:?}", f.guards);
    let ranged = |l: &u32| f.guards.contains(&(*l, 3));
    assert!(f.short_fallbacks.iter().all(ranged), "{:?}", f.guards);
}

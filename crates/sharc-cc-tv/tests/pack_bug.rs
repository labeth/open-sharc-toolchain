// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! `peep::pack` and the parallel semantics of multifunction instructions: an application's
//! -fegraph chorus miscompile packed a store with a later load through another register
//! that may hold the same address (`DM(I4, M6) = R8, R12 = PM(I9, M14)` with I4 = I9). In a
//! multifunction instruction the load reads before the store writes, so it sees the old
//! word. The machine-IR check must reject that packing and accept the safe order.

use sharc_cc::mir::{Addr, MFunc, Reg, MI};
use sharc_cc_tv::mir::{check, MirVerdict};

fn func(insts: Vec<MI>) -> MFunc {
    MFunc {
        name: "t".into(),
        insts,
        ..Default::default()
    }
}

fn st() -> MI {
    MI::St(Reg::R(8), false, Addr::Post(Reg::I(4), Reg::M(6)))
}
fn ld() -> MI {
    MI::Ld(Reg::R(12), true, Addr::Post(Reg::I(9), Reg::M(14)))
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn store_then_aliasing_load_packed_is_a_counterexample() {
    let before = func(vec![st(), ld(), MI::Ret]);
    let after = func(vec![MI::Multi(vec![st(), ld()]), MI::Ret]);
    let v = check(&before, &after, 4);
    assert!(matches!(v, MirVerdict::Counterexample(_)), "{:?}", v);
    // The same store and load through one register at different words may pack.
    let st2 = MI::St(Reg::R(8), false, Addr::Off(Reg::I(4), 0));
    let ld2 = MI::Ld(Reg::R(12), false, Addr::Off(Reg::I(4), 5));
    let b2 = func(vec![st2.clone(), ld2.clone(), MI::Ret]);
    let a2 = func(vec![MI::Multi(vec![st2, ld2]), MI::Ret]);
    assert!(matches!(check(&b2, &a2, 4), MirVerdict::Proven));
}

// TRLC-LINKS: REQ-TC-100
#[test]
fn load_then_store_packed_is_proven() {
    let before = func(vec![ld(), st(), MI::Ret]);
    let after = func(vec![MI::Multi(vec![ld(), st()]), MI::Ret]);
    assert!(matches!(check(&before, &after, 4), MirVerdict::Proven));
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-221
/// The real pass on the miscompiled pattern: the check's verdict must agree with whether
/// `pack` merged the pair (a merge is the historical bug, fixed in sharc-cc b963280).
#[test]
fn real_pack_is_validated() {
    let before = func(vec![st(), ld(), MI::Ret]);
    let mut after = before.clone();
    sharc_cc::peep::pack(&mut after);
    let merged = after.insts.iter().any(|m| matches!(m, MI::Multi(_)));
    let v = check(&before, &after, 4);
    assert_eq!(
        merged,
        matches!(v, MirVerdict::Counterexample(_)),
        "pack merged: {}, verdict {:?}",
        merged,
        v
    );
}

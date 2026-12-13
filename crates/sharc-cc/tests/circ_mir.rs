// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The circular-buffer pseudo-instructions of the machine IR (`MI::CircSet`, `MI::CircClr`,
//! ADR-TC-CIRCBUF): their expansion into B, I and L writes, their registers in
//! `MI::defs_uses` (a B write also loads its I register, PGR 6-23), the allocation checker's
//! rules for them, and the ABI check of the expanded code.

use sharc_cc::mir::{expand_circ, Addr, Class, Imm, MFunc, Reg, Sys, MI};
use std::collections::{BTreeMap, BTreeSet};

const B0: Reg = Reg::Sys(Sys::B(0));
const L0: Reg = Reg::Sys(Sys::L(0));

fn func(insts: Vec<MI>) -> MFunc {
    MFunc {
        name: "_f".into(),
        insts,
        ..Default::default()
    }
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn pseudos_expand_base_first() {
    let mut mf = func(vec![
        MI::CircSet(Reg::I(2), Reg::R(4), Reg::R(5), Reg::R(8)),
        MI::Ld(Reg::R(0), false, Addr::PostImm(Reg::I(2), 1)),
        MI::CircClr(Reg::I(2)),
        MI::CircSet(Reg::I(3), Reg::R(4), Reg::R(4), Reg::R(8)),
        MI::CircClr(Reg::I(3)),
    ]);
    expand_circ(&mut mf);
    let b = |n| Reg::Sys(Sys::B(n));
    let l = |n| Reg::Sys(Sys::L(n));
    assert_eq!(
        mf.insts,
        vec![
            MI::Mov(None, b(2), Reg::R(4)),
            MI::Mov(None, Reg::I(2), Reg::R(5)),
            MI::Mov(None, l(2), Reg::R(8)),
            MI::Ld(Reg::R(0), false, Addr::PostImm(Reg::I(2), 1)),
            MI::Li(l(2), Imm::Num(0)),
            // The pointer is the base: the B write has loaded it.
            MI::Mov(None, b(3), Reg::R(4)),
            MI::Mov(None, l(3), Reg::R(8)),
            MI::Li(l(3), Imm::Num(0)),
        ]
    );
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn base_write_defines_index() {
    let (d, u) = MI::Mov(None, B0, Reg::R(1)).defs_uses();
    assert!(d.contains(&B0) && d.contains(&Reg::I(0)), "{:?}", d);
    assert!(!u.contains(&Reg::I(0)));
    // A conditional write may leave I0 as it was: read too.
    let (d, u) = MI::Mov(Some(sharc_cc::mir::Cc::Eq), B0, Reg::R(1)).defs_uses();
    assert!(d.contains(&Reg::I(0)) && u.contains(&Reg::I(0)));
    let (d, u) = MI::CircSet(Reg::I(0), Reg::R(1), Reg::R(2), Reg::R(3)).defs_uses();
    assert_eq!(d, vec![Reg::I(0), B0, L0]);
    assert_eq!(u, vec![Reg::R(1), Reg::R(2), Reg::R(3)]);
    let (d, u) = MI::CircClr(Reg::I(0)).defs_uses();
    assert_eq!((d, u), (vec![L0], vec![Reg::I(0)]));
    // Before allocation: only the index register.
    let (d, u) = MI::CircClr(Reg::V(7)).defs_uses();
    assert_eq!((d, u), (vec![], vec![Reg::V(7)]));
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn expanded_buffer_must_end_before_return() {
    let set = MI::CircSet(Reg::I(1), Reg::R(4), Reg::R(5), Reg::R(8));
    let mut ok = func(vec![
        set.clone(),
        MI::Ld(Reg::R(0), false, Addr::PostImm(Reg::I(1), -1)),
        MI::CircClr(Reg::I(1)),
        MI::Ret,
    ]);
    expand_circ(&mut ok);
    assert!(sharc_cc::loopcheck::check_abi(&ok).is_ok());
    let mut leak = func(vec![
        set,
        MI::Ld(Reg::R(0), false, Addr::PostImm(Reg::I(1), -1)),
        MI::Ret,
    ]);
    expand_circ(&mut leak);
    let e = sharc_cc::loopcheck::check_abi(&leak).unwrap_err();
    assert!(e.contains("length register"), "{}", e);
}

/// Checks the allocation `assign` (virtual register, physical one) of `orig` rewritten to
/// `fin` (per final instruction: the original it is, `None` if inserted).
fn ra_check(
    orig: &MFunc,
    (fin, origin): (Vec<MI>, Vec<Option<usize>>),
    assign: &[(Reg, Reg)],
) -> Result<(), String> {
    let mut mf = orig.clone();
    mf.insts = fin;
    let assign: BTreeMap<u32, Reg> = assign
        .iter()
        .map(|(v, p)| match v {
            Reg::V(n) => (*n, *p),
            _ => unreachable!(),
        })
        .collect();
    sharc_cc::regalloc::check_assignment(&sharc_cc::racheck::Allocation {
        orig: &orig.insts,
        orig_wide: &BTreeSet::new(),
        mf: &mf,
        origin: &origin,
        assign: &assign,
    })
}

fn ident(n: usize) -> Vec<Option<usize>> {
    (0..n).map(Some).collect()
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn checker_base_write_redefines_index() {
    let mut mf = func(Vec::new());
    let p = mf.vreg(Class::I1);
    let r = mf.vreg(Class::R);
    mf.insts = vec![
        MI::Def(vec![p, r]),
        MI::Mov(None, B0, r),
        MI::Ld(Reg::R(0), false, Addr::Off(p, 0)),
        MI::Use(vec![Reg::R(0)]),
    ];
    let n = mf.insts.len();
    let fin = mf.insts.clone();
    // The pointer in I0 does not survive the write of B0.
    let e = ra_check(
        &mf,
        (fin.clone(), ident(n)),
        &[(p, Reg::I(0)), (r, Reg::R(1))],
    );
    assert!(e.is_err());
    assert!(ra_check(&mf, (fin, ident(n)), &[(p, Reg::I(1)), (r, Reg::R(1))]).is_ok());
}

/// A buffer started in `v`, read once and ended: `Def(b, q, l)`, `CircSet(v, b, q, l)`,
/// `R0 = DM(v, 1)`, `CircClr(v)`.
fn ring_func() -> (MFunc, Reg, [Reg; 3]) {
    let mut mf = func(Vec::new());
    let v = mf.vreg(Class::I1);
    let ins = [mf.vreg(Class::R), mf.vreg(Class::R), mf.vreg(Class::R)];
    mf.insts = vec![
        MI::Def(ins.to_vec()),
        MI::CircSet(v, ins[0], ins[1], ins[2]),
        MI::Ld(Reg::R(0), false, Addr::PostImm(v, 1)),
        MI::CircClr(v),
        MI::Use(vec![Reg::R(0)]),
    ];
    (mf, v, ins)
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn checker_keeps_circular_index_in_place() {
    let (mf, v, ins) = ring_func();
    let regs = [
        (v, Reg::I(0)),
        (ins[0], Reg::R(1)),
        (ins[1], Reg::R(2)),
        (ins[2], Reg::R(3)),
    ];
    let n = mf.insts.len();
    assert!(ra_check(&mf, (mf.insts.clone(), ident(n)), &regs).is_ok());
    // A copy of the index into I1 (as a split would insert): rejected, although I1 then
    // holds the value the access reads.
    let mut moved = mf.clone();
    let t = moved.vreg(Class::I1);
    let fin = vec![
        mf.insts[0].clone(),
        mf.insts[1].clone(),
        MI::Mov(None, t, v),
        MI::Ld(Reg::R(0), false, Addr::PostImm(t, 1)),
        MI::Mov(None, v, t),
        mf.insts[3].clone(),
        mf.insts[4].clone(),
    ];
    let origin = vec![Some(0), Some(1), None, Some(2), None, Some(3), Some(4)];
    let mut with_t = regs.to_vec();
    with_t.push((t, Reg::I(1)));
    let e = ra_check(&moved, (fin, origin), &with_t).unwrap_err();
    assert!(e.contains("circular buffer index"), "{}", e);
    // Spill code writing a length register: rejected.
    let fin = vec![
        mf.insts[0].clone(),
        mf.insts[1].clone(),
        MI::Li(L0, Imm::Num(0)),
        mf.insts[2].clone(),
        mf.insts[3].clone(),
        mf.insts[4].clone(),
    ];
    let origin = vec![Some(0), Some(1), None, Some(2), Some(3), Some(4)];
    let e = ra_check(&mf, (fin, origin), &regs).unwrap_err();
    assert!(e.contains("circular buffer register"), "{}", e);
}

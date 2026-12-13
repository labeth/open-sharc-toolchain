// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The register swap `Rx <-> Sy` (PGR 2-7, 9-22) in machine IR: mirsim against the `sharc`
//! simulator on a hand-written program (SISD and SIMD mode, alone and in a multifunction
//! instruction), the register allocation checker (`racheck`) on correct and broken
//! allocations around a swap, and the lane-pairing validator (`slp_tv`) on a 2x2 transpose of
//! two planar streams, with and without an injected bug.

mod simrun;

use sharc_cc::mir::{Addr, Class, Comp, MFunc, Op2, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

fn add(d: Reg, a: Reg, b: Reg) -> MI {
    MI::Comp(None, Comp::Op2(Op2::Add, d, a, b))
}

fn sub(d: Reg, a: Reg, b: Reg) -> MI {
    MI::Comp(None, Comp::Op2(Op2::Sub, d, a, b))
}

/// `f(a, b, c)`: swaps in SIMD mode, in a bundle with a computation that reads the old
/// value, and in SISD mode; returns (c + b + 2a, (a - c) ^ (a - b)).
fn program() -> MFunc {
    use Reg::R;
    let mut mf = MFunc {
        name: "_f".into(),
        export: true,
        ..Default::default()
    };
    mf.insts = vec![
        MI::Mov(None, R(1), R(8)),
        // S1 = c, S4 = a.
        MI::SimdOn(vec![(R(1), R(12)), (R(4), R(4))], 0),
        // R4 = c, S1 = a.
        MI::Swap(R(4), R(1)),
        // R0 = c + b, S0 = a + a; R1 = a, S4 = b (the addition reads the old R1/S4).
        MI::Multi(vec![add(R(0), R(4), R(1)), MI::Swap(R(1), R(4))]),
        // R2 = a - c, S2 = a - b.
        sub(R(2), R(1), R(4)),
        MI::SimdOff(0),
        MI::FromS(R(3), R(0)),
        // SISD: R5 = S2 = a - b.
        MI::Swap(R(5), R(2)),
        add(R(0), R(0), R(3)),
        MI::Comp(None, Comp::Op2(Op2::Xor, R(1), R(2), R(5))),
        MI::Ld(Reg::I(12), false, Addr::Off(Reg::I(6), -1)),
        MI::JumpInd(Reg::M(14), Reg::I(12), true),
        MI::Nop,
        MI::Rframe,
    ];
    mf
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn swap_mirsim_matches_simulator() {
    let mf = program();
    let mut asm = String::from(".section .text;\n.global _f;\n_f:\n");
    for mi in &mf.insts {
        asm.push_str(&format!("    {};\n", mi.asm(&mf.name)));
    }
    assert!(asm.contains("R4 <-> S1;"), "{}", asm);
    assert!(asm.contains("R0 = R4 + R1, R1 <-> S4;"), "{}", asm);
    let m = sir::parse_module("").unwrap();
    let funcs = vec![mf];
    let l = simrun::build(&asm, "_f").unwrap();
    for (a, b, c) in [(5u32, 1000u32, 70000u32), (0xFFFF_FFF0, 7, 0x8000_0000)] {
        let want0 = c.wrapping_add(b).wrapping_add(a.wrapping_mul(2));
        let want1 = a.wrapping_sub(c) ^ a.wrapping_sub(b);
        let mut s = sharc_cc::mirsim::Sim::new(&m, &funcs);
        let v = sir::interp::Val::W;
        let ty = sir::Type::I32;
        let got = s.call("_f", &[v(a), v(b), v(c)], &[ty, ty, ty]).unwrap();
        assert_eq!(got, (want0, want1), "mirsim");
        let (r0, r1, _, _) = simrun::run(&l, &[a, b, c], 0).unwrap();
        assert_eq!((r0, r1), (want0, want1), "simulator");
    }
}

/// Builds a function of `n` R-class virtual registers.
fn vfunc(n: usize) -> (MFunc, Vec<Reg>) {
    let mut mf = MFunc {
        name: "_g".into(),
        ..Default::default()
    };
    let v = (0..n).map(|_| mf.vreg(Class::R)).collect();
    (mf, v)
}

fn g(k: i32) -> Addr {
    Addr::Abs("_g".into(), k)
}

/// Checks the allocation `assign` of the original code `orig.insts` rewritten to `fin` (final
/// code and, per final instruction, the original it comes from).
fn ra_check(
    orig: &MFunc,
    (fin, origin): (Vec<MI>, Vec<Option<usize>>),
    assign: &[(Reg, u8)],
) -> Result<(), String> {
    let mut mf = orig.clone();
    mf.insts = fin;
    let assign: BTreeMap<u32, Reg> = assign
        .iter()
        .map(|(v, p)| match v {
            Reg::V(n) => (*n, Reg::R(*p)),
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

/// `orig` unchanged as the final code.
fn same(orig: &[MI]) -> (Vec<MI>, Vec<Option<usize>>) {
    (orig.to_vec(), ident(orig.len()))
}

/// `mf` holding `insts` as its original code.
fn with(mf: &MFunc, insts: &[MI]) -> MFunc {
    let mut m = mf.clone();
    m.insts = insts.to_vec();
    m
}

/// a, b in both PEs; a's PEx half and b's PEy half exchanged; stores in SIMD mode read
/// both halves of each (a's PEy half and b's PEx half unchanged).
fn simd_swap(a: Reg, b: Reg) -> Vec<MI> {
    vec![
        MI::Li(a, sharc_cc::mir::Imm::Num(1)),
        MI::Li(b, sharc_cc::mir::Imm::Num(2)),
        MI::SimdOn(vec![(a, a), (b, b)], 0),
        MI::Swap(a, b),
        MI::St(a, false, g(0)),
        MI::St(b, false, g(2)),
        MI::SimdOff(0),
    ]
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn racheck_follows_the_swapped_halves() {
    let (mf, v) = vfunc(4);
    let (a, b) = (v[0], v[1]);
    let orig = simd_swap(a, b);
    ra_check(&with(&mf, &orig), same(&orig), &[(a, 2), (b, 3)]).unwrap();
    // Both in one register: the swap exchanges halves of that register, not of two values.
    let e = ra_check(&with(&mf, &orig), same(&orig), &[(a, 2), (b, 2)]);
    assert!(e.is_err(), "same register accepted");
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn racheck_rejects_a_stale_coalesced_copy_after_a_swap() {
    let (mf, v) = vfunc(4);
    let (a, b, c) = (v[0], v[1], v[2]);
    // A copy of a's old value coalesced into a's register is stale after the swap.
    let orig2 = vec![
        MI::Li(a, sharc_cc::mir::Imm::Num(1)),
        MI::Li(b, sharc_cc::mir::Imm::Num(2)),
        MI::Mov(None, c, a),
        MI::SimdOn(vec![(b, b)], 0),
        MI::Swap(a, b),
        MI::SimdOff(0),
        MI::St(c, false, g(0)),
        MI::St(a, false, g(1)),
    ];
    let n2 = orig2.len();
    ra_check(&with(&mf, &orig2), same(&orig2), &[(a, 2), (b, 3), (c, 4)]).unwrap();
    let mut fin = orig2.clone();
    fin.remove(2);
    let origin: Vec<Option<usize>> = (0..n2).filter(|k| *k != 2).map(Some).collect();
    let e = ra_check(&with(&mf, &orig2), (fin, origin), &[(a, 2), (b, 3), (c, 2)]).unwrap_err();
    assert!(e.contains("does not hold"), "{}", e);
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn racheck_rejects_a_pey_half_lost_through_a_spill_slot() {
    let (mf, v) = vfunc(4);
    let (a, b) = (v[0], v[1]);
    let orig = simd_swap(a, b);
    // b reloaded from a one-word spill slot inside the SIMD region: its PEy half is lost
    // before the swap reads it.
    let mut mf3 = mf.clone();
    let slot = mf3.slot(1);
    let mut fin = orig.clone();
    fin.insert(3, MI::St(b, false, Addr::Slot(slot, 0)));
    fin.insert(4, MI::Ld(b, false, Addr::Slot(slot, 0)));
    let origin = vec![
        Some(0),
        Some(1),
        Some(2),
        None,
        None,
        Some(3),
        Some(4),
        Some(5),
        Some(6),
    ];
    let e = ra_check(&with(&mf3, &orig), (fin, origin), &[(a, 2), (b, 3)]).unwrap_err();
    // Since REQ-TC-386 racheck refuses any spill code in SIMD mode before it reaches the
    // PEy-half check; either refusal is correct.
    assert!(
        e.contains("PEy half") || e.contains("spill code in SIMD mode"),
        "{}",
        e
    );
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn racheck_reads_a_swap_bundle_in_parallel() {
    let (mf, v) = vfunc(4);
    let (a, b, d) = (v[0], v[1], v[3]);
    // In a bundle: the computation reads a's old PEx half (parallel reading).
    let orig4 = vec![
        MI::Li(a, sharc_cc::mir::Imm::Num(1)),
        MI::Li(b, sharc_cc::mir::Imm::Num(2)),
        MI::SimdOn(vec![(b, b)], 0),
        MI::SimdOff(0),
        MI::Multi(vec![add(d, a, a), MI::Swap(a, b)]),
        MI::St(d, false, g(0)),
        MI::St(a, false, g(1)),
    ];
    ra_check(&with(&mf, &orig4), same(&orig4), &[(a, 2), (b, 3), (d, 4)]).unwrap();
    // The computation's result in the swap's register: rejected, whichever reading holds.
    let e = ra_check(&with(&mf, &orig4), same(&orig4), &[(a, 2), (b, 3), (d, 2)]).unwrap_err();
    assert!(e.contains("conflicts with its swap"), "{}", e);
}

/// `c[i] = a[i] * k; d[i] = b[i] * k` over two samples (the original body, unrolled), and
/// its SIMD form through a 2x2 transpose: one pair load per stream, a swap to put the two
/// streams in the two lanes, one multiply, a swap back, one pair store per stream.
fn transpose_bodies(drop_back_swap: bool) -> (Vec<MI>, Vec<MI>) {
    use Reg::{I, R};
    let mul = |d: u8, a: u8| MI::Comp(None, Comp::Op2(Op2::FMul, R(d), R(a), R(8)));
    let ld = |d: u8, i: u8, s: i32| MI::Ld(R(d), false, Addr::PostImm(I(i), s));
    let st = |d: u8, i: u8, s: i32| MI::St(R(d), false, Addr::PostImm(I(i), s));
    let before = vec![
        ld(0, 0, 1),
        ld(1, 0, 1),
        ld(2, 1, 1),
        ld(3, 1, 1),
        mul(0, 0),
        mul(1, 1),
        mul(2, 2),
        mul(3, 3),
        st(0, 2, 1),
        st(1, 2, 1),
        st(2, 3, 1),
        st(3, 3, 1),
    ];
    let mut after = vec![
        // R0 = a0, S0 = a1; R1 = b0, S1 = b1.
        ld(0, 0, 2),
        ld(1, 1, 2),
        // R1 = a1, S0 = b0: lane x holds stream a, lane y stream b.
        MI::Swap(R(1), R(0)),
        mul(0, 0),
        mul(1, 1),
    ];
    if !drop_back_swap {
        after.push(MI::Swap(R(1), R(0)));
    }
    after.extend([st(0, 2, 2), st(1, 3, 2)]);
    (before, after)
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn slp_tv_proves_a_transpose_and_rejects_a_dropped_swap() {
    let mf = MFunc::default();
    let pro = vec![MI::SimdOn(vec![(Reg::R(8), Reg::R(8))], 0)];
    let epi = vec![MI::SimdOff(0)];
    let live: BTreeSet<Reg> = (0..4).map(Reg::I).chain([Reg::R(8)]).collect();
    let check = |(before, after): (Vec<MI>, Vec<MI>)| {
        let code = sharc_cc::slp_tv::LoopCode {
            before: &before,
            prologue: &pro,
            after: &after,
            epilogue: &epi,
        };
        sharc_cc::slp_tv::check_loop(&mf, &code, &live)
    };
    check(transpose_bodies(false)).unwrap();
    let e = check(transpose_bodies(true)).unwrap_err();
    assert!(e.contains("memory differs"), "{}", e);
}

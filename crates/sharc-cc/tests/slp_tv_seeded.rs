// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Seeded wrong rewrites against the lane-pairing validator (`slp_tv`, bughunt3): each test
//! hands the validator a SIMD loop or region that does NOT compute what the original does on
//! the SHARC (PGR; the `sharc` simulator's SIMD semantics) and expects a refusal.

use sharc_cc::mir::{Addr, Comp, MFunc, Op2, Reg, MI};
use sharc_cc::slp_tv::{check_loop, check_straight, LoopCode, StraightCode};
use std::collections::BTreeSet;

use Reg::{I, R};

fn ld(d: u8, i: u8, s: i32) -> MI {
    MI::Ld(R(d), false, Addr::PostImm(I(i), s))
}

fn st(d: u8, i: u8, s: i32) -> MI {
    MI::St(R(d), false, Addr::PostImm(I(i), s))
}

fn simd_on(copies: Vec<(Reg, Reg)>) -> MI {
    MI::SimdOn(copies, 0)
}

fn live(rs: &[Reg]) -> BTreeSet<Reg> {
    rs.iter().copied().collect()
}

/// A copy loop: two words per iteration, as two SISD words and as one SIMD pair.
fn copy_loop() -> (Vec<MI>, Vec<MI>) {
    let before = vec![ld(0, 0, 1), ld(1, 0, 1), st(0, 1, 1), st(1, 1, 1)];
    let after = vec![ld(0, 0, 2), st(0, 1, 2)];
    (before, after)
}

// TRLC-LINKS: REQ-TC-380
#[test]
fn the_copy_loop_is_proven() {
    let (before, after) = copy_loop();
    let mf = MFunc::default();
    let r = check_loop(
        &mf,
        &LoopCode {
            before: &before,
            prologue: &[simd_on(vec![])],
            after: &after,
            epilogue: &[MI::SimdOff(0)],
        },
        &live(&[I(0), I(1)]),
    );
    assert!(r.is_ok(), "{:?}", r);
}

// TRLC-LINKS: REQ-TC-380
#[test]
fn a_store_in_the_prologue_is_refused() {
    let (before, after) = copy_loop();
    let mf = MFunc::default();
    let pro = vec![MI::St(R(5), false, Addr::Off(I(3), 0)), simd_on(vec![])];
    let r = check_loop(
        &mf,
        &LoopCode {
            before: &before,
            prologue: &pro,
            after: &after,
            epilogue: &[MI::SimdOff(0)],
        },
        &live(&[I(0), I(1)]),
    );
    assert!(
        r.is_err(),
        "a prologue store the original does not make was accepted"
    );
}

// TRLC-LINKS: REQ-TC-380
#[test]
fn a_store_in_the_epilogue_is_refused() {
    let (before, after) = copy_loop();
    let mf = MFunc::default();
    let epi = vec![MI::SimdOff(0), MI::St(R(5), false, Addr::Off(I(3), 0))];
    let r = check_loop(
        &mf,
        &LoopCode {
            before: &before,
            prologue: &[simd_on(vec![])],
            after: &after,
            epilogue: &epi,
        },
        &live(&[I(0), I(1)]),
    );
    assert!(
        r.is_err(),
        "an epilogue store the original does not make was accepted"
    );
}

// TRLC-LINKS: REQ-TC-381
#[test]
fn an_immediate_load_in_simd_mode_sets_both_lanes() {
    // Original: stores 7, then R4 (unchanged). SIMD: `R4 = 7` also sets S4 = 7 (PGR type 17
    // in SIMD mode), so the pair store writes 7, 7.
    let before = vec![
        MI::Li(R(9), sharc_cc::mir::Imm::Num(7)),
        st(9, 1, 1),
        st(4, 1, 1),
    ];
    let after = vec![MI::Li(R(4), sharc_cc::mir::Imm::Num(7)), st(4, 1, 2)];
    let mf = MFunc::default();
    let r = check_loop(
        &mf,
        &LoopCode {
            before: &before,
            prologue: &[simd_on(vec![(R(4), R(4))])],
            after: &after,
            epilogue: &[MI::SimdOff(0)],
        },
        &live(&[I(1)]),
    );
    assert!(r.is_err(), "SIMD `R4 = 7` modelled as leaving S4 alone");
}

// TRLC-LINKS: REQ-TC-381
#[test]
fn a_move_from_a_dag_register_in_simd_mode_sets_both_lanes() {
    // `R4 = I3` in SIMD mode also sets S4 = I3 (PGR type 5, no complement source).
    let before = vec![MI::Mov(None, R(9), I(3)), st(9, 1, 1), st(4, 1, 1)];
    let after = vec![MI::Mov(None, R(4), I(3)), st(4, 1, 2)];
    let mf = MFunc::default();
    let r = check_loop(
        &mf,
        &LoopCode {
            before: &before,
            prologue: &[simd_on(vec![(R(4), R(4))])],
            after: &after,
            epilogue: &[MI::SimdOff(0)],
        },
        &live(&[I(1), I(3)]),
    );
    assert!(r.is_err(), "SIMD `R4 = I3` modelled as leaving S4 alone");
}

// TRLC-LINKS: REQ-TC-382
#[test]
fn add_with_carry_is_not_a_function_of_its_operands() {
    // The second `R0 + R1 + CI` reads the carry of the addition between them: not the first
    // one's value.
    let adc = |d: u8| MI::Comp(None, Comp::Op2(Op2::AddCi, R(d), R(0), R(1)));
    let before = vec![
        adc(2),
        MI::Comp(None, Comp::Op2(Op2::Add, R(5), R(6), R(7))),
        adc(3),
    ];
    let after = vec![
        adc(2),
        MI::Comp(None, Comp::Op2(Op2::Add, R(5), R(6), R(7))),
        MI::Mov(None, R(3), R(2)),
    ];
    let mf = MFunc::default();
    let r = check_straight(
        &mf,
        &StraightCode {
            before: &before,
            after: &after,
        },
        &live(&[R(2), R(3), R(5)]),
    );
    assert!(r.is_err(), "AddCi treated as a pure function of Rx, Ry");
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Kani proof harnesses for semantic preservation of SIR passes and SHARC arithmetic
//! identities (`REQ-TC-201`), built only by `cargo kani` (scripts/kani.sh).

#![cfg(kani)]

use crate::arith::{self, Boundary, FMode, Round};
use crate::canon;
use crate::ir::{Flags, Imm, Inst, Opcode};

/// Symbolic `Opcode` over `Opcode::ALL`.
fn any_opcode() -> Opcode {
    let i: usize = kani::any();
    kani::assume(i < Opcode::ALL.len());
    Opcode::ALL[i]
}

// TRLC-LINKS: REQ-TC-201
/// `canon::pure` (used by `remove_dead_cycles` to decide which instructions may be dropped)
/// never marks a store, call, intrinsic or volatile load as pure, for every opcode and
/// flag combination.
#[kani::proof]
#[kani::unwind(4)]
fn dead_cycle_purity_preserves_all_side_effects_and_volatile_loads() {
    let op = any_opcode();
    let vol: bool = kani::any();
    let inst = Inst {
        result: None,
        ty: None,
        op,
        flags: Flags {
            vol,
            ..Flags::default()
        },
        imm: Imm::None,
        args: Vec::new(),
    };
    let is_pure = canon::pure(&inst);
    let observable = matches!(
        op,
        Opcode::Store | Opcode::Call | Opcode::CallInd | Opcode::Intrin
    ) || (op == Opcode::Load && vol);
    assert!(!observable || !is_pure);
    assert_eq!(
        is_pure,
        !op.has_side_effects() && !(op == Opcode::Load && vol)
    );
    kani::cover!(is_pure && op == Opcode::Load && !vol);
    kani::cover!(!is_pure && op == Opcode::Load && vol);
    kani::cover!(!is_pure && op == Opcode::Store);
    kani::cover!(!is_pure && op == Opcode::Call);
}

/// Checks `boolarith` rules R1..R4 (multiply, `1 - b`, bitwise logic on `conv a`).
fn check_bool_arith_ops(a: bool, b: bool, x: u32) {
    let (ca, cb) = (u32::from(a), u32::from(b));
    assert_eq!(ca.wrapping_mul(cb), u32::from(a && b));
    assert_eq!(x.wrapping_mul(ca), if a { x } else { 0 });
    assert_eq!(arith::sub(1, ca, false), u32::from(!a));
    assert_eq!(
        (ca & cb, ca | cb, ca ^ cb),
        (u32::from(a && b), u32::from(a || b), u32::from(a ^ b))
    );
}

/// Checks `boolarith` rules R5..R7 (compares, selects and `conv.f32` on `conv a`).
fn check_bool_arith_selects(a: bool, b: bool) {
    let (ca, cb) = (u32::from(a), u32::from(b));
    assert_eq!((ca != 0, ca == 0), (a, !a));
    assert_eq!(if a { cb } else { 0 }, u32::from(a && b));
    assert_eq!(if a { 1 } else { cb }, u32::from(a || b));
    let f_conv = arith::ffloat(ca as i32, 0, Round::Nearest);
    let f_sel = arith::f32_to_40(if a { 1.0f32 } else { 0.0f32 }.to_bits());
    assert_eq!(f_conv, f_sel);
}

// TRLC-LINKS: REQ-TC-201
/// Every algebraic rewrite rule of `boolarith` (R1..R7) is bit-exact for all boolean pairs
/// and all 32-bit words under `sir::arith`.
#[kani::proof]
fn bool_arith_identities_exact_for_all_words() {
    let a: bool = kani::any();
    let b: bool = kani::any();
    let x: u32 = kani::any();
    check_bool_arith_ops(a, b, x);
    check_bool_arith_selects(a, b);
    kani::cover!(a && b && (x as i32) < 0);
    kani::cover!(a && !b);
    kani::cover!(!a && b);
    kani::cover!(!a && !b);
}

// TRLC-LINKS: REQ-TC-201
/// `negmul::fold_neg_mul` law: `fneg(fmul(c, x)) == fmul(-c, x)` is bit-exact over all
/// 32-bit IEEE single bit patterns (including denormals, ±0, ±Inf and NaNs) in both SHARC
/// rounding modes.
#[kani::proof]
fn neg_mul_identity_exact_for_all_sharc_floats() {
    let c_bits: u32 = kani::any();
    let x_bits: u32 = kani::any();
    let trunc: bool = kani::any();
    let mode = FMode {
        round: if trunc { Round::Zero } else { Round::Nearest },
        boundary: Boundary::B32,
    };
    let c = arith::f32_to_40(c_bits);
    let x = arith::f32_to_40(x_bits);
    let neg_c = arith::f32_to_40(c_bits ^ 0x8000_0000);
    let lhs = arith::fneg(arith::fmul(c, x, mode), Boundary::B32);
    let rhs = arith::fmul(neg_c, x, mode);
    assert_eq!(lhs, rhs);

    kani::cover!(lhs == arith::NAN40);
    kani::cover!(lhs == arith::f32_to_40(0.0f32.to_bits()));
    kani::cover!(lhs == arith::f32_to_40((-0.0f32).to_bits()));
    kani::cover!(trunc && lhs != arith::NAN40);
}

// TRLC-LINKS: REQ-TC-201
/// SHARC integer and float algebraic identities used by SIR passes (`add(x, 0) == x`,
/// `sub(x, 0) == x`, `sub(x, x) == 0`, commutativity of `add`, `fabs(fneg(x)) == fabs(x)`,
/// `fneg(fneg(x)) == fpass(x)`) hold bit-for-bit across all 32-bit inputs.
#[kani::proof]
fn sir_arith_algebraic_identities_bit_exact() {
    let x: u32 = kani::any();
    let y: u32 = kani::any();
    let sat: bool = kani::any();
    assert!(arith::add(x, 0, sat) == x && arith::sub(x, 0, sat) == x);
    assert!(arith::sub(x, x, sat) == 0 && arith::add(x, y, sat) == arith::add(y, x, sat));
    let fx = arith::f32_to_40(x);
    assert_eq!(
        arith::fabs(arith::fneg(fx, Boundary::B32), Boundary::B32),
        arith::fabs(fx, Boundary::B32)
    );
    assert_eq!(
        arith::fneg(arith::fneg(fx, Boundary::B32), Boundary::B32),
        arith::fpass(fx, Boundary::B32)
    );
    kani::cover!(sat && (x as i32) < 0 && (y as i32) < 0);
    kani::cover!(arith::fpass(fx, Boundary::B32) == arith::NAN40);
    kani::cover!(arith::fpass(fx, Boundary::B32) == arith::f32_to_40(0.0f32.to_bits()));
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Bookkeeping rewrites (research asm-ref/trk/GAP2.md rows E, F; ADR-TC-BOOKKEEP-VALUES):
//! negated products with a constant (`sir::negmul`) and compares recomputed in their use
//! blocks (`sir::cmpremat`), each against the original through the interpreter.

use sir::interp::Val;
use sir::{Opcode, Term};

/// Every instruction of the first function with opcode `op`.
fn count(m: &sir::Module, op: Opcode) -> usize {
    m.funcs[0]
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == op)
        .count()
}

/// Applies `pass`, verifies, and compares with the original on `args`; returns the result.
fn check(src: &str, pass: fn(&mut sir::Function) -> bool, args: &[Vec<Val>]) -> sir::Module {
    let m0 = sir::parse_module(src).unwrap();
    let mut m1 = m0.clone();
    assert!(pass(&mut m1.funcs[0]), "no change\n{}", m1);
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
    for a in args {
        let x = sir::Interp::new(&m0).call("f", a).unwrap();
        let y = sir::Interp::new(&m1).call("f", a).unwrap();
        assert_eq!(x, y, "{:?}\n{}", a, m1);
    }
    m1
}

/// Pairs of special and ordinary binary32 values (NaN, infinities, signed zeros,
/// denormals, the largest finite value, products that overflow and underflow).
fn floats() -> Vec<Vec<Val>> {
    let v = [
        0.0f32,
        -0.0,
        1.0,
        -1.0,
        0.3,
        -2.5,
        1e-40,
        -1e-40,
        1e-30,
        3e38,
        -3e38,
        f32::NAN,
        f32::INFINITY,
        -f32::INFINITY,
    ];
    let mut out = Vec::new();
    for a in v {
        for b in v {
            out.push(vec![Val::W(a.to_bits()), Val::W(b.to_bits())]);
        }
    }
    out
}

/// `-(0.3 * a) + -(b * -2.5) + -(1e-30 * b)`: three negated products by constants.
const NEG_MUL: &str = "func @f(f32, f32) -> f32 {
bb0(%0: f32, %1: f32):
  %2: f32 = const 1050253722
  %3: f32 = mul %2, %0
  %4: f32 = neg %3
  %5: f32 = const 3223322624
  %6: f32 = mul %1, %5
  %7: f32 = neg %6
  %8: f32 = const 228737632
  %9: f32 = mul %8, %1
  %10: f32 = neg %9
  %11: f32 = add %4, %7
  %12: f32 = add %11, %10
  ret %12
}
";

/// A negated product used twice keeps its negation (the product stays).
const NEG_MUL_SHARED: &str = "func @f(f32, f32) -> f32 {
bb0(%0: f32, %1: f32):
  %2: f32 = const 1050253722
  %3: f32 = mul %2, %0
  %4: f32 = neg %3
  %5: f32 = const 1069547520
  %6: f32 = mul %5, %1
  %7: f32 = neg %6
  %8: f32 = add %4, %7
  %9: f32 = add %8, %6
  ret %9
}
";

// TRLC-LINKS: REQ-TC-310
#[test]
fn negated_products_by_constants_fold_exactly() {
    let m = check(NEG_MUL, sir::negmul::fold_neg_mul, &floats());
    assert_eq!(count(&m, Opcode::Neg), 0, "{}", m);
    assert_eq!(count(&m, Opcode::Mul), 3, "{}", m);
    let m = check(NEG_MUL_SHARED, sir::negmul::fold_neg_mul, &floats());
    assert_eq!(count(&m, Opcode::Neg), 1, "{}", m);
    assert_eq!(count(&m, Opcode::Mul), 2, "{}", m);
}

/// A crossing flag `c = t != 0` computed in bb0, guarding bb1 and tested again in bb2
/// (select) and bb3 (branch); `x > 0.5` used in bb2 too.
const CROSS: &str = "func @f(i32, f32) -> i32 {
bb0(%0: i32, %1: f32):
  %2: i32 = const 0
  %3: i1 = cmp.ne %0, %2
  %4: f32 = const 1056964608
  %5: i1 = cmp.gt %1, %4
  %6: i32 = const 7
  cbr %3, bb1(), bb2(%2)
bb1():
  %7: i32 = add %0, %6
  br bb2(%7)
bb2(%8: i32):
  %9: i32 = select %3, %8, %6
  %10: i32 = select %5, %9, %0
  cbr %3, bb3(), bb4(%10)
bb3():
  %11: i32 = add %10, %6
  br bb4(%11)
bb4(%12: i32):
  ret %12
}
";

/// Pairs of integers and floats for [`CROSS`].
fn mixed() -> Vec<Vec<Val>> {
    let f = floats();
    let ints = [0u32, 1, 2, u32::MAX, 0x8000_0000];
    let mut out = Vec::new();
    for i in ints {
        for a in &f {
            out.push(vec![Val::W(i), a[0]]);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-313
#[test]
fn compares_are_recomputed_in_their_use_blocks() {
    let m = check(CROSS, sir::cmpremat::remat_compares, &mixed());
    let f = &m.funcs[0];
    // bb2 and the branch of bb2 use their own copies; bb0 only its branch.
    for b in [0usize, 2] {
        let cmps = f.blocks[b]
            .insts
            .iter()
            .filter(|i| i.op == Opcode::Cmp)
            .filter_map(|i| i.result)
            .collect::<Vec<_>>();
        let uses_own = match &f.blocks[b].term {
            Term::CondBr(c, ..) => cmps.contains(c),
            _ => true,
        };
        assert!(uses_own, "bb{}\n{}", b, m);
    }
    assert_eq!(count(&m, Opcode::Cmp), 3, "{}", m);
}

/// A compare of two values (`env > thr`) that guards its block's select and the event block.
const CROSS2: &str = "func @f(f32, f32) -> f32 {
bb0(%0: f32, %1: f32):
  %2: i1 = cmp.gt %0, %1
  %3: f32 = const 0
  %4: f32 = select %2, %0, %3
  %5: i1 = cmp.ne %4, %3
  cbr %5, bb1(), bb2(%4)
bb1():
  %6: f32 = select %2, %1, %0
  br bb2(%6)
bb2(%7: f32):
  ret %7
}
";

// TRLC-LINKS: REQ-TC-313
#[test]
fn two_operand_compares_are_recomputed_in_their_use_blocks() {
    let m = check(CROSS2, sir::cmpremat::remat_compares, &floats());
    let f = &m.funcs[0];
    let own = f.blocks[1]
        .insts
        .iter()
        .any(|i| i.op == Opcode::Cmp && i.args == [sir::Value(0), sir::Value(1)]);
    assert!(own, "{}", m);
}

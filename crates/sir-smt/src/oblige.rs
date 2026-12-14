// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Proof obligations as `sir` functions (docs/design/clocking.md section 3, REQ-TC-795).
//!
//! An obligation is a function of one block without memory accesses or calls that returns
//! an `i1`: "the rewrite is wrong for these arguments". It is discharged when no arguments
//! make it return 1. Rounding `f32` arithmetic uses the sign-exact encodings of
//! [`crate::fexact`], everything else [`crate::sem`].

use crate::solver::{self, Answer, Query};
use crate::term::{Ctx, T};
use crate::{fexact, sem};
use sir::{Function, Imm, Inst, Opcode, Term, Type, Value};
use std::collections::BTreeMap;

// TRLC-LINKS: REQ-TC-795
/// The term of instruction `i` on operand terms `args`; `None` for an instruction an
/// obligation may not hold.
fn inst_term(c: &mut Ctx, (f, i): (&Function, &Inst), args: &[T]) -> Option<T> {
    let rt = i.ty?;
    if i.op == Opcode::Const {
        let Imm::Int(n) = i.imm else { return None };
        return Some(sem::konst(c, n, rt));
    }
    if !sem::is_pure(i.op) {
        return None;
    }
    if let Some(t) = exact_term(c, (f, i), args) {
        return Some(t);
    }
    {
        let tys: Vec<Type> = i.args.iter().map(|a| f.ty(*a)).collect();
        let p = sem::PureApp {
            inst: i,
            args,
            tys: &tys,
            rt,
        };
        Some(sem::pure(c, p))
    }
}

// TRLC-LINKS: REQ-TC-795, REQ-TC-935
/// The bit-exact term of instruction `i` on `args` when it is a float add, subtract or
/// multiply or a conversion between `i32` and `f32`; `None` for any other.
fn exact_term(c: &mut Ctx, (f, i): (&Function, &Inst), args: &[T]) -> Option<T> {
    let rt = i.ty?;
    match (i.op, args) {
        (Opcode::Conv, [x]) => conv_term(c, (f.ty(i.args[0]), rt), *x),
        (_, [x, y]) if rt == Type::F32 => match i.op {
            Opcode::Add => Some(fexact::fadd32(c, *x, *y)),
            Opcode::Sub => Some(fexact::fsub32(c, *x, *y)),
            Opcode::Mul => Some(fexact::fmul32(c, *x, *y)),
            _ => None,
        },
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-935
/// The bit-exact term of a conversion of `x` from `from` to `to` between `i32` and `f32`;
/// `None` for any other conversion.
fn conv_term(c: &mut Ctx, (from, to): (Type, Type), x: T) -> Option<T> {
    match (from, to) {
        (Type::I32, Type::F32) => Some(fexact::i32_to_f32(c, x)),
        (Type::F32, Type::I32) => Some(fexact::f32_to_i32(c, x)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-795
/// The Boolean term "obligation `f` returns 1", over one free variable per parameter;
/// `None` when `f` is not an obligation (more than one block, an impure instruction, no
/// `i1` result).
pub fn violation(c: &mut Ctx, f: &Function) -> Option<T> {
    let [b] = f.blocks.as_slice() else {
        return None;
    };
    let mut val: BTreeMap<Value, T> = BTreeMap::new();
    for p in &b.params {
        let t = c.var(&format!("p{}", p.0), sem::sort(f.ty(*p)));
        val.insert(*p, t);
    }
    for i in &b.insts {
        let args: Option<Vec<T>> = i.args.iter().map(|a| val.get(a).copied()).collect();
        let t = inst_term(c, (f, i), &args?)?;
        val.insert(i.result?, t);
    }
    let Term::Ret(Some(r)) = &b.term else {
        return None;
    };
    if f.ty(*r) != Type::I1 {
        return None;
    }
    let one = c.bv(1, 1);
    Some(c.eq(val[r], one))
}

// TRLC-LINKS: REQ-TC-795
/// Whether obligation `f` can return 1: `Unsat` discharges it. A function that is not an
/// obligation, a timeout and a missing solver are `Unknown`.
pub fn check(f: &Function, timeout_ms: u64) -> Answer {
    let mut c = Ctx::new();
    let Some(v) = violation(&mut c, f) else {
        return Answer::Unknown(format!("{}: not an obligation", f.name));
    };
    solver::check(&c, Query::new(&[v], &[], timeout_ms))
}

// TRLC-LINKS: REQ-TC-795
/// Whether obligation `f` is discharged within `timeout_ms`.
pub fn discharged(f: &Function, timeout_ms: u64) -> bool {
    matches!(check(f, timeout_ms), Answer::Unsat)
}

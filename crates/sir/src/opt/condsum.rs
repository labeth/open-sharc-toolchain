// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! A sum with a term that is there only sometimes, `x + (c ? a : 0)`, as a sum made only
//! sometimes, `c ? x + a : x`. So a position is wrapped (`if (i < 0) i += length`); LLVM writes
//! it in the first form, and SHARC computes the second with one conditional addition (PGR 3-4).

use super::util::{def_of, int_consts, mk};
use crate::ir::*;
use crate::reassoc::use_counts;
use std::collections::BTreeMap;

/// The term `c ? a : 0`, or with `swapped` `c ? 0 : a`.
struct Term0 {
    c: Value,
    a: Value,
    swapped: bool,
}

/// What the sums are examined with: the constants, and how often each value is used.
struct Facts {
    consts: BTreeMap<Value, i64>,
    uses: BTreeMap<Value, usize>,
}

/// Instruction `k` of block `b` as a sum: in an address the base `p`, then `x` and the term.
struct Sum {
    at: (usize, usize),
    p: Option<Value>,
    x: Value,
    term: Term0,
}

impl Facts {
    // TRLC-LINKS: REQ-TC-053
    /// The instruction of `v`, if nothing else uses it.
    fn own<'f>(&self, f: &'f Function, v: Value) -> Option<&'f Inst> {
        let (b, k) = def_of(f, v)?;
        let i = &f.blocks[b].insts[k];
        (self.uses.get(&v) == Some(&1) && !i.flags.sat).then_some(i)
    }

    // TRLC-LINKS: REQ-TC-053
    /// The [`Term0`] of `v`, also through a change of the integer type.
    fn term(&self, f: &Function, v: Value) -> Option<Term0> {
        let mut i = self.own(f, v)?;
        let whole = |v| matches!(f.ty(v), Type::I32 | Type::U32);
        if i.op == Opcode::Conv && whole(v) && whole(i.args[0]) {
            i = self.own(f, i.args[0])?;
        }
        if i.op != Opcode::Select {
            return None;
        }
        let (c, yes, no) = (i.args[0], i.args[1], i.args[2]);
        let zero = |v: Value| self.consts.get(&v) == Some(&0);
        let (a, swapped) = if zero(no) { (yes, false) } else { (no, true) };
        (!swapped || zero(yes)).then_some(Term0 { c, a, swapped })
    }

    // TRLC-LINKS: REQ-TC-053
    /// Instruction `at` as a [`Sum`] with such a term.
    fn sum(&self, f: &Function, at: (usize, usize)) -> Option<Sum> {
        let i = &f.blocks[at.0].insts[at.1];
        let found = |p, x, s| {
            let term = self.term(f, s)?;
            let known = self.consts.contains_key(&x);
            (!known).then_some(Sum { at, p, x, term })
        };
        match (i.op, i.ty?) {
            (Opcode::Add, Type::I32 | Type::U32) if !i.flags.sat => {
                let (x, s) = (i.args[0], i.args[1]);
                found(None, x, s).or_else(|| found(None, s, x))
            }
            (Opcode::PtrAdd, _) => {
                let inner = self.own(f, i.args[0]).filter(|p| p.op == Opcode::PtrAdd)?;
                found(Some(inner.args[0]), inner.args[1], i.args[1])
            }
            _ => None,
        }
    }
}

// TRLC-LINKS: REQ-TC-053
/// Makes the addition of `s` conditional.
fn rewrite(f: &mut Function, s: &Sum) {
    let ty = f.ty(s.x);
    let mut new = Vec::new();
    let mut push = |f: &mut Function, op, args| {
        let (v, i) = mk(f, (ty, op, Imm::None), args);
        new.push(i);
        v
    };
    let a = if f.ty(s.term.a) == ty {
        s.term.a
    } else {
        push(f, Opcode::Conv, vec![s.term.a])
    };
    let sum = push(f, Opcode::Add, vec![s.x, a]);
    let (yes, no) = if s.term.swapped {
        (s.x, sum)
    } else {
        (sum, s.x)
    };
    let choice = vec![s.term.c, yes, no];
    let (b, k) = s.at;
    if let Some(p) = s.p {
        let offset = push(f, Opcode::Select, choice);
        f.blocks[b].insts[k].args = vec![p, offset];
    } else {
        let i = &mut f.blocks[b].insts[k];
        (i.op, i.args) = (Opcode::Select, choice);
    }
    f.blocks[b].insts.splice(k..k, new);
}

// TRLC-LINKS: REQ-TC-053
/// Makes the sums of `f` with a term `c ? a : 0` conditional; true if there was one.
pub(super) fn conditional_sums(f: &mut Function) -> bool {
    let facts = Facts {
        consts: int_consts(f),
        uses: use_counts(f),
    };
    let sizes = f.blocks.iter().map(|b| b.insts.len()).enumerate();
    let places: Vec<(usize, usize)> = sizes
        .flat_map(|(b, n)| (0..n).rev().map(move |k| (b, k)))
        .collect();
    let mut any = false;
    for at in places {
        if let Some(s) = facts.sum(f, at) {
            rewrite(f, &s);
            any = true;
        }
    }
    any
}

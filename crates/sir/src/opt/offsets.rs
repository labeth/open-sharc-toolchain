// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Offsets of addresses computed in one integer type. `a[i * 2u]` with an `int i` converts the
//! counter to `unsigned` and the product back; sums, products and shifts to the left give the
//! same word in both types (`unsigned` counts modulo 2^32, C11 §6.2.5p9), so the conversions
//! around them go and the passes after this one see the counter itself.

use super::util::{def_of, int_consts, mk};
use crate::ir::*;
use crate::reassoc::use_counts;
use std::collections::BTreeMap;

/// The offsets under examination: the constants, and how often each value is used.
struct Offsets {
    consts: BTreeMap<Value, i64>,
    uses: BTreeMap<Value, usize>,
}

/// An offset as `i32`: a value that is there, or an operation on two of them.
enum Int {
    Old(Value),
    Const(i64),
    Conv(Value),
    Op(Opcode, Box<[Int; 2]>),
}

impl Offsets {
    // TRLC-LINKS: REQ-TC-053
    fn of(f: &Function) -> Offsets {
        Offsets {
            consts: int_consts(f),
            uses: use_counts(f),
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// The `u32` value `v` as `i32`.
    fn int(&self, f: &Function, v: Value) -> Int {
        if let Some(c) = self.consts.get(&v) {
            return Int::Const(*c as i32 as i64);
        }
        let inst = def_of(f, v).map(|(b, k)| &f.blocks[b].insts[k]);
        let Some(i) = inst.filter(|i| !i.flags.sat) else {
            return Int::Conv(v);
        };
        match i.op {
            Opcode::Conv | Opcode::Bitcast if f.ty(i.args[0]) == Type::I32 => Int::Old(i.args[0]),
            Opcode::Add | Opcode::Sub | Opcode::Mul if self.uses[&v] == 1 => {
                Int::Op(i.op, Box::new([0, 1].map(|n| self.int(f, i.args[n]))))
            }
            Opcode::Shl if self.uses[&v] == 1 => Int::Op(
                i.op,
                Box::new([self.int(f, i.args[0]), Int::Old(i.args[1])]),
            ),
            _ => Int::Conv(v),
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// The offset of the `ptradd` `i`, if it is an operation on `u32` converted to `i32` with an
    /// `i32` among its operands.
    fn mixed(&self, f: &Function, i: &Inst) -> Option<Int> {
        let (b, k) = def_of(f, *i.args.get(1).filter(|_| i.op == Opcode::PtrAdd)?)?;
        let c = &f.blocks[b].insts[k];
        let cast = matches!(c.op, Opcode::Conv | Opcode::Bitcast) && !c.flags.sat;
        if !cast || f.ty(c.args[0]) != Type::U32 {
            return None;
        }
        Some(self.int(f, c.args[0])).filter(|n| matches!(n, Int::Op(..)) && n.has_old())
    }
}

impl Int {
    // TRLC-LINKS: REQ-TC-053
    /// Whether an operand of a sum or a product, or what is shifted, was an `i32` before.
    fn has_old(&self) -> bool {
        match self {
            Int::Old(_) => true,
            Int::Op(Opcode::Shl, n) => n[0].has_old(),
            Int::Op(_, n) => n.iter().any(Int::has_old),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// Appends the instructions that compute it to `out`.
    fn emit(&self, f: &mut Function, out: &mut Vec<Inst>) -> Value {
        let (op, imm, args) = match self {
            Int::Old(v) => return *v,
            Int::Const(c) => (Opcode::Const, Imm::Int(*c), vec![]),
            Int::Conv(v) => (Opcode::Conv, Imm::None, vec![*v]),
            Int::Op(op, n) => (*op, Imm::None, n.iter().map(|n| n.emit(f, out)).collect()),
        };
        let (v, i) = mk(f, (Type::I32, op, imm), args);
        out.push(i);
        v
    }
}

// TRLC-LINKS: REQ-TC-053
/// Computes the offsets that mix both integer types in `i32`; true if there was one.
pub(super) fn int_offsets(f: &mut Function) -> bool {
    let offsets = Offsets::of(f);
    let mut any = false;
    for b in 0..f.blocks.len() {
        for k in (0..f.blocks[b].insts.len()).rev() {
            let Some(n) = offsets.mixed(f, &f.blocks[b].insts[k]) else {
                continue;
            };
            let mut new = Vec::new();
            let v = n.emit(f, &mut new);
            f.blocks[b].insts[k].args[1] = v;
            f.blocks[b].insts.splice(k..k, new);
            any = true;
        }
    }
    any
}

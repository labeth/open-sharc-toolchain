// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Shared value substitution, instruction emission, and definition-lookup helpers for `sir::opt` (docs/architecture.md).

use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// Helper that creates fresh SSA values and appends instructions to an output buffer.
pub(super) struct Emitter<'a> {
    pub(super) f: &'a mut Function,
    pub(super) out: &'a mut Vec<Inst>,
}

impl Emitter<'_> {
    // TRLC-LINKS: REQ-TC-201
    /// Emits a plain instruction (default flags, `Imm::None`) and returns its result value.
    pub(super) fn push(&mut self, op: Opcode, ty: Type, args: Vec<Value>) -> Value {
        self.push_imm((op, ty), Imm::None, args)
    }

    // TRLC-LINKS: REQ-TC-201
    /// Emits an instruction with an explicit immediate and returns its result value.
    pub(super) fn push_imm(
        &mut self,
        (op, ty): (Opcode, Type),
        imm: Imm,
        args: Vec<Value>,
    ) -> Value {
        let (r, inst) = mk(self.f, (ty, op, imm), args);
        self.out.push(inst);
        r
    }

    // TRLC-LINKS: REQ-TC-201
    /// Emits an integer constant instruction and returns its result value.
    pub(super) fn konst(&mut self, ty: Type, v: i64) -> Value {
        self.push_imm((Opcode::Const, ty), Imm::Int(v), vec![])
    }
}

// TRLC-LINKS: REQ-TC-204
/// Follows value-forwarding chains in `map` to their final target.
pub(super) fn subst(map: &BTreeMap<Value, Value>, mut v: Value) -> Value {
    let mut n = 0;
    while let Some(w) = map.get(&v) {
        v = *w;
        n += 1;
        if n > 1_000_000 {
            break;
        }
    }
    v
}

// TRLC-LINKS: REQ-TC-204
/// Replaces every value in `args` through `map`.
fn subst_args(args: &mut [Value], map: &BTreeMap<Value, Value>) {
    for a in args {
        *a = subst(map, *a);
    }
}

// TRLC-LINKS: REQ-TC-204
/// Replaces every operand and branch argument in `term` through `map`.
fn subst_term(term: &mut Term, map: &BTreeMap<Value, Value>) {
    match term {
        Term::CondBr(c, ..) | Term::Switch(c, ..) => *c = subst(map, *c),
        Term::Ret(Some(r)) => *r = subst(map, *r),
        _ => {}
    }
    for t in term.targets_mut() {
        subst_args(&mut t.args, map);
    }
}

// TRLC-LINKS: REQ-TC-204
/// Replaces every operand use in block `b` through `map`.
pub(super) fn subst_block(b: &mut BlockData, map: &BTreeMap<Value, Value>) {
    for i in &mut b.insts {
        subst_args(&mut i.args, map);
    }
    subst_term(&mut b.term, map);
}

// TRLC-LINKS: REQ-TC-204
/// Replaces every operand use across `f` through `map`.
pub(crate) fn apply_subst(f: &mut Function, map: &BTreeMap<Value, Value>) {
    if map.is_empty() {
        return;
    }
    for b in &mut f.blocks {
        subst_block(b, map);
    }
}

// TRLC-LINKS: REQ-TC-053
/// Constant integer values defined in `f`.
pub(super) fn int_consts(f: &Function) -> BTreeMap<Value, i64> {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| match (i.result, i.op, &i.imm) {
            (Some(r), Opcode::Const, Imm::Int(n)) => Some((r, *n)),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-204
/// Returns the integer constant value of `v` if `v` is defined by an `Imm::Int` constant.
pub(crate) fn const_of(f: &Function, v: Value) -> Option<i64> {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .find_map(|i| match (i.result, i.op, &i.imm) {
            (Some(r), Opcode::Const, Imm::Int(n)) if r == v => Some(*n),
            _ => None,
        })
}

// TRLC-LINKS: REQ-TC-204
/// Returns `(block_index, inst_index)` of the instruction that defines `v`, if any.
pub(crate) fn def_of(f: &Function, v: Value) -> Option<(usize, usize)> {
    f.blocks.iter().enumerate().find_map(|(bi, b)| {
        b.insts
            .iter()
            .position(|i| i.result == Some(v))
            .map(|k| (bi, k))
    })
}

// TRLC-LINKS: REQ-TC-053
/// An instruction without flags or immediate.
pub(super) fn plain_inst(
    (result, ty): (Option<Value>, Option<Type>),
    op: Opcode,
    args: Vec<Value>,
) -> Inst {
    Inst {
        result,
        ty,
        op,
        flags: Flags::default(),
        imm: Imm::None,
        args,
    }
}

// TRLC-LINKS: REQ-TC-201
/// Allocates a fresh SSA value of `ty` and builds its instruction.
pub(super) fn mk(
    f: &mut Function,
    (ty, op, imm): (Type, Opcode, Imm),
    args: Vec<Value>,
) -> (Value, Inst) {
    let r = f.new_value(ty);
    (
        r,
        Inst {
            result: Some(r),
            ty: Some(ty),
            op,
            flags: Flags::default(),
            imm,
            args,
        },
    )
}

// TRLC-LINKS: REQ-TC-204
/// Returns all predecessor block indices of `h` dominated by `h` (loop back-edge latches).
pub(super) fn loop_latches(idom: &[Option<Block>], preds: &[Vec<Block>], h: usize) -> Vec<usize> {
    preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|&p| crate::verify::dominates(idom, Block(h as u32), Block(p as u32)))
        .collect()
}

// TRLC-LINKS: REQ-TC-204
/// Walks predecessors backward from `latches` to `h` to collect the natural loop body.
pub(super) fn collect_natural_body(
    preds: &[Vec<Block>],
    h: usize,
    latches: &[usize],
) -> BTreeSet<usize> {
    let mut body: BTreeSet<usize> = latches.iter().copied().chain([h]).collect();
    let mut work: Vec<usize> = latches.to_vec();
    while let Some(x) = work.pop() {
        if x == h {
            continue;
        }
        let fresh = preds[x]
            .iter()
            .map(|p| p.0 as usize)
            .filter(|&p| body.insert(p));
        work.extend(fresh);
    }
    body
}

// TRLC-LINKS: REQ-TC-204
/// Returns whether SSA value `v` is defined (parameter or instruction result) inside `body`.
pub(super) fn defined_in_body(f: &Function, body: &BTreeSet<usize>, v: Value) -> bool {
    body.iter().any(|&b| {
        let blk = &f.blocks[b];
        blk.params.contains(&v) || blk.insts.iter().any(|i| i.result == Some(v))
    })
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Builds an empty block whose terminator is `term`.
pub(super) fn bare_block(term: Term) -> BlockData {
    BlockData {
        params: vec![],
        insts: vec![],
        term,
        loop_count: None,
        prob: None,
        wcet_guard: None,
        private: Vec::new(),
    }
}

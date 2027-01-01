// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Scalar and CFG cleanup passes: constant hoisting, identity simplification, constant
//! folding, branch folding, DCE, unreachable-block removal, block merging, and dead block
//! parameter elimination (docs/architecture.md).

use super::ptradd::canon_ptradds;
use super::util::{apply_subst, int_consts};
use crate::interp::{eval_pure, Val};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-204
/// Thread two successive diamonds testing the same SSA operands. Move the
/// first join's parameters to the second join only if all uses remain dominated.
pub(super) fn thread_equal_guards(f: &mut Function) -> bool {
    use crate::verify::{dominates, idoms};
    let dom = idoms(f);
    let preds = f.preds();
    let block = |b: Block| &f.blocks[b.0 as usize];
    let exits = |join: Block, yes: Block, no: Block| {
        let [a, b] = preds[join.0 as usize].as_slice() else {
            return None;
        };
        let other = if *a == no {
            *b
        } else if *b == no {
            *a
        } else {
            return None;
        };
        if !dominates(&dom, yes, other) {
            return None;
        }
        let Term::Br(t) = &block(other).term else {
            return None;
        };
        let Term::Br(u) = &block(no).term else {
            return None;
        };
        Some((other, t.args.clone(), u.args.clone()))
    };
    for (idx, mid) in f.blocks.iter().enumerate() {
        let [prefix @ .., cmp] = mid.insts.as_slice() else {
            continue;
        };
        let Term::CondBr(c, yes, no) = &mid.term else {
            continue;
        };
        if cmp.op != Opcode::Cmp
            || cmp.result != Some(*c)
            || mid.wcet_guard.is_some()
            || !yes.args.is_empty()
            || !no.args.is_empty()
        {
            continue;
        }
        let Some(first) = dom[idx] else { continue };
        let Term::CondBr(prev, a, b) = &block(first).term else {
            continue;
        };
        if !block(first).insts.iter().any(|i| {
            i.result == Some(*prev)
                && i.op == cmp.op
                && i.imm == cmp.imm
                && i.args == cmp.args
                && i.flags == cmp.flags
        }) {
            continue;
        }
        let m = Block(idx as u32);
        if [
            (a.block, first),
            (b.block, first),
            (yes.block, m),
            (no.block, m),
        ]
        .iter()
        .any(|&(child, parent)| preds[child.0 as usize] != [parent] || child == Block(0))
        {
            continue;
        }
        // A small shared store may consume the join parameter before the
        // repeated test. Keep it on both paths, in the original order. No
        // definition from the join may be needed after the split.
        if !prefix.is_empty() {
            let Some((_, _, x)) = exits(m, b.block, a.block) else {
                continue;
            };
            let left = a.block;
            if mid.loop_count.is_some()
                || prefix.len() > 4
                || !prefix.iter().all(|i| {
                    matches!(
                        i.op,
                        Opcode::Load | Opcode::PtrAdd | Opcode::Conv | Opcode::Store
                    )
                })
            {
                continue;
            }
            let local: BTreeSet<_> = mid
                .params
                .iter()
                .copied()
                .chain(mid.insts.iter().filter_map(|i| i.result))
                .collect();
            if f.blocks.iter().enumerate().any(|(k, blk)| {
                k != idx
                    && blk
                        .insts
                        .iter()
                        .flat_map(|i| &i.args)
                        .copied()
                        .chain(blk.term.uses())
                        .any(|v| local.contains(&v))
            }) {
                continue;
            }
            let (take, tail) = (yes.clone(), no.clone());
            let mut copy = mid.clone();
            copy.insts.pop();
            copy.term = Term::Br(take);
            let mut map: BTreeMap<_, _> = copy.params.drain(..).zip(x).collect();
            for i in &mut copy.insts {
                if let Some(v) = &mut i.result {
                    let fresh = f.new_value(f.ty(*v));
                    map.insert(*v, fresh);
                    *v = fresh;
                }
            }
            super::util::subst_block(&mut copy, &map);
            f.blocks[left.0 as usize].insts.extend(copy.insts);
            f.blocks[left.0 as usize].term = copy.term;
            f.blocks[idx].insts.pop();
            f.blocks[idx].term = Term::Br(tail);
            f.blocks[idx].prob = None;
            bypass_constant_guard(f, first);
            merge_blocks(f);
            return true;
        }
        let Term::Br(end) = &block(no.block).term else {
            continue;
        };
        let join = end.block;
        if dom[join.0 as usize] != Some(m) {
            continue;
        }
        let Some((left, x, y)) = exits(m, a.block, b.block) else {
            continue;
        };
        let Some((right, _, _)) = exits(join, yes.block, no.block) else {
            continue;
        };
        if f.blocks.iter().enumerate().any(|(k, blk)| {
            blk.insts
                .iter()
                .flat_map(|i| &i.args)
                .copied()
                .chain(blk.term.uses())
                .any(|v| {
                    (v == *c && k != idx)
                        || (mid.params.contains(&v) && !dominates(&dom, join, Block(k as u32)))
                })
        }) {
            continue;
        }
        let (skip, take, tail) = (b.block, yes.clone(), no.clone());
        let params = std::mem::take(&mut f.blocks[idx].params);
        f.blocks[join.0 as usize].params.extend(params);
        for (exit, args) in [(right, x), (tail.block, y)] {
            let Term::Br(t) = &mut f.blocks[exit.0 as usize].term else {
                unreachable!()
            };
            t.args.extend(args);
        }
        f.blocks[skip.0 as usize].term = Term::Br(tail);
        f.blocks[left.0 as usize].term = Term::Br(take);
        remove_unreachable(f);
        return true;
    }
    false
}

// TRLC-LINKS: REQ-TC-204
/// After threading, the first test may be the only use of a materialized
/// boolean. Send each constant incoming edge straight to its known target.
fn bypass_constant_guard(f: &mut Function, first: Block) {
    let b = &f.blocks[first.0 as usize];
    let ([p], [cmp], Term::CondBr(c, yes, no)) = (&b.params[..], &b.insts[..], &b.term) else {
        return;
    };
    if first == Block(0)
        || b.wcet_guard.is_some()
        || b.loop_count.is_some()
        || !matches!(f.ty(*p), Type::I32 | Type::U32)
        || cmp.op != Opcode::Cmp
        || cmp.result != Some(*c)
        || cmp.imm != Imm::Cond(Cond::Ne)
        || cmp.args[0] != *p
        || !yes.args.is_empty()
        || !no.args.is_empty()
        || f.blocks.iter().enumerate().any(|(k, blk)| {
            k != first.0 as usize
                && blk
                    .insts
                    .iter()
                    .flat_map(|i| &i.args)
                    .copied()
                    .chain(blk.term.uses())
                    .any(|v| v == *p || v == *c)
        })
    {
        return;
    }
    let constants = int_consts(f);
    let Some(&rhs) = constants.get(&cmp.args[1]) else {
        return;
    };
    let (yes, no) = (yes.clone(), no.clone());
    for blk in &mut f.blocks {
        if let Term::Br(t) = &mut blk.term {
            if t.block == first {
                if let Some(&lhs) = constants.get(&t.args[0]) {
                    *t = if lhs as u32 != rhs as u32 {
                        yes.clone()
                    } else {
                        no.clone()
                    };
                }
            }
        }
    }
    remove_unreachable(f);
}

// TRLC-LINKS: REQ-TC-204
/// Moves constants defined in blocks that lie on a cycle to the entry block, so loops do
/// not rematerialise them on every iteration (SHARC computations take no immediates).
pub fn hoist_loop_constants(f: &mut Function) {
    let on_cycle: Vec<bool> = (0..f.blocks.len()).map(|b| reaches_self(f, b)).collect();
    let mut entry = extract_cycle_consts(f, &on_cycle);
    entry.append(&mut f.blocks[0].insts);
    f.blocks[0].insts = entry;
    dedup_entry_consts(f);
}

// TRLC-LINKS: REQ-TC-204
/// Returns whether block `b` can reach itself along CFG edges.
fn reaches_self(f: &Function, b: usize) -> bool {
    let mut seen = vec![false; f.blocks.len()];
    let mut stack: Vec<u32> = f.blocks[b]
        .term
        .targets()
        .iter()
        .map(|t| t.block.0)
        .collect();
    while let Some(x) = stack.pop() {
        if x as usize == b {
            return true;
        }
        if std::mem::replace(&mut seen[x as usize], true) {
            continue;
        }
        stack.extend(
            f.blocks[x as usize]
                .term
                .targets()
                .iter()
                .map(|t| t.block.0),
        );
    }
    false
}

// TRLC-LINKS: REQ-TC-204
/// Removes `Const` instructions from every non-entry block on a cycle and returns them.
fn extract_cycle_consts(f: &mut Function, on_cycle: &[bool]) -> Vec<Inst> {
    let mut moved = Vec::new();
    for (b, blk) in f.blocks.iter_mut().enumerate().skip(1) {
        if !on_cycle[b] {
            continue;
        }
        let (c, rest): (Vec<Inst>, Vec<Inst>) = std::mem::take(&mut blk.insts)
            .into_iter()
            .partition(|i| i.op == Opcode::Const);
        blk.insts = rest;
        moved.extend(c);
    }
    moved
}

// TRLC-LINKS: REQ-TC-204
/// Deduplicates equal constants in the entry block so each occupies at most one register.
fn dedup_entry_consts(f: &mut Function) {
    let mut first: Vec<(Type, Imm, Value)> = Vec::new();
    let mut map: BTreeMap<Value, Value> = BTreeMap::new();
    f.blocks[0].insts.retain(|i| {
        let (Opcode::Const, Some(r), Some(t)) = (i.op, i.result, i.ty) else {
            return true;
        };
        match first.iter().find(|(ft, fi, _)| *ft == t && *fi == i.imm) {
            Some((_, _, v)) => {
                map.insert(r, *v);
                false
            }
            None => {
                first.push((t, i.imm.clone(), r));
                true
            }
        }
    });
    if !map.is_empty() {
        apply_subst(f, &map);
    }
}

// TRLC-LINKS: REQ-TC-204
/// Algebraic identities: `ptradd p, 0`, `add x, 0`, `add 0, x`,
/// `sub x, 0`, `or x, 0`, `xor x, 0`, `mul x, 1` on integers, `shl/shr x, 0`, and bit casts
/// to the same type. The result is replaced by the operand. Addresses first become
/// canonical ([`canon_ptradds`]).
pub fn simplify(f: &mut Function) {
    canon_ptradds(f);
    let consts = int_consts(f);
    let map: BTreeMap<Value, Value> = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| Some((i.result?, forwarded(f, i, &consts)?)))
        .collect();
    if map.is_empty() {
        return;
    }
    apply_subst(f, &map);
    for b in &mut f.blocks {
        b.insts
            .retain(|i| !i.result.is_some_and(|r| map.contains_key(&r)));
    }
}

// TRLC-LINKS: REQ-TC-201
/// The operand instruction `i` only forwards ([`simplify`]), if it is such an identity.
fn forwarded(f: &Function, i: &Inst, consts: &BTreeMap<Value, i64>) -> Option<Value> {
    // Promoted mixed-type stack slots can wrap a loaded sample in a pair
    // of inverse casts. The load already supplied an exact 32-bit word.
    if i.op == Opcode::Bitcast && i.ty == Some(Type::F32) && f.ty(i.args[0]).is_int() {
        let (b, j) = super::util::def_of(f, i.args[0])?;
        let inner = &f.blocks[b].insts[j];
        if inner.op == Opcode::Bitcast && f.ty(inner.args[0]) == Type::F32 {
            let (b, j) = super::util::def_of(f, inner.args[0])?;
            return (f.blocks[b].insts[j].op == Opcode::Load).then_some(inner.args[0]);
        }
    }
    let int = i.ty.is_some_and(is_int_or_ptr);
    let plain = int && !i.flags.sat;
    if is_zero_lhs_add(i, plain, consts) {
        return Some(i.args[1]);
    }
    let c1 = i.args.get(1).and_then(|a| consts.get(a)).copied();
    is_rhs_identity(f, i, (int, plain, c1)).then(|| i.args[0])
}

// TRLC-LINKS: REQ-TC-201
/// Returns whether `t` is an integer or pointer type.
fn is_int_or_ptr(t: Type) -> bool {
    t.is_int() || matches!(t, Type::Ptr(_))
}

// TRLC-LINKS: REQ-TC-201
/// Returns whether `i` is a non-saturating `add 0, x` or `mul 1, x` (forwarding `x`).
fn is_zero_lhs_add(i: &Inst, plain: bool, consts: &BTreeMap<Value, i64>) -> bool {
    if !plain || i.args.len() != 2 {
        return false;
    }
    let c0 = i.args.first().and_then(|a| consts.get(a)).copied();
    matches!((i.op, c0), (Opcode::Add, Some(0)) | (Opcode::Mul, Some(1)))
}

// TRLC-LINKS: REQ-TC-201
/// Returns whether `i` forwards its first operand `i.args[0]`.
fn is_rhs_identity(f: &Function, i: &Inst, (int, plain, c1): (bool, bool, Option<i64>)) -> bool {
    match neutral(i.op, (int, plain)) {
        Some(n) => c1 == Some(n),
        None => i.op == Opcode::Bitcast && is_same_type(f, i),
    }
}

// TRLC-LINKS: REQ-TC-201
/// The second operand with which an operation gives its first.
fn neutral(op: Opcode, (int, plain): (bool, bool)) -> Option<i64> {
    match op {
        Opcode::PtrAdd => Some(0),
        Opcode::Add | Opcode::Sub | Opcode::Or | Opcode::Xor | Opcode::Shl | Opcode::Shr => {
            plain.then_some(0)
        }
        Opcode::Mul => int.then_some(1),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-201
/// Whether a cast is to the type its operand has. (One with a number marks the start of an array.)
fn is_same_type(f: &Function, i: &Inst) -> bool {
    i.imm == Imm::None && i.ty == Some(f.ty(i.args[0]))
}

// TRLC-LINKS: REQ-TC-204
/// Replaces pure instructions whose operands are all constants by constants.
pub fn fold_constants(f: &mut Function) {
    let mut consts = int_consts(f);
    while fold_constants_pass(f, &mut consts) {}
}

// TRLC-LINKS: REQ-TC-204
/// Runs one full scan of `f`, folding constant-operand scalar instructions.
fn fold_constants_pass(f: &mut Function, consts: &mut BTreeMap<Value, i64>) -> bool {
    let mut changed = false;
    for bi in 0..f.blocks.len() {
        changed |= fold_constants_block(f, bi, consts);
    }
    changed
}

// TRLC-LINKS: REQ-TC-204
/// Folds constant-operand scalar instructions in block `bi`.
fn fold_constants_block(f: &mut Function, bi: usize, consts: &mut BTreeMap<Value, i64>) -> bool {
    let mut changed = false;
    for k in 0..f.blocks[bi].insts.len() {
        let Some((r, bits, inst)) = try_fold_inst(f, &f.blocks[bi].insts[k], consts) else {
            continue;
        };
        f.blocks[bi].insts[k] = inst;
        consts.insert(r, bits);
        changed = true;
    }
    changed
}

// TRLC-LINKS: REQ-TC-204
/// Evaluates `i` if it is a foldable scalar op whose operands are all known constants.
pub(super) fn try_fold_inst(
    f: &Function,
    i: &Inst,
    consts: &BTreeMap<Value, i64>,
) -> Option<(Value, i64, Inst)> {
    if !is_foldable(i) || !i.args.iter().all(|a| consts.contains_key(a)) {
        return None;
    }
    let tys: Vec<Type> = i.args.iter().map(|a| f.ty(*a)).collect();
    if tys.iter().any(|&t| !is_scalar_ty(t)) {
        return None;
    }
    let vals: Vec<Val> = i
        .args
        .iter()
        .zip(&tys)
        .map(|(a, t)| to_val(consts[a], *t))
        .collect();
    let rt = i.ty?;
    let bits = val_to_bits(eval_pure(i, (&vals, &tys), rt), rt)?;
    let r = i.result?;
    let inst = Inst {
        result: Some(r),
        ty: Some(rt),
        op: Opcode::Const,
        flags: Flags::default(),
        imm: Imm::Int(bits),
        args: vec![],
    };
    Some((r, bits, inst))
}

// TRLC-LINKS: REQ-TC-204
/// Converts a folded scalar [`Val`] into its `Imm::Int` representation.
fn val_to_bits(v: Val, rt: Type) -> Option<i64> {
    match v {
        Val::W(w) if rt.is_signed() => Some(w as i32 as i64),
        Val::W(w) => Some(w as i64),
        Val::D(d) => Some(d as i64),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-204
/// Returns whether `t` is a scalar type supported by constant folding.
fn is_scalar_ty(t: Type) -> bool {
    !matches!(t, Type::Acc | Type::Circ(_) | Type::V2(_))
}

// TRLC-LINKS: REQ-TC-204
/// Returns whether `i` is a pure scalar instruction eligible for constant folding.
fn is_foldable(i: &Inst) -> bool {
    let Some(t) = i.ty else {
        return false;
    };
    is_foldable_op(i.op) && is_scalar_ty(t) && !i.args.is_empty()
}

// TRLC-LINKS: REQ-TC-204
/// Returns whether `op` is a pure opcode evaluated by [`eval_pure`].
fn is_foldable_op(op: Opcode) -> bool {
    use Opcode::*;
    matches!(
        op,
        Add | Sub
            | Mul
            | Div
            | Rem
            | Neg
            | Abs
            | Min
            | Max
            | Clip
            | And
            | Or
            | Xor
            | Not
            | Shl
            | Shr
            | Rotl
            | Clz
            | Cmp
            | Select
            | Conv
            | Bitcast
            | PtrAdd
            | Copysign
            | Scalb
            | Sqrt
    )
}

// TRLC-LINKS: REQ-TC-204
/// Converts a constant `Imm::Int` bit pattern to a [`Val`] of type `t`.
fn to_val(n: i64, t: Type) -> Val {
    match t {
        Type::I64 | Type::U64 | Type::F64 => Val::D(n as u64),
        Type::F40 | Type::N40 => Val::D(n as u64 & 0xFF_FFFF_FFFF),
        Type::I1 => Val::W(n as u32 & 1),
        _ => Val::W(n as u32),
    }
}

// TRLC-LINKS: REQ-TC-204
/// `cbr` on a constant becomes `br`; `switch` on a constant picks its target.
pub fn fold_branches(f: &mut Function) {
    let consts = int_consts(f);
    for b in &mut f.blocks {
        if let Some(t) = folded_term(&b.term, &consts) {
            // A folded `cbr` loses its probability (crate::facts).
            b.term = t;
            b.prob = None;
        }
    }
}

// TRLC-LINKS: REQ-TC-204
/// Computes the folded unconditional branch for `term` when its selector is constant.
fn folded_term(term: &Term, consts: &BTreeMap<Value, i64>) -> Option<Term> {
    match term {
        Term::CondBr(c, x, y) => consts
            .get(c)
            .map(|n| Term::Br(if n & 1 == 1 { x.clone() } else { y.clone() })),
        Term::Switch(v, d, cs) => consts.get(v).map(|n| {
            let k = *n as u32;
            let tgt = cs
                .iter()
                .find(|(c, _)| *c as u32 == k)
                .map_or_else(|| d.clone(), |c| c.1.clone());
            Term::Br(tgt)
        }),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-204
/// Removes pure instructions whose results are unused.
pub fn dce(f: &mut Function) {
    while dce_step(f) {}
}

// TRLC-LINKS: REQ-TC-204
/// Runs one pass of dead-code elimination, returning whether any instruction was removed.
fn dce_step(f: &mut Function) -> bool {
    let used = collect_used(f);
    let mut removed = false;
    for b in &mut f.blocks {
        let before = b.insts.len();
        b.insts.retain(|i| !is_dead_pure(i, &used));
        removed |= b.insts.len() != before;
    }
    removed
}

// TRLC-LINKS: REQ-TC-204
/// Collects every SSA value referenced by an instruction or terminator in `f`.
fn collect_used(f: &Function) -> BTreeSet<Value> {
    let mut used = BTreeSet::new();
    for b in &f.blocks {
        used.extend(b.insts.iter().flat_map(|i| i.args.iter().copied()));
        used.extend(b.term.uses());
    }
    used
}

// TRLC-LINKS: REQ-TC-204
/// Returns whether `i` is pure and defines a result absent from `used`.
fn is_dead_pure(i: &Inst, used: &BTreeSet<Value>) -> bool {
    let pure = !(i.op.has_side_effects() || i.op == Opcode::Load && i.flags.vol);
    pure && i.result.is_some_and(|r| !used.contains(&r))
}

// TRLC-LINKS: REQ-TC-204
/// Deletes blocks unreachable from the entry and renumbers the rest.
pub fn remove_unreachable(f: &mut Function) {
    let rpo = f.rpo();
    if rpo.len() == f.blocks.len() {
        return;
    }
    let mut keep: Vec<u32> = rpo.iter().map(|b| b.0).collect();
    keep.sort();
    let remap: BTreeMap<u32, u32> = keep
        .iter()
        .enumerate()
        .map(|(k, b)| (*b, k as u32))
        .collect();
    let old = std::mem::take(&mut f.blocks);
    for (bi, mut b) in old.into_iter().enumerate() {
        if !remap.contains_key(&(bi as u32)) {
            continue;
        }
        for t in b.term.targets_mut() {
            t.block = Block(remap[&t.block.0]);
        }
        f.blocks.push(b);
    }
}

/// Mutable predecessor and parameter-forwarding state for [`merge_blocks`].
struct MergeState {
    preds: Vec<Vec<Block>>,
    params: BTreeMap<Value, Value>,
}

// TRLC-LINKS: REQ-TC-053
/// Straight-line chains of blocks become one block: a block entered only by an
/// unconditional branch from one other block is appended to that block (its parameters
/// replaced by the branch's arguments). Inlining and if-conversion leave such chains
/// (`br bb7` / `bb7: br bb13`), and the loop passes count a loop body's blocks (a
/// versioned or promoted loop must have one exit, from its header). Blocks that carry a
/// `#pragma loop_count` stay apart. Returns whether it changed anything.
pub fn merge_blocks(f: &mut Function) -> bool {
    let mut st = MergeState {
        preds: f.preds(),
        params: BTreeMap::new(),
    };
    let mut any = false;
    for a in 0..f.blocks.len() {
        while let Some(b) = sole_successor(f, &st.preds, a) {
            append_block(f, (a, b), &mut st);
            any = true;
        }
    }
    if any {
        apply_subst(f, &st.params);
        remove_unreachable(f);
    }
    any
}

// TRLC-LINKS: REQ-TC-053
/// The block `a` ends in an unconditional branch to, when `a` is its only predecessor and
/// it is neither the entry, `a` itself nor a block with a `#pragma loop_count`.
fn sole_successor(f: &Function, preds: &[Vec<Block>], a: usize) -> Option<usize> {
    let Term::Br(t) = &f.blocks[a].term else {
        return None;
    };
    let b = t.block.0 as usize;
    if b == 0 || b == a {
        return None;
    }
    (preds[b].len() == 1 && f.blocks[b].loop_count.is_none()).then_some(b)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-160
/// Appends block `b` to block `a` (which branches to it): `b`'s parameters map to the
/// branch's arguments in `st.params`, `b` is left empty and unreachable, and `st.preds`
/// follows; `b`'s guard mark goes to an unmarked `a`.
fn append_block(f: &mut Function, (a, b): (usize, usize), st: &mut MergeState) {
    let empty = BlockData {
        params: Vec::new(),
        insts: Vec::new(),
        term: Term::Open,
        loop_count: None,
        prob: None,
        wcet_guard: None,
        private: Vec::new(),
    };
    let blk = std::mem::replace(&mut f.blocks[b], empty);
    if let Term::Br(t) = &f.blocks[a].term {
        st.params
            .extend(blk.params.iter().copied().zip(t.args.iter().copied()));
    }
    redirect_preds(&mut st.preds, &blk.term, (a, b));
    st.preds[b].clear();
    f.blocks[a].insts.extend(blk.insts);
    f.blocks[a].term = blk.term;
    // `a` ended in a `br`: the probability of `b`'s `cbr` goes with it.
    f.blocks[a].prob = blk.prob;
    // A guard's test or fallback merged into an unmarked block keeps its mark (the entry
    // and a jam's first test become one block; crate::guard::fallback_kind wants every
    // edge into the fallback to leave a test block).
    if f.blocks[a].wcet_guard.is_none() {
        f.blocks[a].wcet_guard = blk.wcet_guard;
    }
}

// TRLC-LINKS: REQ-TC-053
/// Replaces `b` with `a` in the predecessor lists of all successors of `term`.
fn redirect_preds(preds: &mut [Vec<Block>], term: &Term, (a, b): (usize, usize)) {
    for s in term.targets() {
        for q in preds[s.block.0 as usize]
            .iter_mut()
            .filter(|q| q.0 as usize == b)
        {
            *q = Block(a as u32);
        }
    }
}

// TRLC-LINKS: REQ-TC-204
/// Removes block parameters whose values are never used except to be passed on to other
/// dead parameters (typically left by mem2reg for variables local to a loop body).
pub fn remove_dead_params(f: &mut Function) {
    let mut live = seed_live_values(f);
    while propagate_live_step(f, &mut live) {}
    let dead = collect_dead_params(f, &live);
    if dead.iter().all(|d| d.is_empty()) {
        return;
    }
    strip_dead_args(f, &dead);
    strip_dead_block_params(f, &dead);
}

// TRLC-LINKS: REQ-TC-204
/// Collects values directly used by instructions or terminator conditions/returns.
fn seed_live_values(f: &Function) -> BTreeSet<Value> {
    let mut live = BTreeSet::new();
    for b in &f.blocks {
        live.extend(b.insts.iter().flat_map(|i| i.args.iter().copied()));
        match &b.term {
            Term::CondBr(c, ..) | Term::Switch(c, ..) => {
                live.insert(*c);
            }
            Term::Ret(Some(r)) => {
                live.insert(*r);
            }
            _ => {}
        }
    }
    live
}

// TRLC-LINKS: REQ-TC-204
/// Marks branch arguments feeding live block parameters as live; returns whether any grew.
fn propagate_live_step(f: &Function, live: &mut BTreeSet<Value>) -> bool {
    let mut changed = false;
    for t in f.blocks.iter().flat_map(|b| b.term.targets()) {
        let params = &f.blocks[t.block.0 as usize].params;
        let fresh: Vec<Value> = params
            .iter()
            .zip(&t.args)
            .filter(|(p, _)| live.contains(p))
            .map(|(_, &a)| a)
            .collect();
        for a in fresh {
            changed |= live.insert(a);
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-204
/// Lists dead parameter indices per non-entry block.
fn collect_dead_params(f: &Function, live: &BTreeSet<Value>) -> Vec<Vec<usize>> {
    let mut dead = vec![Vec::new(); f.blocks.len()];
    for (bi, b) in f.blocks.iter().enumerate().skip(1) {
        dead[bi] = b
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| !live.contains(p))
            .map(|(k, _)| k)
            .collect();
    }
    dead
}

// TRLC-LINKS: REQ-TC-204
/// Drops arguments corresponding to dead parameters from every branch target in `f`.
fn strip_dead_args(f: &mut Function, dead: &[Vec<usize>]) {
    for t in f.blocks.iter_mut().flat_map(|b| b.term.targets_mut()) {
        let d = &dead[t.block.0 as usize];
        if !d.is_empty() {
            t.args = keep_indices(&t.args, d);
        }
    }
}

// TRLC-LINKS: REQ-TC-204
/// Drops dead parameters from each block's parameter list.
fn strip_dead_block_params(f: &mut Function, dead: &[Vec<usize>]) {
    for (bi, b) in f.blocks.iter_mut().enumerate() {
        let d = &dead[bi];
        if !d.is_empty() {
            b.params = keep_indices(&b.params, d);
        }
    }
}

// TRLC-LINKS: REQ-TC-204
/// Returns elements of `vals` whose indices are not in `drop`.
fn keep_indices(vals: &[Value], drop: &[usize]) -> Vec<Value> {
    vals.iter()
        .enumerate()
        .filter(|(k, _)| !drop.contains(k))
        .map(|(_, v)| *v)
        .collect()
}

#[cfg(test)]
#[path = "cleanup_tests.rs"]
mod tests;

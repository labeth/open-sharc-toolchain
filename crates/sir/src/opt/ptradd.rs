// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Canonicalisation of `ptradd` chains and deduplication of equal dominating `ptradd`s (docs/architecture.md).

use super::util::{apply_subst, int_consts, mk};
use crate::ir::*;
use crate::verify::idoms;
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-053
/// Canonical addresses: a chain of constant offsets `ptradd (ptradd p, c1), c2` becomes
/// `ptradd p, c1 + c2` (both add modulo 2^32, as `ptradd` does), and equal `ptradd`s (same
/// base, same offset value or constant) become the first one when it dominates the other.
/// A struct field array `d->a[k]` (`ptradd (ptradd d, off(a)), k`) then has the struct
/// pointer as its root, as `d->x` has, so versioning and promotion see every word of the
/// struct at a constant offset of one pointer.
pub(super) fn canon_ptradds(f: &mut Function) {
    fold_ptradd_chains(f);
    merge_equal_ptradds(f);
}

// TRLC-LINKS: REQ-TC-053
/// Root, total constant offset (modulo 2^32) and length of the chain of constant `ptradd`s
/// ending in `v` (`base`: ptradd result -> (base, offset)).
fn ptradd_chain(
    base: &BTreeMap<Value, (Value, Value)>,
    consts: &BTreeMap<Value, i64>,
    mut v: Value,
) -> (Value, u32, usize) {
    let (mut off, mut n) = (0u32, 0usize);
    while let Some(c) = base.get(&v).and_then(|(_, c)| consts.get(c)) {
        off = off.wrapping_add(*c as u32);
        n += 1;
        v = base[&v].0;
    }
    (v, off, n)
}

// TRLC-LINKS: REQ-TC-053
/// The constant `n` of type `t` in the entry block: an existing one, or a new one put at the
/// start of the entry block.
fn entry_const(f: &mut Function, t: Type, n: i64) -> Value {
    let found = f.blocks[0]
        .insts
        .iter()
        .find_map(|i| match (i.op, i.result, i.ty, &i.imm) {
            (Opcode::Const, Some(r), Some(it), Imm::Int(k)) if it == t && *k == n => Some(r),
            _ => None,
        });
    found.unwrap_or_else(|| {
        let (c, inst) = mk(f, (t, Opcode::Const, Imm::Int(n)), vec![]);
        f.blocks[0].insts.insert(0, inst);
        c
    })
}

// TRLC-LINKS: REQ-TC-053
/// `ptradd (ptradd p, c1), c2` -> `ptradd p, c1 + c2`, for chains of any length.
fn fold_ptradd_chains(f: &mut Function) {
    let consts = int_consts(f);
    let base: BTreeMap<Value, (Value, Value)> = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == Opcode::PtrAdd)
        .filter_map(|i| Some((i.result?, (i.args[0], i.args[1]))))
        .collect();
    let rewrite = build_chain_rewrites(f, &base, &consts);
    for i in f.blocks.iter_mut().flat_map(|b| b.insts.iter_mut()) {
        if let Some(a) = i.result.and_then(|r| rewrite.get(&r)) {
            i.args = a.to_vec();
        }
    }
}

// TRLC-LINKS: REQ-TC-053
/// Computes collapsed `[root, offset_const]` arguments for every `ptradd` chain of length >= 2.
fn build_chain_rewrites(
    f: &mut Function,
    base: &BTreeMap<Value, (Value, Value)>,
    consts: &BTreeMap<Value, i64>,
) -> BTreeMap<Value, [Value; 2]> {
    let mut rewrite = BTreeMap::new();
    for (&r, &(_, c)) in base {
        let (root, off, n) = ptradd_chain(base, consts, r);
        if n < 2 {
            continue;
        }
        let t = f.ty(c);
        let off = if t.is_signed() {
            off as i32 as i64
        } else {
            off as i64
        };
        rewrite.insert(r, [root, entry_const(f, t, off)]);
    }
    rewrite
}

type PtrAddGroups = BTreeMap<(Value, Result<u32, Value>), Vec<(usize, Value)>>;

// TRLC-LINKS: REQ-TC-053
/// Groups non-carried `ptradd` definitions by `(base, const_offset_or_value)` in program order.
fn group_ptradds(f: &Function, consts: &BTreeMap<Value, i64>) -> PtrAddGroups {
    let carried: BTreeSet<Value> = f.blocks[1..]
        .iter()
        .flat_map(|b| b.params.iter().copied())
        .collect();
    let mut seen: PtrAddGroups = BTreeMap::new();
    for (b, blk) in f.blocks.iter().enumerate() {
        for i in blk
            .insts
            .iter()
            .filter(|i| i.op == Opcode::PtrAdd && !carried.contains(&i.args[0]))
        {
            let off = consts.get(&i.args[1]).map(|n| *n as u32).ok_or(i.args[1]);
            seen.entry((i.args[0], off))
                .or_default()
                .extend(i.result.map(|r| (b, r)));
        }
    }
    seen.retain(|_, v| v.len() > 1);
    seen
}

// TRLC-LINKS: REQ-TC-053
/// Maps each duplicate `ptradd` in `defs` to the earliest dominating surviving definition.
fn record_ptradd_merges(
    defs: &[(usize, Value)],
    idom: &[Option<Block>],
    map: &mut BTreeMap<Value, Value>,
) {
    for (k, &(b, r)) in defs.iter().enumerate() {
        let first = defs[..k]
            .iter()
            .find(|&&(a, v)| !map.contains_key(&v) && same_or_dominates(idom, a, b));
        if let Some(&(_, v)) = first {
            map.insert(r, v);
        }
    }
}

// TRLC-LINKS: REQ-TC-053
/// Returns whether block `a` is `b` itself or dominates `b`.
fn same_or_dominates(idom: &[Option<Block>], a: usize, b: usize) -> bool {
    a == b || crate::verify::dominates(idom, Block(a as u32), Block(b as u32))
}

// TRLC-LINKS: REQ-TC-053
/// Equal `ptradd`s, offsets compared by constant value modulo 2^32 (inlining and lowering
/// give each copy its own `const`), become the first one that dominates them. Not those of
/// induction pointers (parameters of a block other than the entry): the step `p + c` of a
/// latch stays apart from a body access `p[c]`, so the backend keeps the access with
/// post-modify addressing.
fn merge_equal_ptradds(f: &mut Function) {
    let consts = int_consts(f);
    let seen = group_ptradds(f, &consts);
    if seen.is_empty() {
        return;
    }
    let idom = idoms(f);
    let mut map: BTreeMap<Value, Value> = BTreeMap::new();
    for defs in seen.values() {
        record_ptradd_merges(defs, &idom, &mut map);
    }
    apply_subst(f, &map);
    for blk in &mut f.blocks {
        blk.insts
            .retain(|i| !i.result.is_some_and(|r| map.contains_key(&r)));
    }
}

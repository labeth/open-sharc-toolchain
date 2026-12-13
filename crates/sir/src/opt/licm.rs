// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Loop-invariant code motion of pure scalar arithmetic (`licm`, docs/architecture.md).

use super::util::{collect_natural_body, loop_latches};
use crate::ir::*;
use crate::verify::idoms;
use std::collections::BTreeSet;

// TRLC-LINKS: REQ-TC-204
/// Loop-invariant code motion of pure arithmetic: an instruction in a loop whose operands
/// are all defined outside the loop moves to the end of the loop's single entry block
/// (which must end in a plain branch to the header).
pub fn licm(f: &mut Function) {
    while licm_step(f) {}
}

// TRLC-LINKS: REQ-TC-204
/// Performs one full LICM sweep across all loops in `f`, returning whether any instruction moved.
fn licm_step(f: &mut Function) -> bool {
    let mut moved = false;
    let idom = idoms(f);
    let preds = f.preds();
    for h in 1..f.blocks.len() {
        let Some((e, body)) = find_licm_loop(f, (&idom, &preds), h) else {
            continue;
        };
        moved |= hoist_loop_body(f, e, &body);
    }
    moved
}

// TRLC-LINKS: REQ-TC-204
/// Recognises a loop at header `h` with a single entry block ending in a plain `br h(...)`.
fn find_licm_loop(
    f: &Function,
    (idom, preds): (&[Option<Block>], &[Vec<Block>]),
    h: usize,
) -> Option<(usize, BTreeSet<usize>)> {
    let latches = loop_latches(idom, preds, h);
    let entries: Vec<usize> = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|p| !latches.contains(p))
        .collect();
    if latches.is_empty() || entries.len() != 1 {
        return None;
    }
    let e = entries[0];
    let ok = matches!(&f.blocks[e].term, Term::Br(t) if t.block.0 as usize == h);
    ok.then(|| (e, collect_natural_body(preds, h, &latches)))
}

// TRLC-LINKS: REQ-TC-204
/// Hoists loop-invariant pure instructions from `body` into entry block `e`.
fn hoist_loop_body(f: &mut Function, e: usize, body: &BTreeSet<usize>) -> bool {
    let mut defined = collect_defined(f, body);
    let mut blocks: Vec<usize> = body.iter().copied().collect();
    blocks.sort();
    let mut moved = false;
    for b in blocks {
        moved |= hoist_from_block(f, (b, e), &mut defined);
    }
    moved
}

// TRLC-LINKS: REQ-TC-204
/// Collects every SSA value defined by a parameter or instruction inside `body`.
fn collect_defined(f: &Function, body: &BTreeSet<usize>) -> BTreeSet<Value> {
    let mut defined = BTreeSet::new();
    for &b in body {
        defined.extend(f.blocks[b].params.iter().copied());
        defined.extend(f.blocks[b].insts.iter().filter_map(|i| i.result));
    }
    defined
}

// TRLC-LINKS: REQ-TC-204
/// Moves all hoistable instructions out of block `b` into entry block `e`.
fn hoist_from_block(
    f: &mut Function,
    (b, e): (usize, usize),
    defined: &mut BTreeSet<Value>,
) -> bool {
    let mut moved = false;
    let mut k = 0;
    while k < f.blocks[b].insts.len() {
        let i = &f.blocks[b].insts[k];
        if is_licm_pure(i) && i.args.iter().all(|a| !defined.contains(a)) {
            let inst = f.blocks[b].insts.remove(k);
            defined.remove(&inst.result.unwrap());
            f.blocks[e].insts.push(inst);
            moved = true;
        } else {
            k += 1;
        }
    }
    moved
}

// TRLC-LINKS: REQ-TC-204
/// Returns whether `i` is a pure scalar instruction eligible for LICM.
fn is_licm_pure(i: &Inst) -> bool {
    is_licm_op(i.op) && i.result.is_some() && !matches!(i.ty, Some(Type::Acc) | Some(Type::Circ(_)))
}

// TRLC-LINKS: REQ-TC-204
/// Returns whether opcode `op` is pure and safe to hoist out of a loop.
fn is_licm_op(op: Opcode) -> bool {
    use Opcode::*;
    matches!(
        op,
        Add | Sub
            | Mul
            | And
            | Or
            | Xor
            | Not
            | Neg
            | Shl
            | Shr
            | Min
            | Max
            | Conv
            | Bitcast
            | PtrAdd
            | Addr
            | Cmp
            | Select
            | Abs
    )
}

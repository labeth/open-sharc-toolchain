// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Demoting cross-block interfering carried homes (`crate::latch`, docs/faust.md).
//!
//! When loop promotion keeps a recursion `(p, x)` in a header parameter `p` of a
//! high-pressure innermost loop and `p` is still read in a later body block after `x` is
//! defined, `p` and `x` interfere through the body and the register allocator emits two
//! stack slots plus a stack-to-stack latch copy on every iteration. When the home's word
//! offset fits a 6-bit signed `DM(imm6, Ix)` offset (so its load and store pack with compute
//! instructions), demoting `p` back to its memory home `H` removes both the latch copy and
//! `x`'s spill slot. `SIR_NO_LATCH_INTERF=1` turns this off.

use super::{accesses, load_inst, store_inst, Acc};
use crate::demote::{subst_value, Pressure};
use crate::ir::*;
use crate::loopcopy::{defined_in, innermost_loops, Loop};
use crate::opt::{AddrFacts, Assumed, Root};
use crate::verify::{dominates, idoms};
use std::collections::BTreeSet;

/// Minimum peak R-register pressure of a loop body before demoting interfering carried homes.
const INTERF_BUDGET: usize = 16;
/// Range of signed 6-bit immediate offsets (`DM(imm6, Ix)`) that pack into compute slots.
const IMM6_MIN: i64 = -32;
const IMM6_MAX: i64 = 31;

/// Per-loop analysis context shared while scanning carried parameters.
struct LoopCx<'a> {
    l: &'a Loop,
    latch: usize,
    facts: &'a AddrFacts,
    acc: &'a [Acc],
    idom: &'a [Option<Block>],
    defined: &'a BTreeSet<Value>,
}

/// One interfering carried parameter to demote to its memory home.
struct Cand {
    j: usize,
    p: Value,
    x: Value,
    addr: Value,
    db: usize,
    dk: usize,
}

// TRLC-LINKS: REQ-TC-581
fn off_interf() -> bool {
    std::env::var_os("SIR_NO_LATCH_INTERF").is_some_and(|v| v == "1")
}

// TRLC-LINKS: REQ-TC-581
/// Demotes cross-block interfering carried homes of high-pressure innermost loops; returns
/// whether anything changed.
pub(super) fn demote_interfering(f: &mut Function) -> bool {
    if off_interf() {
        return false;
    }
    let mut any = false;
    for l in innermost_loops(f) {
        any |= demote_loop(f, &l);
    }
    any
}

// TRLC-LINKS: REQ-TC-581
/// Demotes all qualifying interfering carried homes of loop `l`.
fn demote_loop(f: &mut Function, l: &Loop) -> bool {
    let Some(latch) = eligible_loop(f, l) else {
        return false;
    };
    let mut any = false;
    let limit = f.blocks[l.header].params.len();
    for _ in 0..limit {
        let Some(c) = next_cand(f, l, latch) else {
            break;
        };
        apply_cand(f, (l, latch), &c);
        any = true;
    }
    any
}

// TRLC-LINKS: REQ-TC-581
/// Returns the single latch block if `l` exits only from its header to a single-predecessor
/// exit block and its body R-register pressure exceeds [`INTERF_BUDGET`].
fn eligible_loop(f: &Function, l: &Loop) -> Option<usize> {
    if l.exit.0 != l.header {
        return None;
    }
    let preds = f.preds();
    if preds[l.exit.1] != [Block(l.header as u32)] {
        return None;
    }
    let latches: Vec<usize> = preds[l.header]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|p| l.body.contains(p))
        .collect();
    let [latch] = latches[..] else { return None };
    let ok = matches!(f.blocks[latch].term, Term::Br(_))
        && Pressure::of(f, &l.body, INTERF_BUDGET).max > INTERF_BUDGET;
    ok.then_some(latch)
}

// TRLC-LINKS: REQ-TC-581
/// Finds the first qualifying interfering carried home in loop `l`.
fn next_cand(f: &Function, l: &Loop, latch: usize) -> Option<Cand> {
    let facts = AddrFacts::new(f);
    let acc = accesses(f, l, &facts)?;
    let idom = idoms(f);
    let defined = defined_in(f, &l.body);
    let Term::Br(pre_t) = &f.blocks[l.pre].term else {
        return None;
    };
    let Term::Br(latch_t) = &f.blocks[latch].term else {
        return None;
    };
    let cx = LoopCx {
        l,
        latch,
        facts: &facts,
        acc: &acc,
        idom: &idom,
        defined: &defined,
    };
    let n = f.blocks[l.header].params.len();
    (0..n).find_map(|j| check_param(f, &cx, (j, pre_t.args[j], latch_t.args[j], &latch_t.args)))
}

// TRLC-LINKS: REQ-TC-581
fn check_param(
    f: &Function,
    cx: &LoopCx<'_>,
    (j, pre_arg, x, latch_args): (usize, Value, Value, &[Value]),
) -> Option<Cand> {
    let p = f.blocks[cx.l.header].params[j];
    if x == p || latch_args.iter().filter(|a| **a == x).count() != 1 {
        return None;
    }
    let addr = preheader_home(f, (cx.l, cx.facts, cx.defined), pre_arg)?;
    if !packable_home(cx.facts, addr)
        || !home_untouched(f, (cx.l, cx.facts, cx.acc), (addr, f.ty(p)))
    {
        return None;
    }
    let (db, dk) = interfering_def(f, (cx.l, cx.latch, cx.idom), (p, x))?;
    Some(Cand {
        j,
        p,
        x,
        addr,
        db,
        dk,
    })
}

// TRLC-LINKS: REQ-TC-581
/// Whether `addr` has a word offset fitting `DM(imm6, Ix)` (packs into compute slots).
fn packable_home(facts: &AddrFacts, addr: Value) -> bool {
    let (_, off) = facts.key_of(addr);
    (IMM6_MIN..=IMM6_MAX).contains(&off)
}

// TRLC-LINKS: REQ-TC-581
/// Whether `t` is a one-word R-class scalar other than `f40`.
fn plain_r(t: Type) -> bool {
    matches!(
        t,
        Type::I32 | Type::U32 | Type::Q31 | Type::UQ32 | Type::F32
    )
}

// TRLC-LINKS: REQ-TC-581
/// The invariant home address of preheader load `v`, if nothing later in the preheader may
/// overwrite it.
fn preheader_home(
    f: &Function,
    (l, facts, defined): (&Loop, &AddrFacts, &BTreeSet<Value>),
    v: Value,
) -> Option<Value> {
    let pre = &f.blocks[l.pre].insts;
    let k = pre.iter().position(|i| i.result == Some(v))?;
    let ld = &pre[k];
    if ld.op != Opcode::Load || ld.flags.vol || !plain_r(f.ty(v)) {
        return None;
    }
    let addr = ld.args[0];
    let ok = !defined.contains(&addr)
        && preheader_unwritten((f, facts, l.header), &pre[k + 1..], (addr, f.ty(v)));
    ok.then_some(addr)
}

// TRLC-LINKS: REQ-TC-581
fn preheader_unwritten(
    (f, facts, h): (&Function, &AddrFacts, usize),
    later: &[Inst],
    (addr, ty): (Value, Type),
) -> bool {
    let none = Assumed::new();
    later.iter().all(|i| match i.op {
        Opcode::Store => {
            !i.flags.vol && facts.disjoint((&none, h), (addr, ty), (i.args[0], f.ty(i.args[1])))
        }
        Opcode::Call => i.flags.nomem,
        o => !o.has_side_effects(),
    })
}

// TRLC-LINKS: REQ-TC-581
/// Whether no memory access of the loop body may touch `(addr, ty)`.
fn home_untouched(
    f: &Function,
    (l, facts, acc): (&Loop, &AddrFacts, &[Acc]),
    (addr, ty): (Value, Type),
) -> bool {
    let key = facts.key_of(addr);
    let priv_ok = matches!(&key.0, Root::Val(r) if f.blocks[l.header]
        .private
        .iter()
        .any(|w| w.loads && w.root == *r && w.off == key.1))
        && acc.iter().all(|a| a.key != key);
    if priv_ok {
        return true;
    }
    let none = Assumed::new();
    acc.iter()
        .all(|a| facts.disjoint((&none, l.header), (addr, ty), (a.addr, a.ty)))
}

// TRLC-LINKS: REQ-TC-581
/// Returns `(db, dk)` for `x`'s definition if `p` and `x` interfere across body blocks and
/// the demotion preconditions hold.
fn interfering_def(
    f: &Function,
    (l, latch, idom): (&Loop, usize, &[Option<Block>]),
    (p, x): (Value, Value),
) -> Option<(usize, usize)> {
    let (db, dk) = find_body_def(f, l, x)?;
    if db == l.header || !dominates(idom, Block(db as u32), Block(latch as u32)) {
        return None;
    }
    if used_outside(f, l, x)
        || block_uses(&f.blocks[l.header], p)
        || pinned_use(f, (l, latch), (p, x))
    {
        return None;
    }
    p_cross_dominated(f, (l, idom), (db, p)).then_some((db, dk))
}

// TRLC-LINKS: REQ-TC-581
fn find_body_def(f: &Function, l: &Loop, x: Value) -> Option<(usize, usize)> {
    l.body.iter().find_map(|b| {
        let k = f.blocks[*b]
            .insts
            .iter()
            .position(|i| i.result == Some(x))?;
        Some((*b, k))
    })
}

// TRLC-LINKS: REQ-TC-581
fn p_cross_dominated(
    f: &Function,
    (l, idom): (&Loop, &[Option<Block>]),
    (db, p): (usize, Value),
) -> bool {
    let p_blocks: Vec<usize> = l
        .body
        .iter()
        .copied()
        .filter(|b| block_uses(&f.blocks[*b], p))
        .collect();
    let dominated = p_blocks
        .iter()
        .all(|b| *b == db || dominates(idom, Block(db as u32), Block(*b as u32)));
    dominated && p_blocks.iter().any(|b| *b != db)
}

// TRLC-LINKS: REQ-TC-581
fn block_uses(blk: &BlockData, v: Value) -> bool {
    blk.insts.iter().any(|i| i.args.contains(&v)) || blk.term.uses().contains(&v)
}

// TRLC-LINKS: REQ-TC-581
fn used_outside(f: &Function, l: &Loop, v: Value) -> bool {
    f.blocks
        .iter()
        .enumerate()
        .filter(|(b, _)| !l.body.contains(b))
        .any(|(_, blk)| block_uses(blk, v))
}

// TRLC-LINKS: REQ-TC-581
/// Whether `p` or `x` feeds a circular-buffer op or a header/latch branch compare.
fn pinned_use(f: &Function, (l, latch): (&Loop, usize), (p, x): (Value, Value)) -> bool {
    let conds: Vec<Value> = [l.header, latch]
        .iter()
        .filter_map(|b| match &f.blocks[*b].term {
            Term::CondBr(c, ..) => Some(*c),
            _ => None,
        })
        .collect();
    l.body.iter().flat_map(|b| &f.blocks[*b].insts).any(|i| {
        let pin = matches!(i.op, Opcode::CircNew | Opcode::CircAdd | Opcode::CircPtr)
            || i.result.is_some_and(|r| conds.contains(&r));
        pin && (i.args.contains(&p) || i.args.contains(&x))
    })
}

// TRLC-LINKS: REQ-TC-581
/// Rewrites `c` to use its memory home `c.addr` inside `l` and reloads `p` at the exit block
/// if needed outside the loop.
fn apply_cand(f: &mut Function, (l, latch): (&Loop, usize), c: &Cand) {
    let ty = f.ty(c.p);
    reload_outside(f, l, (c.p, c.addr, ty));
    drop_header_param(f, (l, latch), c.j);
    let old = f.new_value(ty);
    let first_p = f.blocks[c.db]
        .insts
        .iter()
        .position(|i| i.args.contains(&c.p));
    let old_pos = first_p.map_or(c.dk, |k| k.min(c.dk));
    f.blocks[c.db]
        .insts
        .insert(old_pos, load_inst(old, ty, c.addr));
    f.blocks[c.db]
        .insts
        .insert(c.dk + 2, store_inst(c.addr, c.x));
    for &b in &l.body {
        subst_value(&mut f.blocks[b], c.p, old);
    }
    reload_other_blocks(f, l, (c.db, c.x, c.addr, ty));
}

// TRLC-LINKS: REQ-TC-581
fn reload_outside(f: &mut Function, l: &Loop, (p, addr, ty): (Value, Value, Type)) {
    if !used_outside(f, l, p) {
        return;
    }
    let pe = f.new_value(ty);
    for (b, blk) in f.blocks.iter_mut().enumerate() {
        if !l.body.contains(&b) {
            subst_value(blk, p, pe);
        }
    }
    f.blocks[l.exit.1].insts.insert(0, load_inst(pe, ty, addr));
}

// TRLC-LINKS: REQ-TC-581
fn reload_other_blocks(f: &mut Function, l: &Loop, (db, x, addr, ty): (usize, Value, Value, Type)) {
    let others: Vec<usize> = l
        .body
        .iter()
        .copied()
        .filter(|&b| b != db && block_uses(&f.blocks[b], x))
        .collect();
    for b in others {
        reload_in_block(f, b, (x, addr, ty));
    }
}

// TRLC-LINKS: REQ-TC-581
fn drop_header_param(f: &mut Function, (l, latch): (&Loop, usize), j: usize) {
    f.blocks[l.header].params.remove(j);
    for b in [l.pre, latch] {
        let targets = f.blocks[b].term.targets_mut();
        for t in targets
            .into_iter()
            .filter(|t| t.block.0 as usize == l.header)
        {
            t.args.remove(j);
        }
    }
}

// TRLC-LINKS: REQ-TC-581
fn reload_in_block(f: &mut Function, b: usize, (v, addr, ty): (Value, Value, Type)) {
    let at = f.blocks[b]
        .insts
        .iter()
        .position(|i| i.args.contains(&v))
        .unwrap_or(f.blocks[b].insts.len());
    let r = f.new_value(ty);
    subst_value(&mut f.blocks[b], v, r);
    f.blocks[b].insts.insert(at, load_inst(r, ty, addr));
}

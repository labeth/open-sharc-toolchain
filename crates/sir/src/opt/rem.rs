// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Wraparound remainder counters in counted loops (`rem_counters`, docs/architecture.md).

use super::util::{apply_subst, const_of, def_of, Emitter};
use crate::ir::*;
use crate::verify::idoms;
use std::collections::{BTreeMap, BTreeSet};

/// Single-latch natural loop eligible for remainder counter promotion.
struct RemLoop {
    h: usize,
    latch: usize,
    entries: Vec<usize>,
    body: BTreeSet<usize>,
}

/// Remainder instruction `(p + offset) % pp` matched inside a [`RemLoop`].
struct RemCand {
    b: usize,
    ii: usize,
    k: usize,
    pty: Type,
    la: Value,
    rm: Inst,
    offset: Option<Value>,
}

// TRLC-LINKS: REQ-TC-452
/// Wraparound counters: in a loop with a counter `i` stepped by +1 on its single back edge,
/// `(i + c) % P` (or `i % P`; `c`, `P` loop-invariant, 32-bit integers) becomes a loop
/// parameter `r`, computed once on entry and updated on the back edge by `t = r + 1;
/// r' = t == P ? 0 : t` when that is exact, else by the remainder itself:
///
/// ```text
///     v' = i' + c
///     cbr ok, fast(), slow()      ok = v' > 0 && P >= 0 (signed), v' != 0 (unsigned)
/// fast():  r' = select t == P, 0, t
/// slow():  r' = rem v', P
/// ```
///
/// With `v' > 0` (no wrap, `v = v' - 1 >= 0`) and `P > 0`, `v % P = r` lies in `[0, P)` and
/// `v' % P` is `t` or 0; with `P = 0`, `x % 0 = x` (arith::udiv, sdiv) and `t = v'`.
pub fn rem_counters(f: &mut Function) {
    let mut n = 0;
    while n < 16 && rem_counter_one(f) {
        n += 1;
    }
}

// TRLC-LINKS: REQ-TC-452
/// Rewrites one eligible remainder counter in `f`, returning whether any changed.
fn rem_counter_one(f: &mut Function) -> bool {
    let idom = idoms(f);
    let preds = f.preds();
    for h in 1..f.blocks.len() {
        let Some(lp) = find_rem_loop(f, (&idom, &preds), h) else {
            continue;
        };
        if let Some(cand) = find_rem_in_loop(f, &lp) {
            rewrite_rem_counter(f, &lp, &cand);
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-452
/// Recognises a single-latch loop at header `h` whose latch and entries branch directly to `h`.
fn find_rem_loop(
    f: &Function,
    (idom, preds): (&[Option<Block>], &[Vec<Block>]),
    h: usize,
) -> Option<RemLoop> {
    let latches: Vec<usize> = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|p| crate::verify::dominates(idom, Block(h as u32), Block(*p as u32)))
        .collect();
    if latches.len() != 1 {
        return None;
    }
    let latch = latches[0];
    let entries: Vec<usize> = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|p| *p != latch)
        .collect();
    if entries.is_empty() || !br_to_header(f, latch, h) {
        return None;
    }
    if !entries.iter().all(|&e| br_to_header(f, e, h)) {
        return None;
    }
    let body = collect_loop_body(preds, h, latch);
    Some(RemLoop {
        h,
        latch,
        entries,
        body,
    })
}

// TRLC-LINKS: REQ-TC-452
/// Returns whether block `b` ends in an unconditional branch to header `h`.
fn br_to_header(f: &Function, b: usize, h: usize) -> bool {
    matches!(&f.blocks[b].term, Term::Br(t) if t.block.0 as usize == h)
}

// TRLC-LINKS: REQ-TC-452
/// Walks predecessors backward from `latch` to `h` to collect the natural loop body.
fn collect_loop_body(preds: &[Vec<Block>], h: usize, latch: usize) -> BTreeSet<usize> {
    let mut body: BTreeSet<usize> = [latch, h].into_iter().collect();
    let mut work = vec![latch];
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

// TRLC-LINKS: REQ-TC-452
/// Returns whether SSA value `v` is defined inside `body`.
fn defined_inside(f: &Function, body: &BTreeSet<usize>, v: Value) -> bool {
    body.iter().any(|b| {
        let blk = &f.blocks[*b];
        blk.params.contains(&v) || blk.insts.iter().any(|i| i.result == Some(v))
    })
}

// TRLC-LINKS: REQ-TC-452
/// Returns whether `la` is a non-saturating `p + 1` (in either operand order).
fn is_step_one(f: &Function, p: Value, la: Value) -> bool {
    let Some((b, idx)) = def_of(f, la) else {
        return false;
    };
    let i = &f.blocks[b].insts[idx];
    if i.op != Opcode::Add || i.flags.sat {
        return false;
    }
    let other = if i.args[0] == p {
        i.args[1]
    } else if i.args[1] == p {
        i.args[0]
    } else {
        return false;
    };
    const_of(f, other).map(|c| c as i32) == Some(1)
}

// TRLC-LINKS: REQ-TC-452
/// Matches `x == p` (returns `Some(None)`) or `x == p + inv` (returns `Some(Some(inv))`).
fn rem_offset(
    f: &Function,
    body: &BTreeSet<usize>,
    (x, p): (Value, Value),
) -> Option<Option<Value>> {
    if x == p {
        return Some(None);
    }
    let (db, di) = def_of(f, x)?;
    let i = &f.blocks[db].insts[di];
    if i.op != Opcode::Add || i.flags.sat {
        return None;
    }
    let inv = if i.args[0] == p {
        i.args[1]
    } else if i.args[1] == p {
        i.args[0]
    } else {
        return None;
    };
    (!defined_inside(f, body, inv)).then_some(Some(inv))
}

// TRLC-LINKS: REQ-TC-452
/// Finds the first eligible remainder candidate across header parameters of `lp`.
fn find_rem_in_loop(f: &Function, lp: &RemLoop) -> Option<RemCand> {
    let mut blocks: Vec<usize> = lp.body.iter().copied().collect();
    blocks.sort();
    for (k, &p) in f.blocks[lp.h].params.iter().enumerate() {
        if let Some(cand) = find_rem_for_param(f, lp, (&blocks, k, p)) {
            return Some(cand);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-452
/// Searches `blocks` for a remainder keyed on header parameter `(k, p)`.
fn find_rem_for_param(
    f: &Function,
    lp: &RemLoop,
    (blocks, k, p): (&[usize], usize, Value),
) -> Option<RemCand> {
    let pty = f.ty(p);
    if !matches!(pty, Type::I32 | Type::U32) {
        return None;
    }
    let Term::Br(t) = &f.blocks[lp.latch].term else {
        unreachable!();
    };
    let la = t.args[k];
    if !is_step_one(f, p, la) {
        return None;
    }
    for &b in blocks {
        if let Some(cand) = find_rem_in_block(f, lp, (b, k, p, pty, la)) {
            return Some(cand);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-452
/// Scans block `b` for a matching `rem (p [+ c]), P` instruction.
fn find_rem_in_block(
    f: &Function,
    lp: &RemLoop,
    (b, k, p, pty, la): (usize, usize, Value, Type, Value),
) -> Option<RemCand> {
    for (ii, rm) in f.blocks[b].insts.iter().enumerate() {
        if rm.op != Opcode::Rem || rm.ty != Some(pty) {
            continue;
        }
        if defined_inside(f, &lp.body, rm.args[1]) {
            continue;
        }
        let Some(offset) = rem_offset(f, &lp.body, (rm.args[0], p)) else {
            continue;
        };
        return Some(RemCand {
            b,
            ii,
            k,
            pty,
            la,
            rm: rm.clone(),
            offset,
        });
    }
    None
}

// TRLC-LINKS: REQ-TC-452
/// Emits `(i + offset) % P` into a new instruction vector and returns `(insts, rem_value)`.
fn emit_entry_rem(f: &mut Function, cand: &RemCand, i: Value) -> (Vec<Inst>, Value) {
    let mut new = Vec::new();
    let v = match cand.offset {
        None => i,
        Some(c) => Emitter { f, out: &mut new }.push(Opcode::Add, cand.pty, vec![i, c]),
    };
    let r = f.new_value(cand.pty);
    new.push(Inst {
        result: Some(r),
        ty: Some(cand.pty),
        op: Opcode::Rem,
        flags: cand.rm.flags,
        imm: Imm::None,
        args: vec![v, cand.rm.args[1]],
    });
    (new, r)
}

// TRLC-LINKS: REQ-TC-452
/// Appends the initial remainder computation to every loop entry block.
fn rewrite_entries(f: &mut Function, lp: &RemLoop, cand: &RemCand) {
    for &e in &lp.entries {
        let Term::Br(t) = &f.blocks[e].term else {
            unreachable!();
        };
        let p0 = t.args[cand.k];
        let (new, r0) = emit_entry_rem(f, cand, p0);
        f.blocks[e].insts.extend(new);
        if let Term::Br(t) = &mut f.blocks[e].term {
            t.args.push(r0);
        }
    }
}

// TRLC-LINKS: REQ-TC-452
/// Emits the fast-path guard `ok` into `new` (hoisting `P >= 0` on single-entry signed loops).
fn emit_fast_guard(
    f: &mut Function,
    lp: &RemLoop,
    (cand, new, v, z): (&RemCand, &mut Vec<Inst>, Value, Value),
) -> Value {
    let pp = cand.rm.args[1];
    let mut em = Emitter { f, out: new };
    if cand.pty != Type::I32 {
        return em.push_imm((Opcode::Cmp, Type::I1), Imm::Cond(Cond::Ne), vec![v, z]);
    }
    let a = em.push_imm((Opcode::Cmp, Type::I1), Imm::Cond(Cond::Gt), vec![v, z]);
    let bq = em.f.new_value(Type::I1);
    let mut pre = Vec::new();
    let z0 = if lp.entries.len() == 1 {
        Emitter {
            f: em.f,
            out: &mut pre,
        }
        .konst(cand.pty, 0)
    } else {
        z
    };
    pre.push(Inst {
        result: Some(bq),
        ty: Some(Type::I1),
        op: Opcode::Cmp,
        flags: Flags::default(),
        imm: Imm::Cond(Cond::Ge),
        args: vec![pp, z0],
    });
    if lp.entries.len() == 1 {
        em.f.blocks[lp.entries[0]].insts.extend(pre);
    } else {
        em.out.extend(pre);
    }
    em.push(Opcode::And, Type::I1, vec![a, bq])
}

// TRLC-LINKS: REQ-TC-452
/// Populates the `fast` and `slow` back-edge blocks and wires `join` back to the header.
fn build_backedge_blocks(
    f: &mut Function,
    (fast, slow, join): (Block, Block, Block),
    (cand, r, v, rn, old): (&RemCand, Value, Value, Value, Term),
) {
    let pp = cand.rm.args[1];
    let mut fi = Vec::new();
    let rf = {
        let mut em = Emitter { f, out: &mut fi };
        let one = em.konst(cand.pty, 1);
        let t = em.push(Opcode::Add, cand.pty, vec![r, one]);
        let eq = em.push_imm((Opcode::Cmp, Type::I1), Imm::Cond(Cond::Eq), vec![t, pp]);
        let z2 = em.konst(cand.pty, 0);
        em.push(Opcode::Select, cand.pty, vec![eq, z2, t])
    };
    f.blocks[fast.0 as usize].insts = fi;
    f.blocks[fast.0 as usize].term = Term::Br(Target {
        block: join,
        args: vec![rf],
    });
    let rs = f.new_value(cand.pty);
    f.blocks[slow.0 as usize].insts = vec![Inst {
        result: Some(rs),
        ty: Some(cand.pty),
        op: Opcode::Rem,
        flags: cand.rm.flags,
        imm: Imm::None,
        args: vec![v, pp],
    }];
    f.blocks[slow.0 as usize].term = Term::Br(Target {
        block: join,
        args: vec![rs],
    });
    let Term::Br(mut back) = old else {
        unreachable!();
    };
    back.args.push(rn);
    f.blocks[join.0 as usize].term = Term::Br(back);
}

// TRLC-LINKS: REQ-TC-452
/// Rewrites `lp` to maintain `cand`'s remainder as a wraparound header parameter.
fn rewrite_rem_counter(f: &mut Function, lp: &RemLoop, cand: &RemCand) {
    let r = f.add_param(Block(lp.h as u32), cand.pty);
    rewrite_entries(f, lp, cand);
    let (fast, slow, join) = (f.add_block(), f.add_block(), f.add_block());
    let rn = f.add_param(join, cand.pty);
    let mut new = Vec::new();
    let v = match cand.offset {
        None => cand.la,
        Some(c) => Emitter { f, out: &mut new }.push(Opcode::Add, cand.pty, vec![cand.la, c]),
    };
    let z = Emitter { f, out: &mut new }.konst(cand.pty, 0);
    let ok = emit_fast_guard(f, lp, (cand, &mut new, v, z));
    f.blocks[lp.latch].insts.extend(new);
    let old = std::mem::replace(
        &mut f.blocks[lp.latch].term,
        Term::CondBr(
            ok,
            Target {
                block: fast,
                args: vec![],
            },
            Target {
                block: slow,
                args: vec![],
            },
        ),
    );
    build_backedge_blocks(f, (fast, slow, join), (cand, r, v, rn, old));
    let res = cand.rm.result.unwrap();
    f.blocks[cand.b].insts.remove(cand.ii);
    let map = BTreeMap::from([(res, r)]);
    apply_subst(f, &map);
}

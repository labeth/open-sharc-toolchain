// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Four-way unroll-and-jam selection for SHARC+ and counted hardware outer loops for
//! unroll-and-jammed nests ([`crate::jam`], docs/sharc-plus.md, PGR 3-40..3-42).
//!
//! On SHARC+ (`-mcpu=adsp-2156x`), floating-point multiply and add have two-cycle latency
//! (PRM table 4-36), so a single SIMD accumulator pair (two jammed outer iterations) is
//! recurrence-bound to II = 2 for two outputs. Jamming four outer iterations gives two
//! independent SIMD accumulator pairs sharing one broadcast stream and two DM streams,
//! hiding the latency without reassociating any sum (bit-exact at `-O2`).
//!
//! When an unguarded (or split, [`crate::jamsplit`]) jammed outer loop has a canonical
//! counted header `cmp.lt t, bound` with unit step, [`counted_outer`] separates the
//! full-group loop `for (j = 0; j < (bound - t0) >> shift; j++)` from the remaining tail
//! iterations so the backend lowers the jammed outer loop to a hardware `DO` loop.

use crate::interchange::Gen;
use crate::ir::*;
use crate::jamdep::Shift;
use crate::loopcopy;
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// Largest inner-loop body size (instructions) eligible for four-way unroll-and-jam.
const FOUR_BODY_MAX: usize = 16;
/// Largest number of non-control inner header parameters eligible for four-way jam.
const FOUR_PARAMS_MAX: usize = 6;

/// Description of an unguarded jammed outer loop to convert into a counted hardware loop.
pub(crate) struct CountedJam {
    pub h: usize,
    pub j: usize,
    pub jp: usize,
    pub postj: usize,
    pub pre: usize,
    pub post: usize,
    pub k: usize,
}

/// Outer-header facts needed to decide or build a counted jammed loop.
struct OuterHead {
    at: usize,
    tpos: usize,
    ty: Type,
    bound: Value,
    exit: usize,
    entry_args: Vec<Value>,
}

/// Values prepared in `prep` before entering the counted jammed loop `HJ`.
struct PrepVals {
    t0_u: Value,
    groups: Value,
}

// TRLC-LINKS: REQ-TC-561
/// Whether four-way unroll-and-jam is enabled and suitable for a nest on the current
/// target: SHARC+, speed mode, counted unit-step outer loop, read-only compact inner loop
/// carrying a floating-point reduction.
pub(crate) fn want_four(
    f: &Function,
    (h, h_then, ib): (usize, bool, &[usize]),
    (iparams, ctl, shift): (&[Value], &BTreeSet<usize>, &Shift),
) -> bool {
    if !sharc_plus_four_enabled(f) || !h_then {
        return false;
    }
    if unit_counted_outer(f, h, shift).is_none() {
        return false;
    }
    compact_float_reduction(f, ib, (iparams, ctl))
}

// TRLC-LINKS: REQ-TC-561
/// Four-way jam is active for SHARC+ speed compilations unless `SIR_JAM_4=0`.
fn sharc_plus_four_enabled(f: &Function) -> bool {
    let plus = crate::dpplus::model() == crate::dpplus::DoubleModel::SharcPlus;
    let off = std::env::var("SIR_JAM_4").is_ok_and(|v| v == "0");
    plus && !f.attrs.opt_size && !off
}

// TRLC-LINKS: REQ-TC-561
/// True when `ib` has no stores, at most [`FOUR_BODY_MAX`] instructions, at most
/// [`FOUR_PARAMS_MAX`] non-control inner parameters, and a float reduction on one of them.
fn compact_float_reduction(
    f: &Function,
    ib: &[usize],
    (iparams, ctl): (&[Value], &BTreeSet<usize>),
) -> bool {
    let own: BTreeSet<Value> = iparams
        .iter()
        .enumerate()
        .filter(|(k, _)| !ctl.contains(k))
        .map(|(_, v)| *v)
        .collect();
    if own.len() > FOUR_PARAMS_MAX {
        return false;
    }
    let insts: Vec<&Inst> = ib.iter().flat_map(|b| f.blocks[*b].insts.iter()).collect();
    if insts.len() > FOUR_BODY_MAX || insts.iter().any(|i| i.op == Opcode::Store) {
        return false;
    }
    insts.iter().any(|i| {
        let fadd = matches!(i.op, Opcode::Add | Opcode::Sub);
        let float_ty = matches!(i.ty, Some(Type::F32 | Type::F40));
        fadd && float_ty && i.args.iter().any(|a| own.contains(a))
    })
}

// TRLC-LINKS: REQ-TC-561, REQ-TC-562
/// Checks that `h` is a canonical `cmp.lt t, bound` outer header entered from one plain
/// preheader with `t` stepping by `+1` under `shift`.
fn unit_counted_outer(f: &Function, h: usize, shift: &Shift) -> Option<OuterHead> {
    let head = outer_head(f, h, None)?;
    let t = f.blocks[h].params[head.tpos];
    let (m, c) = shift.apply((BTreeMap::from([(t, 1u32)]), 0));
    (m == BTreeMap::from([(t, 1u32)]) && c == 1).then_some(head)
}

// TRLC-LINKS: REQ-TC-562
/// Extracts the counted-header shape of `h`: one preheader `at` branching to `h`, one
/// `cmp.lt t, bound` instruction (`i32`/`u32`), `bound` invariant outside `h`'s loop, and
/// `then_target` matching `want_then` when given.
fn outer_head(f: &Function, h: usize, want_then: Option<usize>) -> Option<OuterHead> {
    let idom = idoms(f);
    let (at, entry_args) = single_entry(f, &idom, h)?;
    let (tpos, ty, bound, exit) = counted_cmp(f, h, want_then)?;
    if defined_under(f, (&idom, h), bound) {
        return None;
    }
    Some(OuterHead {
        at,
        tpos,
        ty,
        bound,
        exit,
        entry_args,
    })
}

// TRLC-LINKS: REQ-TC-562
/// Single non-loop predecessor of `h` ending in `br h(entry_args)`.
fn single_entry(f: &Function, idom: &[Option<Block>], h: usize) -> Option<(usize, Vec<Value>)> {
    let preds = f.preds();
    let hb = Block(h as u32);
    let mut entries: Vec<usize> = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|p| !dominates(idom, hb, Block(*p as u32)))
        .collect();
    let at = entries.pop().filter(|_| entries.is_empty())?;
    match &f.blocks[at].term {
        Term::Br(et) if et.block == hb => Some((at, et.args.clone())),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-562
/// Checks that `h` holds only `c = cmp.lt t, bound; cbr c, then, exit` on an integer
/// parameter `t` and returns `(tpos, ty, bound, exit)`.
fn counted_cmp(
    f: &Function,
    h: usize,
    want_then: Option<usize>,
) -> Option<(usize, Type, Value, usize)> {
    let [ci] = f.blocks[h].insts.as_slice() else {
        return None;
    };
    let Term::CondBr(cond, tt, ef) = &f.blocks[h].term else {
        return None;
    };
    let plain = tt.args.is_empty() && ef.args.is_empty();
    let then_ok = want_then.is_none_or(|w| tt.block.0 as usize == w);
    let lt = ci.result == Some(*cond) && ci.op == Opcode::Cmp && ci.imm == Imm::Cond(Cond::Lt);
    if !(plain && then_ok && lt) {
        return None;
    }
    let (t, bound) = (ci.args[0], ci.args[1]);
    let ty = f.ty(t);
    let tpos = f.blocks[h].params.iter().position(|p| *p == t)?;
    matches!(ty, Type::I32 | Type::U32).then_some((tpos, ty, bound, ef.block.0 as usize))
}

// TRLC-LINKS: REQ-TC-562
/// True when `v` is defined in `h` or in a block dominated by `h`.
fn defined_under(f: &Function, (idom, h): (&[Option<Block>], usize), v: Value) -> bool {
    let hb = Block(h as u32);
    f.blocks.iter().enumerate().any(|(b, blk)| {
        let under = b == h || dominates(idom, hb, Block(b as u32));
        under && (blk.params.contains(&v) || blk.insts.iter().any(|i| i.result == Some(v)))
    })
}

// TRLC-LINKS: REQ-TC-562
/// Blocks reachable from `start` without passing through `stop`.
fn reachable_until(f: &Function, start: usize, stop: usize) -> BTreeSet<usize> {
    let mut seen = BTreeSet::new();
    let mut work = vec![start];
    while let Some(b) = work.pop() {
        if b == stop || !seen.insert(b) {
            continue;
        }
        for t in f.blocks[b].term.targets() {
            work.push(t.block.0 as usize);
        }
    }
    seen
}

// TRLC-LINKS: REQ-TC-562
/// Converts an unguarded `k`-way jammed outer loop (`k` is 2 or 4) into a counted hardware
/// `DO` outer loop `HJ(j, ...): cmp.lt j, (bound - t0) >> shift`, followed by the original
/// single-iteration tail `c.h`. Returns true if rewritten.
pub(crate) fn counted_outer(f: &mut Function, c: &CountedJam) -> bool {
    if f.attrs.opt_size || !matches!(c.k, 2 | 4) {
        return false;
    }
    let Some(head) = outer_head(f, c.h, Some(c.j)) else {
        return false;
    };
    let jam_blocks = reachable_until(f, c.jp, c.h);
    if !jam_blocks.contains(&c.postj) || jam_blocks.contains(&c.pre) {
        return false;
    }
    if !matches!(&f.blocks[c.postj].term, Term::Br(t) if t.block.0 as usize == c.h) {
        return false;
    }
    if !f.blocks[c.j].insts.iter().all(pure_inst) {
        return false;
    }
    rewrite_counted(f, (c, &head), &jam_blocks);
    true
}

// TRLC-LINKS: REQ-TC-562
fn pure_inst(i: &Inst) -> bool {
    let mem = matches!(i.op, Opcode::Load | Opcode::Stack) || i.flags.vol;
    !i.op.has_side_effects() && !mem
}

// TRLC-LINKS: REQ-TC-562
fn to(b: usize) -> Target {
    Target {
        block: Block(b as u32),
        args: vec![],
    }
}

// TRLC-LINKS: REQ-TC-562
/// Emits the counted outer loop `HJ` and wires `head.at` -> `prep` -> `HJ` -> tail `c.h`.
fn rewrite_counted(
    f: &mut Function,
    (c, head): (&CountedJam, &OuterHead),
    jam_blocks: &BTreeSet<usize>,
) {
    // Move lane-step computations out of `c.j` to the top of `c.jp` so `HJ -> c.jp` keeps
    // SSA dominance; unused compares in `c.j` vanish under DCE.
    let j_insts = std::mem::take(&mut f.blocks[c.j].insts);
    f.blocks[c.jp].insts.splice(0..0, j_insts);
    f.blocks[c.j].term = Term::Unreachable;

    let h_params = f.blocks[c.h].params.clone();
    let j_cnt = f.new_value(Type::U32);
    let hj_params: Vec<Value> = h_params.iter().map(|p| f.new_value(f.ty(*p))).collect();

    let prep = f.add_block().0 as usize;
    let hj = f.add_block().0 as usize;
    let to_tail1 = f.add_block().0 as usize;

    let live_out = tail_live_out(f, c, jam_blocks);
    let zero_trip = if live_out {
        Target {
            block: Block(c.h as u32),
            args: head.entry_args.clone(),
        }
    } else {
        to(head.exit)
    };
    emit_entry_guard(f, head, (prep, zero_trip));
    let pv = emit_prep(f, head, (prep, hj, c.k));
    emit_to_tail1(f, (c, head, &pv), (to_tail1, &hj_params));
    emit_hj(f, (hj, j_cnt, &hj_params), (pv.groups, c.jp, to_tail1));
    rewire_jam_body(f, (c, jam_blocks, hj, j_cnt), (&h_params, &hj_params));
    rewire_tail(f, (c, head), live_out);
}

// TRLC-LINKS: REQ-TC-562, REQ-TC-602
/// True when `head.ty == Type::U32` and the entry start value `t0` is the constant `0`.
fn is_zero_u32_start(f: &Function, head: &OuterHead) -> bool {
    if head.ty != Type::U32 {
        return false;
    }
    let t0 = head.entry_args[head.tpos];
    crate::opt::def_of(f, t0).is_some_and(|(b, i)| {
        let inst = &f.blocks[b].insts[i];
        inst.op == Opcode::Const && inst.imm == Imm::Int(0)
    })
}

// TRLC-LINKS: REQ-TC-562, REQ-TC-602
/// Emits `c0 = cmp.lt t0, bound; cbr c0, prep, zero_trip` at the end of `head.at`, or a direct
/// branch to `prep` when `t0` is unsigned constant `0` (`rem = bound`, `groups = bound >> shift`,
/// and `t_after = groups << shift <= bound` holds for every `u32` including `0`).
fn emit_entry_guard(f: &mut Function, head: &OuterHead, (prep, zero_trip): (usize, Target)) {
    if is_zero_u32_start(f, head) {
        f.blocks[head.at].term = Term::Br(to(prep));
        return;
    }
    let t0 = head.entry_args[head.tpos];
    let c0 = f.new_value(Type::I1);
    f.blocks[head.at].insts.push(Inst {
        result: Some(c0),
        ty: Some(Type::I1),
        op: Opcode::Cmp,
        flags: Flags::default(),
        imm: Imm::Cond(Cond::Lt),
        args: vec![t0, head.bound],
    });
    f.blocks[head.at].term = Term::CondBr(c0, to(prep), zero_trip);
}

// TRLC-LINKS: REQ-TC-562, REQ-TC-602
/// Emits `rem = (u32)bound - (u32)t0; groups = rem >> shift; br hj(0, entry_args)` in `prep`.
fn emit_prep(f: &mut Function, head: &OuterHead, (prep, hj, k): (usize, usize, usize)) -> PrepVals {
    let shift = if k == 4 { 2i64 } else { 1i64 };
    let zero_start = is_zero_u32_start(f, head);
    let mut g = Gen { f, out: Vec::new() };
    let t0_u = as_u32(&mut g, head.entry_args[head.tpos], head.ty);
    let b = as_u32(&mut g, head.bound, head.ty);
    let rem = if zero_start {
        b
    } else {
        g.op((Type::U32, Opcode::Sub, Imm::None), vec![b, t0_u])
    };
    let sh = g.op((Type::I32, Opcode::Const, Imm::Int(shift)), vec![]);
    let groups = g.op((Type::U32, Opcode::Shr, Imm::None), vec![rem, sh]);
    let zero = g.op((Type::U32, Opcode::Const, Imm::Int(0)), vec![]);
    let insts = g.take();
    let mut args = Vec::with_capacity(1 + head.entry_args.len());
    args.push(zero);
    args.extend(head.entry_args.iter().copied());
    f.blocks[prep].insts = insts;
    f.blocks[prep].term = Term::Br(Target {
        block: Block(hj as u32),
        args,
    });
    PrepVals { t0_u, groups }
}

// TRLC-LINKS: REQ-TC-562
/// Emits `t_after = t0 + (groups << shift); br c.h(..)` in `to_tail1` so the outer counter
/// `t` is dead inside `HJ` whenever the loop body only uses pointer induction variables.
fn emit_to_tail1(
    f: &mut Function,
    (c, head, pv): (&CountedJam, &OuterHead, &PrepVals),
    (to_tail1, hj_params): (usize, &[Value]),
) {
    let shift = if c.k == 4 { 2i64 } else { 1i64 };
    let mut g = Gen { f, out: Vec::new() };
    let sh = g.op((Type::I32, Opcode::Const, Imm::Int(shift)), vec![]);
    let done = g.op((Type::U32, Opcode::Shl, Imm::None), vec![pv.groups, sh]);
    let t_u = g.op((Type::U32, Opcode::Add, Imm::None), vec![pv.t0_u, done]);
    let t_after = if head.ty == Type::U32 {
        t_u
    } else {
        g.op((head.ty, Opcode::Bitcast, Imm::None), vec![t_u])
    };
    let insts = g.take();
    let mut args = hj_params.to_vec();
    args[head.tpos] = t_after;
    f.blocks[to_tail1].insts = insts;
    f.blocks[to_tail1].term = Term::Br(Target {
        block: Block(c.h as u32),
        args,
    });
}

// TRLC-LINKS: REQ-TC-562
fn as_u32(g: &mut Gen, v: Value, ty: Type) -> Value {
    if ty == Type::U32 {
        v
    } else {
        g.op((Type::U32, Opcode::Bitcast, Imm::None), vec![v])
    }
}

// TRLC-LINKS: REQ-TC-562
/// Populates the counted jammed header `hj(j_cnt, hj_params): cmp.lt j_cnt, groups`.
fn emit_hj(
    f: &mut Function,
    (hj, j_cnt, hj_params): (usize, Value, &[Value]),
    (groups, jp, to_tail1): (Value, usize, usize),
) {
    let cj = f.new_value(Type::I1);
    let mut params = Vec::with_capacity(1 + hj_params.len());
    params.push(j_cnt);
    params.extend(hj_params.iter().copied());
    f.blocks[hj].params = params;
    f.blocks[hj].insts = vec![Inst {
        result: Some(cj),
        ty: Some(Type::I1),
        op: Opcode::Cmp,
        flags: Flags::default(),
        imm: Imm::Cond(Cond::Lt),
        args: vec![j_cnt, groups],
    }];
    f.blocks[hj].term = Term::CondBr(cj, to(jp), to(to_tail1));
}

// TRLC-LINKS: REQ-TC-562
/// Substitutes `h_params -> hj_params` in the jammed body and rewires `postj -> hj`.
fn rewire_jam_body(
    f: &mut Function,
    (c, jam_blocks, hj, j_cnt): (&CountedJam, &BTreeSet<usize>, usize, Value),
    (h_params, hj_params): (&[Value], &[Value]),
) {
    let sub: BTreeMap<Value, Value> = h_params
        .iter()
        .copied()
        .zip(hj_params.iter().copied())
        .collect();
    for b in jam_blocks {
        loopcopy::subst_in(&mut f.blocks[*b], &sub);
    }
    patch_postj(f, c.postj, (hj, j_cnt));
    if let Some((max, min)) = f.blocks[c.pre].loop_count {
        let d = c.k as u32;
        f.blocks[c.jp].loop_count = Some((max / d, min / d));
    }
}

// TRLC-LINKS: REQ-TC-562
/// Appends `j_next = j_cnt + 1` to `postj` and redirects its back-edge to `hj`.
fn patch_postj(f: &mut Function, postj: usize, (hj, j_cnt): (usize, Value)) {
    let one = f.new_value(Type::U32);
    let j_next = f.new_value(Type::U32);
    let old_args = match &f.blocks[postj].term {
        Term::Br(t) => t.args.clone(),
        _ => unreachable!(),
    };
    let mut next_args = Vec::with_capacity(1 + old_args.len());
    next_args.push(j_next);
    next_args.extend(old_args);
    f.blocks[postj].insts.extend([
        Inst {
            result: Some(one),
            ty: Some(Type::U32),
            op: Opcode::Const,
            flags: Flags::default(),
            imm: Imm::Int(1),
            args: vec![],
        },
        Inst {
            result: Some(j_next),
            ty: Some(Type::U32),
            op: Opcode::Add,
            flags: Flags::default(),
            imm: Imm::None,
            args: vec![j_cnt, one],
        },
    ]);
    f.blocks[postj].term = Term::Br(Target {
        block: Block(hj as u32),
        args: next_args,
    });
}

// TRLC-LINKS: REQ-TC-562
/// True when any value defined in `c.h` or the tail blocks is used outside the tail and jam
/// bodies (in which case `c.h` must keep dominating `head.exit`).
fn tail_live_out(f: &Function, c: &CountedJam, jam_blocks: &BTreeSet<usize>) -> bool {
    let mut tail_all = reachable_until(f, c.pre, c.h);
    tail_all.insert(c.h);
    used_outside(f, &tail_all, jam_blocks)
}

// TRLC-LINKS: REQ-TC-562
/// Wires `c.h` directly to `c.pre` (the tail). For `k == 2` with no post-loop uses of
/// `c.h`'s values, turns `c.post -> c.h` into `c.post -> exit` (a single straight-line
/// tail pass rather than a second outer loop).
fn rewire_tail(f: &mut Function, (c, head): (&CountedJam, &OuterHead), live_out: bool) {
    if let Term::CondBr(_, t, _) = &mut f.blocks[c.h].term {
        *t = to(c.pre);
    }
    let loops_back = matches!(&f.blocks[c.post].term, Term::Br(t) if t.block.0 as usize == c.h);
    if c.k == 2 && !live_out && loops_back {
        f.blocks[c.post].term = Term::Br(to(head.exit));
        f.blocks[c.pre].loop_count = None;
        return;
    }
    if let Some((max, _)) = f.blocks[c.pre].loop_count {
        f.blocks[c.pre].loop_count = Some((max.min((c.k - 1) as u32), 0));
    }
}

// TRLC-LINKS: REQ-TC-562
/// True if any value defined in `tail_all` is referenced outside `tail_all` (ignoring the
/// dead `jam_blocks` which were already rewritten to `hj_params`).
fn used_outside(f: &Function, tail_all: &BTreeSet<usize>, jam_blocks: &BTreeSet<usize>) -> bool {
    let defs: BTreeSet<Value> = tail_all
        .iter()
        .flat_map(|b| {
            let blk = &f.blocks[*b];
            blk.params
                .iter()
                .copied()
                .chain(blk.insts.iter().filter_map(|i| i.result))
        })
        .collect();
    f.blocks.iter().enumerate().any(|(b, blk)| {
        if tail_all.contains(&b) || jam_blocks.contains(&b) {
            return false;
        }
        let in_inst = blk
            .insts
            .iter()
            .any(|i| i.args.iter().any(|a| defs.contains(a)));
        let in_term = blk.term.uses().iter().any(|u| defs.contains(u));
        in_inst || in_term
    })
}

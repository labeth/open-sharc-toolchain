// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! Straight-line code that moves 40-bit floats through PX, scheduled like a loop body that
//! runs once (docs/perf.md, "40-bit memory"; ADR-TC-PX-RESOURCE).
//!
//! Instruction selection emits each 40-bit operand where it is used: the memory access of
//! PX, the transfer to a data register, then the computation. In that order nothing shares
//! an instruction: the computation waits for the transfer before it and the access after it
//! has no form that takes a computation (type 15). A computation fits beside the transfer of
//! the *next* operand (`F1 = F0 * F4, R2 = PX`, type 5), which needs the loads interleaved
//! with the arithmetic, and a store can use PX while the next sum is still being computed.
//!
//! Every run of simple operations with a move of PX in it is therefore scheduled by the
//! modulo scheduler's search ([`super::ims`]) as
//! one pass: the dependences within the run, no time beyond its length, the shortest length
//! below that of the run packed in its order. Operations that share a time become one
//! multifunction instruction. The moves of PX keep their order (PX as a register) unless
//! taking them in any order (PX as a resource, [`super::pxweb`]) is shorter. A schedule is
//! taken only if it holds no more values of any register class at once than the run did or
//! the ABI leaves free: a value computed early costs a register, and a function that runs
//! once pays a save and a restore or a spill for it. A run without such a schedule stays as
//! it is. Both processors: code without 40-bit moves is not touched, nor is a function that
//! accesses volatile memory (its accesses keep their order).

use super::deps::run_graph;
use super::ims::{schedule_run, search_limit, slot_order};
use super::{px_op, straight_op, STRICT_GROUPS};
use crate::mir::{Class, MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// The longest run scheduled (the search tries every length from the lower bound up, each a
/// placement of every operation).
const MAX_RUN: usize = 96;

// TRLC-LINKS: REQ-TC-1564
/// Schedules the straight-line runs of `mf` that move 40-bit floats through PX (module doc),
/// before allocation.
pub(super) fn schedule_runs(mf: &mut MFunc) {
    if super::px_in_order() {
        return;
    }
    schedule(mf, false, &|mi| straight_op(mi) || px_op(mi));
}

// TRLC-LINKS: REQ-TC-1564
/// [`schedule_runs`] for allocated code, where the spills and reloads of 40-bit values and
/// their stack arguments are (three instructions each, through the halves). The registers
/// are final, so a multiplier/ALU pair is formed only with operands in its register groups;
/// an instruction that moves the stack or the frame pointer ends a run (a frame word is
/// written only once the stack pointer is below it).
pub(super) fn schedule_allocated(mf: &mut MFunc) {
    let frame = |mi: &MI| {
        let (d, _) = mi.defs_uses();
        d.iter().any(|r| matches!(r, Reg::I(6 | 7)))
    };
    schedule(mf, true, &|mi| (straight_op(mi) || px_op(mi)) && !frame(mi));
}

// TRLC-LINKS: REQ-TC-1564
/// Schedules the runs of instructions of `mf` that `in_run` accepts and that move PX;
/// `strict`: with the multiplier/ALU register groups enforced.
fn schedule(mf: &mut MFunc, strict: bool, in_run: &dyn Fn(&MI) -> bool) {
    if mf.has_volatile || !mf.insts.iter().any(px_op) {
        return;
    }
    let before = STRICT_GROUPS.with(|g| g.replace(strict));
    let (mut k, mut simd) = (0, false);
    while k < mf.insts.len() {
        simd = match &mf.insts[k] {
            MI::SimdOn(..) => true,
            MI::SimdOff(_) => false,
            _ => simd,
        };
        let n = mf.insts[k..].iter().take_while(|mi| in_run(mi)).count();
        let new = (!simd).then(|| planned(mf, k, n)).flatten();
        let len = new.as_ref().map_or(n.max(1), Vec::len);
        if let Some(new) = new {
            mf.insts.splice(k..k + n, new);
        }
        k += len;
    }
    STRICT_GROUPS.with(|g| g.set(before));
}

// TRLC-LINKS: REQ-TC-1564
/// [`plan`] for the run of `n` instructions at `k`, when it is of a size worth a search and
/// moves PX.
fn planned(mf: &MFunc, k: usize, n: usize) -> Option<Vec<MI>> {
    let run = &mf.insts[k..k + n];
    let fit = (3..=MAX_RUN).contains(&n) && run.iter().any(px_op);
    fit.then(|| plan(mf, run, k)).flatten()
}

// TRLC-LINKS: REQ-TC-1564
/// The instructions of `run` in a shorter one-pass schedule, if the search finds one: with
/// the moves of PX in their order, or in any order ([`super::pxweb`]) when that is shorter
/// still. Either is taken only if it needs no more registers of any class than the run has
/// or the ABI leaves free (a schedule that computes values early keeps them in registers
/// that the function then has to save or spill).
fn plan(mf: &MFunc, run: &[MI], k: usize) -> Option<Vec<MI>> {
    let at = (k, run.len());
    let fits = |new: &Vec<MI>| {
        let room = |c: &Class| pressure(mf, (run, *c), at).max(scratch(*c));
        CLASSES
            .iter()
            .all(|c| pressure(mf, (new, *c), at) <= room(c))
    };
    let ordered = scheduled(mf, run, (false, None)).filter(fits);
    // The code after the run may read what the run leaves in PX (a multifunction instruction
    // of a pipelined loop next to it): its last write then stays the last.
    if super::pxweb::read_after(&mf.insts[k + run.len()..]) {
        return ordered;
    }
    let below = ordered.as_ref().map(|o| o.len() as i32);
    let free = scheduled(mf, run, (true, below)).filter(fits);
    free.or(ordered)
}

/// The classes of virtual registers.
const CLASSES: [Class; 6] = [
    Class::R,
    Class::I1,
    Class::I2,
    Class::Mr,
    Class::M1,
    Class::M2,
];

// TRLC-LINKS: REQ-TC-1564
/// The registers of class `c` a function may use without saving them (docs/abi.md).
fn scratch(c: Class) -> usize {
    let free = |rs: std::ops::Range<u8>, reg: fn(u8) -> Reg| {
        rs.filter(|n| crate::regalloc::caller_saved(reg(*n)))
            .count()
    };
    match c {
        Class::R => free(0..16, Reg::R),
        Class::I1 => free(0..8, Reg::I),
        Class::I2 => free(8..16, Reg::I),
        Class::M1 => free(0..8, Reg::M),
        Class::M2 => free(8..16, Reg::M),
        Class::Mr => 2,
    }
}

// TRLC-LINKS: REQ-TC-1564
/// The most virtual registers of class `c` live at once in `code`, which stands for the run
/// of `len` instructions at `k` of `mf`: a register lives from its first to its last
/// reference in `code`, from the start when that first reference reads it, and to the end
/// when the function refers to it outside the run.
fn pressure(mf: &MFunc, (code, c): (&[MI], Class), (k, len): (usize, usize)) -> usize {
    let data = |r: &Reg| r.is_virtual() && mf.class_of(*r) == Some(c);
    let outside: BTreeSet<Reg> = mf.insts[..k]
        .iter()
        .chain(&mf.insts[k + len..])
        .flat_map(|mi| {
            let (d, u) = mi.defs_uses();
            d.into_iter().chain(u)
        })
        .filter(data)
        .collect();
    // Per instruction its reads, which reach back to the start when they come first, then
    // its writes.
    let refs = code.iter().enumerate().flat_map(|(at, mi)| {
        let (d, u) = mi.defs_uses();
        let reads = u.into_iter().map(move |r| (r, 0, at));
        reads.chain(d.into_iter().map(move |r| (r, at, at)))
    });
    let mut span: BTreeMap<Reg, (usize, usize)> = BTreeMap::new();
    for (r, from, at) in refs.filter(|(r, ..)| data(r)) {
        span.entry(r).or_insert((from, at)).1 = at;
    }
    for (_, s) in span.iter_mut().filter(|(r, _)| outside.contains(r)) {
        s.1 = code.len();
    }
    let live = |at: usize| span.values().filter(|s| s.0 <= at && at <= s.1).count();
    (0..code.len()).map(live).max().unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-1564
/// The instructions of `run` in the shortest one-pass schedule found below its packed
/// length (and below `below`), with PX as a resource (`webs`) or as a register.
fn scheduled(mf: &MFunc, run: &[MI], (webs, below): (bool, Option<i32>)) -> Option<Vec<MI>> {
    let (ops, edges, fres) = run_graph(mf, run, webs);
    if webs && fres.spans.is_empty() {
        return None;
    }
    let packed = search_limit(mf, &ops, &edges);
    let limit = below.map_or(packed, |b| b.min(packed));
    let (ii, t) = schedule_run(mf, (&ops, &edges, &fres), limit)?;
    let tt: Vec<Option<i32>> = t.iter().map(|x| Some(*x)).collect();
    let mut out = Vec::new();
    for c in 0..ii {
        let members: Vec<usize> = (0..ops.len()).filter(|m| t[*m] == c).collect();
        let order = slot_order(mf, (&ops, &edges, ii), (&tt, &members))?;
        match order.as_slice() {
            [] => {}
            [m] => out.push(ops[*m].mi.clone()),
            ms => out.push(MI::Multi(ms.iter().map(|m| ops[*m].mi.clone()).collect())),
        }
    }
    Some(out)
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Control-flow graph, natural loops, liveness segments, and execution-frequency
//! estimates over flat machine IR (docs/architecture.md, docs/abi.md).

use super::live;
use crate::mir::{MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// Basic blocks of a flat MIR list: (start, end exclusive) and successor block indices.
#[derive(Debug)]
pub struct Cfg {
    pub blocks: Vec<(usize, usize)>,
    pub succs: Vec<Vec<usize>>,
}

/// Shared lookup tables used while building basic-block successor edges.
struct SuccCtx<'a> {
    insts: &'a [MI],
    blocks: &'a [(usize, usize)],
    label_block: BTreeMap<u32, usize>,
    do_body: BTreeMap<u32, usize>,
    closed: &'a BTreeSet<u32>,
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-335
/// Builds the control-flow graph of a flat MIR function.
pub fn cfg(mf: &MFunc) -> Cfg {
    let closed = closed_do_ends(&mf.insts);
    let blocks = build_blocks(&mf.insts, &closed);
    let ctx = SuccCtx {
        insts: &mf.insts,
        blocks: &blocks,
        label_block: label_blocks(&mf.insts, &blocks),
        do_body: do_body_blocks(&mf.insts, &blocks),
        closed: &closed,
    };
    let succs = (0..blocks.len()).map(|bi| block_succs(&ctx, bi)).collect();
    Cfg { blocks, succs }
}

// TRLC-LINKS: REQ-TC-335
fn build_blocks(insts: &[MI], closed: &BTreeSet<u32>) -> Vec<(usize, usize)> {
    let n = insts.len();
    let mut starts = block_starts(insts, closed);
    starts.sort();
    starts.dedup();
    starts
        .iter()
        .enumerate()
        .filter_map(|(k, &s)| {
            let e = starts.get(k + 1).copied().unwrap_or(n);
            (s < e).then_some((s, e))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-335
fn label_blocks(insts: &[MI], blocks: &[(usize, usize)]) -> BTreeMap<u32, usize> {
    let mut out = BTreeMap::new();
    for (bi, &(s, e)) in blocks.iter().enumerate() {
        for l in leading_labels(insts, (s, e)) {
            out.insert(l, bi);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-335
fn leading_labels(insts: &[MI], (s, e): (usize, usize)) -> impl Iterator<Item = u32> + '_ {
    insts[s..e].iter().map_while(|m| match m {
        MI::Label(l) => Some(*l),
        _ => None,
    })
}

// TRLC-LINKS: REQ-TC-335
/// DO loops: the block holding `LoopEnd(l)` also continues at the first body block.
fn do_body_blocks(insts: &[MI], blocks: &[(usize, usize)]) -> BTreeMap<u32, usize> {
    let mut out = BTreeMap::new();
    for (bi, &(s, _)) in blocks.iter().enumerate() {
        if let Some(MI::Do(_, l)) = s.checked_sub(1).map(|i| &insts[i]) {
            out.insert(*l, bi);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-335
fn block_succs(ctx: &SuccCtx, bi: usize) -> Vec<usize> {
    let mut s = Vec::new();
    push_term_succs(ctx, bi, &mut s);
    push_loop_and_mid_succs(ctx, bi, &mut s);
    s.sort();
    s.dedup();
    s
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-335
fn push_term_succs(ctx: &SuccCtx, bi: usize, s: &mut Vec<usize>) {
    let last = &ctx.insts[terminator(ctx.insts, ctx.blocks[bi])];
    let fall = bi + 1 < ctx.blocks.len();
    match last {
        MI::Jump(c, l, _) => {
            s.extend(ctx.label_block.get(l).copied());
            s.extend((c.is_some() && fall).then_some(bi + 1));
        }
        MI::Ret | MI::Rti | MI::RestoreRet(_) => {}
        m if is_return_jump(m) => {}
        _ => s.extend(fall.then_some(bi + 1)),
    }
    if let MI::LoopEnd(l) = last {
        s.extend(ctx.do_body.get(l).copied());
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-335
fn push_loop_and_mid_succs(ctx: &SuccCtx, bi: usize, s: &mut Vec<usize>) {
    // A finished DO loop: the block that starts at its end label closes it.
    for l in ctx
        .closed
        .iter()
        .filter(|l| ctx.label_block.get(*l) == Some(&bi))
    {
        s.extend(ctx.do_body.get(l).copied());
    }
    // Conditional jumps inside a block (before its end) also branch.
    let (bs, be) = ctx.blocks[bi];
    for mi in &ctx.insts[bs..be - 1] {
        if let MI::Jump(_, l, _) = mi {
            s.extend(ctx.label_block.get(l).copied());
        }
    }
}

// TRLC-LINKS: REQ-TC-335
/// The first instruction of every block: the entry, labels, the instruction after a branch
/// and its delay slots, and the instruction after the one that closes a finished DO loop
/// (`closed`).
fn block_starts(insts: &[MI], closed: &BTreeSet<u32>) -> Vec<usize> {
    let n = insts.len();
    let mut starts = vec![0usize];
    for (i, mi) in insts.iter().enumerate() {
        match mi {
            MI::Label(l) => {
                starts.extend((i > 0).then_some(i));
                starts.extend(do_close(insts, i, closed.contains(l)));
            }
            MI::Jump(..) | MI::Ret | MI::Rti | MI::Do(..) | MI::LoopEnd(_) | MI::RestoreRet(_) => {
                starts.push(i + 1 + delay_slots(mi))
            }
            _ if is_return_jump(mi) => starts.push(i + 1 + delay_slots(mi)),
            _ => {}
        }
    }
    starts.retain(|s| *s < n || *s == 0);
    starts
}

// TRLC-LINKS: REQ-TC-335
/// After the end label at `at` of a finished DO loop (`closes`): the position after the
/// first instruction that follows it, where the loop closes.
fn do_close(insts: &[MI], at: usize, closes: bool) -> Option<usize> {
    if !closes {
        return None;
    }
    (at + 1..insts.len())
        .find(|j| !is_pseudo(&insts[*j]))
        .map(|j| j + 1)
}

// TRLC-LINKS: REQ-TC-335
/// The end labels of the DO loops whose `LoopEnd` pseudo crate::peep::finish_loops has
/// resolved: such a loop closes after the first instruction that follows its end label.
fn closed_do_ends(insts: &[MI]) -> BTreeSet<u32> {
    let open: BTreeSet<u32> = insts
        .iter()
        .filter_map(|m| match m {
            MI::LoopEnd(l) => Some(*l),
            _ => None,
        })
        .collect();
    insts
        .iter()
        .filter_map(|m| match m {
            MI::Do(_, l) if !open.contains(l) => Some(*l),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-335
/// Whether `mi` emits no instruction of a loop body (a label, line or liveness marker).
fn is_pseudo(mi: &MI) -> bool {
    matches!(mi, MI::Label(_) | MI::Use(_) | MI::Def(_) | MI::Loc(..))
}

// TRLC-LINKS: REQ-TC-335
/// The delay slots of `mi`: two after a delayed jump (`(DB)`), else none (PGR 4-21).
fn delay_slots(mi: &MI) -> usize {
    match mi {
        MI::Jump(_, _, true) | MI::JumpInd(_, _, true) => 2,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-335
/// Whether `mi` is the return jump of the frame pass's return sequence, `JUMP (M14, I12)`
/// (docs/abi.md; an indirect call, `JUMP (M13, Ix)`, comes back).
fn is_return_jump(mi: &MI) -> bool {
    matches!(mi, MI::JumpInd(Reg::M(14), Reg::I(12), _))
}

// TRLC-LINKS: REQ-TC-335
/// The instruction that ends the block `(start, end)`: a delayed branch followed by its two
/// slots, else the last instruction.
pub fn terminator(insts: &[MI], (start, end): (usize, usize)) -> usize {
    match end.checked_sub(3) {
        Some(j) if j >= start && delay_slots(&insts[j]) == 2 => j,
        _ => end - 1,
    }
}

// TRLC-LINKS: REQ-TC-052
/// Registers tracked by liveness: virtual and allocatable physical ones.
pub(super) fn tracked(r: Reg) -> bool {
    matches!(
        r,
        Reg::V(_) | Reg::R(_) | Reg::I(_) | Reg::Mr(_) | Reg::M(0 | 1 | 3 | 4 | 8 | 9 | 11 | 12)
    )
}

/// Live segments per register.
type SegMap = BTreeMap<Reg, Vec<(usize, usize)>>;

// TRLC-LINKS: REQ-TC-052, REQ-TC-544
/// Live segments (inclusive position ranges; use of instruction i at 2i, def at 2i+1).
pub fn segments(mf: &MFunc, g: &Cfg) -> SegMap {
    let live_out = live::live_out(mf, g);
    let mut seg: SegMap = BTreeMap::new();
    for (bi, &range) in g.blocks.iter().enumerate() {
        block_segments(mf, (range, &live_out[bi]), &mut seg);
    }
    seg
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-544
fn block_segments(mf: &MFunc, ((s, e), live_out): ((usize, usize), &[Reg]), seg: &mut SegMap) {
    // Backward scan: `open[r]` = end position of the segment being built.
    let mut open: BTreeMap<Reg, usize> = live_out.iter().map(|&r| (r, 2 * (e - 1) + 1)).collect();
    for i in (s..e).rev() {
        inst_liveness(&mf.insts[i], i, (&mut open, seg));
    }
    for (r, end) in open {
        seg.entry(r).or_default().push((2 * s, end));
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-544
fn inst_liveness(mi: &MI, i: usize, (open, seg): (&mut BTreeMap<Reg, usize>, &mut SegMap)) {
    let (d, u) = mi.defs_uses();
    for r in d.into_iter().filter(|r| tracked(*r)) {
        let end = open.remove(&r).unwrap_or(2 * i + 1);
        seg.entry(r)
            .or_default()
            .push((2 * i + 1, end.max(2 * i + 1)));
    }
    // A bundle's operands stay live until its results are written, so no result
    // shares a register with an operand of another part: the bundle can then be
    // split in its listed order if it turns out not to be encodable.
    let upos = if matches!(mi, MI::Multi(_)) {
        2 * i + 1
    } else {
        2 * i
    };
    for r in u.into_iter().filter(|r| tracked(*r)) {
        open.entry(r).or_insert(upos);
    }
}

/// Per-block register sets: (gen, kill).
type GenKill = (Vec<BTreeSet<Reg>>, Vec<BTreeSet<Reg>>);

// TRLC-LINKS: REQ-TC-052
/// Per block: the registers of `regs` used before any definition (gen) and those defined
/// (kill).
fn gen_kill(mf: &MFunc, g: &Cfg, regs: &BTreeSet<Reg>) -> GenKill {
    let nb = g.blocks.len();
    let mut gen: Vec<BTreeSet<Reg>> = vec![BTreeSet::new(); nb];
    let mut kill: Vec<BTreeSet<Reg>> = vec![BTreeSet::new(); nb];
    for (bi, (s, e)) in g.blocks.iter().enumerate() {
        for mi in &mf.insts[*s..*e] {
            let (d, u) = mi.defs_uses();
            let fresh: Vec<Reg> = u
                .into_iter()
                .filter(|r| regs.contains(r) && !kill[bi].contains(r))
                .collect();
            gen[bi].extend(fresh);
            kill[bi].extend(d.into_iter().filter(|r| regs.contains(r)));
        }
    }
    (gen, kill)
}

// TRLC-LINKS: REQ-TC-052
/// Whether any of `regs` is live into the function's first instruction: a [`segments`]
/// segment of it starts at 0. The same dataflow restricted to these registers, so that a
/// spill does not recompute the liveness of every register (a large function spills
/// thousands of values, and that made allocation quadratic).
pub(super) fn live_into_entry(mf: &MFunc, g: &Cfg, regs: &BTreeSet<Reg>) -> bool {
    let nb = g.blocks.len();
    let gk = gen_kill(mf, g, regs);
    let mut live_in: Vec<BTreeSet<Reg>> = vec![BTreeSet::new(); nb];
    // Every block is updated in each pass (no short circuit) until none changes.
    while (0..nb).rev().fold(false, |changed, bi| {
        update_live_in((g, &gk), &mut live_in, bi) || changed
    }) {}
    g.blocks
        .iter()
        .zip(&live_in)
        .any(|((s, _), l)| *s == 0 && !l.is_empty())
}

// TRLC-LINKS: REQ-TC-052
/// Recomputes the live-in set of block `bi` of `g` from its successors' ([`gen_kill`]);
/// whether it changed.
fn update_live_in(
    (g, (gen, kill)): (&Cfg, &GenKill),
    live_in: &mut [BTreeSet<Reg>],
    bi: usize,
) -> bool {
    let mut inn: BTreeSet<Reg> = g.succs[bi]
        .iter()
        .flat_map(|s| live_in[*s].iter().copied())
        .filter(|r| !kill[bi].contains(r))
        .collect();
    inn.extend(gen[bi].iter().copied());
    if inn == live_in[bi] {
        return false;
    }
    live_in[bi] = inn;
    true
}

// TRLC-LINKS: REQ-TC-052
pub(super) fn overlaps(a: (usize, usize), b: (usize, usize)) -> bool {
    a.0 <= b.1 && b.0 <= a.1
}

// TRLC-LINKS: REQ-TC-052
/// Sorted, merged copy of a register's live segments.
pub(super) fn merged(s: &[(usize, usize)]) -> Vec<(usize, usize)> {
    let mut v = s.to_vec();
    v.sort();
    let mut out: Vec<(usize, usize)> = Vec::with_capacity(v.len());
    for x in v {
        match out.last_mut() {
            Some(l) if x.0 <= l.1 + 1 => l.1 = l.1.max(x.1),
            _ => out.push(x),
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-052
/// Two sorted, merged segment lists share a position.
pub(super) fn segs_overlap(a: &[(usize, usize)], b: &[(usize, usize)]) -> bool {
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if overlaps(a[i], b[j]) {
            return true;
        }
        if a[i].1 < b[j].1 {
            i += 1;
        } else {
            j += 1;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-052
/// The instruction indices of the calls `calls` ((position, index), in increasing position)
/// that a value with the sorted, disjoint segments `s` is live across ([`live_across`]):
/// a binary search per segment instead of a test per call.
pub(super) fn calls_across(calls: &[(usize, usize)], s: &[(usize, usize)]) -> Vec<usize> {
    let mut out = Vec::new();
    for &(a, b) in s {
        let lo = calls.partition_point(|(c, _)| *c <= a);
        let hi = calls.partition_point(|(c, _)| *c <= b);
        out.extend(calls[lo..hi].iter().map(|(_, i)| *i));
    }
    out
}

/// A value with these (sorted, merged) segments is live across the call defined at
/// position `c`: live at the call's use position and after it. The definition that
/// [`calls_across`] computes for many calls at once.
#[cfg(test)]
pub(super) fn live_across(s: &[(usize, usize)], c: usize) -> bool {
    s.iter().any(|x| x.0 < c && c <= x.1)
}

// TRLC-LINKS: REQ-TC-052
/// Natural loops of a CFG: (header block, body blocks), one per header (the bodies of its
/// back edges merged). A back edge is an edge `b -> h` with `h` not after `b` in layout
/// order; its body is `h` plus every block that reaches `b` without passing `h`. Headers
/// that are the entry block, and bodies holding the entry block, are left out.
pub fn natural_loops(g: &Cfg) -> Vec<(usize, BTreeSet<usize>)> {
    let preds = predecessors(g);
    let mut by_header: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for (b, h) in back_edges(g) {
        let body = by_header.entry(h).or_insert_with(|| BTreeSet::from([h]));
        add_loop_body(&preds, body, b);
    }
    by_header
        .into_iter()
        .filter(|(_, body)| !body.contains(&0))
        .collect()
}

// TRLC-LINKS: REQ-TC-052
fn predecessors(g: &Cfg) -> Vec<Vec<usize>> {
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); g.blocks.len()];
    for (b, ss) in g.succs.iter().enumerate() {
        for &s in ss {
            preds[s].push(b);
        }
    }
    preds
}

// TRLC-LINKS: REQ-TC-052
fn back_edges(g: &Cfg) -> Vec<(usize, usize)> {
    g.succs
        .iter()
        .enumerate()
        .flat_map(|(b, ss)| {
            ss.iter()
                .copied()
                .filter(move |&h| h <= b && h != 0)
                .map(move |h| (b, h))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-052
fn add_loop_body(preds: &[Vec<usize>], body: &mut BTreeSet<usize>, b: usize) {
    let mut work = vec![b];
    while let Some(x) = work.pop() {
        if body.insert(x) {
            work.extend(preds[x].iter().copied());
        }
    }
}

// TRLC-LINKS: REQ-TC-052
/// Loop depth (natural loops, DO loops included, at most 4) of every instruction.
pub fn loop_depths(mf: &MFunc) -> Vec<u32> {
    let g = cfg(mf);
    let loops = natural_loops(&g);
    let mut d = vec![0u32; mf.insts.len()];
    for (bi, (s, e)) in g.blocks.iter().enumerate() {
        let n = loops.iter().filter(|l| l.1.contains(&bi)).count().min(4) as u32;
        d[*s..*e].fill(n);
    }
    d
}

// TRLC-LINKS: REQ-TC-465
/// Trips of the hardware loop whose body starts at instruction `s`, when its count is a
/// constant (`LCNTR = n` from `Rc = n`): None for other loops.
fn known_trips(mf: &MFunc, s: usize) -> Option<u64> {
    do_trips(mf, s)
}

// TRLC-LINKS: REQ-TC-1351
/// What the producer's hints say about the loop whose header block starts at `s`
/// ([`MFunc::loop_hints`], at one of the block's labels).
fn loop_hint(mf: &MFunc, s: usize) -> Option<sir::freq::LoopHint> {
    mf.insts[s..]
        .iter()
        .take_while(|m| matches!(m, MI::Label(_) | MI::Loc(..)))
        .find_map(|m| match m {
            MI::Label(l) => mf.loop_hints.get(l).copied(),
            _ => None,
        })
}

// TRLC-LINKS: REQ-TC-465
/// The constant trip count of the DO loop whose body starts at `s`.
fn do_trips(mf: &MFunc, s: usize) -> Option<u64> {
    let before = mf.insts[..s]
        .iter()
        .rev()
        .find(|m| !matches!(m, MI::Label(_) | MI::Loc(..)))?;
    let MI::Do(cnt, _) = before else {
        return None;
    };
    let at = mf.insts[..s]
        .iter()
        .rposition(|m| matches!(m, MI::Do(..)))?;
    let def = mf.insts[..at]
        .iter()
        .rev()
        .find(|m| m.defs_uses().0.contains(cnt))?;
    match def {
        MI::Li(_, crate::mir::Imm::Num(n)) => Some((*n as u64).clamp(1, 1000)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-465, REQ-TC-553
/// Estimated executions of every instruction per function entry: the product over the
/// loops around it (at most four) of their trip count when constant, else 10. The weight
/// of spill code and of the instructions a pipelined loop saves (crate::lib
/// `pipeline_and_allocate`): with 10^depth for every loop, a NAM layer's 3- and 4-trip
/// channel loops counted three times their weight against the spill code around them.
/// Blocks only a cold guard fallback or a pipelined loop's trip-count fallback reaches
/// ([`cold_blocks`]) count 1/16 of that.
pub fn frequencies(mf: &MFunc) -> Vec<u64> {
    block_frequencies(mf, (false, false))
}

// TRLC-LINKS: REQ-TC-1351
/// [`frequencies`] for the cycle estimate that chooses between finished variants (crate::lib
/// `cost_rows`): a loop whose back edges the producer marks rare counts its expected trips,
/// and a loop that only some runs enter counts that share ([`MFunc::loop_hints`]). The
/// allocator's own choices keep [`frequencies`]: counting such a loop once there changed the
/// allocation of the loops around it, not only the choice.
pub fn estimate_frequencies(mf: &MFunc) -> Vec<u64> {
    block_frequencies(mf, (false, true))
}

// TRLC-LINKS: REQ-TC-218, REQ-TC-465, REQ-TC-553
/// [`frequencies`] scaled by [`COLD_SHARE`] on warm blocks so cold-fallback instructions keep
/// their exact `1 / COLD_SHARE` share relative to warm non-loop instructions (instead of
/// rounding `1 / COLD_SHARE` back up to `1`).
pub fn frequencies_scaled(mf: &MFunc) -> Vec<u64> {
    block_frequencies(mf, (true, false))
}

// TRLC-LINKS: REQ-TC-218, REQ-TC-465, REQ-TC-553, REQ-TC-1351
fn block_frequencies(mf: &MFunc, (scale, hinted): (bool, bool)) -> Vec<u64> {
    let g = cfg(mf);
    let loops = natural_loops(&g);
    let hints = loop_hints(mf, (&g, &loops), hinted);
    let trips = hinted_trips(mf, (&g, &loops), &hints);
    let entry: Vec<f64> = hints
        .iter()
        .map(|h| h.map_or(1.0, |x| f64::from(x.entry) / 1000.0))
        .collect();
    let base = if scale { COLD_SHARE } else { 1 };
    let mut f = vec![base; mf.insts.len()];
    let fac = mf.freq_factors();
    let cold = cold_blocks(mf, &g);
    for (bi, (s, e)) in g.blocks.iter().enumerate() {
        let w: u64 = loops
            .iter()
            .zip(&trips)
            .filter(|(l, _)| l.1.contains(&bi))
            .take(4)
            .map(|(_, t)| *t)
            .product();
        let shares: f64 = loops
            .iter()
            .zip(&entry)
            .filter(|(l, _)| l.1.contains(&bi))
            .take(4)
            .map(|(_, e)| *e)
            .product();
        let k = fac.get(*s).copied().unwrap_or(1.0) * shares;
        let v = block_freq_value((w, k), cold.contains(&bi), scale);
        f[*s..*e].fill(v);
    }
    f
}

// TRLC-LINKS: REQ-TC-1351
/// The producer's hints of each loop of `loops` (none unless `hinted`).
fn loop_hints(
    mf: &MFunc,
    (g, loops): (&Cfg, &[(usize, BTreeSet<usize>)]),
    hinted: bool,
) -> Vec<Option<sir::freq::LoopHint>> {
    loops
        .iter()
        .map(|(h, _)| hinted.then(|| loop_hint(mf, g.blocks[*h].0)).flatten())
        .collect()
}

// TRLC-LINKS: REQ-TC-465, REQ-TC-1351
/// The passes per entry each loop of `loops` counts with: its constant trip count, else its
/// hinted trips, else 10.
fn hinted_trips(
    mf: &MFunc,
    (g, loops): (&Cfg, &[(usize, BTreeSet<usize>)]),
    hints: &[Option<sir::freq::LoopHint>],
) -> Vec<u64> {
    loops
        .iter()
        .zip(hints)
        .map(|((h, _), hint)| {
            known_trips(mf, g.blocks[*h].0)
                .or_else(|| hint.and_then(|x| x.trips).map(u64::from))
                .unwrap_or(10)
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-1370
/// The estimated entries of each loop of `loops` (natural loops of `g`), on the scale of
/// [`estimate_frequencies`] (`freq`): its header's executions over the passes it counts per
/// entry, at least one.
pub fn loop_entries(
    mf: &MFunc,
    (g, loops): (&Cfg, &[(usize, BTreeSet<usize>)]),
    freq: &[u64],
) -> Vec<u64> {
    let hints = loop_hints(mf, (g, loops), true);
    let trips = hinted_trips(mf, (g, loops), &hints);
    loops
        .iter()
        .zip(trips)
        .map(|((h, _), t)| (freq[g.blocks[*h].0] / t.max(1)).max(1))
        .collect()
}

// TRLC-LINKS: REQ-TC-218, REQ-TC-465, REQ-TC-553
fn block_freq_value((w, k): (u64, f64), is_cold: bool, scale: bool) -> u64 {
    if scale {
        let mult = if is_cold { 1 } else { COLD_SHARE };
        return ((w as f64 * k * mult as f64).round() as u64).max(mult);
    }
    let raw = ((w as f64 * k).round() as u64).max(1);
    if is_cold {
        (raw / COLD_SHARE).max(1)
    } else {
        raw
    }
}

/// Guard kinds whose fallback runs only when the data breaks what the versioning pass
/// expects (sir::guard codes: 1 ring placement, 2 disjoint address ranges).
const COLD_GUARDS: [u32; 2] = [1, 2];

/// The share (1 / COLD_SHARE) of its loops' executions a cold fallback block counts with.
const COLD_SHARE: u64 = 16;

// TRLC-LINKS: REQ-TC-465, REQ-TC-553
/// The blocks of `g` that only a cold guard fallback reaches ([`MFunc::guards`] of the kinds
/// [`COLD_GUARDS`], and the trip-count fallbacks of pipelined loops,
/// [`MFunc::short_fallbacks`]): every path from the entry to them passes a fallback's
/// landing block.
pub fn cold_blocks(mf: &MFunc, g: &Cfg) -> BTreeSet<usize> {
    let cold: BTreeSet<u32> = mf
        .guards
        .iter()
        .filter(|(_, k)| COLD_GUARDS.contains(k))
        .map(|(l, _)| *l)
        .chain(mf.short_fallbacks.iter().copied())
        .collect();
    let heads: BTreeSet<usize> = (0..g.blocks.len())
        .filter(|b| block_labels(mf, g.blocks[*b]).any(|l| cold.contains(&l)))
        .collect();
    if heads.is_empty() || heads.contains(&0) {
        return BTreeSet::new();
    }
    let all = reach(g, &BTreeSet::new());
    let warm = reach(g, &heads);
    all.difference(&warm).copied().collect()
}

// TRLC-LINKS: REQ-TC-465
/// The labels a block `(s, e)` starts with.
fn block_labels(mf: &MFunc, (s, e): (usize, usize)) -> impl Iterator<Item = u32> + '_ {
    leading_labels(&mf.insts, (s, e))
}

// TRLC-LINKS: REQ-TC-465
/// The blocks reachable from the entry block without entering one of `stop`.
fn reach(g: &Cfg, stop: &BTreeSet<usize>) -> BTreeSet<usize> {
    let mut seen = BTreeSet::from([0]);
    let mut todo = vec![0];
    while let Some(b) = todo.pop() {
        let next: Vec<usize> = g.succs[b]
            .iter()
            .copied()
            .filter(|s| !stop.contains(s) && seen.insert(*s))
            .collect();
        todo.extend(next);
    }
    seen
}

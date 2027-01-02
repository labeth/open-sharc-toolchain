// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Run fusion: the lane work of a later straight-line run moves up into an earlier one, so one
//! SIMD region holds both (one region per loop pass instead of one per band pair, research
//! asm-ref/trk/GAP2.md rows A1 and C: trk's second band pair sits after the first pair's event
//! bookkeeping, whose stores and branches keep PEYEN from staying set across it).
//!
//! The later run `b` must execute exactly when the earlier run `a` does: `a`'s block dominates
//! `b`'s, and every path from `a` reaches `b` before it leaves the iteration (no path back to `a`,
//! to a loop end or out of the function avoids `b`). The operations that move are `b`'s pairing
//! ([`super::Run::grow`]) with everything in `b` they depend on; they go, in their order, right
//! before `a`'s last flag writer. Nothing on the way (the rest of `a`'s block from there, every
//! block between, `b`'s block up to `b`, the operations of `b` that stay) may define what they
//! read, read or define what they define, store to a word they access or access a word they
//! store (address spans, [`crate::addrspan`]), call, or depend on flags they would change. Each
//! operation then reads and writes the same values and words as before: the code computes the
//! same.

use super::deps::RunSpans;
use super::Run;
use crate::mir::{MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// Maximum combined lane-work instructions for run fusion (larger pairs split back into two
/// regions anyway, losing paired ops on the hoisted run).
const MAX_FUSE_OPS: usize = 160;

/// A straight-line run: start, length, identifier ([`super::runs`]).
type RunAt = (usize, usize, u32);

/// The code between the insertion point and the moved operations' places, and what it does.
struct Between {
    defs: BTreeSet<Reg>,
    uses: BTreeSet<Reg>,
    /// Instruction indices of its memory accesses.
    mem: Vec<usize>,
    /// Flag groups it reads.
    reads: BTreeSet<u8>,
    /// It holds a call, an unknown instruction or a mode switch.
    opaque: bool,
}

// TRLC-LINKS: REQ-TC-356
/// Moves the lane work of later runs into earlier ones where `want` accepts the earlier run's
/// first stage and its build mode allows fusion; the identifiers of the runs that grew.
pub(super) fn fuse(mf: &mut MFunc, want: &dyn Fn(u32) -> bool) -> Vec<u32> {
    let mut grown = Vec::new();
    let mut tried: BTreeSet<(u32, u32)> = BTreeSet::new();
    loop {
        let runs = super::runs(mf);
        let ctx = Ctx {
            mf,
            g: crate::regalloc::cfg(mf),
            spans: RunSpans::new(mf),
            work: std::cell::RefCell::new(BTreeMap::new()),
        };
        let next = candidates(&runs)
            .filter(|(a, _)| want(a.2) && !super::no_fusion(a.2))
            .filter(|(a, b)| tried.insert((a.2, b.2)))
            .find_map(|(a, b)| plan(&ctx, (a, b)).map(|m| (a, m)));
        let Some((a, moved)) = next else {
            return grown;
        };
        apply(mf, moved);
        grown.push(a.2);
    }
}

/// One round of [`fuse`]: the function, its control flow, its address spans, and each run's
/// lane work ([`movable`], computed once per run).
struct Ctx<'a> {
    mf: &'a MFunc,
    g: crate::regalloc::Cfg,
    spans: RunSpans<'a>,
    work: std::cell::RefCell<BTreeMap<usize, Option<std::rc::Rc<Work>>>>,
}

impl Ctx<'_> {
    // TRLC-LINKS: REQ-TC-356, REQ-TC-470, REQ-TC-540
    /// The lane work of run `r` ([`movable`]), computed once per round.
    fn lane_work(&self, r: RunAt) -> Option<std::rc::Rc<Work>> {
        if let Some(w) = self.work.borrow().get(&r.0) {
            return w.clone();
        }
        let w = movable(self, r).map(std::rc::Rc::new);
        self.work.borrow_mut().insert(r.0, w.clone());
        w
    }
}

/// The lane work of a run: its paired operations with their partners, the data dependences
/// in the run, and its last flag writers (all run-relative indices).
struct Work {
    start: usize,
    partner: BTreeMap<usize, usize>,
    pred: Vec<Vec<usize>>,
    flag_last: Vec<usize>,
}

impl Work {
    // TRLC-LINKS: REQ-TC-356
    /// The paired operations and everything in the run they depend on.
    fn closure(&self, pairs: impl Iterator<Item = usize>) -> BTreeSet<usize> {
        let mut keep: BTreeSet<usize> = BTreeSet::new();
        let mut work: Vec<usize> = pairs.collect();
        while let Some(k) = work.pop() {
            if keep.insert(k) {
                work.extend(self.pred[k].iter().copied());
            }
        }
        keep
    }

    // TRLC-LINKS: REQ-TC-356
    /// Every lane operation with its dependences, as sorted indices in `mf`.
    fn all(&self) -> Vec<usize> {
        let keep = self.closure(self.partner.keys().copied());
        keep.into_iter().map(|k| k + self.start).collect()
    }

    // TRLC-LINKS: REQ-TC-356
    /// The pairs that can pass the code `bw` (neither operation nor anything it depends on in
    /// the run reads, defines or accesses what the code between defines, uses or stores, and
    /// every flag reader moves with the writer it reads), with their dependences, as sorted
    /// indices in `mf`; `None` if no pair can.
    fn passing(&self, ctx: &Ctx, bw: &Between) -> Option<Vec<usize>> {
        let mf = ctx.mf;
        let ops = &mf.insts[self.start..self.start + self.pred.len()];
        let mut pinned: Vec<bool> = (0..ops.len())
            .map(|k| {
                let i = k + self.start;
                !registers_ok(&mf.insts[i], bw)
                    || !memory_ok(mf, (i, &bw.mem), (&ctx.spans, &bw.defs))
            })
            .collect();
        loop {
            let keep = self.free(&pinned);
            let pins = flag_pins(ops, &self.flag_last, &keep);
            if pins.is_empty() {
                return (!keep.is_empty())
                    .then(|| keep.into_iter().map(|k| k + self.start).collect());
            }
            for k in pins {
                pinned[k] = true;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-356
    /// The pairs none of whose operations is `pinned` or depends on one, with their
    /// dependences.
    fn free(&self, pinned: &[bool]) -> BTreeSet<usize> {
        let mut stuck = pinned.to_vec();
        for k in 0..stuck.len() {
            stuck[k] |= self.pred[k].iter().any(|j| stuck[*j]);
        }
        let free = self
            .partner
            .iter()
            .filter(|(x, y)| !stuck[**x] && !stuck[**y])
            .map(|(x, _)| *x);
        self.closure(free)
    }
}

/// The operations to move: their indices in `mf` and where they go.
struct Move {
    ops: Vec<usize>,
    at: usize,
}

// TRLC-LINKS: REQ-TC-356
/// Every earlier run with every later one.
fn candidates(runs: &[RunAt]) -> impl Iterator<Item = (RunAt, RunAt)> + '_ {
    runs.iter()
        .enumerate()
        .flat_map(move |(i, a)| runs[i + 1..].iter().map(move |b| (*a, *b)))
}

// TRLC-LINKS: REQ-TC-356
/// The move of `b`'s lane work into `a`, if `b` runs exactly when `a` does and the move is
/// legal ([`Between`]).
fn plan(ctx: &Ctx, (a, b): (RunAt, RunAt)) -> Option<Move> {
    let (mf, g) = (ctx.mf, &ctx.g);
    let block = |i: usize| g.blocks.iter().position(|(s, e)| *s <= i && i < *e);
    let (ba, bb) = (block(a.0 + a.1 - 1)?, block(b.0)?);
    if ba == bb || !dominates(g, ba, bb) || repeats_without(g, bb, ba) {
        return None;
    }
    let gap = always_reaches(g, ba, bb)?;
    let at = insertion(mf, a)?;
    // The code on the way: `a` from the insertion point to the end of its block (what follows
    // the run there too), the blocks between, and `b`'s block up to the run (a call before
    // `b` in its block, for example).
    let mut common: Vec<usize> = (at..g.blocks[ba].1).collect();
    common.extend(gap.iter().flat_map(|k| g.blocks[*k].0..g.blocks[*k].1));
    common.extend(g.blocks[bb].0..b.0);
    let bw = summary(mf, &common);
    // Only a run with lane work of its own takes more: the gain is one region instead of two.
    // Skip fusing two already-large runs whose combined work would exceed a single SIMD region
    // and split right back into two regions (losing paired ops on the second run).
    let a_ops = ctx.lane_work(a)?.all();
    let ops = ctx.lane_work(b)?.passing(ctx, &bw)?;
    if a_ops.len() + ops.len() > fuse_cap() {
        return None;
    }
    legal(ctx, (&ops, bw), (b, at)).then_some(Move { ops, at })
}

// TRLC-LINKS: REQ-TC-356
/// [`MAX_FUSE_OPS`], or `SHARC_CC_FUSE_CAP` (experiments: trk's two band pairs fuse from 253).
fn fuse_cap() -> usize {
    std::env::var("SHARC_CC_FUSE_CAP")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(MAX_FUSE_OPS)
}

// TRLC-LINKS: REQ-TC-356
/// Block `a` dominates block `b`: no path from the entry reaches `b` without `a`.
pub(crate) fn dominates(g: &crate::regalloc::Cfg, a: usize, b: usize) -> bool {
    let mut seen = vec![false; g.blocks.len()];
    let mut work = vec![0usize];
    while let Some(k) = work.pop() {
        if k == a || std::mem::replace(&mut seen[k], true) {
            continue;
        }
        if k == b {
            return false;
        }
        work.extend(g.succs[k].iter().copied());
    }
    true
}

// TRLC-LINKS: REQ-TC-356
/// Block `b` can run again without block `a` running in between (`b` in a loop that does not
/// hold `a`): then it may run more often than `a`.
fn repeats_without(g: &crate::regalloc::Cfg, b: usize, a: usize) -> bool {
    let mut seen = vec![false; g.blocks.len()];
    let mut work: Vec<usize> = g.succs[b].clone();
    while let Some(k) = work.pop() {
        if k == a || std::mem::replace(&mut seen[k], true) {
            continue;
        }
        if k == b {
            return true;
        }
        work.extend(g.succs[k].iter().copied());
    }
    false
}

// TRLC-LINKS: REQ-TC-356
/// The blocks on the paths from `a` to `b`, if every path from `a` reaches `b` before it comes
/// back to `a` or an earlier block (the loop's next pass) or ends.
fn always_reaches(g: &crate::regalloc::Cfg, a: usize, b: usize) -> Option<BTreeSet<usize>> {
    let mut seen = BTreeSet::new();
    let mut work: Vec<usize> = g.succs[a].clone();
    while let Some(k) = work.pop() {
        if k == b || !seen.insert(k) {
            continue;
        }
        if k <= a || g.succs[k].is_empty() {
            return None;
        }
        work.extend(g.succs[k].iter().copied());
    }
    Some(seen)
}

// TRLC-LINKS: REQ-TC-356, REQ-TC-540
/// The lane work of run `b` (its pairing and the data dependences in `b`); `None` if it pairs
/// nothing.
fn movable(ctx: &Ctx, b: RunAt) -> Option<Work> {
    let mf = ctx.mf;
    let run = Run::new(mf, (b.0, b.1, true), ctx.spans.clone());
    let ops = run.ops;
    let p = run.grow();
    if p.role.is_empty() {
        return None;
    }
    // What the pairing needs through registers and memory; flags are checked apart (a moved
    // writer goes above the staying writers whose flags the staying readers read).
    let mut pred = vec![Vec::new(); ops.len()];
    for (x, y) in super::deps::data_deps(ops, &ctx.spans, &run.span) {
        pred[y].push(x);
    }
    let partner = p
        .role
        .iter()
        .map(|(k, r)| match r {
            super::Role::Lane0(o) | super::Role::Lane1(o) => (*k, *o),
        })
        .collect();
    Some(Work {
        start: b.0,
        partner,
        pred,
        flag_last: run.flag_last.clone(),
    })
}

// TRLC-LINKS: REQ-TC-356
/// The operations of the run `ops` that must stay for the flags to keep their readers when
/// `moved` moves: the writer a staying reader reads (per flag group: a multiplier operation
/// moving past an ALU compare and its conditional changes nothing they read), a moving reader
/// whose writer stays or is before the run, and a moving last writer of the flags read after
/// the run (`flag_last`). Empty when the move keeps every flag reader's writer.
fn flag_pins(ops: &[MI], flag_last: &[usize], moved: &BTreeSet<usize>) -> Vec<usize> {
    let mut pins: Vec<usize> = flag_last
        .iter()
        .copied()
        .filter(|k| moved.contains(k))
        .collect();
    let readers = (0..ops.len()).filter(|k| crate::blockdeps::reads_flags(&ops[*k]));
    let reads = readers.flat_map(|k| {
        super::deps::flags_read(&ops[k])
            .into_iter()
            .map(move |g| (k, writer_of(ops, k, g)))
    });
    pins.extend(reads.filter_map(|(k, w)| pin(moved, k, w)));
    pins
}

// TRLC-LINKS: REQ-TC-356
/// The last operation before `k` in `ops` that writes flag group `g`.
fn writer_of(ops: &[MI], k: usize, g: u8) -> Option<usize> {
    (0..k)
        .rev()
        .find(|j| crate::sched::flags_written(&ops[*j]).contains(&g))
}

// TRLC-LINKS: REQ-TC-356
/// The operation that must stay for reader `k` to keep reading writer `w` ([`flag_pins`]):
/// the reader when it moves and its writer does not (or is before the run), the writer when
/// it moves and the reader stays.
fn pin(moved: &BTreeSet<usize>, k: usize, w: Option<usize>) -> Option<usize> {
    let w_moves = w.is_some_and(|j| moved.contains(&j));
    match (moved.contains(&k), w_moves) {
        (true, false) => Some(k),
        (false, true) => w,
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-356
/// Where the moved operations go in run `a`: before its last flag writer (the flags `a` leaves
/// to its branch then still come from `a`). Not before one that also reads flags (`IF GE Rn =
/// Rx - Ry`): those of the moved operations would come between it and its compare.
fn insertion(mf: &MFunc, a: RunAt) -> Option<usize> {
    let ops = &mf.insts[a.0..a.0 + a.1];
    let last = (0..ops.len())
        .rev()
        .filter(|k| !crate::blockdeps::reads_flags(&ops[*k]))
        .find(|k| !crate::sched::flags_written(&ops[*k]).is_empty());
    last.map(|k| a.0 + k)
}

// TRLC-LINKS: REQ-TC-356, REQ-TC-540
/// The moved operations `ops` keep every dependence on the code `between` them and their
/// new place (registers, memory, flags; no call or unknown instruction there).
fn legal(ctx: &Ctx, (ops, mut bw): (&[usize], Between), (b, at): (RunAt, usize)) -> bool {
    let (mf, spans) = (ctx.mf, &ctx.spans);
    if bw.opaque || !flags_kept(mf, ops, (&bw, at)) {
        return false;
    }
    // Each moved operation passes the code of `a` and the blocks between, and the operations of
    // `b` before it that stay.
    let last = ops.last().copied().unwrap_or(b.0);
    (b.0..=last).all(|i| {
        let moved = ops.binary_search(&i).is_ok();
        if !moved {
            note(mf, &mut bw, i);
        }
        !moved
            || (registers_ok(&mf.insts[i], &bw) && memory_ok(mf, (i, &bw.mem), (spans, &bw.defs)))
    })
}

// TRLC-LINKS: REQ-TC-356
/// The flag groups the moved operations `ops` write are rewritten by `a`'s last flag writer (at
/// `at`, on every path after the move) or read nowhere in the code between.
fn flags_kept(mf: &MFunc, ops: &[usize], (bw, at): (&Between, usize)) -> bool {
    let rewritten = crate::sched::flags_written(&mf.insts[at]);
    ops.iter().all(|k| {
        let w = crate::sched::flags_written(&mf.insts[*k]);
        w.iter()
            .all(|g| rewritten.contains(g) || !bw.reads.contains(g))
    })
}

// TRLC-LINKS: REQ-TC-356
/// What the code at `idx` does ([`Between`]).
fn summary(mf: &MFunc, idx: &[usize]) -> Between {
    let mut bw = Between {
        defs: BTreeSet::new(),
        uses: BTreeSet::new(),
        mem: Vec::new(),
        reads: BTreeSet::new(),
        opaque: false,
    };
    for &i in idx {
        note(mf, &mut bw, i);
    }
    bw
}

// TRLC-LINKS: REQ-TC-356
/// Instruction `i` added to the code between.
fn note(mf: &MFunc, bw: &mut Between, i: usize) {
    let mi = &mf.insts[i];
    let (d, u) = mi.defs_uses();
    bw.defs.extend(d);
    bw.uses.extend(u);
    bw.opaque |= opaque(mi);
    bw.reads.extend(super::deps::flags_read(mi));
    if access(mi).is_some() {
        bw.mem.push(i);
    }
}

// TRLC-LINKS: REQ-TC-356
/// An instruction whose effects the move cannot see through: a call, a mode or system register
/// write, inline assembly, a SIMD region, a nested loop.
fn opaque(mi: &MI) -> bool {
    let plain = crate::sched::straight_op(mi)
        || matches!(
            mi,
            MI::Label(_) | MI::Jump(_, _, false) | MI::Loc(..) | MI::Nop | MI::Use(_) | MI::Def(_)
        );
    !plain
}

// TRLC-LINKS: REQ-TC-356
/// `mi` reads nothing the code between defines and defines nothing it reads or defines.
fn registers_ok(mi: &MI, bw: &Between) -> bool {
    let (d, u) = mi.defs_uses();
    u.iter().all(|r| !bw.defs.contains(r))
        && d.iter()
            .all(|r| !bw.defs.contains(r) && !bw.uses.contains(r))
}

// TRLC-LINKS: REQ-TC-356
/// The access of instruction `k` (if any) and every access `mem` between, one of them a
/// store, touch provably different words.
fn memory_ok(
    mf: &MFunc,
    (k, mem): (usize, &[usize]),
    (spans, defs): (&RunSpans, &BTreeSet<Reg>),
) -> bool {
    let Some((a, store)) = access(&mf.insts[k]) else {
        return true;
    };
    mem.iter().all(|&j| {
        let Some((c, other)) = access(&mf.insts[j]) else {
            return true;
        };
        !(store || other) || apart(spans, (a, c), defs)
    })
}

// TRLC-LINKS: REQ-TC-356
/// The address of a load or store and whether it stores.
fn access(mi: &MI) -> Option<(&crate::mir::Addr, bool)> {
    match mi {
        MI::Ld(_, _, a) | MI::LdC(_, _, a) => Some((a, false)),
        MI::St(_, _, a) | MI::StC(_, _, a) => Some((a, true)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-356
/// Two addresses touch different words: one pointer that the code between leaves alone at
/// different offsets, or address spans apart.
fn apart(
    spans: &RunSpans,
    (a, c): (&crate::mir::Addr, &crate::mir::Addr),
    defs: &BTreeSet<Reg>,
) -> bool {
    use crate::mir::Addr;
    if let (Addr::Off(p, o), Addr::Off(q, r)) = (a, c) {
        if p == q && !defs.contains(p) {
            return o != r;
        }
    }
    spans.apart_access((a, spans.of(a)), (c, spans.of(c)))
}

// TRLC-LINKS: REQ-TC-356
/// Moves the operations of `m` to its insertion point, in their order.
fn apply(mf: &mut MFunc, m: Move) {
    let moved: BTreeMap<usize, MI> = m.ops.iter().map(|k| (*k, mf.insts[*k].clone())).collect();
    for k in m.ops.iter().rev() {
        mf.insts.remove(*k);
    }
    let at = m.at;
    mf.insts.splice(at..at, moved.into_values());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::regalloc::Cfg;

    /// Blocks 0..n, one instruction each, with these successors.
    fn cfg(succs: &[&[usize]]) -> Cfg {
        Cfg {
            blocks: (0..succs.len()).map(|k| (k, k + 1)).collect(),
            succs: succs.iter().map(|s| s.to_vec()).collect(),
        }
    }

    // TRLC-LINKS: REQ-TC-356
    #[test]
    fn a_diamond_between_two_runs_is_control_equivalent() {
        // 0 entry, 1 = a, diamond 2 | 3, 4 = b, 5 loop end back to 1, 6 exit.
        let g = cfg(&[&[1], &[2, 3], &[4], &[4], &[5], &[1, 6], &[]]);
        assert!(dominates(&g, 1, 4));
        assert_eq!(always_reaches(&g, 1, 4), Some([2, 3].into_iter().collect()));
        assert!(!repeats_without(&g, 4, 1));
    }

    // TRLC-LINKS: REQ-TC-356
    /// `COMP; IF GE d = a - b`: moved operations go before the compare.
    #[test]
    fn nothing_moves_between_a_compare_and_its_conditional_computation() {
        use crate::mir::{Cc, Comp, Op2};
        let (a, b, d) = (Reg::R(1), Reg::R(2), Reg::R(3));
        let mf = MFunc {
            insts: vec![
                MI::Nop,
                MI::Comp(None, Comp::Comp(a, b)),
                MI::Comp(Some(Cc::Ge), Comp::Op2(Op2::Sub, d, a, b)),
            ],
            ..Default::default()
        };
        assert_eq!(insertion(&mf, (0, 3, 0)), Some(1));
    }

    // TRLC-LINKS: REQ-TC-356
    #[test]
    fn a_branch_around_b_or_a_loop_around_b_keeps_the_runs_apart() {
        // 1 = a may skip b (1 -> 3).
        let skip = cfg(&[&[1], &[2, 3], &[3], &[1, 4], &[]]);
        assert_eq!(always_reaches(&skip, 1, 2), None);
        // b (2) in an inner loop 2 -> 3 -> 2 that does not hold a (1).
        let inner = cfg(&[&[1], &[2], &[3], &[2, 4], &[]]);
        assert!(dominates(&inner, 1, 2));
        assert!(repeats_without(&inner, 2, 1));
        // b reachable from the entry without a.
        let side = cfg(&[&[1, 2], &[2], &[]]);
        assert!(!dominates(&side, 1, 2));
    }
}

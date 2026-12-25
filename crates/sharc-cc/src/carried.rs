// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-REGALLOC
//! One home per loop-carried value: splitting the old value of a carried register at the
//! definition of its new value, so that the two share one register (or one spill slot) and
//! the copy at the loop latch disappears.
//!
//! A loop-carried value reaches the allocator as a header register `p` and the copy
//! `p = x` at the latch, `x` being the value of the next iteration. Code generated from Faust
//! (and most filter code) reads the old value after it has computed the new one
//! (`fRec8[0] = c * t - fRec8[1]; u = k * fRec8[1]`), so `p` and `x` interfere and copy
//! coalescing ([`crate::regalloc::coalesce`]) keeps them apart. Under register pressure both
//! are then spilled to two slots and the latch copies every carried word from one slot to the
//! other: a load and a store that pack with nothing (trk: 106 such copies per sample).
//!
//! Where the interference is confined to one block, from the definition of `x` at `a` to
//! the last read of `p` in that block, the split inserts `p2 = p` right before `a` and lets
//! the later reads in the block read `p2`. Then `p` ends at `a`, `p` and `x` no longer
//! interfere and coalescing merges them: one location per carried value, as in hand-written
//! code that keeps a filter state in one memory word. `p2` is short-lived (the reads of the
//! old value right after the new one is made) and usually stays in a register.
//!
//! The split is applied only in blocks where more data registers are live at some point than
//! the register file holds (the latch copy is then a slot-to-slot copy, not a register move).
//! It is exact: `p` is not written between `a` and the reads that now read `p2`, so `p2`
//! equals `p` at each of them (checked again by the allocation checker, crate::racheck).
//!
//! Before that, [`sink_exit_copies`] moves the latch copies of store-only promoted words
//! (Faust's `fRec[0]`: written in the loop, read only after it) behind the hardware loop.

use crate::mir::{Class, MFunc, Reg, MI};
use crate::regalloc::{cfg, segments, Cfg};
use std::collections::{BTreeMap, BTreeSet};

/// Data registers of the register file (R0-R15).
const R_FILE: usize = 16;

/// Live segments per register ([`crate::regalloc::segments`]).
type Segs = BTreeMap<Reg, Vec<(usize, usize)>>;

/// What copy coalescing ([`crate::regalloc::coalesce`]) must know of the splits.
#[derive(Debug, Default)]
pub struct Carried {
    /// The old values split off (`p2`): never merged back into `p`.
    pub apart: BTreeSet<u32>,
    /// The split header registers (`p`): their latch copy `p = x` is merged with `x` also
    /// where `x` stays live after the copy (both hold the same value there).
    pub joined: BTreeSet<u32>,
}

/// One planned split: copy `p` into `p2` before instruction `at`, then rename the reads of
/// `p` in the instructions `at + 1 ..= last`.
struct Split {
    at: usize,
    last: usize,
    p: u32,
}

// TRLC-LINKS: REQ-TC-252
/// Whether the rewrites of this module are switched off (`SHARC_CC_NO_CARRIED_SPLIT`).
fn off() -> bool {
    std::env::var_os("SHARC_CC_NO_CARRIED_SPLIT").is_some()
}

// TRLC-LINKS: REQ-TC-252
/// Splits the carried registers of the blocks under register pressure (module
/// documentation). Returns what copy coalescing must know ([`Carried`]).
pub fn split_carried(mf: &mut MFunc, origin: &mut Vec<Option<usize>>) -> Carried {
    if off() {
        return Carried::default();
    }
    let plan = plan(mf);
    apply(mf, origin, &plan)
}

// TRLC-LINKS: REQ-TC-252
/// Moves the copies `q = s` of a hardware loop body whose destination the body never reads or
/// writes otherwise to just after the loop, as `q = p`, where `p = s` is another copy of the
/// body: the value of `q` only matters where the loop is left, and there `p` holds it. Such
/// copies appear when a promoted word is only stored in the loop (Faust's `fRec[0]`): its
/// header register carries the stored value to the write-back after the loop, next to the
/// word's old value `p` (`fRec[1]`). Valid when no jump leaves the body (it is left only at its
/// end), and neither `s` (after `q = s`) nor `p` (after `p = s`) is written up to the end, so
/// after the last iteration `p` holds what `q` would; a zero-trip path never enters the body
/// and keeps `q` from before the loop. Reading `p` rather than `s` keeps `s` dead at the end
/// of the body.
pub fn sink_exit_copies(mf: &mut MFunc) {
    if off() {
        return;
    }
    let simd = simd_positions(mf);
    let mut moves: Vec<(usize, usize, MI)> = Vec::new();
    for body in do_loops(mf) {
        moves.extend(body.sinkable(&simd));
    }
    if !moves.is_empty() {
        move_copies(mf, &moves);
    }
}

// TRLC-LINKS: REQ-TC-252
/// Removes the instructions `moves.0` and puts `moves.2` right after `moves.1`.
fn move_copies(mf: &mut MFunc, moves: &[(usize, usize, MI)]) {
    let gone: BTreeSet<usize> = moves.iter().map(|m| m.0).collect();
    let mut after: BTreeMap<usize, Vec<MI>> = BTreeMap::new();
    for (_, end, mi) in moves {
        after.entry(*end).or_default().push(mi.clone());
    }
    let old = std::mem::take(&mut mf.insts);
    for (i, mi) in old.into_iter().enumerate() {
        if !gone.contains(&i) {
            mf.insts.push(mi);
        }
        mf.insts.extend(after.remove(&i).unwrap_or_default());
    }
}

/// A hardware loop body: the function, the index of its `Do` and of its `LoopEnd`.
struct Body<'a> {
    mf: &'a MFunc,
    start: usize,
    end: usize,
}

// TRLC-LINKS: REQ-TC-252
/// The hardware loops left only at their end.
fn do_loops(mf: &MFunc) -> Vec<Body<'_>> {
    let mut out = Vec::new();
    for (d, mi) in mf.insts.iter().enumerate() {
        let MI::Do(_, l) = mi else { continue };
        let end = (d + 1..mf.insts.len()).find(|e| mf.insts[*e] == MI::LoopEnd(*l));
        let body = end.map(|end| Body { mf, start: d, end });
        out.extend(body.filter(|b| !b.leaves()));
    }
    out
}

impl Body<'_> {
    // TRLC-LINKS: REQ-TC-252
    /// Whether control can leave the body other than at its end (a jump to a label outside it,
    /// an indirect jump, a return, a nested hardware loop).
    fn leaves(&self) -> bool {
        let body = &self.mf.insts[self.start + 1..self.end];
        let labels: BTreeSet<u32> = body
            .iter()
            .filter_map(|m| match m {
                MI::Label(x) => Some(*x),
                _ => None,
            })
            .collect();
        body.iter().any(|m| match m {
            MI::Jump(_, t, _) => !labels.contains(t),
            MI::JumpInd(..) | MI::Ret | MI::Rti | MI::RestoreRet(_) | MI::Do(..) => true,
            _ => false,
        })
    }

    // TRLC-LINKS: REQ-TC-252
    /// The copies to move behind the loop: (index, loop end, the new copy). A copy that another
    /// one is read from after the loop stays in the body.
    fn sinkable(&self, simd: &[bool]) -> Vec<(usize, usize, MI)> {
        let mut stays = BTreeSet::new();
        let mut out: Vec<(usize, usize, MI)> = Vec::new();
        for m in (self.start + 1..self.end).filter(|m| !simd[*m]) {
            let Some((q, s)) = self.copy(m).filter(|_| !stays.contains(&m)) else {
                continue;
            };
            let kept = |k: &usize| !out.iter().any(|moved| moved.0 == *k);
            let Some((k, p)) = self.sink_source(m, (q, s), kept) else {
                continue;
            };
            stays.insert(k);
            out.push((m, self.end, MI::Mov(None, Reg::V(q), Reg::V(p))));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-252
    /// The copy `q = s` at `m` between two different data registers.
    fn copy(&self, m: usize) -> Option<(u32, u32)> {
        let MI::Mov(None, Reg::V(q), Reg::V(s)) = self.mf.insts[m] else {
            return None;
        };
        let ok = q != s && candidate(self.mf, q) && candidate(self.mf, s);
        ok.then_some((q, s))
    }

    // TRLC-LINKS: REQ-TC-252
    /// The copy `p = s` (its index and `p`) that the copy `q = s` at `m` can be read from after
    /// the loop, among those that are `kept` in the body: `q` referred to by no other body
    /// instruction, and both copies in the straight end of the body that every iteration runs,
    /// with neither `s` (after the first of the two) nor `p` (after its copy) written up to the
    /// end.
    fn sink_source(
        &self,
        m: usize,
        (q, s): (u32, u32),
        kept: impl Fn(&usize) -> bool,
    ) -> Option<(usize, u32)> {
        let alone = (self.start + 1..self.end).all(|i| i == m || !self.refers(i, q));
        if !alone || !self.straight(m) {
            return None;
        }
        (self.start + 1..self.end)
            .filter(kept)
            .find_map(|k| Some((k, self.partner(k, (m, q, s))?)))
    }

    // TRLC-LINKS: REQ-TC-252
    /// `p` if the instruction at `k` is a copy `p = s` (for the copy `q = s` at `m`) in the
    /// straight end of the body, with `s` unwritten after the first of the two and `p` after `k`.
    fn partner(&self, k: usize, (m, q, s): (usize, u32, u32)) -> Option<u32> {
        let (p, x) = self.copy(k).filter(|(p, x)| *x == s && *p != q)?;
        let kept = self.unwritten(k.min(m), x) && self.unwritten(k, p);
        (kept && self.straight(k)).then_some(p)
    }

    // TRLC-LINKS: REQ-TC-252
    /// Whether instruction `i` reads or writes `v`.
    fn refers(&self, i: usize, v: u32) -> bool {
        let (d, u) = self.mf.insts[i].defs_uses();
        d.contains(&Reg::V(v)) || u.contains(&Reg::V(v))
    }

    // TRLC-LINKS: REQ-TC-252
    /// Whether no instruction after `i` up to the end writes `v`.
    fn unwritten(&self, i: usize, v: u32) -> bool {
        (i + 1..self.end).all(|j| !self.mf.insts[j].defs_uses().0.contains(&Reg::V(v)))
    }

    // TRLC-LINKS: REQ-TC-252
    /// Whether no label or jump lies from `i` to the end: `i` is in the block that ends the
    /// body, which every iteration runs to its end.
    fn straight(&self, i: usize) -> bool {
        (i..self.end).all(|j| !matches!(self.mf.insts[j], MI::Label(_) | MI::Jump(..)))
    }
}

// TRLC-LINKS: REQ-TC-252
/// The splits to make: one per latch copy `p = x` whose interference with `x` qualifies.
fn plan(mf: &MFunc) -> Vec<Split> {
    let g = cfg(mf);
    let seg = segments(mf, &g);
    let block_of = block_index(mf, &g);
    let ctx = Ctx {
        mf,
        seg: &seg,
        block_of: &block_of,
        simd: simd_positions(mf),
        hot: pressured_blocks(mf, &seg, &block_of),
    };
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for i in 0..mf.insts.len() {
        let s = ctx
            .copy_at(i)
            .and_then(|(p, x)| ctx.split_for(p, x, 2 * i + 1));
        if let Some(s) = s.filter(|s| seen.insert(s.p)) {
            out.push(s);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-252
/// A data register that copy coalescing may merge: R class, one word, no preference.
fn candidate(mf: &MFunc, v: u32) -> bool {
    let plain = !mf.prefs.contains_key(&v) && !mf.circ.contains(&v);
    mf.vclass[v as usize] == Class::R && !mf.wide.contains(&v) && plain
}

/// What the split decision of one copy reads.
struct Ctx<'a> {
    mf: &'a MFunc,
    seg: &'a Segs,
    block_of: &'a [usize],
    simd: Vec<bool>,
    hot: BTreeSet<usize>,
}

impl Ctx<'_> {
    // TRLC-LINKS: REQ-TC-252
    /// The copy `p = x` at `i` between two different mergeable data registers.
    fn copy_at(&self, i: usize) -> Option<(u32, u32)> {
        let MI::Mov(None, Reg::V(p), Reg::V(x)) = self.mf.insts[i] else {
            return None;
        };
        let ok = p != x && candidate(self.mf, p) && candidate(self.mf, x);
        ok.then_some((p, x))
    }

    // TRLC-LINKS: REQ-TC-252
    /// The split for the copy `p = x`: the positions where both are live lie in one block
    /// under register pressure, start at an instruction `a` (not in a SIMD region) defining
    /// `x` and not `p`, and `p` is not written after `a` up to the last of them. The overlap
    /// that starts at the copy itself (`copy_def`) is none: there `p` holds `x`'s value
    /// ([`crate::regalloc::interferes`]).
    fn split_for(&self, p: u32, x: u32, copy_def: usize) -> Option<Split> {
        let both = overlap(
            self.seg.get(&Reg::V(p))?,
            self.seg.get(&Reg::V(x))?,
            copy_def,
        );
        let lo = both.iter().map(|o| o.0).min()?;
        let hi = both.iter().map(|o| o.1).max()?;
        let (a, last) = (lo / 2, hi / 2);
        let placed = lo % 2 == 1 && self.placed(a, last) && !self.shifted(last, p);
        (placed && self.starts_new(a, last, (p, x))).then_some(Split { at: a, last, p })
    }

    // TRLC-LINKS: REQ-TC-252
    /// Whether instructions `a < last` lie in one block under register pressure, `a` outside a
    /// SIMD region.
    fn placed(&self, a: usize, last: usize) -> bool {
        let one_block = last > a && self.block_of[a] == self.block_of[last];
        one_block && self.hot.contains(&self.block_of[a]) && !self.simd[a]
    }

    // TRLC-LINKS: REQ-TC-252
    /// Whether the last read of `p` is a copy of it (a shift register: `q = p` at the latch).
    /// The old value then lives to the latch anyway, and the split would only lengthen it.
    fn shifted(&self, last: usize, p: u32) -> bool {
        matches!(self.mf.insts[last], MI::Mov(None, Reg::V(_), Reg::V(s)) if s == p)
    }

    // TRLC-LINKS: REQ-TC-252
    /// Whether instruction `a` defines `x` and not `p`, and `p` is not written up to `last`.
    fn starts_new(&self, a: usize, last: usize, (p, x): (u32, u32)) -> bool {
        let defines = |i: usize, v: u32| self.mf.insts[i].defs_uses().0.contains(&Reg::V(v));
        let fresh = defines(a, x) && !defines(a, p);
        fresh && !((a + 1)..=last).any(|i| defines(i, p))
    }
}

// TRLC-LINKS: REQ-TC-252
/// The position ranges where two sets of live segments overlap, but for a range starting
/// at `copy_def`.
fn overlap(a: &[(usize, usize)], b: &[(usize, usize)], copy_def: usize) -> Vec<(usize, usize)> {
    a.iter()
        .flat_map(|x| b.iter().map(move |y| (x.0.max(y.0), x.1.min(y.1))))
        .filter(|(s, e)| s <= e && *s != copy_def)
        .collect()
}

// TRLC-LINKS: REQ-TC-252
/// The block of every instruction.
fn block_index(mf: &MFunc, g: &Cfg) -> Vec<usize> {
    let mut b = vec![0usize; mf.insts.len()];
    for (bi, (s, e)) in g.blocks.iter().enumerate() {
        b[*s..*e].fill(bi);
    }
    b
}

// TRLC-LINKS: REQ-TC-252
/// Whether each instruction may run in SIMD mode (a copy there would copy the PEy half
/// too): inside a region in layout order, or SIMD (or unknown) along the control flow.
fn simd_positions(mf: &MFunc) -> Vec<bool> {
    let (flow, _) = crate::simd::simd_states(mf);
    let mut on = false;
    let mut out = Vec::with_capacity(mf.insts.len());
    for (i, mi) in mf.insts.iter().enumerate() {
        out.push(on || flow[i] != Some(false));
        on = match mi {
            MI::SimdOn(..) => true,
            MI::SimdOff(..) => false,
            _ => on,
        };
    }
    out
}

// TRLC-LINKS: REQ-TC-252
/// Whether `r` is a data register (R class) for the pressure count.
fn is_data(mf: &MFunc, r: &Reg) -> bool {
    match r {
        Reg::V(n) => mf.vclass[*n as usize] == Class::R,
        Reg::R(_) => true,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-252
/// The blocks where more data registers (R class) are live at one position than the
/// register file holds.
fn pressured_blocks(mf: &MFunc, seg: &Segs, block_of: &[usize]) -> BTreeSet<usize> {
    let mut delta: BTreeMap<usize, i64> = BTreeMap::new();
    let data = seg.iter().filter(|(r, _)| is_data(mf, r));
    for s in data.flat_map(|(_, ss)| ss) {
        *delta.entry(s.0).or_default() += 1;
        *delta.entry(s.1 + 1).or_default() -= 1;
    }
    let mut live = 0i64;
    let mut out = BTreeSet::new();
    for (pos, d) in delta {
        live += d;
        let block = block_of.get(pos / 2).filter(|_| live > R_FILE as i64);
        out.extend(block.copied());
    }
    out
}

// TRLC-LINKS: REQ-TC-252
/// Inserts the copies and renames the reads; returns the registers made and split.
fn apply(mf: &mut MFunc, origin: &mut Vec<Option<usize>>, plan: &[Split]) -> Carried {
    let mut before: BTreeMap<usize, Vec<MI>> = BTreeMap::new();
    let mut made = Carried::default();
    for s in plan {
        let p2 = mf.vreg(Class::R);
        if let Reg::V(n) = p2 {
            made.apart.insert(n);
        }
        made.joined.insert(s.p);
        before
            .entry(s.at)
            .or_default()
            .push(MI::Mov(None, p2, Reg::V(s.p)));
        rename_reads(&mut mf.insts[s.at + 1..=s.last], Reg::V(s.p), p2);
    }
    let old = std::mem::take(&mut mf.insts);
    let old_origin = std::mem::take(origin);
    for (i, (mi, o)) in old.into_iter().zip(old_origin).enumerate() {
        let ins = before.remove(&i).unwrap_or_default();
        origin.extend(ins.iter().map(|_| None));
        mf.insts.extend(ins);
        mf.insts.push(mi);
        origin.push(o);
    }
    made
}

// TRLC-LINKS: REQ-TC-252
/// Lets the instructions read `to` where they read `from` (their writes stay).
fn rename_reads(insts: &mut [MI], from: Reg, to: Reg) {
    for mi in insts {
        mi.map_regs(&mut |r, def| if r == from && !def { to } else { r });
    }
}

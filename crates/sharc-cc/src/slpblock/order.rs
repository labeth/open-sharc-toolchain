// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The order of a SIMD region's instructions: program order, except that after a multiplier
//! operation the first ready ALU operation that does not depend on it comes next (and the
//! other way round), so the multifunction pairing ([`crate::mfpair`]) finds partners next to
//! each other (research asm-ref/trk/GAP2.md row A2: in program order trk's band-pair regions
//! offer almost none).
//!
//! An instruction goes after every instruction of the region it depends on through registers
//! or memory ([`super::deps::data_deps`]) and after the flag writer it reads. Flags are kept per
//! group by windows: once a writer whose flags a later instruction reads is placed, no other
//! writer of that group is placed until all its readers are, and a writer opens its window
//! only when every other writer of the group its readers depend on is placed. A reader whose
//! writer is outside the region goes before every writer of the group in the region, and the
//! region's last writer of a group stays its last. Every instruction therefore reads the same
//! registers, words and flags as in program order, and the region computes the same.

use super::{lane0_ops, Pairing, Run};
use std::collections::BTreeMap;

/// The flag-group constraints of the region's instructions (indices into its list).
struct Flags {
    /// Per instruction: the groups it writes.
    writes: Vec<Vec<u8>>,
    /// Per instruction: the groups it reads whose writer is in the region.
    reads: Vec<Vec<u8>>,
    /// Per instruction: the readers of its flags, by group.
    readers: Vec<BTreeMap<u8, Vec<usize>>>,
    /// Per instruction: the other writers of the groups it opens windows for that its readers
    /// depend on (placed first, or the window would wait for them forever).
    blockers: Vec<Vec<usize>>,
}

/// The list-scheduling state of [`interleave`] (and [`super::press`]).
pub(super) struct Sched {
    pub(super) pred: Vec<Vec<usize>>,
    pub(super) succ: Vec<Vec<usize>>,
    unit: Vec<Option<u8>>,
    fl: Flags,
    left: Vec<usize>,
    pub(super) done: Vec<bool>,
    /// Open flag windows: group to the readers still to be placed.
    open: BTreeMap<u8, Vec<usize>>,
}

thread_local! {
    /// The pressure-aware order is off ([`without_press`]).
    pub(crate) static PRESS_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// A region took the pressure-aware order and it differs from [`interleave`]'s
    /// ([`recording_press`]).
    static PRESS_USED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-341
/// `f` with every region in [`interleave`]'s order (the pressure-aware order off).
pub(crate) fn without_press<T>(f: impl FnOnce() -> T) -> T {
    let old = PRESS_OFF.with(|c| c.replace(true));
    let out = f();
    PRESS_OFF.with(|c| c.set(old));
    out
}

// TRLC-LINKS: REQ-TC-1392
/// Notes that a region took the pressure-aware order (on another thread, crate::orders).
pub(crate) fn note_press_used() {
    PRESS_USED.with(|c| c.set(true));
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-341
/// Whether the pressure-aware order is on (not [`without_press`]).
pub(crate) fn press_on() -> bool {
    !PRESS_OFF.with(std::cell::Cell::get)
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-341
/// `f`, and whether some region of it took a pressure-aware order other than
/// [`interleave`]'s (then the order without it is worth comparing).
pub(crate) fn recording_press<T>(f: impl FnOnce() -> T) -> (T, bool) {
    let old = PRESS_USED.with(|c| c.replace(false));
    let out = f();
    let used = PRESS_USED.with(|c| c.replace(old));
    PRESS_USED.with(|c| c.set(old || used));
    (out, used)
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-341
/// The instructions of region `p` (lane 0 with its lane 1 partner) in their emission order:
/// the register-pressure-aware order ([`super::press`]); [`interleave`]'s for a region that
/// computes addresses, inside [`without_press`] or with `SHARC_CC_SLP_PRESS=0`, program
/// order with `SHARC_CC_SLP_INTERLEAVE=0`.
pub(super) fn region_ops(run: &Run, p: &Pairing) -> Vec<(usize, usize)> {
    let ops: Vec<(usize, usize)> = lane0_ops(p).collect();
    if std::env::var_os("SHARC_CC_SLP_INTERLEAVE").is_some_and(|v| v == "0") {
        return ops;
    }
    let off = std::env::var_os("SHARC_CC_SLP_PRESS").is_some_and(|v| v == "0");
    let il = interleave(run, &ops);
    if off || PRESS_OFF.with(std::cell::Cell::get) || addresses(run, &ops) {
        return il.unwrap_or(ops);
    }
    let pressed = super::press::order(run, p).unwrap_or_else(|| ops.clone());
    if il.as_ref() != Some(&pressed) {
        PRESS_USED.with(|c| c.set(true));
    }
    pressed
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-353
/// The region computes addresses: a gather or an index move ([`super::gather`]). Its DAG
/// registers, which [`super::press`] does not count, keep the order of [`interleave`].
fn addresses(run: &Run, ops: &[(usize, usize)]) -> bool {
    ops.iter()
        .any(|(x, _)| run.gather[*x].is_some() || super::gather::is_dag_move(run.mf, &run.ops[*x]))
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-341
/// `ops` list-scheduled: of the ready instructions, the first in program order that can share
/// a multifunction instruction with the previous computation, else the first; `None` if the
/// flag windows leave nothing ready (program order then).
fn interleave(run: &Run, ops: &[(usize, usize)]) -> Option<Vec<(usize, usize)>> {
    let mut s = Sched::new(run, ops);
    let mut out = Vec::with_capacity(ops.len());
    let mut last: Option<usize> = None;
    while out.len() < ops.len() {
        let ready: Vec<usize> = (0..ops.len()).filter(|i| s.ready(*i)).collect();
        let pick = ready
            .iter()
            .copied()
            .find(|i| last.is_some_and(|l| s.partners(l, *i)))
            .or_else(|| ready.first().copied())?;
        s.place(pick);
        if s.unit[pick].is_some() {
            last = Some(pick);
        }
        out.push(ops[pick]);
    }
    Some(out)
}

impl Sched {
    // TRLC-LINKS: REQ-TC-175
    pub(super) fn new(run: &Run, ops: &[(usize, usize)]) -> Sched {
        let pred = region_deps(run, ops);
        let fl = flags(run, ops, &pred);
        let mut succ = vec![Vec::new(); pred.len()];
        for (j, ps) in pred.iter().enumerate() {
            for i in ps {
                succ[*i].push(j);
            }
        }
        Sched {
            left: pred.iter().map(Vec::len).collect(),
            unit: ops.iter().map(|(x, _)| unit_of(&run.ops[*x])).collect(),
            done: vec![false; ops.len()],
            open: BTreeMap::new(),
            pred,
            succ,
            fl,
        }
    }

    // TRLC-LINKS: REQ-TC-175
    /// Instruction `i` may go now: its predecessors are placed, every group it writes has no
    /// window open for other readers, and the writers its own window waits for are placed.
    pub(super) fn ready(&self, i: usize) -> bool {
        let waiting = self.done[i] || self.left[i] > 0;
        !waiting && self.flags_free(i)
    }

    // TRLC-LINKS: REQ-TC-175
    /// The flag windows let `i` go: no window of a group it writes waits for another reader,
    /// and the writers its own window waits for are placed.
    pub(super) fn flags_free(&self, i: usize) -> bool {
        self.fl.writes[i].iter().all(|g| self.free(*g, i))
            && self.fl.blockers[i].iter().all(|b| self.done[*b])
    }

    // TRLC-LINKS: REQ-TC-175
    /// No window of group `g` waits for a reader other than `i`.
    fn free(&self, g: u8, i: usize) -> bool {
        let rs = self.open.get(&g).map_or(&[][..], Vec::as_slice);
        rs.iter().all(|r| *r == i)
    }

    // TRLC-LINKS: REQ-TC-175
    /// Reader `i` of group `g` placed: the window no longer waits for it.
    fn close(&mut self, g: u8, i: usize) {
        let Some(rs) = self.open.get_mut(&g) else {
            return;
        };
        rs.retain(|r| *r != i);
        if rs.is_empty() {
            self.open.remove(&g);
        }
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-341
    /// `i` and `j` use different units (multiplier and ALU) and `j` does not depend on `i`.
    fn partners(&self, i: usize, j: usize) -> bool {
        self.unit[j].is_some() && self.unit[j] != self.unit[i] && !self.pred[j].contains(&i)
    }

    // TRLC-LINKS: REQ-TC-175
    /// Instruction `i` placed: it closes its part of the windows it reads and opens one for
    /// each group whose flags it writes and others read.
    pub(super) fn place(&mut self, i: usize) {
        for g in self.fl.reads[i].clone() {
            self.close(g, i);
        }
        for (g, rs) in &self.fl.readers[i] {
            self.open.insert(*g, rs.clone());
        }
        self.done[i] = true;
        for s in &self.succ[i] {
            self.left[*s] -= 1;
        }
    }
}

// TRLC-LINKS: REQ-TC-175
/// The unit of a computation: the multiplier or the ALU (`None`: neither, or the shifter).
pub(super) fn unit_of(mi: &crate::mir::MI) -> Option<u8> {
    match crate::sched::flags_written(mi) {
        [g] if *g != crate::sched::FLAG_SHF => Some(*g),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-175
/// The register and memory dependences between the region's instructions (either lane), plus
/// the flag orderings windows cannot express ([`group_order`]).
fn region_deps(run: &Run, ops: &[(usize, usize)]) -> Vec<Vec<usize>> {
    let mut at = BTreeMap::new();
    for (i, (x, y)) in ops.iter().enumerate() {
        at.insert(*x, i);
        at.insert(*y, i);
    }
    let mut pred = vec![Vec::new(); ops.len()];
    let edges = super::deps::data_deps(run.ops, &run.spans, &run.span)
        .into_iter()
        .filter_map(|(a, b)| Some((*at.get(&a)?, *at.get(&b)?)))
        .filter(|(i, j)| i != j);
    for (i, j) in edges {
        if !pred[j].contains(&i) {
            pred[j].push(i);
        }
    }
    for g in crate::sched::FLAG_ALL {
        group_order((run, ops), g, &mut pred);
    }
    pred
}

// TRLC-LINKS: REQ-TC-175
/// The orderings through flag group `g`: a reader after the writer it reads, a reader whose
/// writer is outside the region before every writer of the group, and every writer of the
/// group before its last.
fn group_order((run, ops): (&Run, &[(usize, usize)]), g: u8, pred: &mut [Vec<usize>]) {
    let writers: Vec<usize> = (0..ops.len())
        .filter(|i| crate::sched::flags_written(&run.ops[ops[*i].0]).contains(&g))
        .collect();
    let reads = |r: &usize| super::deps::flags_read(&run.ops[ops[*r].0]).contains(&g);
    for r in (0..ops.len()).filter(reads) {
        let w = writers.iter().rev().find(|w| **w < r).copied();
        pred[r].extend(w);
        let later: &[usize] = if w.is_none() { &writers } else { &[] };
        for k in later {
            pred[*k].push(r);
        }
    }
    if let Some((l, rest)) = writers.split_last() {
        pred[*l].extend(rest.iter().copied());
    }
}

// TRLC-LINKS: REQ-TC-175
/// Writers, readers and window blockers of the region's flags ([`Flags`]).
fn flags(run: &Run, ops: &[(usize, usize)], pred: &[Vec<usize>]) -> Flags {
    let n = ops.len();
    let writes: Vec<Vec<u8>> = ops
        .iter()
        .map(|(x, _)| crate::sched::flags_written(&run.ops[*x]).to_vec())
        .collect();
    let mut reads = vec![Vec::new(); n];
    let mut readers = vec![BTreeMap::new(); n];
    let edges: Vec<(usize, u8, usize)> = (0..n)
        .flat_map(|i| {
            let writes = &writes;
            super::deps::flags_read(&run.ops[ops[i].0])
                .into_iter()
                .filter_map(move |g| Some((i, g, (0..i).rev().find(|w| writes[*w].contains(&g))?)))
        })
        .collect();
    for (i, g, w) in edges {
        reads[i].push(g);
        readers[w].entry(g).or_insert_with(Vec::new).push(i);
    }
    let blockers = (0..n)
        .map(|i| window_blockers((&writes, pred), &readers[i], i))
        .collect();
    Flags {
        writes,
        reads,
        readers,
        blockers,
    }
}

// TRLC-LINKS: REQ-TC-175
/// The writers other than `i` of each group in `readers` that some reader there depends on.
fn window_blockers(
    (writes, pred): (&[Vec<u8>], &[Vec<usize>]),
    readers: &BTreeMap<u8, Vec<usize>>,
    i: usize,
) -> Vec<usize> {
    let mut out = Vec::new();
    for (g, rs) in readers {
        let up = ancestors(pred, rs);
        out.extend((0..pred.len()).filter(|k| up[*k] && *k != i && writes[*k].contains(g)));
    }
    out
}

// TRLC-LINKS: REQ-TC-175
/// Which instructions the instructions `of` depend on, directly or not, in `pred`.
fn ancestors(pred: &[Vec<usize>], of: &[usize]) -> Vec<bool> {
    let mut seen = vec![false; pred.len()];
    let mut work: Vec<usize> = of.iter().flat_map(|r| pred[*r].iter().copied()).collect();
    while let Some(k) = work.pop() {
        if !std::mem::replace(&mut seen[k], true) {
            work.extend(pred[k].iter().copied());
        }
    }
    seen
}

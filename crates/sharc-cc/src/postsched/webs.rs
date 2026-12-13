// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! Intra-run register def-use webs and Kempe-chain register swaps for post-allocation
//! multifunction pairing (`PGR figure 3-9`, `docs/abi.md`).
//!
//! Each physical data register (`R0..R15`) in a flattened straight-line run is partitioned
//! into maximal def-use webs. A web is pinned when it is live-in, live-out, locked by an
//! already-formed multifunction pair, or touched by a non-renamable instruction. Moving an
//! unpinned web into a target operand bank succeeds either by taking a free register or by
//! swapping its connected Kempe chain of interfering unpinned webs with the target register,
//! introducing zero moves, zero spills, and zero register-pressure increase.

use super::rename::{renamable_use, unconditional_full_r_def, Live};
use crate::mir::{Reg, MI};
use std::collections::BTreeSet;

/// One maximal def-use web of a physical data register (`R0..R15`) within a run.
#[derive(Clone, Debug)]
pub(super) struct Web {
    pub reg: u8,
    /// Defining instruction index, or `None` for a live-in / live-through web.
    pub def: Option<usize>,
    /// Instructions reading this web's value.
    pub uses: Vec<usize>,
    /// Last instruction reading this web, or `flat.len()` if live-out of the run.
    pub last_use: usize,
    /// True when this web must keep its current physical register.
    pub pinned: bool,
}

impl Web {
    // TRLC-LINKS: REQ-TC-640
    /// First instruction index occupied by this web (`0` when live-in).
    pub(super) fn start(&self) -> usize {
        self.def.unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-640
    /// Whether two webs cannot share one physical register across the run.
    pub(super) fn interferes(&self, o: &Web) -> bool {
        if self.def.is_none() || o.def.is_none() {
            return self.start() <= o.last_use && o.start() <= self.last_use;
        }
        (self.start() < o.last_use && o.start() < self.last_use) || self.def == o.def
    }
}

/// Incremental web builder over a flattened straight-line run.
struct Builder<'a> {
    simd: bool,
    locked: &'a BTreeSet<usize>,
    webs: Vec<Web>,
    cur: [Option<usize>; 16],
}

impl<'a> Builder<'a> {
    // TRLC-LINKS: REQ-TC-640
    fn new(simd: bool, locked: &'a BTreeSet<usize>) -> Self {
        Self {
            simd,
            locked,
            webs: Vec::new(),
            cur: [None; 16],
        }
    }

    // TRLC-LINKS: REQ-TC-640
    fn live_in(&mut self, r: u8, at: usize) -> usize {
        if let Some(id) = self.cur[r as usize] {
            return id;
        }
        let id = self.webs.len();
        self.webs.push(Web {
            reg: r,
            def: None,
            uses: Vec::new(),
            last_use: at,
            pinned: true,
        });
        self.cur[r as usize] = Some(id);
        id
    }

    // TRLC-LINKS: REQ-TC-640
    fn record_use(&mut self, i: usize, r: u8, ok: bool) {
        let id = self.live_in(r, i);
        let w = &mut self.webs[id];
        if w.uses.last() != Some(&i) {
            w.uses.push(i);
        }
        w.last_use = w.last_use.max(i);
        w.pinned |= !ok;
    }

    // TRLC-LINKS: REQ-TC-640
    fn record_def(&mut self, i: usize, r: u8, full: bool) {
        if full {
            let id = self.webs.len();
            self.webs.push(Web {
                reg: r,
                def: Some(i),
                uses: Vec::new(),
                last_use: i,
                pinned: self.locked.contains(&i),
            });
            self.cur[r as usize] = Some(id);
            return;
        }
        let id = self.live_in(r, i);
        let w = &mut self.webs[id];
        w.last_use = w.last_use.max(i);
        w.pinned = true;
    }

    // TRLC-LINKS: REQ-TC-640
    fn step(&mut self, i: usize, mi: &MI) {
        let (defs, uses) = mi.defs_uses();
        let ok = renamable_use(mi, self.simd);
        let full = unconditional_full_r_def(mi, self.simd);
        for n in r_nums(&uses) {
            self.record_use(i, n, ok);
        }
        for n in r_nums(&defs) {
            self.record_def(i, n, full == Some(n));
        }
    }

    // TRLC-LINKS: REQ-TC-640
    fn finish_live_out(&mut self, len: usize, live_out: Live) {
        let mask = live_out.mask(self.simd);
        for r in 0..16u8 {
            if (mask & (1u16 << r)) == 0 {
                continue;
            }
            let id = self.live_in(r, len);
            self.webs[id].last_use = len;
            self.webs[id].pinned = true;
        }
    }
}

/// Maximum connected Kempe chain size explored per operand bank swap (bounds compile time
/// on large straight-line runs, `REQ-TC-556`).
const MAX_KEMPE: usize = 8;

/// Indexed set of intra-run def-use webs, grouped by current physical register `R0..R15`.
pub(super) struct Webs {
    pub items: Vec<Web>,
    by_reg: [Vec<usize>; 16],
}

impl Webs {
    // TRLC-LINKS: REQ-TC-640
    fn from_items(items: Vec<Web>) -> Self {
        let mut by_reg: [Vec<usize>; 16] = std::array::from_fn(|_| Vec::new());
        for (id, w) in items.iter().enumerate() {
            by_reg[w.reg as usize].push(id);
        }
        Self { items, by_reg }
    }

    // TRLC-LINKS: REQ-TC-640
    /// Swaps register assignments of `(set_a, set_b)` between `ra` and `rb` in place.
    pub(super) fn swap_regs(&mut self, (set_a, set_b): (&[usize], &[usize]), (ra, rb): (u8, u8)) {
        let (a, b) = (ra as usize, rb as usize);
        self.by_reg[a].retain(|id| !set_a.contains(id));
        self.by_reg[b].retain(|id| !set_b.contains(id));
        for &id in set_a {
            self.items[id].reg = rb;
            self.by_reg[b].push(id);
        }
        for &id in set_b {
            self.items[id].reg = ra;
            self.by_reg[a].push(id);
        }
    }
}

// TRLC-LINKS: REQ-TC-640
fn r_nums(regs: &[Reg]) -> impl Iterator<Item = u8> + '_ {
    regs.iter().filter_map(|r| match *r {
        Reg::R(n) if n < 16 => Some(n),
        _ => None,
    })
}

// TRLC-LINKS: REQ-TC-640
/// Partitions every `R0..R15` lifetime in `flat` into maximal def-use webs.
pub(super) fn build_webs(
    flat: &[MI],
    (simd, live_out): (bool, Live),
    locked_defs: &BTreeSet<usize>,
) -> Webs {
    let mut b = Builder::new(simd, locked_defs);
    for (i, mi) in flat.iter().enumerate() {
        b.step(i, mi);
    }
    b.finish_live_out(flat.len(), live_out);
    Webs::from_items(b.webs)
}

// TRLC-LINKS: REQ-TC-640
/// Index of the web supplying register `reg` read by `flat[use_i]`.
pub(super) fn find_web_for(webs: &Webs, use_i: usize, reg: u8) -> Option<usize> {
    webs.by_reg[reg as usize].iter().copied().find(|&id| {
        let w = &webs.items[id];
        w.start() <= use_i && use_i <= w.last_use && w.uses.contains(&use_i)
    })
}

/// Mutable state of a two-register Kempe-chain search.
struct Kempe<'a> {
    webs: &'a Webs,
    pinned: &'a BTreeSet<usize>,
    ra: u8,
    rb: u8,
    set_a: Vec<usize>,
    set_b: Vec<usize>,
}

impl<'a> Kempe<'a> {
    // TRLC-LINKS: REQ-TC-640
    fn add_opposite(&mut self, w_id: usize, from_a: bool) -> bool {
        let (other_reg, dst, other_len) = if from_a {
            (self.rb, &mut self.set_b, self.set_a.len())
        } else {
            (self.ra, &mut self.set_a, self.set_b.len())
        };
        let src = &self.webs.items[w_id];
        for &j in &self.webs.by_reg[other_reg as usize] {
            if !try_push_interfering((self.webs, self.pinned), (src, j), (dst, other_len)) {
                return false;
            }
        }
        true
    }

    // TRLC-LINKS: REQ-TC-640
    fn drain_side(&mut self, idx: &mut usize, from_a: bool) -> bool {
        loop {
            let next = if from_a {
                self.set_a.get(*idx).copied()
            } else {
                self.set_b.get(*idx).copied()
            };
            let Some(w) = next else {
                return true;
            };
            *idx += 1;
            if !self.add_opposite(w, from_a) {
                return false;
            }
        }
    }
    // TRLC-LINKS: REQ-TC-640
    fn expand(&mut self) -> bool {
        let (mut ia, mut ib) = (0, 0);
        while ia < self.set_a.len() || ib < self.set_b.len() {
            if !self.drain_side(&mut ia, true) || !self.drain_side(&mut ib, false) {
                return false;
            }
        }
        true
    }
}

// TRLC-LINKS: REQ-TC-640
fn try_push_interfering(
    (webs, pinned): (&Webs, &BTreeSet<usize>),
    (src, j): (&Web, usize),
    (dst, other_len): (&mut Vec<usize>, usize),
) -> bool {
    let w = &webs.items[j];
    if dst.contains(&j) || !src.interferes(w) {
        return true;
    }
    if w.pinned || pinned.contains(&j) || other_len + dst.len() >= MAX_KEMPE {
        return false;
    }
    dst.push(j);
    true
}

// TRLC-LINKS: REQ-TC-640
/// Connected Kempe chain `(set_a, set_b)` needed to move unpinned web `start` into `target_reg`,
/// or `None` if any interfering web is pinned, in `extra_pinned`, or exceeds [`MAX_KEMPE`].
pub(super) fn kempe_chain(
    webs: &Webs,
    (start, target_reg): (usize, u8),
    extra_pinned: &BTreeSet<usize>,
) -> Option<(Vec<usize>, Vec<usize>)> {
    let ra = webs.items[start].reg;
    if ra == target_reg || webs.items[start].pinned || extra_pinned.contains(&start) {
        return None;
    }
    let mut k = Kempe {
        webs,
        pinned: extra_pinned,
        ra,
        rb: target_reg,
        set_a: vec![start],
        set_b: Vec::new(),
    };
    k.expand().then_some((k.set_a, k.set_b))
}

/// Swap target `(sets, registers)` for [`rewrite_flat`].
pub(super) type FlatSwap<'a> = ((&'a [usize], &'a [usize]), (u8, u8));

// TRLC-LINKS: REQ-TC-640
/// Rewrites `ra <-> rb` across all defs and uses of `(set_a, set_b)` in `flat`.
pub(super) fn rewrite_flat(flat: &mut [MI], webs: &Webs, ((set_a, set_b), regs): FlatSwap) {
    let mut touched = BTreeSet::new();
    for &id in set_a.iter().chain(set_b) {
        touched.extend(webs.items[id].def);
        touched.extend(webs.items[id].uses.iter().copied());
    }
    for k in touched {
        let def_a = set_a.iter().any(|&w| webs.items[w].def == Some(k));
        let def_b = set_b.iter().any(|&w| webs.items[w].def == Some(k));
        let use_a = set_a.iter().any(|&w| webs.items[w].uses.contains(&k));
        let use_b = set_b.iter().any(|&w| webs.items[w].uses.contains(&k));
        swap_inst(&mut flat[k], regs, ((def_a, def_b), (use_a, use_b)));
    }
}

// TRLC-LINKS: REQ-TC-640
fn swap_inst(mi: &mut MI, (ra, rb): (u8, u8), (defs, uses): ((bool, bool), (bool, bool))) {
    let (a, b) = (Reg::R(ra), Reg::R(rb));
    mi.map_regs(&mut |r, is_def| {
        let (sa, sb) = if is_def { defs } else { uses };
        if sa && r == a {
            b
        } else if sb && r == b {
            a
        } else {
            r
        }
    });
}

// TRLC-LINKS: REQ-TC-640
/// Breaks false WAR/WAW register reuse within `flat` by moving repeated unpinned intra-run
/// webs into completely free registers of `allowed_r` (preferring an unused register and an
/// MF operand bank suited to the web's first compute consumer). When a register has a pinned
/// web (e.g. a live-out load), every unpinned web sharing that register is moved off it so
/// the pinned operations are freed from false anti-dependences.
pub(super) fn break_anti_deps(
    flat: &mut [MI],
    locked: &BTreeSet<usize>,
    (simd, live_out, allowed_r): (bool, Live, u16),
) -> bool {
    if allowed_r == 0 {
        return false;
    }
    let mut webs = build_webs(flat, (simd, live_out), locked);
    let mut has_pinned = [false; 16];
    for w in &webs.items {
        has_pinned[w.reg as usize] |= w.pinned;
    }
    let mut kept_one = [false; 16];
    let mut changed = false;
    for id in 0..webs.items.len() {
        changed |= try_relocate_web(flat, &mut webs, (id, allowed_r, &has_pinned, &mut kept_one));
    }
    changed
}

// TRLC-LINKS: REQ-TC-640
fn try_relocate_web(
    flat: &mut [MI],
    webs: &mut Webs,
    (id, allowed_r, has_pinned, kept_one): (usize, u16, &[bool; 16], &mut [bool; 16]),
) -> bool {
    let r = webs.items[id].reg as usize;
    if webs.by_reg[r].len() < 2 || webs.items[id].pinned {
        return false;
    }
    if !has_pinned[r] && !kept_one[r] {
        kept_one[r] = true;
        return false;
    }
    let pref = preferred_bank(flat, &webs.items[id]);
    let Some(cand) = free_reg_for(webs, id, (allowed_r, pref)) else {
        return false;
    };
    rewrite_flat(flat, webs, ((&[id], &[]), (r as u8, cand)));
    webs.swap_regs((&[id], &[]), (r as u8, cand));
    true
}

// TRLC-LINKS: REQ-TC-640
/// Preferred MF operand bank (`0..4`) for `w` based on its first MUL or ALU consumer.
fn preferred_bank(flat: &[MI], w: &Web) -> Option<u8> {
    let r = Reg::R(w.reg);
    for &u in &w.uses {
        match crate::bundle::pair_unit(&flat[u]) {
            Some(false) => return Some(mul_other_bank(&flat[u], r)),
            Some(true) => return Some(alu_bank_for(&flat[u], r)),
            None => {}
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-640
fn mul_other_bank(mi: &MI, r: Reg) -> u8 {
    let (_, uses) = mi.defs_uses();
    let other = uses.iter().copied().find(|&x| x != r);
    match other {
        Some(Reg::R(n)) if n < 4 => 1,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-640
fn alu_bank_for(mi: &MI, r: Reg) -> u8 {
    let (_, uses) = mi.defs_uses();
    match uses.as_slice() {
        [a, b] if *b == r && *a != r => 3,
        _ => 2,
    }
}

// TRLC-LINKS: REQ-TC-640
/// A register in `allowed_r` with zero webs interfering with `webs.items[id]`, preferring a
/// register in `pref` bank and with fewest existing webs in the run.
fn free_reg_for(webs: &Webs, id: usize, (allowed_r, pref): (u16, Option<u8>)) -> Option<u8> {
    let w = &webs.items[id];
    (0..16u8)
        .filter(|&cand| {
            cand != w.reg
                && (allowed_r & (1u16 << cand)) != 0
                && !webs.by_reg[cand as usize]
                    .iter()
                    .any(|&j| w.interferes(&webs.items[j]))
        })
        .min_by_key(|&c| {
            let n = webs.by_reg[c as usize].len();
            let bank_miss = usize::from(pref.is_some_and(|b| c / 4 != b));
            (n > 0, bank_miss, n, c)
        })
}

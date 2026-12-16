// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The chain-step addressing of the places the engine lays out (REQ-TC-908,
//! [`crate::laid`]): per place and bus one chain over the main objects, which the layout put
//! first in the body order of their accesses, circular over their words with one step; an
//! index register at the word of each hot object's access that shares its instruction or
//! cannot ride by offset (post-modify by 0; a broadcast load's: the broadcast index register);
//! every other access of a hot object rides by offset from one within reach, else from a
//! register set at the window of the hot words it opens.

use super::{Acc, Builder, Chain, Mods, Place, Reach};
use crate::laid::WINDOW;

impl Builder<'_> {
    // TRLC-LINKS: REQ-TC-908
    /// Whether `place` is a block the engine lays out and chain-step addressing is on.
    pub(super) fn laid_place(&self, place: Place) -> bool {
        match (place, &self.laid) {
            (Place::Block(b), Some(_)) => crate::laid::laid(self.cx, self.l.blocks[b].region),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-908, REQ-TC-977
    /// The chains of the places the engine lays out (none without chain-step addressing).
    pub(super) fn laid_chains(&mut self) -> Result<(), String> {
        for place in self.ordered_laid_places() {
            self.laid_place_chains(place)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-908, REQ-TC-977
    /// Distinct laid places appearing in `self.accs`, ordering `main`-chain blocks first under
    /// `share_chains`.
    fn ordered_laid_places(&self) -> Vec<Place> {
        let mut places: Vec<Place> = Vec::new();
        for a in &self.accs {
            if self.laid_place(a.place) && !places.contains(&a.place) {
                places.push(a.place);
            }
        }
        if self.share_chains {
            places.sort_by_key(|&p| !self.accs.iter().any(|a| a.place == p && self.is_main(a)));
        }
        places
    }

    // TRLC-LINKS: REQ-TC-908, REQ-TC-977
    /// Build chain-step chains for one laid `place` using plain or shared addressing.
    fn laid_place_chains(&mut self, place: Place) -> Result<(), String> {
        let accs: Vec<Acc> = (self.accs.iter())
            .filter(|a| a.place == place)
            .copied()
            .collect();
        if self.share_chains {
            self.laid_place_shared(place, accs)
        } else {
            self.laid_place_plain(place, accs)
        }
    }

    // TRLC-LINKS: REQ-TC-908
    /// Standard chain-step chains of laid block `place`.
    fn laid_place_plain(&mut self, place: Place, accs: Vec<Acc>) -> Result<(), String> {
        self.main_chain(place, &accs)?;
        self.level_chains(place, &accs);
        let (exact, riders): (Vec<Acc>, Vec<Acc>) = (accs.into_iter())
            .filter(|a| !self.is_main(a) && !self.is_level(a))
            .partition(|a| a.reach == Reach::No);
        self.exact_chains(place, &exact);
        self.riders(place, riders);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-977, REQ-TC-919
    /// Shared-chain addressing of laid block `place` under `Schedule::swing`: uses one static
    /// window register when all non-broadcast accesses fit inside `WINDOW` without `Reach::No`,
    /// else absorbs hot table/record accesses into `main_chain` when free modify registers or
    /// immediate steps suffice, chains multiple `Reach::No` accesses onto one circular index
    /// register, and collapses multi-chain level runs so DAG1 index registers stay within budget.
    fn laid_place_shared(&mut self, place: Place, accs: Vec<Acc>) -> Result<(), String> {
        if self.try_single_window_place(place, &accs) {
            return Ok(());
        }
        let main_idx = self.main_chain(place, &accs)?;
        let use_levels = self.keep_single_level(place, &accs);
        let (bcast, non_bcast): (Vec<Acc>, Vec<Acc>) = (accs.into_iter())
            .filter(|a| !(self.is_main(a) || (use_levels && self.is_level(a))))
            .partition(|a| a.bcast);
        self.bcast_shared(place, bcast);
        if non_bcast.is_empty() {
            return Ok(());
        }
        if let Some(mc) = main_idx {
            if self.absorb_into_chain(mc, place, &non_bcast) {
                return Ok(());
            }
        }
        self.non_bcast_shared(place, non_bcast);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-977, REQ-TC-919
    /// When every non-broadcast access of `place` can ride by offset (`reach != Reach::No`) and
    /// all of their offsets span `< WINDOW` (`<= 63` words), cover the whole block (main, level,
    /// and hot combined) with one static window index register and zero modify registers.
    fn try_single_window_place(&mut self, place: Place, accs: &[Acc]) -> bool {
        let (bcast, non_bcast): (Vec<Acc>, Vec<Acc>) = accs.iter().copied().partition(|a| a.bcast);
        if non_bcast.is_empty() || non_bcast.iter().any(|a| a.reach == Reach::No) {
            return false;
        }
        let min_off = non_bcast.iter().map(|a| a.off).min().unwrap_or(0);
        let max_off = non_bcast.iter().map(|a| a.off).max().unwrap_or(0);
        if max_off - min_off >= WINDOW {
            return false;
        }
        self.bcast_shared(place, bcast);
        self.riders(place, non_bcast);
        true
    }

    // TRLC-LINKS: REQ-TC-919, REQ-TC-977
    /// Address broadcast accesses of laid block `place` using at most the DAG's single broadcast
    /// index register (`I1` on DM, `I9` on PM): chains `Reach::No` broadcast accesses onto one
    /// circular broadcast chain and absorbs out-of-reach riders into it before opening a window.
    fn bcast_shared(&mut self, place: Place, bcast: Vec<Acc>) {
        if bcast.is_empty() {
            return;
        }
        let (b_exact, b_riders): (Vec<Acc>, Vec<Acc>) =
            bcast.into_iter().partition(|a| a.reach == Reach::No);
        if b_exact.is_empty() {
            self.bcast_riders_only(place, b_riders);
            return;
        }
        let first = self.exact_chains_shared_for(place, &b_exact, true);
        let absorbed = first
            .is_some_and(|bc| !b_riders.is_empty() && self.absorb_into_chain(bc, place, &b_riders));
        if !absorbed {
            self.riders(place, b_riders);
        }
    }

    // TRLC-LINKS: REQ-TC-919, REQ-TC-977
    /// Address rider-only broadcast accesses of `place` using one window if offsets span `< WINDOW`,
    /// else a shared circular broadcast chain before falling back to windows.
    fn bcast_riders_only(&mut self, place: Place, b_riders: Vec<Acc>) {
        let min_off = b_riders.iter().map(|a| a.off).min().unwrap_or(0);
        let max_off = b_riders.iter().map(|a| a.off).max().unwrap_or(0);
        if max_off - min_off < WINDOW {
            self.riders(place, b_riders);
            return;
        }
        if self
            .exact_chains_shared_for(place, &b_riders, true)
            .is_none()
        {
            self.riders(place, b_riders);
        }
    }

    // TRLC-LINKS: REQ-TC-977
    /// Keep level chains on `place` only when they take at most one general index register;
    /// otherwise return `false` so level accesses share a single circular chain or window.
    fn keep_single_level(&mut self, place: Place, accs: &[Acc]) -> bool {
        let Some(laid) = self.laid.clone() else {
            return false;
        };
        let mut total_stretches = 0usize;
        for run in &laid.runs {
            let mut members: Vec<Acc> = Vec::new();
            for &op in &run.ops {
                members.extend(accs.iter().filter(|a| a.op == op));
            }
            if members.len() == run.ops.len() {
                total_stretches += stretches(&members, laid.w).len();
            }
        }
        if total_stretches == 0 || total_stretches > 1 {
            return false;
        }
        self.level_chains(place, accs);
        true
    }

    // TRLC-LINKS: REQ-TC-977
    /// Address non-broadcast hot accesses on `place` by sharing one circular chain across
    /// `Reach::No` accesses (and absorbing out-of-reach riders into it) before opening windows.
    fn non_bcast_shared(&mut self, place: Place, non_bcast: Vec<Acc>) {
        let (exact, riders): (Vec<Acc>, Vec<Acc>) =
            non_bcast.into_iter().partition(|a| a.reach == Reach::No);
        let first_exact = self.exact_chains_shared_for(place, &exact, false);
        if let Some(ec) = first_exact {
            if !riders.is_empty() && self.absorb_into_chain(ec, place, &riders) {
                return;
            }
        }
        self.riders(place, riders);
    }

    // TRLC-LINKS: REQ-TC-977
    /// Try absorbing hot non-broadcast accesses `cands` onto existing circular chain `c` of
    /// `place`: out-of-reach and `Reach::No` accesses join `c.parts` in body order (circular
    /// over `blk.words`), while in-reach riders ride via `self.offs`. Commits only when every
    /// step fits in `self.mods` / `by_imm`.
    fn absorb_into_chain(&mut self, c: usize, place: Place, cands: &[Acc]) -> bool {
        let len = self.shape(place).1;
        let Some((parts, riders)) = self.collect_absorbed(c, cands) else {
            return false;
        };
        let Some(mods) = self.fit_chain_mods(&parts, len) else {
            return false;
        };
        self.chains[c].parts = parts;
        self.chains[c].len = len;
        self.mods = mods;
        for a in riders {
            self.offs.push((a.part, c));
        }
        true
    }

    // TRLC-LINKS: REQ-TC-977
    /// Iteratively pull any `Reach::No` or out-of-reach candidate in `cands` into `c`'s sorted
    /// post-modify `parts` until every remaining candidate rides in reach (`None` if a
    /// conditional store would have to post-modify).
    fn collect_absorbed(&self, c: usize, cands: &[Acc]) -> Option<(Vec<usize>, Vec<Acc>)> {
        let mut parts = self.chains[c].parts.clone();
        let mut rem: Vec<Acc> = cands.to_vec();
        loop {
            parts.sort_by_key(|&p| (self.acc(p).q, p));
            let (next_rem, grew) = self.absorb_pass(&mut parts, rem)?;
            rem = next_rem;
            if !grew {
                return Some((parts, rem));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-977
    /// Run one pass separating `rem` into in-reach riders and newly absorbed post-modify `parts`.
    fn absorb_pass(&self, parts: &mut Vec<usize>, rem: Vec<Acc>) -> Option<(Vec<Acc>, bool)> {
        let mut next_rem = Vec::with_capacity(rem.len());
        let mut grew = false;
        for a in rem {
            if self.acc_rides_parts(&a, parts) {
                next_rem.push(a);
                continue;
            }
            if a.cond {
                return None;
            }
            parts.push(a.part);
            grew = true;
        }
        Some((next_rem, grew))
    }

    // TRLC-LINKS: REQ-TC-977
    /// Whether non-`Reach::No` access `a` can ride by offset from sorted post-modify `parts`.
    fn acc_rides_parts(&self, a: &Acc, parts: &[usize]) -> bool {
        a.reach != Reach::No && !parts.is_empty() && self.admits(a, self.offset_over(a, parts))
    }

    // TRLC-LINKS: REQ-TC-977
    /// Offset of fixed-block access `a` relative to the next post-modify part in sorted `parts`.
    fn offset_over(&self, a: &Acc, parts: &[usize]) -> i64 {
        let key = (a.q, a.part);
        let next = parts
            .iter()
            .map(|&p| self.acc(p))
            .find(|b| (b.q, b.part) > key)
            .unwrap_or_else(|| self.acc(parts[0]));
        a.off - next.off
    }

    // TRLC-LINKS: REQ-TC-977
    /// Verify every step around circular `parts` (over `len` words) fits in a clone of
    /// `self.mods` (accounting for immediate post-modify `by_imm`), returning the updated `Mods`.
    fn fit_chain_mods(&self, parts: &[usize], len: Option<i64>) -> Option<Mods> {
        if parts.is_empty() {
            return Some(self.mods.clone());
        }
        let mut mods = self.mods.clone();
        for (k, &p) in parts.iter().enumerate() {
            let a = self.acc(p);
            let b = self.acc(parts[(k + 1) % parts.len()]);
            let st = step_with(&mods, len, (a, b));
            if self.by_imm(a, st) && !mods.has(st) {
                continue;
            }
            mods.get(st)?;
        }
        Some(mods)
    }

    // TRLC-LINKS: REQ-TC-977, REQ-TC-919
    /// Pack `Reach::No` (or wide broadcast) accesses `exact` of `place` onto as few circular
    /// chains as `self.mods` permits (1 chain whenever all distinct steps fit), allocating
    /// broadcast (`I1`/`I9`) or general index registers per `bcast`, returning the first chain.
    fn exact_chains_shared_for(
        &mut self,
        place: Place,
        exact: &[Acc],
        bcast: bool,
    ) -> Option<usize> {
        if exact.is_empty() {
            return None;
        }
        let len = self.shape(place).1;
        let mut sorted: Vec<Acc> = exact.to_vec();
        sorted.sort_by_key(|a| (a.q, a.part));
        let all_parts: Vec<usize> = sorted.iter().map(|a| a.part).collect();
        if sorted.iter().all(|a| !a.cond) {
            if let Some(mods) = self.fit_chain_mods(&all_parts, len) {
                self.mods = mods;
                return Some(self.push_shared_chain(place, all_parts, (sorted[0].off, len, bcast)));
            }
        }
        let first = self.pack_exact_groups(place, &sorted, (len, bcast));
        Some(first)
    }

    // TRLC-LINKS: REQ-TC-977, REQ-TC-919
    /// Group `sorted` `Reach::No` accesses by word (0-cost constant step `M5`) and merge groups
    /// onto shared circular chains while free modify registers remain.
    fn pack_exact_groups(
        &mut self,
        place: Place,
        sorted: &[Acc],
        (len, bcast): (Option<i64>, bool),
    ) -> usize {
        let groups = group_by_word(sorted);
        let chains = self.merge_exact_groups(groups, len);
        let mut first = 0usize;
        for (idx, mut parts) in chains.into_iter().enumerate() {
            parts.sort_by_key(|&p| (self.acc(p).q, p));
            let start = self.acc(parts[0]).off;
            let c = self.push_shared_chain(place, parts, (start, len, bcast));
            if idx == 0 {
                first = c;
            }
        }
        first
    }

    // TRLC-LINKS: REQ-TC-977
    /// Merge word-grouped exact access lists into shared circular chains while `self.mods` allows.
    fn merge_exact_groups(&mut self, groups: Vec<Vec<usize>>, len: Option<i64>) -> Vec<Vec<usize>> {
        let mut chains: Vec<Vec<usize>> = Vec::new();
        for grp in groups {
            if !self.try_merge_group(&mut chains, &grp, len) {
                chains.push(grp);
            }
        }
        chains
    }

    // TRLC-LINKS: REQ-TC-977
    /// Try merging same-word access group `grp` into an existing exact chain in `chains` if the
    /// merged circular chain still fits in `self.mods` (reserving its modify registers).
    fn try_merge_group(
        &mut self,
        chains: &mut [Vec<usize>],
        grp: &[usize],
        len: Option<i64>,
    ) -> bool {
        if grp.iter().any(|&p| self.acc(p).cond) {
            return false;
        }
        for existing in chains.iter_mut() {
            let mut trial = existing.clone();
            trial.extend_from_slice(grp);
            trial.sort_by_key(|&p| (self.acc(p).q, p));
            if let Some(mods) = self.fit_chain_mods(&trial, len) {
                *existing = trial;
                self.mods = mods;
                return true;
            }
        }
        false
    }

    // TRLC-LINKS: REQ-TC-977, REQ-TC-919
    /// Allocate an index register (`bcast` or general) and append a circular shared chain on `place`.
    fn push_shared_chain(
        &mut self,
        place: Place,
        parts: Vec<usize>,
        (start, len, bcast): (i64, Option<i64>, bool),
    ) -> usize {
        let ireg = self.take_i(bcast, place);
        self.chains.push(Chain {
            ireg,
            place,
            bus: self.bus,
            parts,
            start,
            adv: 0,
            len,
            base: 0,
        });
        self.chains.len() - 1
    }

    // TRLC-LINKS: REQ-TC-908
    /// Whether access `a` is of a main object.
    fn is_main(&self, a: &Acc) -> bool {
        self.laid.as_ref().is_some_and(|l| l.main[a.obj])
    }

    // TRLC-LINKS: REQ-TC-910
    /// Whether access `a` walks a level chain.
    fn is_level(&self, a: &Acc) -> bool {
        self.laid.as_ref().is_some_and(|l| l.run_of(a.op).is_some())
    }

    // TRLC-LINKS: REQ-TC-910
    /// The chains of the level runs of `place` among `accs`: a run whose accesses run in its
    /// block order round the loop (one descent) is one chain circular over its words; else
    /// one chain per stretch of the block order whose accesses run in order.
    fn level_chains(&mut self, place: Place, accs: &[Acc]) {
        let Some(laid) = self.laid.clone() else {
            return;
        };
        for run in &laid.runs {
            let mut members: Vec<Acc> = Vec::new();
            for &op in &run.ops {
                members.extend(accs.iter().filter(|a| a.op == op));
            }
            if members.len() != run.ops.len() {
                continue;
            }
            for stretch in stretches(&members, laid.w) {
                self.level_chain(place, &stretch, laid.w);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-910
    /// One chain over the level accesses `members` (in block order, next to each other),
    /// circular over their words.
    fn level_chain(&mut self, place: Place, members: &[Acc], w: i64) {
        let mut parts: Vec<&Acc> = members.iter().collect();
        parts.sort_by_key(|a| (a.q, a.part));
        let ireg = self.take_i(false, place);
        self.chains.push(Chain {
            ireg,
            place,
            bus: self.bus,
            parts: parts.iter().map(|a| a.part).collect(),
            start: members[0].off,
            adv: 0,
            len: Some(members.len() as i64 * w),
            base: members[0].off,
        });
    }

    // TRLC-LINKS: REQ-TC-908
    /// The chain over the main objects of `place` among `accs` (each accessed once, laid out
    /// first in body order): circular over their words, each step one object's words.
    fn main_chain(&mut self, place: Place, accs: &[Acc]) -> Result<Option<usize>, String> {
        let parts: Vec<usize> = (accs.iter())
            .filter(|a| self.is_main(a))
            .map(|a| a.part)
            .collect();
        if parts.is_empty() {
            return Ok(None);
        }
        let w = self.laid.as_ref().map_or(1, |l| l.w);
        self.mods.get(w).ok_or("out of modify registers")?;
        let ireg = self.take_i(false, place);
        self.chains.push(Chain {
            ireg,
            place,
            bus: self.bus,
            start: 0,
            adv: 0,
            len: Some(parts.len() as i64 * w),
            parts,
            base: 0,
        });
        Ok(Some(self.chains.len() - 1))
    }

    // TRLC-LINKS: REQ-TC-908
    /// A chain at the word of each access of `exact` (accesses of hot objects that share
    /// their instruction or cannot ride by offset), post-modified by 0: one per word and
    /// broadcast or not.
    fn exact_chains(&mut self, place: Place, exact: &[Acc]) {
        let mut done: Vec<(bool, i64)> = Vec::new();
        for a in exact {
            if done.contains(&(a.bcast, a.off)) {
                continue;
            }
            done.push((a.bcast, a.off));
            let parts: Vec<usize> = (exact.iter())
                .filter(|x| (x.bcast, x.off) == (a.bcast, a.off))
                .map(|x| x.part)
                .collect();
            let ireg = self.take_i(a.bcast, place);
            self.chains.push(Chain {
                ireg,
                place,
                bus: self.bus,
                start: a.off,
                adv: 0,
                len: self.shape(place).1,
                parts,
                base: 0,
            });
        }
    }

    // TRLC-LINKS: REQ-TC-908
    /// The accesses of hot objects that ride by offset: from a chain of their place within
    /// reach, else from a register set where its window covers the riders' words from this
    /// one up (a broadcast one: the broadcast index register).
    fn riders(&mut self, place: Place, mut riders: Vec<Acc>) {
        riders.sort_by_key(|a| (a.off, a.q, a.part));
        for k in 0..riders.len() {
            let a = riders[k];
            let near = (0..self.chains.len()).find(|&c| {
                let ch = &self.chains[c];
                ch.place == place
                    && ch.ireg_bcast() == a.bcast
                    && self.admits(&a, self.offset(&a, c))
            });
            let c = match near {
                Some(c) => c,
                None => {
                    let start = window_start(&riders[k..], &a);
                    let ireg = self.take_i(a.bcast, place);
                    self.chains.push(Chain {
                        ireg,
                        place,
                        bus: self.bus,
                        parts: Vec::new(),
                        start,
                        adv: 0,
                        len: self.shape(place).1,
                        base: 0,
                    });
                    self.chains.len() - 1
                }
            };
            self.offs.push((a.part, c));
        }
    }
}

// TRLC-LINKS: REQ-TC-910
/// The stretches of a level run's accesses `members` (in block order, `w` words apart): the
/// whole run when its accesses run in block order round the loop (one descent of their body
/// positions, the last back to the first, counted), else the stretches between the descents.
fn stretches(members: &[Acc], w: i64) -> Vec<Vec<Acc>> {
    let n = members.len();
    let down = |j: usize| members[(j + 1) % n].q < members[j].q;
    let descents = (0..n).filter(|&j| down(j)).count();
    if descents <= 1 {
        return vec![members.to_vec()];
    }
    let mut out: Vec<Vec<Acc>> = vec![Vec::new()];
    for (j, a) in members.iter().enumerate() {
        let apart = j > 0 && (down(j - 1) || a.off != members[j - 1].off + w);
        if apart {
            out.push(Vec::new());
        }
        if let Some(s) = out.last_mut() {
            s.push(*a);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-977
/// Group sorted `Reach::No` accesses by word offset, preserving first-seen word order.
fn group_by_word(sorted: &[Acc]) -> Vec<Vec<usize>> {
    let mut groups: Vec<Vec<usize>> = Vec::new();
    let mut words: Vec<i64> = Vec::new();
    for a in sorted {
        if let Some(idx) = words.iter().position(|&w| w == a.off) {
            groups[idx].push(a.part);
        } else {
            words.push(a.off);
            groups.push(vec![a.part]);
        }
    }
    groups
}

// TRLC-LINKS: REQ-TC-977
/// Circular step from fixed-block access `a` to `b` over `len` words, matching `Builder::step_in`
/// against candidate modify table `mods`.
fn step_with(mods: &Mods, len: Option<i64>, (a, b): (&Acc, &Acc)) -> i64 {
    let raw = b.off - a.off;
    match len {
        Some(l) if l > 0 => {
            let lo = raw.rem_euclid(l);
            let hi = lo - l;
            if mods.has(hi) && !mods.has(lo) {
                hi
            } else if mods.has(lo) || lo <= -hi {
                lo
            } else {
                hi
            }
        }
        _ => raw,
    }
}

// TRLC-LINKS: REQ-TC-908
/// Where a register for rider `a` (the lowest word of the riders `rest` of its class not in
/// reach of a chain) points: within `-32..=31` of every word of `rest` within a window from
/// `a`'s word, as far up as that allows (a rider by any offset is in reach of any).
fn window_start(rest: &[Acc], a: &Acc) -> i64 {
    let (lo, hi) = (-WINDOW / 2, WINDOW / 2 - 1);
    let last = (rest.iter())
        .filter(|x| x.bcast == a.bcast)
        .map(|x| x.off)
        .filter(|&w| w - a.off <= hi - lo)
        .max()
        .unwrap_or(a.off);
    (a.off - lo).min(last - hi).max(a.off)
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The chain-step addressing of the places the engine lays out (REQ-TC-908,
//! [`crate::laid`]): per place and bus one chain over the main objects, which the layout put
//! first in the body order of their accesses, circular over their words with one step; an
//! index register at the word of each hot object's access that shares its instruction or
//! cannot ride by offset (post-modify by 0; a broadcast load's: the broadcast index register);
//! every other access of a hot object rides by offset from one within reach, else from a
//! register set at the window of the hot words it opens.

use super::{Acc, Builder, Chain, Place, Reach};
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

    // TRLC-LINKS: REQ-TC-908
    /// The chains of the places the engine lays out (none without chain-step addressing).
    pub(super) fn laid_chains(&mut self) -> Result<(), String> {
        let mut places: Vec<Place> = Vec::new();
        for a in &self.accs {
            if self.laid_place(a.place) && !places.contains(&a.place) {
                places.push(a.place);
            }
        }
        for place in places {
            let accs: Vec<Acc> = (self.accs.iter())
                .filter(|a| a.place == place)
                .copied()
                .collect();
            self.main_chain(place, &accs)?;
            self.level_chains(place, &accs);
            let (exact, riders): (Vec<Acc>, Vec<Acc>) = (accs.into_iter())
                .filter(|a| !self.is_main(a) && !self.is_level(a))
                .partition(|a| a.reach == Reach::No);
            self.exact_chains(place, &exact);
            self.riders(place, riders);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-908
    /// Whether access `a` is of a main object.
    fn is_main(&self, a: &Acc) -> bool {
        self.laid.as_ref().is_some_and(|l| l.main[a.obj])
    }

    // TRLC-LINKS: REQ-TC-910
    /// Whether access `a` walks a level chain.
    fn is_level(&self, a: &Acc) -> bool {
        self.laid.as_ref().is_some_and(|l| l.level[a.obj])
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
                self.level_chain(place, (&stretch, run.bcast), laid.w);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-910
    /// One chain over the level accesses `members` (in block order, next to each other),
    /// circular over their words, broadcast or not.
    fn level_chain(&mut self, place: Place, (members, bcast): (&[Acc], bool), w: i64) {
        let mut parts: Vec<&Acc> = members.iter().collect();
        parts.sort_by_key(|a| (a.q, a.part));
        let ireg = self.take_i(bcast, place);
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
    fn main_chain(&mut self, place: Place, accs: &[Acc]) -> Result<(), String> {
        let parts: Vec<usize> = (accs.iter())
            .filter(|a| self.is_main(a))
            .map(|a| a.part)
            .collect();
        if parts.is_empty() {
            return Ok(());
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
        Ok(())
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

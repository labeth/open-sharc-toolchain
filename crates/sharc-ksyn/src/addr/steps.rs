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
            let (exact, riders): (Vec<Acc>, Vec<Acc>) = (accs.into_iter())
                .filter(|a| !self.is_main(a))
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
                    });
                    self.chains.len() - 1
                }
            };
            self.offs.push((a.part, c));
        }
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

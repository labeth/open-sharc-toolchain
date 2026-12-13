// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! PM reads first: before the guests of a run are placed, each PM-bus post-modify read (a
//! constant stream's table read, crate::cstream) moves into an instruction that holds a
//! DM-bus post-modify access and no PM access, so the two share one type 1 instruction
//! (PGR 9-5). Packing put the read beside the computation next to its use, where it takes the
//! move slot a DM move (which can never pair) needs; after the move that slot is free for the
//! guests placed next.
//!
//! The read moves by the rules of an evicted move ([`super::pair`]), to the nearest such
//! instruction within [`REACH`], and when its own computation reads the register it loads
//! (the old value, in parallel), or an instruction on the way up touches it, with its
//! destination renamed to a data register free from its new place to the loaded value's
//! last read (the rules of a renamed load, [`Run::place_renamed`]). A read that has an
//! instruction of its own disappears into its partner. Moves that add DAG stall cycles are
//! not made.

use super::{Dir, Item, Run};
use crate::mir::{Addr, Reg, MI};

/// How far a PM read may move, in either direction.
const REACH: usize = 16;

impl Run<'_> {
    // TRLC-LINKS: REQ-TC-545
    /// Moves every PM-bus post-modify read of the run next to a DM-bus post-modify access
    /// (module doc); true if one moved.
    pub(super) fn pair_pm_reads(&mut self) -> bool {
        let mut moved = false;
        for h in 0..self.items.len() {
            if let Some(p) = self.pm_read(h) {
                moved |= self.pair_read(h, p) || self.pair_read_renamed(h, p);
            }
        }
        moved
    }

    // TRLC-LINKS: REQ-TC-545
    /// The part of instruction `h` that is a PM-bus post-modify read into a data register
    /// and its only move (none that a renaming relies on).
    fn pm_read(&self, h: usize) -> Option<usize> {
        let it = &self.items[h];
        if it.gone || it.stub {
            return None;
        }
        let moves: Vec<usize> = (0..it.parts.len())
            .filter(|i| !crate::bundle::packable_comp(&it.parts[*i]))
            .collect();
        let [p] = moves.as_slice() else {
            return None;
        };
        let MI::Ld(rk @ Reg::R(_), true, a) = &it.parts[*p] else {
            return None;
        };
        let post = matches!(a, Addr::Post(..) | Addr::PostImm(_, -1..=1));
        let pinned = self.kills.contains(&(h, *rk));
        (post && !pinned && super::guest(self.mf, &it.parts[*p], self.simd)).then_some(*p)
    }

    // TRLC-LINKS: REQ-TC-545
    /// Whether instruction `k` may take a PM read as the PM half of a type 1 pair: it has a
    /// DM-bus access, no PM-bus access and calls no stub.
    fn dm_partner(&self, k: usize) -> bool {
        let (dm, pm) = super::buses(&self.items[k]);
        dm && !pm && !self.items[k].stub
    }

    // TRLC-LINKS: REQ-TC-545
    /// Moves read `p` of instruction `h` without renaming into the nearest DM partner it
    /// reaches; true if moved.
    fn pair_read(&mut self, h: usize, p: usize) -> bool {
        let (moved, rest) = self.split_any(h, p);
        let free = |e: &Dir| rest.as_ref().is_none_or(|r| self.leaves(&moved, r, *e));
        let ways: Vec<Dir> = [Dir::Up, Dir::Down].into_iter().filter(free).collect();
        ways.into_iter().any(|e| {
            let ks = self.partners(&moved, h, e);
            ks.into_iter()
                .any(|k| self.dm_partner(k) && self.try_pair((h, k), (&moved, rest.as_ref()), e))
        })
    }
    // TRLC-LINKS: REQ-TC-545
    /// Moves read `p` of instruction `h` up into the nearest DM partner with its destination
    /// renamed (module doc); true if moved.
    fn pair_read_renamed(&mut self, h: usize, p: usize) -> bool {
        let MI::Ld(rk, ..) = self.items[h].parts[p] else {
            return false;
        };
        let Some((readers, end)) = self.value_readers(h, rk) else {
            return false;
        };
        let (moved, rest) = self.split_any(h, p);
        for k in self.walk(h, Dir::Up).into_iter().take(REACH) {
            let Some((rj, kill)) = self.free_reg(rk, (k, end)) else {
                return false;
            };
            if self.dm_partner(k)
                && self.try_renamed_pair((h, k), (&moved, rest.as_ref()), (&readers, rk, rj))
            {
                self.record_kill(kill, rj);
                return true;
            }
            if !self.item_passes(&moved, &self.items[k], Some(rk)) {
                return false;
            }
        }
        false
    }

    // TRLC-LINKS: REQ-TC-545
    /// Instruction `h` split into its part `p` and the rest (None when `p` is all of it).
    fn split_any(&self, h: usize, p: usize) -> (Item, Option<Item>) {
        if self.items[h].parts.len() == 1 {
            return (self.items[h].clone(), None);
        }
        let (moved, rest) = self.split(h, p);
        (moved, Some(rest))
    }

    // TRLC-LINKS: REQ-TC-545
    /// The read renamed as `ren` joins `k` from above `h` (its readers renamed too); undone
    /// (false) when it does not join or the stall cycles rise.
    fn try_renamed_pair(
        &mut self,
        (h, k): (usize, usize),
        (moved, rest): (&Item, Option<&Item>),
        (readers, rk, rj): super::Renaming,
    ) -> bool {
        let mut mi = moved.mi();
        mi.map_regs(&mut |r, is_def| if r == rk && is_def { rj } else { r });
        let renamed = Item::new(self.mf, &mi, self.simd);
        let mut undo = Vec::new();
        for &j in readers {
            let Some(it) = self.renamed(j, (rk, rj), false) else {
                self.restore(undo);
                return false;
            };
            undo.push((j, std::mem::replace(&mut self.items[j], it)));
        }
        if self.try_pair((h, k), (&renamed, rest), Dir::Up) {
            return true;
        }
        self.restore(undo);
        false
    }

    // TRLC-LINKS: REQ-TC-545
    /// Puts back the items of `undo` (index, previous state).
    fn restore(&mut self, undo: Vec<(usize, Item)>) {
        for (j, it) in undo {
            self.items[j] = it;
        }
    }

    // TRLC-LINKS: REQ-TC-545
    /// The read `moved` (split from `h`, leaving `rest`) joins `k` from direction `e` when the
    /// bundle is encodable and the DAG stall cycles do not rise; true if done.
    fn try_pair(
        &mut self,
        (h, k): (usize, usize),
        (moved, rest): (&Item, Option<&Item>),
        e: Dir,
    ) -> bool {
        let Some(parts) = self.item_joins(moved, &self.items[k], e) else {
            return false;
        };
        let (lo, hi) = (h.min(k), h.max(k));
        let before = self.stalls(lo, hi);
        let saved = [h, k].map(|i| self.items[i].clone());
        match rest {
            Some(r) => self.items[h] = r.clone(),
            None => self.items[h].gone = true,
        }
        self.absorb(k, parts, moved);
        let pays = self.stalls(lo, hi) <= before;
        if !pays {
            let [a, b] = saved;
            (self.items[h], self.items[k]) = (a, b);
        }
        pays
    }
}

#[cfg(test)]
mod tests {
    use super::super::{run, with_slotfill};
    use crate::mir::{Addr, Comp, Imm, MFunc, Op2, Reg, MI};

    // TRLC-LINKS: REQ-TC-545
    fn r(n: u8) -> Reg {
        Reg::R(n)
    }
    // TRLC-LINKS: REQ-TC-545
    fn fmul(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FMul, r(d), r(a), r(b)))
    }

    // TRLC-LINKS: REQ-TC-545
    /// A PM read whose computation reads its destination's old value moves up into the DM
    /// stream read before it with its destination renamed (and its reader), and the store
    /// below takes the freed slot.
    #[test]
    fn pm_read_moves_up_renamed() {
        let i = Reg::I;
        let insts = vec![
            MI::Li(i(0), Imm::Sym("_x".into(), 0)),
            MI::Li(i(11), Imm::Sym("_c".into(), 0)),
            MI::Li(r(13), Imm::Num(1)),
            MI::Li(r(14), Imm::Num(2)),
            MI::Multi(vec![
                fmul(2, 1, 2),
                MI::Ld(r(8), false, Addr::PostImm(i(0), 1)),
            ]),
            MI::Multi(vec![
                fmul(5, 4, 8),
                MI::Ld(r(4), true, Addr::PostImm(i(11), 1)),
            ]),
            MI::St(r(5), false, Addr::Off(i(6), -2)),
            fmul(6, 4, 4),
            MI::Li(r(4), Imm::Num(0)),
            MI::Li(r(9), Imm::Num(0)),
        ];
        let mut mf = MFunc {
            name: "f".into(),
            data_syms: [("_x".to_string(), false), ("_c".to_string(), true)].into(),
            insts,
            ..Default::default()
        };
        with_slotfill(true, || run(&mut mf));
        let pm = |m: &MI| matches!(m, MI::Ld(_, true, _));
        let dual = mf.insts.iter().any(|m| {
            matches!(m, MI::Multi(v) if v.iter().any(pm) && v.iter().any(|p| matches!(p, MI::Ld(_, false, _))))
        });
        assert!(dual, "{:?}", mf.insts);
        assert_eq!(mf.insts.len(), 9, "{:?}", mf.insts);
    }
}

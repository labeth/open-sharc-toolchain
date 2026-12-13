// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Eviction chains of slot filling: a guest that found no free host takes the move slot of
//! a computation whose move moves on into another instruction. The usual second home is an
//! instruction with a post-modify access on the other bus, so a DM stream read (frame or
//! struct stream, post-modify) and a PM table read (constant stream) that the order put into
//! two different computations end up in one type 1 instruction (PGR 9-5), and the freed
//! move slot takes a move that had an instruction of its own.
//!
//! The chain is one step deep: guest `g` joins host `h` once `h`'s only move `p` has left
//! for instruction `k` within [`REACH`] of `h`. `p` leaves the computation it was issued with
//! in parallel: moving up, the computation must not read what `p` writes (it read the old
//! value); moving down, it must not write what `p` reads. On its way `p` passes instructions
//! by the rules of a guest ([`Run::item_passes`]) and joins `k` by them ([`Run::item_joins`],
//! encodable, no new DM/PM pair in one memory block). Then `g` must still reach `h`, and the
//! chain must add fewer DAG stall cycles than the instruction it saves.

use super::{Dir, Item, Run};
use crate::bundle;
use crate::mir::MI;

/// How far the evicted move may go from its host, in either direction.
const REACH: usize = 12;

/// How many hosts with a taken move slot a guest tries, in each direction.
const HOSTS: usize = 24;

// TRLC-LINKS: REQ-TC-537, REQ-TC-538, REQ-TC-539
/// Whether the part `what` (`chain`: eviction chains, `cache`: cache-set balancing,
/// `rebase`: offset rebasing) is on: by default; `SHARC_CC_SLOTPAIR=0` turns all off,
/// `SHARC_CC_SLOTPAIR=no<what>,...` the parts named (measurements).
pub(super) fn on(what: &str) -> bool {
    static SET: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    let set = SET.get_or_init(|| std::env::var("SHARC_CC_SLOTPAIR").unwrap_or_default());
    set != "0" && !set.split(',').any(|w| w.strip_prefix("no") == Some(what))
}

/// A tried chain: guest, host, the evicted move's new instruction, the guest's direction.
#[derive(Clone, Copy)]
struct Chain {
    g: usize,
    h: usize,
    k: usize,
    d: Dir,
}

impl Run<'_> {
    // TRLC-LINKS: REQ-TC-537
    /// Places every guest still in an instruction of its own by an eviction chain, in
    /// order; true if one was placed.
    pub(super) fn place_all_evicting(&mut self) -> bool {
        let mut placed = false;
        for g in 0..self.items.len() {
            let it = &self.items[g];
            if it.guest && !it.gone {
                placed |= self.place_evicting(g);
            }
        }
        placed
    }

    // TRLC-LINKS: REQ-TC-537
    /// Places guest `g` by an eviction chain, in its preferred direction first (loads up,
    /// the rest down, as [`Run::place`]); true if placed.
    fn place_evicting(&mut self, g: usize) -> bool {
        let first = if self.items[g].mem.iter().any(|a| !a.store) {
            Dir::Up
        } else {
            Dir::Down
        };
        let other = if first == Dir::Up { Dir::Down } else { Dir::Up };
        [first, other].into_iter().any(|d| self.evict_dir(g, d))
    }

    // TRLC-LINKS: REQ-TC-537
    /// Walks from `g` in direction `d` (while `g` may pass) and tries each host with a taken
    /// move slot.
    fn evict_dir(&mut self, g: usize, d: Dir) -> bool {
        let orig = self.items[g].clone();
        let (mut tried, mut log) = (0, Vec::new());
        for h in self.walk(g, d) {
            if self.evict_at(Chain { g, h, k: h, d }, &mut tried) {
                return true;
            }
            if tried == HOSTS || !self.advance((g, h), (d, None), &mut log) {
                break;
            }
        }
        self.items[g] = orig;
        self.roll_back(log);
        false
    }

    // TRLC-LINKS: REQ-TC-537
    /// Tries chain `c` when its host has a taken move slot (counted in `tried`).
    fn evict_at(&mut self, c: Chain, tried: &mut usize) -> bool {
        if self.evictable(c.h).is_none() {
            return false;
        }
        *tried += 1;
        self.try_evict(c)
    }
    // TRLC-LINKS: REQ-TC-537
    /// If host `h` is a computation with exactly one move that may move on as a guest (and
    /// is no write a renaming relies on): the index of that move among its parts.
    fn evictable(&self, h: usize) -> Option<usize> {
        let it = &self.items[h];
        if it.gone || it.guest || it.stub {
            return None;
        }
        let moves: Vec<usize> = (0..it.parts.len())
            .filter(|i| !bundle::packable_comp(&it.parts[*i]))
            .collect();
        let [p] = moves.as_slice() else {
            return None;
        };
        let part = &it.parts[*p];
        let pinned = part
            .defs_uses()
            .0
            .iter()
            .any(|r| self.kills.contains(&(h, *r)));
        let comps = it.parts.len() > 1;
        (comps && !pinned && super::guest(self.mf, part, self.simd)).then_some(*p)
    }

    // TRLC-LINKS: REQ-TC-537
    /// Guest `c.g` (arriving from direction `c.d`) joins host `c.h` once the host's move has
    /// moved on to the nearest instruction that takes it; true if done.
    fn try_evict(&mut self, c: Chain) -> bool {
        let p = self.evictable(c.h).expect("checked by the caller");
        let (moved, rest) = self.split(c.h, p);
        if self.item_joins(&self.items[c.g], &rest, c.d).is_none() {
            return false;
        }
        let ways: Vec<Dir> = [Dir::Up, Dir::Down]
            .into_iter()
            .filter(|e| self.leaves(&moved, &rest, *e))
            .collect();
        ways.into_iter()
            .any(|e| self.evict_toward(c, (&moved, &rest), e))
    }

    // TRLC-LINKS: REQ-TC-537
    /// Tries chain `c` with the host's move (`moved`, leaving `rest`) going in direction `e`,
    /// to each instruction it reaches, nearest first.
    fn evict_toward(&mut self, c: Chain, (moved, rest): (&Item, &Item), e: Dir) -> bool {
        let ks = self.partners_past(moved, c.h, (e, Some(c.g)));
        ks.into_iter()
            .any(|k| self.try_chain(Chain { k, ..c }, (moved, rest), e))
    }
    // TRLC-LINKS: REQ-TC-537
    /// Host `h` split into its move (part `p`) and the rest, as items.
    pub(super) fn split(&self, h: usize, p: usize) -> (Item, Item) {
        let parts = &self.items[h].parts;
        let rest: Vec<MI> = (0..parts.len())
            .filter(|i| *i != p)
            .map(|i| parts[i].clone())
            .collect();
        let one = |v: Vec<MI>| match v.as_slice() {
            [m] => m.clone(),
            _ => MI::Multi(v),
        };
        (
            Item::new(self.mf, &parts[p], self.simd),
            Item::new(self.mf, &one(rest), self.simd),
        )
    }

    // TRLC-LINKS: REQ-TC-537
    /// The move `p` may leave the computation `rest` it is issued with in parallel, to an
    /// earlier instruction (`Up`: `rest` must not read what `p` writes) or a later one
    /// (`Down`: `rest` must not write what `p` reads).
    pub(super) fn leaves(&self, p: &Item, rest: &Item, e: Dir) -> bool {
        match e {
            Dir::Up => !super::meet(&rest.uses, &p.defs, None),
            Dir::Down => !super::meet(&rest.defs, &p.uses, None),
        }
    }

    // TRLC-LINKS: REQ-TC-537
    /// The live instructions within [`REACH`] of `h` in direction `e` that the move `p`
    /// reaches (it passes every instruction before them), nearest first.
    pub(super) fn partners(&self, p: &Item, h: usize, e: Dir) -> Vec<usize> {
        self.partners_past(p, h, (e, None))
    }

    // TRLC-LINKS: REQ-TC-537, REQ-TC-539
    /// [`Run::partners`], passing guest `g` (if any, never a partner itself) also when only
    /// its offset rebased past the move makes them independent ([`Run::guest_past_move`]).
    fn partners_past(&self, p: &Item, h: usize, (e, g): (Dir, Option<usize>)) -> Vec<usize> {
        let mut out = Vec::new();
        for k in self.walk(h, e).into_iter().take(REACH) {
            let passed = if Some(k) == g {
                self.guest_past_move(k, p, e).is_some()
            } else {
                self.partner_step(p, k, &mut out)
            };
            if !passed {
                break;
            }
        }
        out
    }

    // TRLC-LINKS: REQ-TC-537
    /// Adds `k` to `out` unless it calls a stub; whether the move `p` passes it.
    fn partner_step(&self, p: &Item, k: usize, out: &mut Vec<usize>) -> bool {
        if !self.items[k].stub {
            out.push(k);
        }
        self.item_passes(p, &self.items[k], None)
    }
    // TRLC-LINKS: REQ-TC-537, REQ-TC-539
    /// Guest `g` as it is once the move `p` passed it going in direction `e`: unchanged when
    /// they are independent, else rebased when `p` steps its index register.
    fn guest_past_move(&self, g: usize, p: &Item, e: Dir) -> Option<Item> {
        let x = &self.items[g];
        if self.item_passes(p, x, None) {
            return Some(x.clone());
        }
        // The move going up leaves the guest below it, and the other way round.
        let d = if e == Dir::Up { Dir::Down } else { Dir::Up };
        self.rebased_item(x, p, d)
    }

    // TRLC-LINKS: REQ-TC-537
    /// Tries `chain`: the move `p` (split from the host as `rest`) joins `k` from direction
    /// `e`, then the guest joins the rest. Kept when the guest still reaches the host and the
    /// stall cycles pay; else everything is restored.
    fn try_chain(&mut self, c: Chain, (p, rest): (&Item, &Item), e: Dir) -> bool {
        if c.k == c.g {
            return false;
        }
        let Some(kparts) = self.item_joins(p, &self.items[c.k], e) else {
            return false;
        };
        let (lo, hi) = (c.g.min(c.h).min(c.k), c.g.max(c.h).max(c.k));
        let before = self.stalls(lo, hi);
        let saved = [c.h, c.k].map(|i| self.items[i].clone());
        let saved_g = self.items[c.g].clone();
        if strictly_between(c.g, (c.h, c.k)) {
            let Some(x) = self.guest_past_move(c.g, p, e) else {
                return false;
            };
            self.items[c.g] = x;
        }
        self.items[c.h] = rest.clone();
        self.absorb(c.k, kparts, p);
        // The guest passed everything between it and the host; now also the move at `k`.
        let passes_k =
            !strictly_between(c.k, (c.g, c.h)) || self.item_passes(&self.items[c.g], p, None);
        let joined = passes_k.then(|| self.joins(c.g, c.h, c.d));
        if let Some(Some(parts)) = joined {
            self.merge(c.g, c.h, parts);
            if self.stalls(lo, hi) < before + 1 {
                return true;
            }
        }
        let [h, k] = saved;
        (self.items[c.h], self.items[c.k], self.items[c.g]) = (h, k, saved_g);
        false
    }

    // TRLC-LINKS: REQ-TC-537
    /// Instruction `k` with the move `p` in it, as `parts`.
    pub(super) fn absorb(&mut self, k: usize, parts: Vec<MI>, p: &Item) {
        let y = &mut self.items[k];
        y.parts = parts;
        y.defs.extend(p.defs.iter().copied());
        y.uses.extend(p.uses.iter().copied());
        y.mem.extend(p.mem.iter().cloned());
        y.guest = false;
    }
}

// TRLC-LINKS: REQ-TC-537
/// Whether `k` lies strictly between `a` and `b` (in either order).
fn strictly_between(k: usize, (a, b): (usize, usize)) -> bool {
    a.min(b) < k && k < a.max(b)
}

#[cfg(test)]
mod tests {
    use super::super::{run, with_slotfill};
    use crate::mir::{Addr, Comp, Imm, MFunc, Op2, Reg, MI};

    // TRLC-LINKS: REQ-TC-537
    fn r(n: u8) -> Reg {
        Reg::R(n)
    }
    // TRLC-LINKS: REQ-TC-537
    fn fadd(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FAdd, r(d), r(a), r(b)))
    }
    // TRLC-LINKS: REQ-TC-537
    fn fmul(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FMul, r(d), r(a), r(b)))
    }

    // TRLC-LINKS: REQ-TC-537
    /// `body` after I0 is set to a `.bss` array and I11 to a `.pmdata` table.
    fn tables(body: Vec<MI>) -> MFunc {
        let i = Reg::I;
        let mut insts = vec![
            MI::Li(i(0), Imm::Sym("_x".into(), 0)),
            MI::Li(i(11), Imm::Sym("_c".into(), 0)),
            // (no DAG stall from the index registers' set-up)
            MI::Li(r(13), Imm::Num(1)),
            MI::Li(r(14), Imm::Num(2)),
        ];
        insts.extend(body);
        MFunc {
            name: "f".into(),
            data_syms: [("_x".to_string(), false), ("_c".to_string(), true)].into(),
            insts,
            ..Default::default()
        }
    }

    // TRLC-LINKS: REQ-TC-537
    /// A DM stream read packed with one computation and a PM table read packed with another
    /// end up in one type 1 instruction, and the frame store that had an instruction of its
    /// own takes the freed move slot.
    #[test]
    fn pm_read_moves_to_the_dm_read_and_frees_a_slot() {
        let (i, m) = (Reg::I, Reg::M);
        let dm = MI::Ld(r(8), false, Addr::PostImm(i(0), 1));
        let pm = MI::Ld(r(3), true, Addr::PostImm(i(11), 1));
        let st = MI::St(r(4), false, Addr::Off(Reg::I(6), -2));
        let mut mf = tables(vec![
            MI::Multi(vec![fadd(2, 4, 2), dm.clone()]),
            MI::Multi(vec![fadd(5, 8, 4), pm.clone()]),
            st.clone(),
            MI::Li(r(12), Imm::Num(5)),
        ]);
        with_slotfill(true, || run(&mut mf));
        let dual = MI::Multi(vec![
            fadd(2, 4, 2),
            MI::Ld(r(8), false, Addr::Post(i(0), m(6))),
            MI::Ld(r(3), true, Addr::Post(i(11), m(14))),
        ]);
        assert_eq!(mf.insts[4], dual, "{:?}", mf.insts);
        assert_eq!(mf.insts[5], MI::Multi(vec![fadd(5, 8, 4), st]));
        assert_eq!(mf.insts.len(), 7);
    }

    // TRLC-LINKS: REQ-TC-537
    /// A move whose computation reads the register it loads (the old value, in parallel)
    /// does not move up out of it.
    #[test]
    fn parallel_read_keeps_the_move() {
        let i = Reg::I;
        let dm = MI::Ld(r(8), false, Addr::PostImm(i(0), 1));
        let pm = MI::Ld(r(4), true, Addr::PostImm(i(11), 1));
        let st = MI::St(r(9), false, Addr::Off(Reg::I(6), -2));
        let mut mf = tables(vec![
            MI::Multi(vec![fadd(2, 1, 2), dm]),
            MI::Multi(vec![fmul(5, 4, 8), pm]),
            st,
            MI::Li(r(12), Imm::Num(5)),
        ]);
        let before = mf.insts.clone();
        with_slotfill(true, || run(&mut mf));
        assert_eq!(mf.insts, before);
    }

    // TRLC-LINKS: REQ-TC-537, REQ-TC-539
    /// A stream store between the computation that makes its value and the stream read of
    /// the next computation: the read moves up past it (its offset one less below the read)
    /// into the free computation, and the store takes the read's slot.
    #[test]
    fn stream_read_moves_up_past_a_relative_store() {
        let i0 = Reg::I(0);
        let mut mf = tables(vec![
            MI::Comp(None, Comp::Op2(Op2::FSub, r(4), r(8), r(4))),
            MI::St(r(4), false, Addr::Off(i0, -2)),
            MI::Multi(vec![
                fmul(4, 3, 12),
                MI::Ld(r(8), false, Addr::PostImm(i0, 1)),
            ]),
            MI::Li(r(12), Imm::Num(5)),
        ]);
        with_slotfill(true, || run(&mut mf));
        let want = [
            MI::Multi(vec![
                MI::Comp(None, Comp::Op2(Op2::FSub, r(4), r(8), r(4))),
                MI::Ld(r(8), false, Addr::PostImm(i0, 1)),
            ]),
            MI::Multi(vec![MI::St(r(4), false, Addr::Off(i0, -3)), fmul(4, 3, 12)]),
        ];
        assert_eq!(&mf.insts[4..6], &want, "{:?}", mf.insts);
        assert_eq!(mf.insts.len(), 7);
    }
}

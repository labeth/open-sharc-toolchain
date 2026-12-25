// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Cache-set balancing of PM-bus data accesses (ADSP-2146x): a PM-bus access conflicts with
//! the fetch of the instruction two after it, which the instruction cache then holds; a loop
//! whose accesses load more than two instructions of one cache set misses on every pass for
//! all of them (sharc_isa::icache, crate::lib `pm_cached`). Where slot filling left such a
//! set, the PM access of one of its instructions moves into another instruction of its
//! straight-line run (by the rules of an evicted move, [`super::pair`]), which keeps every
//! instruction's address, so only the two cache sets change. A move is made when the loop
//! then misses in fewer instructions (or as many, with fewer beyond two per set, on the way
//! to fewer) and it adds no DAG stall cycle; the function keeps the result when its estimate
//! does not rise (stage `pmcache`, [`super::balance_pm_cache`]).

use super::{Item, Run};
use crate::mir::{MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// Most moves per function.
const ROUNDS: usize = 64;

/// The facts slot filling uses of a function being balanced: whether its frame is private, its
/// data bases (super::frame_private, super::data_bases) and the index registers of its circular
/// buffers (crate::window::circular_regs).
type Ctx<'a> = (bool, &'a BTreeMap<Reg, bool>, &'a BTreeSet<Reg>);

/// A function being balanced: its instructions' word offsets and the facts ([`Ctx`]).
#[derive(Clone, Copy)]
struct View<'a> {
    mf: &'a MFunc,
    at: &'a [u32],
    ctx: Ctx<'a>,
}

/// The PM-bus accesses of one loop: instruction and the address its access loads into the
/// cache (word offsets in the function, sharc_isa::icache::conflict_fetch).
type Fills = Vec<(usize, u32)>;

// TRLC-LINKS: REQ-TC-538
/// Moves PM-bus accesses of `mf` out of cache sets that miss in a loop while that lowers the
/// loop's misses (or, at equal misses, its excess over two per set) (module doc).
pub(super) fn balance(mf: &mut MFunc, ctx: Ctx) {
    if !mf.insts.iter().any(crate::is_pm_access) {
        return;
    }
    for _ in 0..ROUNDS {
        let loops = loop_fills(mf);
        let runs = runs(mf);
        let at = crate::word_offsets(mf);
        let found = loops.iter().filter(|f| score(f).0 > 0).find_map(|fills| {
            let bad = fills.iter().filter(|f| crowded(fills, f.1));
            bad.filter_map(|f| {
                runs.iter()
                    .find(|r| (r.0..r.0 + r.1).contains(&f.0))
                    .map(|r| (f.0, *r))
            })
            .find_map(|(k, run)| better(View { mf, at: &at, ctx }, (run, k), fills))
        });
        let Some(next) = found else {
            return;
        };
        *mf = next;
    }
}

// TRLC-LINKS: REQ-TC-538
/// The PM-bus accesses of each natural loop of `mf` that calls nothing (a calling loop's
/// callees use the cache too: crate::lib pm_cached counts those differently).
fn loop_fills(mf: &MFunc) -> Vec<Fills> {
    use sharc_isa::icache;
    let g = crate::regalloc::cfg(mf);
    let at = crate::word_offsets(mf);
    let mut out = Vec::new();
    for (_, blocks) in crate::regalloc::natural_loops(&g) {
        let insts = || blocks.iter().flat_map(|b| g.blocks[*b].0..g.blocks[*b].1);
        let calls = insts().any(|k| matches!(mf.insts[k], MI::Call(_) | MI::CallInd(_)));
        let fills: Fills = insts()
            .filter(|k| crate::is_pm_access(&mf.insts[*k]))
            .map(|k| (k, icache::conflict_fetch(conflict(), at[k])))
            .collect();
        if !calls && !fills.is_empty() {
            out.push(fills);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-538
/// Whether the cache set of `addr` holds more than two of `fills`.
fn crowded(fills: &Fills, addr: u32) -> bool {
    let fills: Vec<u32> = fills.iter().map(|f| f.1).collect();
    !sharc_isa::icache::persistent(conflict(), &fills, addr)
}

// TRLC-LINKS: REQ-TC-538
/// The target's PM-bus conflict and its cache (sharc_isa::machine).
fn conflict() -> sharc_isa::machine::PmConflict {
    crate::target::machine().pm_conflict()
}

// TRLC-LINKS: REQ-TC-538
/// (accesses that miss, accesses beyond two per set) of a loop's `fills`.
fn score(fills: &Fills) -> (usize, usize) {
    use sharc_isa::icache;
    let c = conflict();
    let mut per = vec![0usize; c.sets as usize];
    for f in fills {
        per[icache::set_of(c, f.1) as usize] += 1;
    }
    let ways = c.ways as usize;
    let over = per.iter().filter(|n| **n > ways);
    let misses = over.clone().sum();
    (misses, over.map(|n| n - ways).sum())
}

// TRLC-LINKS: REQ-TC-538
/// The straight-line runs of `mf` outside SIMD regions: (start, length).
fn runs(mf: &MFunc) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let (mut k, mut simd) = (0, false);
    while k < mf.insts.len() {
        let n = mf.insts[k..]
            .iter()
            .take_while(|m| crate::dagdist::simple(m))
            .count();
        if n == 0 {
            simd = super::simd_after(&mf.insts[k], simd);
            k += 1;
            continue;
        }
        if !simd {
            out.push((k, n));
        }
        k += n;
    }
    out
}

// TRLC-LINKS: REQ-TC-538
/// `mf` with the PM access of instruction `k` (in the run `run`, of the loop with `fills`)
/// moved to another instruction of the run so that the loop's score drops ([`score`]); the
/// first such move.
fn better(v: View, ((s, n), k): ((usize, usize), usize), fills: &Fills) -> Option<MFunc> {
    let View { mf, at, ctx } = v;
    let r = Run {
        mf,
        items: mf.insts[s..s + n]
            .iter()
            .map(|m| Item::new(mf, m, false))
            .collect(),
        private: ctx.0,
        simd: false,
        data: ctx.1,
        circular: ctx.2,
        kills: Vec::new(),
        before: Vec::new(),
        live_out: 0xFFFF,
        allowed_r: 0,
    };
    let h = k - s;
    let p = r.pm_part(h)?;
    let (moved, rest) = r.split(h, p);
    let now = score(fills);
    for (j, parts) in r.homes(h, (&moved, &rest)) {
        let fetch = sharc_isa::icache::conflict_fetch(conflict(), at[s + j]);
        let new: Fills = fills
            .iter()
            .map(|f| if f.0 == k { (s + j, fetch) } else { *f })
            .collect();
        if score(&new) >= now {
            continue;
        }
        let mut trial = mf.clone();
        trial.insts[k] = rest.mi();
        trial.insts[s + j] = MI::Multi(parts);
        if r.no_new_stalls(&trial.insts[s..s + n]) {
            return Some(trial);
        }
    }
    None
}

impl Run<'_> {
    // TRLC-LINKS: REQ-TC-538
    /// The part of instruction `h` that accesses the PM bus, if it has one and other parts
    /// that stay.
    fn pm_part(&self, h: usize) -> Option<usize> {
        let parts = &self.items[h].parts;
        let pm = |m: &MI| matches!(m, MI::Ld(_, true, _) | MI::St(_, true, _));
        let p = parts.iter().position(pm)?;
        (parts.len() > 1 && super::guest(self.mf, &parts[p], false)).then_some(p)
    }

    // TRLC-LINKS: REQ-TC-538
    /// The instructions without a PM access that the move `p` (split from instruction `h` as
    /// `rest`) may move into, and their new parts.
    fn homes(&self, h: usize, (p, rest): (&Item, &Item)) -> Vec<(usize, Vec<MI>)> {
        let dirs = [super::Dir::Up, super::Dir::Down];
        let ways = dirs.into_iter().filter(|e| self.leaves(p, rest, *e));
        let targets = ways.flat_map(|e| self.partners(p, h, e).into_iter().map(move |j| (j, e)));
        targets
            .filter(|(j, _)| !super::buses(&self.items[*j]).1)
            .filter_map(|(j, e)| {
                self.item_joins(p, &self.items[j], e)
                    .map(|parts| (j, parts))
            })
            .collect()
    }
    // TRLC-LINKS: REQ-TC-538
    /// The run as `insts` has no more DAG stall cycles than as it is.
    fn no_new_stalls(&self, insts: &[MI]) -> bool {
        let last = self.items.len().saturating_sub(1);
        let before = self.stalls(0, last);
        let after = Run {
            items: insts.iter().map(|m| Item::new(self.mf, m, false)).collect(),
            kills: Vec::new(),
            before: self.before.clone(),
            ..*self
        };
        after.stalls(0, last) <= before
    }
}

#[cfg(test)]
mod tests {
    use super::super::with_slotfill;
    use crate::mir::{Addr, Comp, Imm, MFunc, Op2, Reg, MI};

    // TRLC-LINKS: REQ-TC-538
    fn fadd(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FAdd, Reg::R(d), Reg::R(a), Reg::R(b)))
    }

    // TRLC-LINKS: REQ-TC-538
    /// A DO loop of 48 computations; those at 3, 19 and 35 read a `.pmdata` table, so three
    /// PM accesses load instructions of one cache set: one of them moves to a neighbour and
    /// every PM access of the loop is then held by the cache.
    #[test]
    fn third_access_of_a_set_moves() {
        let mut insts = vec![
            MI::Li(Reg::I(8), Imm::Sym("_c".into(), 0)),
            MI::Li(Reg::R(0), Imm::Num(8)),
            MI::Do(Reg::R(0), 2),
        ];
        for k in 0..48u8 {
            let c = fadd(1 + k % 3, 1 + k % 3, 1 + k % 3);
            insts.push(match k {
                3 | 19 | 35 => {
                    let ld = MI::Ld(Reg::R(4 + k / 16), true, Addr::PostImm(Reg::I(8), 1));
                    MI::Multi(vec![c, ld])
                }
                _ => c,
            });
        }
        insts.extend([MI::LoopEnd(2), MI::Label(2), MI::Ret]);
        let mut mf = MFunc {
            name: "f".into(),
            data_syms: [("_c".to_string(), true)].into(),
            insts,
            ..Default::default()
        };
        let pm = |mf: &MFunc| {
            let cached = crate::pm_cached(mf);
            (0..mf.insts.len())
                .filter(|k| crate::is_pm_access(&mf.insts[*k]))
                .map(|k| cached[k])
                .collect::<Vec<bool>>()
        };
        assert_eq!(pm(&mf), [false; 3]);
        with_slotfill(true, || super::super::balance_pm_cache(&mut mf));
        assert_eq!(pm(&mf), [true; 3], "{:?}", mf.insts);
    }
}

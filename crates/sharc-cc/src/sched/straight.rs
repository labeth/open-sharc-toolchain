// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! The dependences of a long straight-line run without its implied register edges, for
//! crate::postsched, which schedules runs of thousands of operations on every estimate.
//!
//! [`super::straight_deps`] relates every pair of operations that share a register one of
//! them defines: after allocation a register is defined again and again, so the pairs grow
//! with the square of the run. A pair whose order the later definitions of the register
//! already force is implied: [`View::reg_edges`] keeps, per register, the edges from the
//! last [`max_latency`] - 1 definitions to each reference and from the uses since the last
//! definition to the next one. Every dropped edge `x -> y` of latency `l` then has a path of
//! kept edges from `x` to `y` whose latencies add up to at least `l` (through the
//! definitions in between, each at least 1 after the one before), so a list schedule that
//! waits for its predecessors and the latency-weighted path lengths come out the same.

use super::{addr_keys, flags, live_out_flag_deps, ops_of, reg_lat, Key, MSteps, Op};
use crate::mir::{MFunc, Reg, MI};
use sharc_isa::machine::Dep;
use std::collections::{BTreeMap, VecDeque};

/// Every dependence kind of the timing model ([`super::stall_lat`] gives one of them to a true
/// dependence; output, anti and memory dependences are the others).
const ALL_DEPS: [Dep; 9] = [
    Dep::True,
    Dep::Output,
    Dep::Anti,
    Dep::Memory,
    Dep::DagLoadToAddr,
    Dep::MulOperandsFresh,
    Dep::TwoCycleResult,
    Dep::Dp64Forward,
    Dep::DagImmToAddr,
];

// TRLC-LINKS: REQ-TC-556
/// The largest latency of any dependence of the current target (at least 1): no edge of
/// [`super::straight_deps`] is longer.
pub(crate) fn max_latency() -> i32 {
    let m = crate::target::machine();
    ALL_DEPS
        .iter()
        .map(|d| m.latency(*d))
        .max()
        .unwrap_or(1)
        .max(1)
}

/// The operations of a straight-line run as [`super::straight_deps`] sees them: their
/// registers and memory accesses, the address of each access (base, offset) where known,
/// and the edges that are not register or memory edges (flags, rebased accesses).
pub(crate) struct View<'a> {
    mf: &'a MFunc,
    ops: Vec<Op>,
    keys: Vec<Option<(Reg, i64)>>,
    fixed: Vec<(usize, usize, i32)>,
}

/// The recent references of one register: its last definitions (at most the window) and
/// its uses since the last one.
#[derive(Default)]
struct Recent {
    defs: VecDeque<usize>,
    uses: Vec<usize>,
}

impl Recent {
    // TRLC-LINKS: REQ-TC-556
    /// Operation `k` refers to the register (`def`: it defines it): the pairs it keeps go to
    /// `pairs` (from the last `window` definitions; for a definition, from the uses since the
    /// last one), and it becomes a recent reference.
    fn reference(
        &mut self,
        (k, def): (usize, bool),
        window: usize,
        pairs: &mut Vec<(usize, usize)>,
    ) {
        pairs.extend(self.defs.iter().map(|&d| (d, k)));
        if !def {
            self.uses.push(k);
            return;
        }
        pairs.extend(self.uses.drain(..).map(|u| (u, k)));
        self.defs.push_back(k);
        if self.defs.len() > window {
            self.defs.pop_front();
        }
    }
}

impl<'a> View<'a> {
    // TRLC-LINKS: REQ-TC-556
    /// The view of the run `body` of `mf` (the operations, flag edges, rebased pairs and
    /// last-flag-writer edges exactly as [`super::straight_deps`] makes them).
    pub(crate) fn new(mf: &'a MFunc, body: &[MI]) -> View<'a> {
        let (ops, dead, flags) = ops_of(mf, body);
        let mut fixed: Vec<(usize, usize, i32)> = Vec::new();
        if flags {
            let gaps = flags::gap_edges(body, &dead).into_iter();
            fixed.extend(gaps.filter(|e| e.dist == 0).map(|e| (e.from, e.to, e.lat)));
        }
        let pairs = ops.iter().enumerate();
        fixed.extend(pairs.filter_map(|(k, o)| o.rebase.map(|(m, _)| (m.min(k), m.max(k), 1))));
        fixed.extend(live_out_flag_deps(body));
        let keys = addr_keys(mf, body, &MSteps::default())
            .into_iter()
            .map(|k| k.map(|(b, o, _)| (b, o)))
            .collect();
        View {
            mf,
            ops,
            keys,
            fixed,
        }
    }

    // TRLC-LINKS: REQ-TC-556
    /// Whether an access is rebased on a MODIFY (its register order then has an exception).
    pub(crate) fn rebased(&self) -> bool {
        self.ops.iter().any(|o| o.rebase.is_some())
    }

    // TRLC-LINKS: REQ-TC-556
    /// `Some(is_store)` for a memory access.
    pub(crate) fn mem(&self, k: usize) -> Option<bool> {
        self.ops[k].mem
    }

    // TRLC-LINKS: REQ-TC-556
    /// The address of access `k` as (base, offset) when the run steps its base only by
    /// constants: two with one base and different offsets never meet.
    pub(crate) fn key(&self, k: usize) -> Option<(Reg, i64)> {
        self.keys[k]
    }

    // TRLC-LINKS: REQ-TC-556
    /// The latency of the register dependence of `to` on `from`, if any.
    pub(crate) fn lat(&self, (from, to): (usize, usize)) -> Option<i32> {
        reg_lat(self.mf, &self.ops, (from, to))
    }

    // TRLC-LINKS: REQ-TC-556
    /// The flag, rebase and last-flag-writer edges.
    pub(crate) fn fixed(&self) -> &[(usize, usize, i32)] {
        &self.fixed
    }

    // TRLC-LINKS: REQ-TC-556
    /// The register edges that are not implied (module comment): per register, from each
    /// of its last `max_latency() - 1` definitions to every reference, and from each use
    /// to the next definition. Each pair once, with its latency.
    pub(crate) fn reg_edges(&self) -> Vec<(usize, usize, i32)> {
        let window = (max_latency() - 1).max(1) as usize;
        let mut recent: BTreeMap<Key, Recent> = BTreeMap::new();
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        for (k, op) in self.ops.iter().enumerate() {
            let mut refs: Vec<Key> = op.defs.iter().chain(&op.uses).copied().collect();
            refs.sort_unstable();
            refs.dedup();
            for key in refs {
                let r = recent.entry(key).or_default();
                r.reference((k, op.defs.contains(&key)), window, &mut pairs);
            }
        }
        pairs.sort_unstable();
        pairs.dedup();
        let lat = |(f, t): (usize, usize)| self.lat((f, t)).map(|l| (f, t, l));
        pairs.into_iter().filter_map(lat).collect()
    }
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The stores a loop split needs (REQ-TC-511).
//!
//! A value split around a loop ([`crate::regalloc`] `apply_splits`) goes to its stack slot after
//! its definitions and comes back at the loop's exits. A definition from which no exit reload
//! can be reached without passing another definition never has its slot read: its store is
//! dead. Such stores sat in other hot loops (amp_os_down's history shifts stored the pointer
//! every iteration of a later loop that the split loop never follows).

use crate::mir::MFunc;
use crate::regalloc::Cfg;
use std::collections::BTreeSet;

/// The definitions of a split value and the reload points of its loop exits (instruction
/// indices; a reload stands before the instruction at its index).
pub(crate) type DefsAndReloads<'a> = (&'a [usize], &'a [usize]);

// TRLC-LINKS: REQ-TC-511
/// The definitions of `(defs, reloads)` that need a store: those from which some reload is
/// reached along the control flow of `g` before another definition. Off with
/// `SHARC_CC_SPLIT_ALL_STORES` (every definition stores, as before).
pub(crate) fn needed(mf: &MFunc, g: &Cfg, (defs, reloads): DefsAndReloads) -> Vec<usize> {
    if std::env::var_os("SHARC_CC_SPLIT_ALL_STORES").is_some() {
        return defs.to_vec();
    }
    let walk = Walk {
        g,
        block_of: block_index(mf, g),
        defs: defs.iter().copied().collect(),
        reloads: reloads.iter().copied().collect(),
    };
    defs.iter().copied().filter(|d| walk.reaches(*d)).collect()
}

// TRLC-LINKS: REQ-TC-511
/// The block of every instruction.
fn block_index(mf: &MFunc, g: &Cfg) -> Vec<usize> {
    let mut b = vec![0usize; mf.insts.len()];
    for (k, (s, e)) in g.blocks.iter().enumerate() {
        b[*s..*e].fill(k);
    }
    b
}

/// The search of [`needed`].
struct Walk<'a> {
    g: &'a Cfg,
    block_of: Vec<usize>,
    defs: BTreeSet<usize>,
    reloads: BTreeSet<usize>,
}

impl Walk<'_> {
    // TRLC-LINKS: REQ-TC-511
    /// Whether a reload is reached from right after the definition at `d`.
    fn reaches(&self, d: usize) -> bool {
        let b = self.block_of[d];
        let mut seen: BTreeSet<usize> = BTreeSet::new();
        let mut work: Vec<usize> = Vec::new();
        match self.scan(d + 1, self.g.blocks[b].1) {
            Some(hit) => return hit,
            None => work.extend(&self.g.succs[b]),
        }
        while let Some(x) = work.pop() {
            if !seen.insert(x) {
                continue;
            }
            let (s, e) = self.g.blocks[x];
            match self.scan(s, e) {
                Some(true) => return true,
                Some(false) => {}
                None => work.extend(&self.g.succs[x]),
            }
        }
        false
    }

    // TRLC-LINKS: REQ-TC-511
    /// Instructions `from..to` in order: `Some(true)` at a reload, `Some(false)` at a
    /// definition (which stores itself), `None` if neither lies there.
    fn scan(&self, from: usize, to: usize) -> Option<bool> {
        (from..to).find_map(|i| {
            if self.reloads.contains(&i) {
                Some(true)
            } else if self.defs.contains(&i) {
                Some(false)
            } else {
                None
            }
        })
    }
}

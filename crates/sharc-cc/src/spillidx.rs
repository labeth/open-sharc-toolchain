// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The references of a round's spilled values, indexed once per allocation round
//! (REQ-TC-513).
//!
//! Every spill rewrites the whole function ([`crate::regalloc`] `spill_split`) and needs to
//! know which instructions define and use its value. Asking each instruction
//! ([`MI::defs_uses`]) for every spilled value took about a third of the compile time of large
//! Faust functions. The index lists, for every instruction, the round's spilled values it
//! defines or uses; a spill's rewrite carries it along (an inserted instruction refers only to
//! new registers, a rewritten one no longer to the spilled value). The output is unchanged:
//! the index gives the answers the instructions give.

use crate::mir::{MFunc, Reg, MI};
use std::cell::RefCell;
use std::collections::BTreeSet;

/// Of every instruction after a rewrite: its original instruction (the allocator's origin) and
/// its index in the code before the rewrite (`None`: inserted).
pub(crate) type Source = (Option<usize>, Option<usize>);

/// (value, defines, uses) of the indexed values one instruction refers to.
type Refs = Vec<(u32, bool, bool)>;

std::thread_local! {
    /// The index of the current round, one entry per instruction; `None` outside a round.
    static INDEX: RefCell<Option<Vec<Refs>>> = const { RefCell::new(None) };
    /// Whether rounds are indexed ([`with_index`]).
    pub(crate) static ON: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

// TRLC-LINKS: REQ-TC-513
/// Runs `f` with the rounds indexed (`true`, the default) or every spill asking the
/// instructions (`false`; the test of the index compares the two).
pub fn with_index<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = ON.with(|c| c.replace(on));
    let r = f();
    ON.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-513
/// Indexes the references of `vals` (the values the round spills) in `mf`.
pub(crate) fn begin<'a>(mf: &MFunc, vals: impl Iterator<Item = &'a u32>) {
    let set: BTreeSet<u32> = vals.copied().collect();
    let index = ON
        .with(std::cell::Cell::get)
        .then(|| mf.insts.iter().map(|mi| refs_of(mi, &set)).collect());
    INDEX.with(|x| *x.borrow_mut() = index);
}

// TRLC-LINKS: REQ-TC-513
/// The indexed values `mi` defines or uses.
fn refs_of(mi: &MI, set: &BTreeSet<u32>) -> Refs {
    let (d, u) = mi.defs_uses();
    let mut out: Refs = Vec::new();
    for r in d.iter().chain(&u) {
        let Reg::V(n) = r else { continue };
        if set.contains(n) && !out.iter().any(|x| x.0 == *n) {
            out.push((*n, d.contains(r), u.contains(r)));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-513
/// Whether each instruction of `mf` defines and uses `v`: from the index when it covers `mf`
/// and `v`, else from the instructions.
pub(crate) fn refs(mf: &MFunc, v: u32) -> Vec<(bool, bool)> {
    let indexed = INDEX.with(|x| {
        let mut x = x.borrow_mut();
        // Code rewritten without the index (an accumulator or 40-bit spill): it is dropped.
        if x.as_ref().is_some_and(|i| i.len() != mf.insts.len()) {
            *x = None;
        }
        Some(x.as_ref()?.iter().map(|e| lookup(e, v)).collect())
    });
    indexed.unwrap_or_else(|| {
        let target = Reg::V(v);
        mf.insts
            .iter()
            .map(|mi| {
                let (d, u) = mi.defs_uses();
                (d.contains(&target), u.contains(&target))
            })
            .collect()
    })
}

// TRLC-LINKS: REQ-TC-513
/// (defines, uses) of `v` in one index entry.
fn lookup(e: &Refs, v: u32) -> (bool, bool) {
    e.iter()
        .find(|x| x.0 == v)
        .map_or((false, false), |x| (x.1, x.2))
}

// TRLC-LINKS: REQ-TC-513
/// After the spill of `v` rewrote the code into instructions from `src`: the index follows
/// (kept instructions keep their entries without `v`, inserted ones refer to no indexed
/// value). Returns the original instruction of each instruction.
pub(crate) fn rewritten(src: Vec<Source>, v: u32) -> Vec<Option<usize>> {
    INDEX.with(|x| {
        let mut x = x.borrow_mut();
        if let Some(mut old) = x.take() {
            // Each instruction of the code before is at most once in `src`: its entry moves.
            let mut entry = |i: usize| old.get_mut(i).map(std::mem::take).unwrap_or_default();
            let new = src
                .iter()
                .map(|(_, i)| {
                    let mut e = i.map(&mut entry).unwrap_or_default();
                    e.retain(|r| r.0 != v);
                    e
                })
                .collect();
            *x = Some(new);
        }
    });
    src.into_iter().map(|(o, _)| o).collect()
}

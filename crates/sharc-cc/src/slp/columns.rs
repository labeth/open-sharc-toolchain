// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Lane pairing of two adjacent columns of a frame-major array that one row cursor walks.

use super::{is_rv, transform_loop, LoopSpan};
use crate::mir::{Addr, MFunc, Reg, MI};
use std::collections::BTreeSet;

/// The accesses of a loop body through one row cursor.
struct Columns<'a> {
    mf: &'a MFunc,
    /// The row cursor.
    base: Reg,
    /// The registers live after the loop.
    live: BTreeSet<Reg>,
    /// The column numbers, in the order of their first access.
    indices: Vec<Reg>,
    /// The modify registers that held them.
    temps: BTreeSet<Reg>,
    /// The body operations that set the modify registers.
    remove: BTreeSet<usize>,
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-148, REQ-TC-427
/// Jammed columns of a frame-major array: replace `row[channel]` and
/// `row[channel+1]` with offsets 0 and 1 from a single adjusted row cursor.
/// Only the cursor's constant steps may survive between rows. Neither the cursor
/// nor the temporary modify registers may escape the loop.
pub(crate) fn pair_columns(mf: &MFunc, span: LoopSpan) -> Option<MFunc> {
    let mut columns = Columns::new(mf, span)?;
    let (mut ops, locs) = crate::sched::body_ops_pub(mf, span.d, span.e)?;
    for k in 0..ops.len() {
        columns.visit(&mut ops, k)?;
    }
    let [lo, hi] = columns.indices[..] else {
        return None;
    };
    if !crate::sched::adjacent_at_entry(mf, span.d, (lo, hi)) {
        return None;
    }
    let first = ops[*columns.remove.first()?].clone();
    let MI::Mov(_, m, _) = first else { return None };
    let base = columns.base;
    let mut body = vec![first, MI::ModifyM(base, base, m), mf.insts[span.d].clone()];
    body.extend(locs);
    body.extend(columns.kept(ops)?);
    pair_rewritten(mf, span, body)
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-148
/// Lane-pairs a copy of `mf` in which `body` (two operations before the `DO`, then the loop
/// without its end) replaces the loop `span`.
fn pair_rewritten(mf: &MFunc, span: LoopSpan, body: Vec<MI>) -> Option<MFunc> {
    let mut trial = mf.clone();
    let d = span.d + 2;
    let e = span.d + body.len();
    trial.insts.splice(span.d..span.e, body);
    trial.far = crate::extmem::far_pointers(&trial);
    if crate::extmem::leaves(&trial, &trial.insts[d..=e]) {
        return None;
    }
    transform_loop(&mut trial, LoopSpan { d, e, ..span })?;
    Some(trial)
}

impl<'a> Columns<'a> {
    // TRLC-LINKS: REQ-TC-054, REQ-TC-148
    fn new(mf: &'a MFunc, span: LoopSpan) -> Option<Self> {
        let base = mf.insts[span.d + 1..span.e]
            .iter()
            .find_map(|mi| match mi {
                MI::Ld(_, _, Addr::PreM(p, _)) => Some(*p),
                _ => None,
            })?;
        // LoopEnd also has a back edge. Check the exit jump alone for live-outs.
        if !matches!(mf.insts.get(span.e + 1), Some(MI::Jump(None, _, false))) {
            return None;
        }
        let live = crate::slp_tv::live_after(mf, span.e + 1);
        (base.is_virtual() && !live.contains(&base)).then(|| Columns {
            mf,
            base,
            live,
            indices: Vec::new(),
            temps: BTreeSet::new(),
            remove: BTreeSet::new(),
        })
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-148
    /// Takes in operation `k`: a column access gets a constant offset, a step of the cursor
    /// stays, and nothing else may touch the cursor.
    fn visit(&mut self, ops: &mut [MI], k: usize) -> Option<()> {
        match ops[k] {
            MI::Ld(r, _, Addr::PreM(p, m)) | MI::St(r, _, Addr::PreM(p, m))
                if p == self.base && is_rv(self.mf, r) =>
            {
                let set = k.checked_sub(1)?;
                let off = self.column(&ops[set], m)?;
                self.remove.insert(set);
                if let MI::Ld(_, _, a) | MI::St(_, _, a) = &mut ops[k] {
                    *a = Addr::Off(self.base, off);
                }
                Some(())
            }
            MI::Modify(p, q, _) if p == self.base && q == self.base => Some(()),
            _ => {
                let (defs, uses) = ops[k].defs_uses();
                (!defs.contains(&self.base) && !uses.contains(&self.base)).then_some(())
            }
        }
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-148
    /// The offset (0 or 1) of the column whose number `set` moves to the modify register `m`.
    fn column(&mut self, set: &MI, m: Reg) -> Option<i32> {
        let MI::Mov(None, dst, index) = *set else {
            return None;
        };
        let movable = dst == m && m.is_virtual() && is_rv(self.mf, index);
        if !movable || self.live.contains(&m) || !self.temps.insert(m) {
            return None;
        }
        if !self.indices.contains(&index) {
            self.indices.push(index);
        }
        Some(i32::from(index != self.indices[0]))
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-148
    /// The operations that stay in the body. They change no column number and do not touch the
    /// modify registers.
    fn kept(&self, ops: Vec<MI>) -> Option<Vec<MI>> {
        let kept: Vec<MI> = ops
            .into_iter()
            .enumerate()
            .filter(|(k, _)| !self.remove.contains(k))
            .map(|(_, mi)| mi)
            .collect();
        let clean = kept.iter().all(|mi| {
            let (defs, uses) = mi.defs_uses();
            let fixed = !defs.iter().any(|r| self.indices.contains(r));
            fixed && !defs.iter().chain(&uses).any(|r| self.temps.contains(r))
        });
        clean.then_some(kept)
    }
}

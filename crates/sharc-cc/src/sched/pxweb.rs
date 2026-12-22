// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! PX as a resource of a pipelined loop body (docs/perf.md, "40-bit memory";
//! ADR-TC-PX-RESOURCE). Every 40-bit float on its way to or from memory passes through the
//! one bus exchange register: `PX = DM(a) (LW); Fn = PX`, or its halves one after the other
//! (PGR 2-10). As a register with exact dependences PX orders all those moves as the source
//! has them, in this pass and around the loop: the output dependence from one load to the
//! next and the anti dependence from each reader to the next writer chain every move of the
//! body into one recurrence, so a store can never use the time PX is idle while the value
//! it stores is still being computed.
//!
//! The moves need no order, only the register to themselves. A *web* is one value in one
//! half of PX: the instruction that writes the half and the instructions that read that
//! value. Inside a web the dependences stay (reader after writer, and the web's next pass
//! after this one). Between webs there are none; instead the time from a web's writer to
//! its last reader is reserved in the kernel, modulo its length, and no writer of the same
//! half of another web may be scheduled in it ([`super::flags::FlagRes`]: the reservation
//! the dead flag writes use). This is the modulo reservation table of iterative modulo
//! scheduling (Rau 1994) with a reservation whose length the schedule decides: a register
//! of which there is one is scheduled like a functional unit, the view code generators for
//! irregular DSP data paths take of their special registers (Mesman et al. 1999,
//! "Constraint analysis for DSP code generation").
//!
//! PX and its halves overlap: a move of the whole register writes or reads both halves, a
//! long-word access too, so it belongs to a web of each half. A half that is free (PX1 after
//! its word is stored) may be written while the other still waits.

use super::deps::Key;
use crate::mir::{MFunc, Reg, Sys, MI};

/// The reservation groups of the halves PX1 and PX2 (beside the flag groups of
/// [`super::FLAG_ALL`]).
pub(super) const GROUPS: [u8; 2] = [0x10, 0x11];

/// The webs of a body.
pub(super) struct Webs {
    /// Per operation: the web keys it defines and uses, in place of the keys of PX1 and PX2.
    pub(super) keys: Vec<(Vec<Key>, Vec<Key>)>,
    /// Every web's reservations: (group, writer, reader, 0).
    pub(super) spans: Vec<(u8, usize, usize, i32)>,
    /// Per operation: the groups of the halves it writes.
    pub(super) writes: Vec<Vec<u8>>,
}

// TRLC-LINKS: REQ-TC-1562
/// Whether `g` is the reservation group of a half of PX.
pub(super) fn is_group(g: u8) -> bool {
    GROUPS.contains(&g)
}

// TRLC-LINKS: REQ-TC-1562
/// The halves (0 = PX1, 1 = PX2) among `regs`: both for the whole register.
fn halves(regs: &[Reg]) -> Vec<usize> {
    let mut h: Vec<usize> = regs
        .iter()
        .flat_map(|r| match r {
            Reg::Sys(Sys::Px) => vec![0, 1],
            Reg::Sys(Sys::Px1) => vec![0],
            Reg::Sys(Sys::Px2) => vec![1],
            _ => Vec::new(),
        })
        .collect();
    h.sort_unstable();
    h.dedup();
    h
}

// TRLC-LINKS: REQ-TC-1562
/// The halves of PX `mi` reads and writes when it is an instruction of straight-line code (a
/// simple operation, a move of PX, a multifunction instruction of those, whose parts all
/// read before any writes, or a line marker); `None` for anything else: a label, a branch,
/// a call, a loop boundary.
fn flow(mi: &MI) -> Option<(Vec<usize>, Vec<usize>)> {
    let simple = |m: &MI| super::straight_op(m) || super::px_op(m);
    let plain = match mi {
        MI::Loc(..) => return Some((Vec::new(), Vec::new())),
        MI::Multi(v) => v.iter().all(simple),
        m => simple(m),
    };
    let (d, u) = mi.defs_uses();
    plain.then(|| (halves(&u), halves(&d)))
}

// TRLC-LINKS: REQ-TC-1562
/// Whether every read of a half of PX in `mf` follows a write of that half in the same
/// stretch of straight-line code ([`flow`]): PX then carries no value from one block to
/// another, in particular none out of a loop whose moves are reordered.
fn local(mf: &MFunc) -> bool {
    let mut have = [false; 2];
    for mi in &mf.insts {
        let Some((u, d)) = flow(mi) else {
            have = [false; 2];
            continue;
        };
        if u.into_iter().any(|h| !have[h]) {
            return false;
        }
        d.into_iter().for_each(|h| have[h] = true);
    }
    true
}

// TRLC-LINKS: REQ-TC-1564
/// Whether the code `rest` after a straight-line run reads a half of PX the run left in it
/// (a multifunction instruction of a pipelined loop next to the run): the run's last write
/// of PX must then stay the last.
pub(super) fn read_after(rest: &[MI]) -> bool {
    let mut written = [false; 2];
    for mi in rest {
        let Some((u, d)) = flow(mi) else {
            return false;
        };
        if u.into_iter().any(|h| !written[h]) {
            return true;
        }
        d.into_iter().for_each(|h| written[h] = true);
    }
    false
}

// TRLC-LINKS: REQ-TC-1562
/// The webs of `body`, a loop body of `mf`: `None` when it does not move through PX, when a
/// half is read before the body writes it, or when PX is not [`local`] to its runs (the
/// exact register dependences then stay).
pub(super) fn webs(mf: &MFunc, body: &[MI]) -> Option<Webs> {
    if !body.iter().any(super::px_op) || !local(mf) {
        return None;
    }
    let n = body.len();
    let mut w = Webs {
        keys: vec![(Vec::new(), Vec::new()); n],
        spans: Vec::new(),
        writes: vec![Vec::new(); n],
    };
    // Per half: the web in it and its writer.
    let mut cur: [Option<(u32, usize)>; 2] = [None; 2];
    let mut next = 0u32;
    for (k, mi) in body.iter().enumerate() {
        let (d, u) = mi.defs_uses();
        for h in halves(&u) {
            let (web, writer) = cur[h]?;
            w.keys[k].1.push(Key::Px(h as u8, web));
            w.spans.push((GROUPS[h], writer, k, 0));
        }
        for h in halves(&d) {
            cur[h] = Some((next, k));
            w.keys[k].0.push(Key::Px(h as u8, next));
            w.writes[k].push(GROUPS[h]);
            next += 1;
        }
    }
    Some(w)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Addr, Class};

    // TRLC-LINKS: REQ-TC-1562
    /// A long-word load and a store through the halves: the whole register is a web of each
    /// half, the reservations run from each writer to its readers, and a body that reads PX
    /// before writing it has no webs.
    #[test]
    fn webs_of_whole_and_halves() {
        let mut mf = MFunc::default();
        let (p, q, r) = (mf.vreg(Class::I1), mf.vreg(Class::I1), mf.vreg(Class::R));
        let (px1, px2, px) = (Reg::Sys(Sys::Px1), Reg::Sys(Sys::Px2), Reg::Sys(Sys::Px));
        let body = vec![
            MI::Ld(px, false, Addr::Off(p, 0)),
            MI::Mov(None, r, px),
            MI::Mov(None, px, r),
            MI::St(px1, false, Addr::Off(q, 0)),
            MI::St(px2, false, Addr::Off(q, 1)),
        ];
        mf.insts = body.clone();
        let w = webs(&mf, &body).unwrap();
        assert_eq!(w.keys[0].0, vec![Key::Px(0, 0), Key::Px(1, 1)]);
        assert_eq!(w.keys[1].1, vec![Key::Px(0, 0), Key::Px(1, 1)]);
        assert_eq!(w.keys[3].1, vec![Key::Px(0, 2)]);
        assert_eq!(w.keys[4].1, vec![Key::Px(1, 3)]);
        let (g1, g2) = (GROUPS[0], GROUPS[1]);
        assert_eq!(
            w.spans,
            vec![(g1, 0, 1, 0), (g2, 0, 1, 0), (g1, 2, 3, 0), (g2, 2, 4, 0)]
        );
        assert_eq!(w.writes[2], vec![g1, g2]);
        assert!(w.writes[1].is_empty());
        mf.insts = body[1..].to_vec();
        assert!(webs(&mf, &body[1..]).is_none());
    }
}

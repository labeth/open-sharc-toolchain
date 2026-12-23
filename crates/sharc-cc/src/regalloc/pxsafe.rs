// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-REGALLOC
//! Spill code of a 40-bit value placed where PX is free (docs/perf.md, "40-bit memory").
//!
//! A 40-bit float is spilled and reloaded through PX (crate::regalloc::spill), so the three
//! instructions overwrite it. Where instruction selection leaves the moves of a value next
//! to each other that never matters. The schedulers do not: they put a computation beside
//! the transfer from PX (`F1 = F0 * F4, R2 = PX`) and other work between a transfer to PX
//! and the store, and a value whose reload or store lands there would take PX from the
//! value on its way through.
//!
//! PX is *held* at a point when the code after it reads a half before writing it. A reload
//! that lands where PX is held moves back to the nearest point before it where PX is free;
//! a store moves forward. Neither crosses a label, a branch, a call, a loop boundary or the
//! spill code of the same slot that it must stay behind or ahead of. When no such point
//! exists the allocation fails with [`PX_SPILLED`], and the function is compiled again with
//! the moves of PX in the order of the source (crate::sched::with_px_in_order).

use crate::legalize::Unsupported;
use crate::mir::{MFunc, Reg, Sys, MI};

/// The error of an allocation whose 40-bit spill code finds no place where PX is free.
pub const PX_SPILLED: &str = "40-bit spill where PX is held";

// TRLC-LINKS: REQ-TC-1566
/// Whether `e` is [`PX_SPILLED`].
pub fn px_spilled(e: &Unsupported) -> bool {
    e.0.starts_with(PX_SPILLED)
}

/// What an instruction of the function is to the spill being placed.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Tag {
    /// Code of the function.
    Code,
    /// One of the three instructions of a reload from the slot.
    Reload,
    /// One of the three instructions of a store to the slot.
    Store,
}

/// The instructions of a spill sequence.
const GROUP: usize = 3;

// TRLC-LINKS: REQ-TC-1566
/// Whether `mi` reads and whether it writes half `h` of PX (0 = PX1, 1 = PX2; PX is both).
/// The parts of a multifunction instruction read before any of them writes.
fn touches(mi: &MI, h: usize) -> (bool, bool) {
    let half = |r: &Reg| match r {
        Reg::Sys(Sys::Px) => true,
        Reg::Sys(Sys::Px1) => h == 0,
        Reg::Sys(Sys::Px2) => h == 1,
        _ => false,
    };
    let (d, u) = mi.defs_uses();
    (u.iter().any(half), d.iter().any(half))
}

// TRLC-LINKS: REQ-TC-1566
/// Whether the function's own code holds PX before instruction `p` of `insts`: on the way
/// from there a half is read before it is written. Every spill sequence is left out (`tags`),
/// not only the one being placed: a neighbouring one writes PX too, but it may move, and it
/// destroys the value held there just as well. The way follows the instructions in their
/// order, once around a hardware loop from its end, and ends at a call (PX is caller-saved,
/// docs/abi.md).
fn held(insts: &[MI], tags: &[Tag], p: usize) -> bool {
    (0..2).any(|h| {
        let (mut k, mut wrapped) = (p, Vec::new());
        while let Some(mi) = insts.get(k) {
            if tags[k] != Tag::Code {
                k += 1;
                continue;
            }
            match (mi, touches(mi, h)) {
                (_, (true, _)) => return true,
                (_, (_, true)) | (MI::Call(..) | MI::CallInd(..), _) => return false,
                (MI::LoopEnd(l), _) if !wrapped.contains(l) => {
                    wrapped.push(*l);
                    let top = insts
                        .iter()
                        .position(|m| matches!(m, MI::Do(_, e) if e == l));
                    k = top.unwrap_or(k);
                }
                _ => {}
            }
            k += 1;
        }
        false
    })
}

// TRLC-LINKS: REQ-TC-1566
/// Whether spill code may move across `mi`: an operation of straight-line code or a move
/// of PX, alone or in a multifunction instruction.
fn crossable(mi: &MI) -> bool {
    match mi {
        MI::Multi(v) => v.iter().all(crossable),
        m => crate::sched::straight_op(m) || crate::sched::px_op(m),
    }
}

/// The function's code while a spill is placed: instructions, their origins and tags.
pub(super) struct Placing<'a> {
    pub(super) insts: &'a mut Vec<MI>,
    pub(super) origin: &'a mut Vec<Option<usize>>,
    pub(super) tags: Vec<Tag>,
}

impl Placing<'_> {
    // TRLC-LINKS: REQ-TC-1566
    /// Moves the group at `g` to before the instruction now at `to` (`to` <= `g`, or beyond
    /// the group).
    fn shift(&mut self, g: usize, to: usize) {
        if to <= g {
            self.insts[to..g + GROUP].rotate_right(GROUP);
            self.origin[to..g + GROUP].rotate_right(GROUP);
            self.tags[to..g + GROUP].rotate_right(GROUP);
        } else {
            self.insts[g..to].rotate_left(GROUP);
            self.origin[g..to].rotate_left(GROUP);
            self.tags[g..to].rotate_left(GROUP);
        }
    }

    // TRLC-LINKS: REQ-TC-1566
    /// The nearest point before the reload at `g` where PX is free, with only code that a
    /// reload may cross in between (not a store to the slot: the reload would read the
    /// value before it). Other reloads may lie in between, but the point is not inside one.
    fn earlier(&self, g: usize) -> Option<usize> {
        let mut p = g;
        while p > 0 && crossable(&self.insts[p - 1]) && self.tags[p - 1] != Tag::Store {
            p -= 1;
            let whole = self.tags[p] == Tag::Code || run(&self.tags, p);
            if whole && !held(self.insts, &self.tags, p) {
                return Some(p);
            }
        }
        None
    }

    // TRLC-LINKS: REQ-TC-1566
    /// The nearest point after the store at `g` where PX is free, with only code of the
    /// function that a store may cross in between (no reload from the slot and no other
    /// store to it).
    fn later(&self, g: usize) -> Option<usize> {
        let mut p = g + GROUP;
        while p < self.insts.len() && crossable(&self.insts[p]) && self.tags[p] == Tag::Code {
            p += 1;
            if !held(self.insts, &self.tags, p) {
                return Some(p);
            }
        }
        None
    }

    // TRLC-LINKS: REQ-TC-1566
    /// Moves every reload and store of the spill that sits where PX is held to a point
    /// where it is free (module doc); [`PX_SPILLED`] when one has none.
    pub(super) fn place(&mut self, mf: &MFunc) -> Result<(), Unsupported> {
        let px = |mi: &MI| touches(mi, 0).0 || touches(mi, 1).0;
        let code = self.insts.iter().zip(&self.tags);
        if !code.clone().any(|(mi, t)| *t == Tag::Code && px(mi)) {
            return Ok(());
        }
        let stuck = || Unsupported(format!("{} in @{}", PX_SPILLED, mf.name));
        // Reloads from the first on (a move back shifts only what is before the group),
        // then stores from the last on.
        for g in self.groups(Tag::Reload) {
            self.free(g, Self::earlier).ok_or_else(stuck)?;
        }
        for g in self.groups(Tag::Store).into_iter().rev() {
            self.free(g, Self::later).ok_or_else(stuck)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-1566
    /// Where the groups tagged `t` start.
    fn groups(&self, t: Tag) -> Vec<usize> {
        let group = |k: &usize| self.tags[*k] == t && run(&self.tags, *k);
        (0..self.tags.len()).filter(group).collect()
    }

    // TRLC-LINKS: REQ-TC-1566
    /// Moves the group at `g`, if PX is held where it sits now, to the point `to` finds;
    /// `None` when there is no such point.
    fn free(&mut self, g: usize, to: fn(&Self, usize) -> Option<usize>) -> Option<()> {
        if held(self.insts, &self.tags, g + GROUP) {
            let to = to(self, g)?;
            self.shift(g, to);
        }
        Some(())
    }
}

// TRLC-LINKS: REQ-TC-1566
/// Whether a group starts at `k` of `tags`, `k` being inside a run of one tag: the run is
/// made of whole groups, so every third instruction of it starts one.
fn run(tags: &[Tag], k: usize) -> bool {
    let first = (0..k)
        .rev()
        .find(|j| tags[*j] != tags[k])
        .map_or(0, |j| j + 1);
    (k - first).is_multiple_of(GROUP)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Addr, Comp, Op2};

    const PX: Reg = Reg::Sys(Sys::Px);
    const PX1: Reg = Reg::Sys(Sys::Px1);
    const PX2: Reg = Reg::Sys(Sys::Px2);

    fn reload(t: Reg) -> Vec<MI> {
        let slot = |k| Addr::Off(Reg::I(6), -8 + k);
        let (lo, hi) = (MI::Ld(PX1, false, slot(0)), MI::Ld(PX2, false, slot(1)));
        vec![lo, hi, MI::Mov(None, t, PX)]
    }

    fn store(t: Reg) -> Vec<MI> {
        let slot = |k| Addr::Off(Reg::I(6), -8 + k);
        let (lo, hi) = (MI::St(PX1, false, slot(0)), MI::St(PX2, false, slot(1)));
        vec![MI::Mov(None, PX, t), lo, hi]
    }

    fn placed(parts: Vec<(Tag, Vec<MI>)>) -> Result<Vec<MI>, Unsupported> {
        let mut insts = Vec::new();
        let mut tags = Vec::new();
        for (t, v) in parts {
            tags.extend(v.iter().map(|_| t));
            insts.extend(v);
        }
        let mut origin = vec![None; insts.len()];
        let mut p = Placing {
            insts: &mut insts,
            origin: &mut origin,
            tags,
        };
        p.place(&MFunc::default())?;
        Ok(insts)
    }

    // TRLC-LINKS: REQ-TC-1566
    /// A reload between a load of PX and the transfer from it moves before the load; a
    /// store after a transfer whose value PX still carries to memory moves behind the
    /// store; neither crosses a label.
    #[test]
    fn spill_code_leaves_a_held_px() {
        let (a, b, t) = (Reg::R(0), Reg::R(4), Reg::R(8));
        let ld = MI::Ld(PX, false, Addr::Off(Reg::I(4), 0));
        let st = MI::St(PX, false, Addr::Off(Reg::I(4), 2));
        let mul = MI::Comp(None, Comp::Op2(Op2::FMul, a, a, t));
        let get = MI::Mov(None, b, PX);
        let both = MI::Multi(vec![mul.clone(), get.clone()]);
        let code = |v: &[&MI]| {
            (
                Tag::Code,
                v.iter().map(|m| (*m).clone()).collect::<Vec<MI>>(),
            )
        };
        let other = MI::Comp(None, Comp::Op2(Op2::FMul, a, a, a));
        let parts = vec![
            code(&[&ld, &other]),
            (Tag::Reload, reload(t)),
            code(&[&both]),
        ];
        let mut want = reload(t);
        want.extend([ld.clone(), other.clone(), both.clone()]);
        assert_eq!(placed(parts).unwrap(), want);
        // A value transferred from PX and spilled, while PX still carries it to a store.
        let got = placed(vec![
            code(&[&ld, &get]),
            (Tag::Store, store(b)),
            code(&[&st]),
        ])
        .unwrap();
        let mut want = vec![ld.clone(), get.clone(), st.clone()];
        want.extend(store(b));
        assert_eq!(got, want);
        // Where PX is free nothing moves.
        let free = vec![code(&[&ld, &get]), (Tag::Reload, reload(t)), code(&[&mul])];
        let n = placed(free).unwrap();
        assert_eq!(n[2..5], reload(t)[..]);
        // No place: a label before the load.
        let lab = MI::Label(3);
        let stuck = vec![code(&[&lab, &ld]), (Tag::Reload, reload(t)), code(&[&both])];
        assert!(placed(stuck).is_ok());
        let stuck = vec![code(&[&ld, &lab]), (Tag::Reload, reload(t)), code(&[&both])];
        assert!(placed(stuck).is_err_and(|e| px_spilled(&e)));
    }

    // TRLC-LINKS: REQ-TC-1566
    /// Two reloads side by side where PX is held both move out of the way: the first is not
    /// safe because the second writes PX after it, as the second moves. The same for a reload
    /// beside a store.
    #[test]
    fn spill_code_side_by_side_leaves_a_held_px() {
        let (a, t, u) = (Reg::R(0), Reg::R(8), Reg::R(9));
        let put = MI::Mov(None, PX, a);
        let st = MI::St(PX, false, Addr::Off(Reg::I(4), 2));
        let code = |m: &MI| (Tag::Code, vec![m.clone()]);
        let two = [reload(t), reload(u)].concat();
        let got = placed(vec![code(&put), (Tag::Reload, two.clone()), code(&st)]).unwrap();
        assert_eq!(got[6..], [put.clone(), st.clone()]);
        assert_eq!(got.iter().filter(|m| two.contains(m)).count(), 6);
        // (each reload stays whole)
        assert!(matches!(got[2], MI::Mov(None, _, PX)) && matches!(got[5], MI::Mov(None, _, PX)));
        let got = placed(vec![
            code(&put),
            (Tag::Reload, reload(t)),
            (Tag::Store, store(t)),
            code(&st),
        ])
        .unwrap();
        let want = [reload(t), vec![put, st], store(t)].concat();
        assert_eq!(got, want);
    }
}

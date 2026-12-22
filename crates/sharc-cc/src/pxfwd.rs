// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Moves through PX that repeat what PX already holds (docs/perf.md, "40-bit memory"). A
//! 40-bit float passes through PX on its way to and from memory, and instruction selection
//! and spilling each emit a whole load or store:
//!
//! - `PX = Rn; ...; PX = Rn` (a value stored twice): the second transfer is dropped.
//! - `DM(a) = PX1; ...; PX1 = DM(a)` (and PX2, and the long word; a spill and its reload):
//!   the load is dropped while the half still holds the word and nothing has written memory
//!   at an address that may be `a`.
//! - `Rn = PX` to the register whose value PX holds is dropped.
//!
//! `Rn = PX; PX = Rn` is not one of them: the second transfer clears the 24 bits of PX1
//! below the value (PGR 2-10), which a store writes as zeros (docs/abi.md, "40-bit values in
//! memory"); PX loaded from memory may hold anything there.
//!
//! All are found within one straight-line run of instructions; any label, branch, call or
//! loop boundary forgets everything. A function that accesses volatile memory keeps all its
//! loads: the word may have changed since PX was stored to it.

use crate::mir::{Addr, Class, MFunc, Reg, Sys, MI};

const PX: Reg = Reg::Sys(Sys::Px);

/// A word of memory: the space (PM) and an address that names the same word while its
/// registers are unchanged.
type Word = (bool, Addr);

/// What is known between two instructions of a run.
#[derive(Default)]
struct Known {
    /// The data register whose 40 bits PX holds in its upper 40.
    reg: Option<Reg>,
    /// The 24 bits of PX below them are zero: PX was written by a transfer from `reg`.
    clear: bool,
    /// Per half (PX1, PX2): the word of memory the half equals.
    word: [Option<Word>; 2],
}

// TRLC-LINKS: REQ-TC-1563
/// The halves (0 = PX1, 1 = PX2) `r` covers.
fn halves(r: Reg) -> &'static [usize] {
    match r {
        Reg::Sys(Sys::Px) => &[0, 1],
        Reg::Sys(Sys::Px1) => &[0],
        Reg::Sys(Sys::Px2) => &[1],
        _ => &[],
    }
}

// TRLC-LINKS: REQ-TC-1563
/// The word `k` words above address `a`, when `a` names a fixed word (no register of it is
/// stepped by the access).
fn word_at(a: &Addr, k: i32) -> Option<Addr> {
    match a {
        Addr::Off(r, o) => Some(Addr::Off(*r, o + k)),
        Addr::Abs(s, o) => Some(Addr::Abs(s.clone(), o + k)),
        Addr::Slot(s, w) => Some(Addr::Slot(*s, w + k)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1563
/// The words the PX access `mi` moves, per half it names: `None` for a half whose word has
/// no fixed address.
fn px_words(mi: &MI) -> Option<(Reg, bool, Vec<Option<Addr>>)> {
    let (MI::Ld(r, pm, a) | MI::St(r, pm, a)) = mi else {
        return None;
    };
    let n = halves(*r).len();
    (n > 0).then(|| (*r, *pm, (0..n as i32).map(|k| word_at(a, k)).collect()))
}

// TRLC-LINKS: REQ-TC-1563
/// The registers address `a` is formed from.
fn addr_regs(a: &Addr) -> Vec<Reg> {
    match a {
        Addr::Off(r, _) | Addr::PostImm(r, _) => vec![*r],
        Addr::Post(r, m) | Addr::PreM(r, m) => vec![*r, *m],
        Addr::Abs(..) | Addr::Slot(..) => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-1563
/// Whether the word at `a` is the same word with the same contents after an instruction
/// that writes the registers `defs` and stores to `stores`: no register of the address is
/// written and every store is to an address known to be another.
fn stays(a: &Addr, defs: &[Reg], stores: &[Option<Addr>]) -> bool {
    let apart = |sa: &Option<Addr>| {
        sa.as_ref()
            .is_some_and(|sa| crate::peep::addr_distinct(sa, a))
    };
    !addr_regs(a).iter().any(|r| defs.contains(r)) && stores.iter().all(apart)
}

impl Known {
    // TRLC-LINKS: REQ-TC-1563
    /// Whether `mi` only repeats what is known: a transfer between PX and the register whose
    /// value PX holds, in either direction, or a load of words the halves equal.
    fn repeats(&self, mi: &MI) -> bool {
        match mi {
            MI::Mov(None, d, s) if *d == PX => self.clear && self.reg == Some(*s),
            MI::Mov(None, d, s) if *s == PX => self.reg == Some(*d),
            MI::Ld(..) => px_words(mi).is_some_and(|(r, pm, ws)| {
                let same = |(h, w): (&usize, &Option<Addr>)| {
                    w.is_some() && self.word[*h] == w.clone().map(|w| (pm, w))
                };
                halves(r).iter().zip(&ws).all(same)
            }),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-1563
    /// Forgets what `mi` may change: the register PX holds when either is written, a half's
    /// word when the half or a register of the address is written or when a store may write
    /// the word (the spaces share their addresses, so a store through either bus may).
    fn forget(&mut self, mi: &MI) {
        let (defs, _) = mi.defs_uses();
        let px_def = |h: usize| defs.iter().any(|d| halves(*d).contains(&h));
        if px_def(0) || px_def(1) || self.reg.is_some_and(|r| defs.contains(&r)) {
            self.reg = None;
        }
        let stores = stored(mi);
        for h in 0..2 {
            let kept = |(_, a): &(bool, Addr)| !px_def(h) && stays(a, &defs, &stores);
            self.word[h] = self.word[h].take().filter(kept);
        }
    }

    // TRLC-LINKS: REQ-TC-1563
    /// Records what `mi` establishes, after [`Self::forget`]: the data register a transfer
    /// leaves equal to the upper 40 bits of PX, the words a PX access leaves in the halves.
    fn learn(&mut self, mf: &MFunc, mi: &MI) {
        let data = |r: &Reg| mf.class_of(*r) == Some(Class::R);
        match mi {
            MI::Mov(None, d, s) if *d == PX && data(s) => (self.reg, self.clear) = (Some(*s), true),
            MI::Mov(None, d, s) if *s == PX && data(d) && self.reg.is_none() => {
                (self.reg, self.clear) = (Some(*d), false)
            }
            _ => self.learn_words(mi),
        }
    }

    // TRLC-LINKS: REQ-TC-1563
    /// [`Known::learn`] for the words a load or store of PX leaves in its halves.
    fn learn_words(&mut self, mi: &MI) {
        let Some((r, pm, ws)) = px_words(mi) else {
            return;
        };
        for (h, w) in halves(r).iter().zip(ws) {
            self.word[*h] = w.map(|w| (pm, w));
        }
    }
}

// TRLC-LINKS: REQ-TC-1563
/// The words `mi` stores to, each with its address when it has a fixed one.
fn stored(mi: &MI) -> Vec<Option<Addr>> {
    match mi {
        MI::St(_, _, a) | MI::StC(_, _, a) => (0..mi.mem_words())
            .map(|k| {
                if k == 0 {
                    Some(a.clone())
                } else {
                    word_at(a, k)
                }
            })
            .collect(),
        MI::Multi(v) => v.iter().flat_map(stored).collect(),
        _ => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-1563
/// Whether `mi` keeps a run going: an operation of straight-line code or a move of PX, alone
/// or in a multifunction instruction.
fn in_run(mi: &MI) -> bool {
    match mi {
        MI::Multi(v) => v.iter().all(in_run),
        MI::Loc(..) => true,
        m => crate::sched::straight_op(m) || crate::sched::px_op(m),
    }
}

// TRLC-LINKS: REQ-TC-1563
/// Removes the moves through PX of `mf` that repeat what PX holds (module doc). Works on
/// virtual and on allocated registers.
pub fn run(mf: &mut MFunc) {
    if !mf.insts.iter().any(crate::sched::px_op) {
        return;
    }
    let mut known = Known::default();
    let mut keep = Vec::with_capacity(mf.insts.len());
    for mi in &mf.insts {
        if !in_run(mi) {
            known = Known::default();
            keep.push(true);
            continue;
        }
        let read = matches!(mi, MI::Ld(..)) && mf.has_volatile;
        let drop = !read && known.repeats(mi);
        keep.push(!drop);
        if !drop {
            known.forget(mi);
            known.learn(mf, mi);
        }
    }
    let mut it = keep.into_iter();
    mf.insts.retain(|_| it.next().unwrap());
}

#[cfg(test)]
mod tests {
    use super::*;

    fn px_half(h: usize) -> Reg {
        Reg::Sys([Sys::Px1, Sys::Px2][h])
    }

    // TRLC-LINKS: REQ-TC-1563
    /// A value stored twice is transferred once; a copy keeps both transfers (the second
    /// clears the bits below the value); a second transfer from PX to the register is
    /// dropped.
    #[test]
    fn repeated_transfers() {
        let mut mf = MFunc::default();
        let (p, q, r) = (mf.vreg(Class::I1), mf.vreg(Class::I1), mf.vreg(Class::R));
        let ld = MI::Ld(PX, false, Addr::Off(p, 0));
        let st = |k| MI::St(PX, false, Addr::Off(q, k));
        let (get, put) = (MI::Mov(None, r, PX), MI::Mov(None, PX, r));
        let copy = vec![ld.clone(), get.clone(), put.clone(), st(0)];
        mf.insts = copy.clone();
        run(&mut mf);
        assert_eq!(mf.insts, copy);
        mf.insts = vec![put.clone(), st(0), put.clone(), st(2), get.clone()];
        run(&mut mf);
        assert_eq!(mf.insts, vec![put.clone(), st(0), st(2)]);
        mf.insts = vec![ld.clone(), get.clone(), st(0), get.clone()];
        run(&mut mf);
        assert_eq!(mf.insts, vec![ld, get, st(0)]);
    }

    // TRLC-LINKS: REQ-TC-1563
    /// A reload of the words just stored is dropped; not after a store that may write them,
    /// after a label, or when a half was written since.
    #[test]
    fn reload_after_store() {
        let (r, s, p) = (Reg::R(0), Reg::R(4), Reg::I(4));
        let slot = |h: usize| Addr::Off(Reg::I(6), -8 + h as i32);
        let put = MI::Mov(None, PX, r);
        let st = |h| MI::St(px_half(h), false, slot(h));
        let ld = |h| MI::Ld(px_half(h), false, slot(h));
        let get = MI::Mov(None, s, PX);
        let spill = vec![put.clone(), st(0), st(1)];
        let with = |mid: Vec<MI>| {
            let mut v = spill.clone();
            v.extend(mid);
            v.extend([ld(0), ld(1), get.clone()]);
            v
        };
        let after = |mid: Vec<MI>| {
            let mut mf = MFunc {
                insts: with(mid),
                ..MFunc::default()
            };
            run(&mut mf);
            mf.insts
        };
        let mut want = spill.clone();
        want.push(get.clone());
        assert_eq!(after(Vec::new()), want);
        // A store to another word of the frame keeps the fact, one through a pointer does not.
        let other = MI::St(Reg::R(1), false, Addr::Off(Reg::I(6), -3));
        assert_eq!(after(vec![other.clone()]).len(), want.len() + 1);
        let wild = MI::St(Reg::R(1), false, Addr::Off(p, 0));
        assert_eq!(after(vec![wild.clone()]), with(vec![wild]));
        assert_eq!(after(vec![MI::Label(7)]), with(vec![MI::Label(7)]));
        let half = MI::Ld(px_half(0), false, Addr::Off(p, 0));
        let got = after(vec![half.clone()]);
        assert!(got.contains(&ld(0)) && !got.contains(&ld(1)));
        // The slot may be volatile: both loads stay.
        let mut mf = MFunc {
            insts: with(Vec::new()),
            has_volatile: true,
            ..MFunc::default()
        };
        run(&mut mf);
        assert_eq!(mf.insts, with(Vec::new()));
    }
}

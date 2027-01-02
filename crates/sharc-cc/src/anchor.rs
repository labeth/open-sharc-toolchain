// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Accesses through a nearer register that is there anyway. An access packs beside a computation
//! only with an offset of -32..31 (instruction type 4, PGR 9-17). When `d->x` lies further from
//! the structure pointer `B`, but another index register holds `W = B + c` all the time (the
//! start of an array of `*d` that a loop walks over), `DM(o, B)` becomes `DM(o - c, W)`: the same
//! word, now packable. crate::window takes a register of its own for that and runs after this.
//!
//! Both registers are written once in the allocated function, `B` before `W`, and the accesses
//! lie where `W` is always set. Without a later write no other value ever needs the register, so
//! its longer life costs nothing; only a call could change it, if it is caller-saved.

use crate::mir::{Addr, MFunc, Reg, MI};
use crate::regalloc::Cfg;
use std::collections::BTreeMap;

/// `reg = base + offset` from instruction `at` on.
struct Anchor {
    reg: Reg,
    base: Reg,
    offset: i32,
    at: usize,
}

// TRLC-LINKS: REQ-TC-334
/// Where each index register is written, in the order of the code.
fn writes(mf: &MFunc) -> BTreeMap<Reg, Vec<usize>> {
    let all = mf.insts.iter().enumerate();
    let defs = all.flat_map(|(k, mi)| mi.defs_uses().0.into_iter().map(move |r| (r, k)));
    let mut out: BTreeMap<Reg, Vec<usize>> = BTreeMap::new();
    for (r, k) in defs.filter(|(r, _)| matches!(r, Reg::I(_))) {
        out.entry(r).or_default().push(k);
    }
    out
}

// TRLC-LINKS: REQ-TC-334
/// The [`Anchor`] that the `writes` of `reg` make: `W = MODIFY(B, c)`, or a copy of `B` and a
/// `MODIFY` of it in the same block.
fn anchor(mf: &MFunc, reg: Reg, writes: &[usize]) -> Option<Anchor> {
    let (&first, &at) = (writes.first()?, writes.last()?);
    let MI::Modify(_, from, offset) = mf.insts[at] else {
        return None;
    };
    let base = match (writes.len(), &mf.insts[first]) {
        (1, _) => from,
        (2, MI::Mov(None, _, b)) if from == reg => *b,
        _ => return None,
    };
    let made = straight(&mf.insts[first..=at]) && base != reg && same_dag(base, reg);
    made.then_some(Anchor {
        reg,
        base,
        offset,
        at,
    })
}

// TRLC-LINKS: REQ-TC-334
/// Whether the instructions run one after the other.
fn straight(insts: &[MI]) -> bool {
    let turn = |m: &MI| matches!(m, MI::Label(_) | MI::LoopEnd(_) | MI::Do(..) | MI::Jump(..));
    !insts.iter().any(turn)
}

// TRLC-LINKS: REQ-TC-334
/// Whether `base` is an index register, but not the frame's, in the DAG of `reg`.
fn same_dag(base: Reg, reg: Reg) -> bool {
    match (base, reg) {
        (Reg::I(6 | 7), _) => false,
        (Reg::I(b), Reg::I(r)) => (b >= 8) == (r >= 8),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-334
/// The anchors of `mf` whose two registers keep their values.
fn anchors(mf: &MFunc) -> Vec<Anchor> {
    let writes = writes(mf);
    let calls = mf.insts.iter().any(crate::peep::is_call);
    let kept = |r: Reg| !calls || !crate::regalloc::caller_saved(r);
    let found = writes.iter().filter_map(|(r, at)| anchor(mf, *r, at));
    found
        .filter(|a| {
            let base = writes.get(&a.base).map_or(&[][..], Vec::as_slice);
            kept(a.reg) && kept(a.base) && matches!(base, [b] if *b < a.at)
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-334
/// The block of `g` that holds instruction `k`.
fn block_of(g: &Cfg, k: usize) -> Option<usize> {
    g.blocks
        .iter()
        .position(|(from, to)| (*from..*to).contains(&k))
}

// TRLC-LINKS: REQ-TC-334
/// The instructions of `g` that run only after `a` is set.
fn after(g: &Cfg, a: &Anchor) -> Vec<std::ops::Range<usize>> {
    let Some(home) = block_of(g, a.at) else {
        return Vec::new();
    };
    let blocks = g.blocks.iter().enumerate();
    let later = blocks.filter(|(b, _)| crate::slpblock::fuse::dominates(g, home, *b));
    later
        .map(|(b, &(from, to))| if b == home { a.at + 1..to } else { from..to })
        .collect()
}

// TRLC-LINKS: REQ-TC-334
/// Lets the far accesses of `mf` go through a nearer register that holds its value anyway.
pub(crate) fn reuse(mf: &mut MFunc) {
    let on = crate::window::enabled() && crate::window::eligible(mf);
    if !on || !crate::window::circular_regs(mf).is_empty() {
        return;
    }
    let anchors = anchors(mf);
    if anchors.is_empty() {
        return;
    }
    let g = crate::regalloc::cfg(mf);
    for a in anchors {
        let places: Vec<usize> = after(&g, &a).into_iter().flatten().collect();
        let used = places.iter().map(|k| redirect(&mut mf.insts[*k], &a));
        if used.fold(false, |any, one| any | one) {
            mf.windows.push((a.reg, a.base, a.offset));
        }
    }
}

// TRLC-LINKS: REQ-TC-334
/// Lets the far accesses of `mi` through the base go through `a`; true if there was one.
fn redirect(mi: &mut MI, a: &Anchor) -> bool {
    match mi {
        MI::Multi(parts) => {
            let changed = parts.iter_mut().map(|p| redirect(p, a));
            changed.fold(false, |any, one| any | one)
        }
        MI::Ld(_, _, Addr::Off(b, o)) | MI::St(_, _, Addr::Off(b, o))
            if *b == a.base
                && !crate::window::near(*o)
                && crate::window::near(o.wrapping_sub(a.offset)) =>
        {
            (*b, *o) = (a.reg, *o - a.offset);
            true
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `I0 = I4 + 100`, then a loop that reads `words` of I4, then `last`.
    fn func(words: &[i32], last: MI) -> MFunc {
        let (b, w) = (Reg::I(4), Reg::I(0));
        let read = |o: &i32| MI::Ld(Reg::R(2), false, Addr::Off(b, *o));
        let mut insts = vec![
            MI::Mov(None, b, Reg::R(4)),
            read(&99),
            MI::Mov(None, w, b),
            MI::Modify(w, w, 100),
            MI::Do(Reg::R(0), 1),
        ];
        insts.extend(words.iter().map(read));
        insts.extend([MI::LoopEnd(1), last, MI::Ret]);
        MFunc {
            insts,
            ..Default::default()
        }
    }

    /// The addresses of the loads of `func` once [`reuse`] has run.
    fn reads(words: &[i32], last: MI) -> Vec<(Reg, i32)> {
        let mut mf = func(words, last);
        reuse(&mut mf);
        let all = mf.insts.iter().filter_map(|m| match m {
            MI::Ld(_, _, Addr::Off(r, o)) => Some((*r, *o)),
            _ => None,
        });
        all.collect()
    }

    // TRLC-LINKS: REQ-TC-334
    #[test]
    fn far_accesses_go_through_a_register_that_is_there() {
        let (b, w) = (Reg::I(4), Reg::I(0));
        // The read before the register is set stays, as do the near and the farther one.
        assert_eq!(
            reads(&[102, 68, 3, 132], MI::Nop),
            [(b, 99), (w, 2), (w, -32), (b, 3), (b, 132)]
        );
    }

    // TRLC-LINKS: REQ-TC-334
    #[test]
    fn a_register_that_moves_is_no_anchor() {
        let (b, w) = (Reg::I(4), Reg::I(0));
        for last in [
            MI::Modify(w, w, 1),
            MI::Modify(b, b, 1),
            MI::Call("g".into()),
        ] {
            assert_eq!(reads(&[102], last), [(b, 99), (b, 102)]);
        }
    }
}

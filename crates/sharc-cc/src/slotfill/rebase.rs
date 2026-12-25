// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Offset rebasing in slot filling: a guest that addresses `Off(I, o)` (`DM(o, I)`) moves past
//! an instruction that post-modifies `I` by a known step `c` (`DM(I, c)`, or `DM(I, Mk)` with
//! a constant modify register, docs/abi.md) with its offset changed so it still addresses the
//! same word: `o - c` below the step, `o + c` above it. That is the form of a stream's
//! relative accesses (crate::fstream, crate::sstream: stores and second loads at the stream
//! position), which otherwise stay where the stream's reads around them hold them. The new
//! offset must fit six bits (so the move still packs); the two accesses must be independent
//! with both addresses read before the step (the guest's word against the word the step's
//! access reaches). Accesses through the index register of a circular buffer stay on their side
//! of its steps, which wrap.

use super::{Acc, Dir, Item, Run};
use crate::mir::{Addr, Reg, MI};

/// The offsets an access may have and still pack (six-bit immediate, PGR 9-17).
const REACH: std::ops::RangeInclusive<i32> = -32..=31;

impl Run<'_> {
    // TRLC-LINKS: REQ-TC-331, REQ-TC-333, REQ-TC-539
    /// Whether guest `g` may go on past `j` in direction `d` (`skip`: a destination about to
    /// be renamed): it passes; or, with no `skip`, it passes rebased (then `g` is the rebased
    /// item); or `g` is a step of an index register that `j` addresses relative to, and `j`
    /// passes rebased (then `j` is, its previous state in `log`).
    pub(super) fn advance(
        &mut self,
        (g, j): (usize, usize),
        (d, skip): (Dir, Option<Reg>),
        log: &mut Vec<(usize, Item)>,
    ) -> bool {
        if self.passes(g, j, skip) {
            return true;
        }
        if let Some(x) = skip.is_none().then(|| self.rebased_past(g, j, d)).flatten() {
            self.items[g] = x;
            return true;
        }
        let Some(y) = self.passed_rebased(g, j, (d, skip)) else {
            return false;
        };
        log.push((j, std::mem::replace(&mut self.items[j], y)));
        true
    }

    // TRLC-LINKS: REQ-TC-539
    /// Puts back the items of `log` (latest first).
    pub(super) fn roll_back(&mut self, log: Vec<(usize, Item)>) {
        for (j, it) in log.into_iter().rev() {
            self.items[j] = it;
        }
    }

    // TRLC-LINKS: REQ-TC-539, REQ-TC-660
    /// Whether an access through `i` may take another offset to pass a step of `i`: not where
    /// the step may wrap (a circular buffer, PGR 6-20; the offset of a pre-modify access never
    /// wraps, so the word after the last one would lie behind the buffer).
    fn may_rebase(&self, i: Reg) -> bool {
        !self.simd && !self.circular.contains(&i) && super::pair::on("rebase")
    }

    // TRLC-LINKS: REQ-TC-539
    /// Instruction `j` rebased for guest `g`, a step of index register `I` by `c` (one access,
    /// a post-modify), passing it in direction `d`: `j`'s accesses `Off(I, o)` move to `o - c`
    /// when the step goes up past them, `o + c` when it goes down; when `j` touches `I` only
    /// so, stays encodable, its offsets fit six bits, and the two are independent (`skip`: a
    /// register about to be renamed).
    fn passed_rebased(&self, g: usize, j: usize, (d, skip): (Dir, Option<Reg>)) -> Option<Item> {
        let (x, y) = (&self.items[g], &self.items[j]);
        let [part] = x.parts.as_slice() else {
            return None;
        };
        let (i, c) = own_step(part).filter(|(i, _)| self.may_rebase(*i))?;
        let shift = if d == Dir::Up { -c } else { c };
        let moved = shifted(&y.parts, i, shift)?;
        let new = match moved.as_slice() {
            [one] => one.clone(),
            v => MI::Multi(crate::bundle::realize(self.mf, v)?),
        };
        // Both read from the index register's value before the step.
        let before = if d == Dir::Up { 0 } else { c };
        let y_before = Item::new(self.mf, &MI::Multi(shifted(&y.parts, i, before)?), false);
        let x_before = Item::new(self.mf, &with_offset(part, i, 0), false);
        let new = Item::new(self.mf, &new, false);
        let skips: Vec<Reg> = [Some(i), skip].into_iter().flatten().collect();
        let independent =
            super::mem_independent((&x_before.mem, &y_before.mem), (self.private, false));
        (!y.stub && regs_apart_but(x, &new, &skips) && independent).then_some(new)
    }

    // TRLC-LINKS: REQ-TC-539
    /// Guest `g` (one access through `Off(I, o)`) rebased to pass `j` in direction `d`, when
    /// `j`'s only conflict with it is a post-modify of `I` by a known step.
    pub(super) fn rebased_past(&self, g: usize, j: usize, d: Dir) -> Option<Item> {
        self.rebased_item(&self.items[g], &self.items[j], d)
    }

    // TRLC-LINKS: REQ-TC-539
    /// [`Run::rebased_past`] for items: `x` rebased to pass `y` in direction `d`.
    pub(super) fn rebased_item(&self, x: &Item, y: &Item, d: Dir) -> Option<Item> {
        let [part] = x.parts.as_slice() else {
            return None;
        };
        let Some(Addr::Off(i, o)) = address(part) else {
            return None;
        };
        let (i, o) = (*i, *o);
        let (c, at) = step_of(y, i).filter(|_| self.may_rebase(i))?;
        // The guest's offset from I as it is before the step, before and after the move.
        let (before, new) = match d {
            Dir::Down => (o, o - c),
            Dir::Up => (o + c, o + c),
        };
        if !REACH.contains(&new) {
            return None;
        }
        let moved = Item::new(self.mf, &with_offset(part, i, new), false);
        let x_before = Item::new(self.mf, &with_offset(part, i, before), false);
        let y_before = self.access_at(y, at, i);
        let independent = super::mem_independent((&x_before.mem, &y_before), (self.private, false));
        let apart = !y.stub && super::regs_apart(&moved, y, Some(i));
        (apart && independent).then_some(moved)
    }

    // TRLC-LINKS: REQ-TC-539
    /// The memory accesses of `y` with its access through part `at` read as `Off(i, 0)` (the
    /// word it reaches, from the index register's value before the step).
    fn access_at(&self, y: &Item, at: usize, i: Reg) -> Vec<Acc> {
        y.parts
            .iter()
            .enumerate()
            .filter_map(|(k, p)| {
                let p = if k == at {
                    with_offset(p, i, 0)
                } else {
                    p.clone()
                };
                super::access(self.mf, &p)
            })
            .collect()
    }
}

// TRLC-LINKS: REQ-TC-539
/// No register but `skips` is written by one of `x`, `y` and read or written by the other.
fn regs_apart_but(x: &Item, y: &Item, skips: &[Reg]) -> bool {
    let clash = |a: &[Reg], b: &[Reg]| a.iter().any(|r| !skips.contains(r) && b.contains(r));
    !clash(&x.defs, &y.uses) && !clash(&x.uses, &y.defs) && !clash(&x.defs, &y.defs)
}

// TRLC-LINKS: REQ-TC-539
/// If `mi` is one load or store that steps its index register `I` by a known `c` (post-modify),
/// and does not load `I` itself: `(I, c)`.
fn own_step(mi: &MI) -> Option<(Reg, i32)> {
    let (i, c) = match address(mi)? {
        Addr::PostImm(i, c) => (*i, *c),
        Addr::Post(i, m) => (*i, const_step(*m)?),
        _ => return None,
    };
    let loads_i = matches!(mi, MI::Ld(r, ..) if *r == i);
    (!loads_i).then_some((i, c))
}

// TRLC-LINKS: REQ-TC-539
/// `parts` with every access `Off(i, o)` at `o + shift`; None if one would leave six bits or a
/// part touches `i` otherwise.
fn shifted(parts: &[MI], i: Reg, shift: i32) -> Option<Vec<MI>> {
    parts
        .iter()
        .map(|p| {
            let (defs, uses) = p.defs_uses();
            if !defs.contains(&i) && !uses.contains(&i) {
                return Some(p.clone());
            }
            match (p, address(p)) {
                (MI::Ld(r, ..), _) if *r == i => None,
                (_, Some(Addr::Off(b, o)))
                    if *b == i && REACH.contains(&(o + shift)) && !defs.contains(&i) =>
                {
                    Some(with_offset(p, i, o + shift))
                }
                _ => None,
            }
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-539
/// The address of a load or store.
fn address(mi: &MI) -> Option<&Addr> {
    match mi {
        MI::Ld(_, _, a) | MI::St(_, _, a) => Some(a),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-539
/// The load or store `mi` addressing `Off(i, o)` instead.
fn with_offset(mi: &MI, i: Reg, o: i32) -> MI {
    let a = Addr::Off(i, o);
    match mi {
        MI::Ld(r, pm, _) => MI::Ld(*r, *pm, a),
        MI::St(r, pm, _) => MI::St(*r, *pm, a),
        other => other.clone(),
    }
}

// TRLC-LINKS: REQ-TC-539
/// If `y` writes `i` only by one post-modify access with a known step: the step and the
/// part of that access.
fn step_of(y: &Item, i: Reg) -> Option<(i32, usize)> {
    let mut found = None;
    for (k, p) in y.parts.iter().enumerate() {
        if !p.defs_uses().0.contains(&i) {
            continue;
        }
        let step = match address(p) {
            Some(Addr::PostImm(b, c)) if *b == i => *c,
            Some(Addr::Post(b, m)) if *b == i => const_step(*m)?,
            _ => return None,
        };
        // A load into the index register itself is no step.
        if matches!(p, MI::Ld(d, ..) if *d == i) || found.is_some() {
            return None;
        }
        found = Some((step, k));
    }
    found
}

// TRLC-LINKS: REQ-TC-539
/// The value of a constant modify register (docs/abi.md: M5/M13 = 0, M6/M14 = 1,
/// M7/M15 = -1).
fn const_step(m: Reg) -> Option<i32> {
    match m {
        Reg::M(5 | 13) => Some(0),
        Reg::M(6 | 14) => Some(1),
        Reg::M(7 | 15) => Some(-1),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::super::{run, with_slotfill};
    use crate::mir::{Addr, Comp, MFunc, Op2, Reg, MI};

    // TRLC-LINKS: REQ-TC-539
    fn r(n: u8) -> Reg {
        Reg::R(n)
    }
    // TRLC-LINKS: REQ-TC-539
    fn fadd(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FAdd, r(d), r(a), r(b)))
    }

    // TRLC-LINKS: REQ-TC-539
    /// A store relative to a stream register moves down past the stream's next read with
    /// its offset one less, into a free computation; one that would address the word the
    /// read reaches stays.
    #[test]
    fn relative_store_passes_a_stream_read() {
        let i0 = Reg::I(0);
        let read = MI::Multi(vec![
            fadd(2, 1, 2),
            MI::Ld(r(8), false, Addr::PostImm(i0, 1)),
        ]);
        let body = |o: i32| {
            vec![
                MI::Li(i0, crate::mir::Imm::Sym("_x".into(), 0)),
                MI::Li(r(12), crate::mir::Imm::Num(3)),
                MI::St(r(4), false, Addr::Off(i0, o)),
                read.clone(),
                fadd(5, 8, 3),
            ]
        };
        let fill = |insts: Vec<MI>| {
            let mut mf = MFunc {
                name: "f".into(),
                data_syms: [("_x".to_string(), false)].into(),
                insts,
                ..Default::default()
            };
            with_slotfill(true, || run(&mut mf));
            mf.insts
        };
        let out = fill(body(-2));
        let want = MI::Multi(vec![MI::St(r(4), false, Addr::Off(i0, -3)), fadd(5, 8, 3)]);
        assert_eq!(out.last(), Some(&want), "{out:?}");
        assert_eq!(out.len(), 4);
        // Offset 0 is the word the read reaches: the store stays above it.
        assert_eq!(fill(body(0)), body(0));
    }

    // TRLC-LINKS: REQ-TC-539
    /// A stream read whose register the store above it still reads moves up renamed past the
    /// store into the computation that makes the stored value; the store, now after the read's
    /// step, addresses its word one lower.
    #[test]
    fn stream_read_passes_a_relative_store() {
        let i0 = Reg::I(0);
        let fsub = |d: u8, a: u8, b: u8| MI::Comp(None, Comp::Op2(Op2::FSub, r(d), r(a), r(b)));
        let insts = vec![
            MI::Li(i0, crate::mir::Imm::Sym("_x".into(), 0)),
            MI::Li(r(12), crate::mir::Imm::Num(3)),
            MI::Li(r(13), crate::mir::Imm::Num(3)),
            fsub(2, 4, 2),
            MI::St(r(2), false, Addr::Off(i0, -6)),
            MI::Ld(r(2), false, Addr::PostImm(i0, 1)),
            MI::Multi(vec![fsub(1, 1, 2), MI::Ld(r(2), false, Addr::Off(i0, -6))]),
            MI::Li(r(3), crate::mir::Imm::Num(0)),
        ];
        let mut mf = MFunc {
            name: "f".into(),
            data_syms: [("_x".to_string(), false)].into(),
            insts,
            ..Default::default()
        };
        with_slotfill(true, || run(&mut mf));
        let read = MI::Ld(r(3), false, Addr::PostImm(i0, 1));
        assert_eq!(
            mf.insts[3],
            MI::Multi(vec![fsub(2, 4, 2), read]),
            "{:?}",
            mf.insts
        );
        assert_eq!(mf.insts[4], MI::St(r(2), false, Addr::Off(i0, -7)));
        let reader = MI::Multi(vec![fsub(1, 1, 3), MI::Ld(r(2), false, Addr::Off(i0, -6))]);
        assert_eq!(mf.insts[5], reader);
        assert_eq!(mf.insts.len(), 7);
    }

    // TRLC-LINKS: REQ-TC-539
    /// The code of the two tests above, with the index register of a ring: no access takes
    /// another offset, for after the ring's last word the step goes back to the first one. With
    /// a pointer that no length makes circular both change.
    #[test]
    fn accesses_of_a_ring_stay_on_their_side_of_its_step() {
        let i0 = Reg::I(0);
        let fsub = |d: u8, a: u8, b: u8| MI::Comp(None, Comp::Op2(Op2::FSub, r(d), r(a), r(b)));
        let read = |d: u8| MI::Ld(r(d), false, Addr::PostImm(i0, 1));
        let store_down = vec![
            MI::Li(r(12), crate::mir::Imm::Num(3)),
            MI::St(r(4), false, Addr::Off(i0, -2)),
            MI::Multi(vec![fadd(2, 1, 2), read(8)]),
            fadd(5, 8, 3),
        ];
        let read_up = vec![
            MI::Li(r(12), crate::mir::Imm::Num(3)),
            MI::Li(r(13), crate::mir::Imm::Num(3)),
            fsub(2, 4, 2),
            MI::St(r(2), false, Addr::Off(i0, -6)),
            read(2),
            MI::Multi(vec![fsub(1, 1, 2), MI::Ld(r(2), false, Addr::Off(i0, -6))]),
            MI::Li(r(3), crate::mir::Imm::Num(0)),
        ];
        let filled = |start: MI, body: &[MI]| {
            let mut mf = MFunc {
                name: "f".into(),
                data_syms: [("_x".to_string(), false)].into(),
                insts: [&[start], body].concat(),
                ..Default::default()
            };
            with_slotfill(true, || run(&mut mf));
            mf.insts.split_off(1)
        };
        for body in [store_down, read_up] {
            let pointer = MI::Li(i0, crate::mir::Imm::Sym("_x".into(), 0));
            assert_ne!(filled(pointer, &body), body);
            let ring = MI::CircSet(i0, r(9), r(9), r(10));
            assert_eq!(filled(ring, &body), body);
        }
    }
}

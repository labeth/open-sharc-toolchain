// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! Post-modify chains in a loop body. A body that reads two neighbouring words through one
//! pointer and then steps it (`x = DM(0, p); y = DM(1, p); MODIFY(p, 2)`, a deinterleave)
//! keeps the step as an operation of its own: one more use of the data address generator
//! per pass and a recurrence through the step. When every use of the pointer between the
//! first access and the step is an access at a constant offset, each access can step the
//! pointer to the next one instead (`x = DM(p, 1); y = DM(p, 1)`, PGR 9-17: the 6-bit
//! post-modify immediate of type 4): every access then reads the same word as before and the
//! pointer ends where the step left it.
//!
//! The two words of a 40-bit float move through the halves of PX (`PX1 = DM(0, p); PX2 =
//! DM(1, p)`), which have no immediate post-modify form (type 4 takes data registers only):
//! such an access steps by 0, 1 or -1 through the ABI's constant M register (`PX1 = DM(p,
//! M6)`, type 3, which may also share its instruction with a computation). The long-word
//! move of an aligned value (`PX = DM(0, p) (LW)`, one access and a step of 2) steps through
//! a modify register that holds the step, loaded once before the loop ([`fold_loops`]).
//!
//! A chain whose PX accesses would step by more than one amount that no constant M register
//! holds (the 40-bit members of a structure: one modify register for every distance between
//! two members, more than a DAG has) steps once instead: its first access post-modifies the
//! pointer by the whole step and the others address their words from there (`PX = DM(p, Ms)
//! (LW); PX = DM(10 - s, p) (LW)`, type 15: no modify register and no computation beside
//! it, which the transfer between PX and the data register takes).

use crate::mir::{Addr, Class, Imm, MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// A chain: the positions of its accesses in program order, their offsets, the position of
/// the step and its amount.
struct Chain {
    at: Vec<usize>,
    offs: Vec<i32>,
    step_at: usize,
    step: i32,
}

// TRLC-LINKS: REQ-TC-428
/// The pointer and offset of `mi` when it is a data-register access `DM(o, p)` (type 4, so
/// the data operand must be a data register, PGR 9-17) that does not move `p` itself.
fn access(mf: &MFunc, mi: &MI) -> Option<(Reg, i32)> {
    match mi {
        MI::Ld(r, _, Addr::Off(p @ Reg::V(_), o)) | MI::St(r, _, Addr::Off(p @ Reg::V(_), o))
            if r != p && mf.class_of(*r) == Some(Class::R) =>
        {
            Some((*p, *o))
        }
        MI::Ld(r, _, Addr::Off(p @ Reg::V(_), o)) | MI::St(r, _, Addr::Off(p @ Reg::V(_), o))
            if crate::bundle::is_px(*r) =>
        {
            Some((*p, *o))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1522
/// A modify register of a DAG (PM's or DM's) that holds a step at the loop's entry, if one
/// can be had.
pub(super) type StepReg<'a> = &'a mut dyn FnMut(bool, i32) -> Option<Reg>;

// TRLC-LINKS: REQ-TC-1522
/// The post-modify address of access `mi` through `p` by `d`: the 6-bit immediate for a data
/// register; for PX the constant M register of the access's DAG, else a register from
/// `step` (`None`: no such form).
fn post_addr(mi: &MI, (p, d): (Reg, i32), step: StepReg) -> Option<Addr> {
    match mi {
        MI::Ld(r, pm, _) | MI::St(r, pm, _) if crate::bundle::is_px(*r) => {
            let m = crate::bundle::const_m(*pm, d).or_else(|| step(*pm, d))?;
            Some(Addr::Post(p, m))
        }
        _ if (-32..=31).contains(&d) => Some(Addr::PostImm(p, d)),
        MI::Ld(_, pm, _) | MI::St(_, pm, _) => Some(Addr::Post(p, step(*pm, d)?)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-428
/// Whether `mi` names `p` at all.
fn names(mi: &MI, p: Reg) -> bool {
    let (d, u) = mi.defs_uses();
    d.contains(&p) || u.contains(&p)
}

// TRLC-LINKS: REQ-TC-428
/// The chain of pointer `p` that starts with the access at `i` (offset 0): the next uses
/// of `p` are accesses at constant offsets, then `MODIFY(p, c)`. At least two accesses, or
/// one long-word move of PX (a single data-register access is `fold_post_modify`'s).
fn chain_at(mf: &MFunc, ops: &[MI], (i, p): (usize, Reg)) -> Option<Chain> {
    let mut c = Chain {
        at: vec![i],
        offs: vec![0],
        step_at: 0,
        step: 0,
    };
    for (k, mi) in ops.iter().enumerate().skip(i + 1) {
        if !names(mi, p) {
            continue;
        }
        if let MI::Modify(a, b, s) = mi {
            (c.step_at, c.step) = (k, *s);
            let enough = c.at.len() > 1 || ops[i].is_lw();
            return (*a == p && *b == p && enough).then_some(c);
        }
        let (_, o) = access(mf, mi).filter(|(q, _)| *q == p)?;
        c.at.push(k);
        c.offs.push(o);
    }
    None
}

// TRLC-LINKS: REQ-TC-428
/// The post-modify amounts of chain `c`: each access steps to the next one's word, the last
/// to where the step left the pointer. A regular stride can rewind through M.
fn deltas(c: &Chain) -> Option<Vec<i32>> {
    let next = c
        .offs
        .iter()
        .skip(1)
        .copied()
        .chain(std::iter::once(c.step));
    let d: Vec<i32> = c
        .offs
        .iter()
        .zip(next)
        .map(|(o, n)| n.checked_sub(*o))
        .collect::<Option<_>>()?;
    // A strided scatter can step between channels with immediates and
    // rewind to the next frame with a single loop-invariant M register.
    let (&rewind, steps) = d.split_last()?;
    let short = |x: &i32| (-32..=31).contains(x);
    let regular = steps.len() >= 3 && steps.iter().all(|s| *s == steps[0]);
    let rewinds = short(&rewind) || (regular && (-32768..=32767).contains(&rewind));
    (rewinds && steps.iter().all(short)).then_some(d)
}

// TRLC-LINKS: REQ-TC-428
/// The chain of the access at `i` when it reads or writes at offset 0, with its pointer.
fn chain_from(mf: &MFunc, ops: &[MI], i: usize) -> Option<(Reg, Chain)> {
    let (p, o) = access(mf, &ops[i])?;
    if o != 0 {
        return None;
    }
    Some((p, chain_at(mf, ops, (i, p))?))
}

// TRLC-LINKS: REQ-TC-1561
/// The number of different amounts the PX accesses of chain `c` (post-modify amounts `d`)
/// step by that no constant M register holds: the modify registers the chain would take.
fn px_steps(ops: &[MI], c: &Chain, d: &[i32]) -> usize {
    let own = |(k, dk): (&usize, &i32)| match &ops[*k] {
        MI::Ld(r, pm, _) | MI::St(r, pm, _) if crate::bundle::is_px(*r) => {
            crate::bundle::const_m(*pm, *dk).is_none().then_some(*dk)
        }
        _ => None,
    };
    let steps: BTreeSet<i32> = c.at.iter().zip(d).filter_map(own).collect();
    steps.len()
}

// TRLC-LINKS: REQ-TC-1561
/// The addresses of chain `c` of pointer `p` with the whole step in its first access: that
/// one post-modifies by the step, the others address their words from the stepped pointer.
fn led(ops: &[MI], (p, c): (Reg, &Chain), step: StepReg) -> Option<Vec<Addr>> {
    let first = post_addr(&ops[c.at[0]], (p, c.step), step)?;
    let rest = c.offs.iter().skip(1).map(|o| Addr::Off(p, o - c.step));
    Some(std::iter::once(first).chain(rest).collect())
}

// TRLC-LINKS: REQ-TC-428
/// Rewrites chain `c` of pointer `p` in `ops` to post-modify accesses (removing its step);
/// false if an amount does not fit.
fn apply(ops: &mut Vec<MI>, (p, c): (Reg, Chain), step: StepReg) -> bool {
    let Some(d) = deltas(&c) else {
        return false;
    };
    let new: Option<Vec<Addr>> = if px_steps(ops, &c, &d) > 1 {
        led(ops, (p, &c), step)
    } else {
        c.at.iter()
            .zip(&d)
            .map(|(k, dk)| post_addr(&ops[*k], (p, *dk), step))
            .collect()
    };
    let Some(new) = new else {
        return false;
    };
    for (k, n) in c.at.iter().zip(new) {
        if let MI::Ld(_, _, a) | MI::St(_, _, a) = &mut ops[*k] {
            *a = n;
        }
    }
    ops.remove(c.step_at);
    true
}

// TRLC-LINKS: REQ-TC-428
/// Rewrites the post-modify chains of `ops` (module doc); the steps they absorb are removed.
pub(super) fn fold_chains(mf: &MFunc, ops: &mut Vec<MI>, step: StepReg) {
    let mut i = 0;
    while i < ops.len() {
        if let Some(pc) = chain_from(mf, ops, i) {
            apply(ops, pc, step);
        }
        i += 1;
    }
}

// TRLC-LINKS: REQ-TC-428
/// Folds the post-modify chains (and single post-modifies) of every innermost straight-line
/// hardware loop body of `mf` in place, whether or not the loop is pipelined afterwards: an
/// unpipelined body keeps the shorter form too.
pub(super) fn fold_loops(mf: &mut MFunc) {
    let mut done = BTreeSet::new();
    while let Some((d, e, _, end)) = super::next_loop(mf, &done) {
        done.insert(end);
        if super::body_ops(mf, d, e).is_none() {
            continue;
        }
        let mut body = mf.insts[d + 1..e].to_vec();
        super::fold_post_modify(mf, &mut body);
        let regs = step_regs(mf, &body);
        fold_chains(mf, &mut body, &mut |pm, c| regs.get(&(pm, c)).copied());
        let used = |m: &Reg| body.iter().any(|mi| mi.defs_uses().1.contains(m));
        let loads: Vec<MI> = regs
            .iter()
            .filter(|(_, m)| used(m))
            .map(|((_, c), m)| MI::Li(*m, Imm::Num(*c as u32)))
            .collect();
        mf.insts.splice(d + 1..e, body);
        // Before the outermost DO around the loop: the loop's versions and its pipeline all
        // start after these, and a loop nest loads its steps once (a load before the inner
        // DO would run on every pass of the outer loop and stall the first access after it).
        let mut at = outermost_do(mf, d);
        // A paired loop of 40-bit values (crate::simd, `mixed`) enters SIMD mode just before
        // its DO: the loads go before that, into SISD code.
        if mf.pair40.contains_key(&end) && at > 0 && matches!(mf.insts[at - 1], MI::SimdOn(..)) {
            at -= 1;
        }
        mf.insts.splice(at..at, loads);
    }
}

// TRLC-LINKS: REQ-TC-1561
/// The index of the outermost hardware loop's DO around the DO at `d` (`d` itself when no
/// loop is open there).
fn outermost_do(mf: &MFunc, d: usize) -> usize {
    let mut open: Vec<usize> = Vec::new();
    for (k, mi) in mf.insts[..d].iter().enumerate() {
        match mi {
            MI::Do(..) => open.push(k),
            MI::LoopEnd(_) => {
                open.pop();
            }
            _ => {}
        }
    }
    open.first().copied().unwrap_or(d)
}

// TRLC-LINKS: REQ-TC-1522
/// A fresh modify register for every step the chains of `body` ask for that no constant M
/// register holds: (PM DAG, step) to register. None in a function whose modify registers
/// are fixed (crate::isel::FIXED_M).
fn step_regs(mf: &mut MFunc, body: &[MI]) -> BTreeMap<(bool, i32), Reg> {
    if crate::isel::FIXED_M.with(|c| c.get()) {
        return BTreeMap::new();
    }
    let mut want = BTreeSet::new();
    let mut dry = body.to_vec();
    fold_chains(mf, &mut dry, &mut |pm, c| {
        want.insert((pm, c));
        Some(Reg::M(if pm { 12 } else { 4 }))
    });
    want.into_iter()
        .map(|(pm, c)| {
            let class = if pm { Class::M2 } else { Class::M1 };
            ((pm, c), mf.vreg(class))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::Sys;

    // TRLC-LINKS: REQ-TC-1522
    /// The two halves of a 40-bit load step the pointer through the constant M register of
    /// their DAG, and the step is gone; a step no constant M register holds keeps the chain.
    #[test]
    fn px_halves_step_through_the_constant_m_register() {
        let mut mf = MFunc::default();
        let (p, r) = (mf.vreg(Class::I1), mf.vreg(Class::R));
        let (px1, px2, px) = (Reg::Sys(Sys::Px1), Reg::Sys(Sys::Px2), Reg::Sys(Sys::Px));
        let body = |step: i32| {
            vec![
                MI::Ld(px1, false, Addr::Off(p, 0)),
                MI::Ld(px2, false, Addr::Off(p, 1)),
                MI::Mov(None, r, px),
                MI::Modify(p, p, step),
            ]
        };
        let mut ops = body(2);
        fold_chains(&mf, &mut ops, &mut |_, _| None);
        let m1 = crate::bundle::const_m(false, 1).unwrap();
        assert_eq!(
            ops,
            vec![
                MI::Ld(px1, false, Addr::Post(p, m1)),
                MI::Ld(px2, false, Addr::Post(p, m1)),
                MI::Mov(None, r, px),
            ]
        );
        let mut ops = body(4);
        fold_chains(&mf, &mut ops, &mut |_, _| None);
        assert_eq!(ops, body(4));
    }
}

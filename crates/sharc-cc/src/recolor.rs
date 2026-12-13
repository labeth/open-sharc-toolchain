// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Caller-saved recolouring after register allocation (REQ-TC-510).
//!
//! Linear scan hands out caller-saved registers first, but once they are taken a value gets a
//! callee-saved one, and every call of the function then saves and restores it (two
//! instructions for a data register, four for an index register, docs/abi.md) although a
//! caller-saved register may be free over all of that value's life by then. This pass moves
//! every value of such a callee-saved register to one caller-saved register free over all of
//! them; a DM pointer that may live in DAG2 ([`crate::regalloc`] flexible pointers) may also go
//! to I12/I13 (its accesses then use the PM bus, crate::regalloc::flip_spaces). All values of
//! the register move together, so copies between them stay coalesced.

use crate::mir::{Addr, Class, MFunc, Reg, MI};
use crate::regalloc::{caller_saved, order};
use std::collections::{BTreeMap, BTreeSet};

/// Whether `r` is free for value `w` over all of its life given `assign` (the allocator's
/// test: no other value on `r` overlapping, no physical use, no call clobbering it).
pub(crate) type FreeFor<'a> = &'a dyn Fn(&BTreeMap<u32, Reg>, u32, Reg) -> bool;

/// What the recolouring needs from the allocation round.
pub(crate) struct Round<'a> {
    pub mf: &'a MFunc,
    /// DM pointers that may live in DAG2 registers.
    pub flex: &'a BTreeSet<u32>,
    /// Values placed with a partner register (SHARC+ pairs): never moved.
    pub paired: &'a dyn Fn(u32) -> bool,
    pub free_for: FreeFor<'a>,
}

// TRLC-LINKS: REQ-TC-510
/// Moves the values of each callee-saved register in `assign` to a caller-saved register that
/// is free over all of them, when there is one (the register then needs no save). Interrupt
/// handlers save every register they use, so nothing changes there. `SHARC_CC_NO_RECOLOR`
/// turns it off.
pub(crate) fn prefer_caller_saved(rd: &Round, assign: &mut BTreeMap<u32, Reg>) {
    let mf = rd.mf;
    if mf.interrupt || mf.fast_interrupt || std::env::var_os("SHARC_CC_NO_RECOLOR").is_some() {
        return;
    }
    let fixed = fixed_values(mf);
    for r in movable_registers(mf, assign) {
        if let Some(m) = moved(rd, (assign, &fixed), r) {
            *assign = m;
        }
    }
}

// TRLC-LINKS: REQ-TC-510
/// `assign` with the values of `r` on one caller-saved register, if none of them is `fixed`
/// or paired and a register is free for all of them.
fn moved(
    rd: &Round,
    (assign, fixed): (&BTreeMap<u32, Reg>, &BTreeSet<u32>),
    r: Reg,
) -> Option<BTreeMap<u32, Reg>> {
    let vals: Vec<u32> = assign
        .iter()
        .filter(|(_, x)| **x == r)
        .map(|(v, _)| *v)
        .collect();
    if vals.iter().any(|v| fixed.contains(v) || (rd.paired)(*v)) {
        return None;
    }
    targets(rd, &vals)
        .into_iter()
        .find_map(|r2| try_move(rd, (assign, &vals), (r, r2)))
}

// TRLC-LINKS: REQ-TC-510
/// The callee-saved registers of `assign` the code does not name itself: a named one is saved
/// anyway, and its values are usually copies of it (SIMD broadcast loads through I9), which
/// moving them would add back.
fn movable_registers(mf: &MFunc, assign: &BTreeMap<u32, Reg>) -> BTreeSet<Reg> {
    let named = physical(mf);
    assign
        .values()
        .copied()
        .filter(|r| !caller_saved(*r) && !named.contains(r))
        .collect()
}

// TRLC-LINKS: REQ-TC-510
/// `assign` with every value of `vals` moved from `r` to `r2`, if `r2` is free for each and
/// keeps the multifunction group preference each one met on `r`.
fn try_move(
    rd: &Round,
    (assign, vals): (&BTreeMap<u32, Reg>, &[u32]),
    (r, r2): (Reg, Reg),
) -> Option<BTreeMap<u32, Reg>> {
    let mut trial = assign.clone();
    for v in vals {
        let fits = keeps_pref(rd.mf, *v, (r, r2)) && same_cost(rd.mf, (&trial, *v), (r, r2));
        if !fits || !(rd.free_for)(&trial, *v, r2) {
            return None;
        }
        trial.insert(*v, r2);
    }
    Some(trial)
}

// TRLC-LINKS: REQ-TC-510
/// The caller-saved registers every value of `vals` may take, in allocation order.
fn targets(rd: &Round, vals: &[u32]) -> Vec<Reg> {
    let allowed = |v: u32| -> Vec<Reg> {
        let class = rd.mf.vclass[v as usize];
        let mut o = order(class);
        if class == Class::I1 && rd.flex.contains(&v) {
            o.extend(order(Class::I2));
        }
        o
    };
    let Some(first) = vals.first() else {
        return Vec::new();
    };
    allowed(*first)
        .into_iter()
        .filter(|r| caller_saved(*r) && !matches!(r, Reg::M(_) | Reg::Mr(_)))
        .filter(|r| vals.iter().all(|v| allowed(*v).contains(r)))
        .collect()
}

// TRLC-LINKS: REQ-TC-510
/// Whether moving `v` from `r` to `r2` keeps its multifunction group preference: if `r` met
/// it, `r2` must too.
fn keeps_pref(mf: &MFunc, v: u32, (r, r2): (Reg, Reg)) -> bool {
    let Some(mask) = mf.prefs.get(&v) else {
        return true;
    };
    let bit = |x: Reg| matches!(x, Reg::R(n) if mask & (1 << n) != 0);
    !bit(r) || bit(r2)
}

// TRLC-LINKS: REQ-TC-510
/// Values the recolouring leaves alone: circular-buffer index registers (their B and L
/// registers belong to the physical register), modify registers, accumulators, and values
/// referred to inside a SIMD region (their PEy halves name the same register number).
fn fixed_values(mf: &MFunc) -> BTreeSet<u32> {
    let mut out: BTreeSet<u32> = mf.circ.clone();
    out.extend(
        (0..mf.vclass.len() as u32)
            .filter(|v| matches!(mf.vclass[*v as usize], Class::M1 | Class::M2 | Class::Mr)),
    );
    let mut simd = false;
    for mi in &mf.insts {
        let edge = matches!(mi, MI::SimdOn(..) | MI::SimdOff(..));
        match mi {
            MI::SimdOn(..) => simd = true,
            MI::SimdOff(..) => simd = false,
            _ => {}
        }
        if !(simd || edge) {
            continue;
        }
        let (d, u) = mi.defs_uses();
        out.extend(d.iter().chain(&u).filter_map(|r| match r {
            Reg::V(n) => Some(*n),
            _ => None,
        }));
    }
    out
}

// TRLC-LINKS: REQ-TC-510
/// The physical registers the instructions of `mf` name.
fn physical(mf: &MFunc) -> BTreeSet<Reg> {
    let mut out = BTreeSet::new();
    for mi in &mf.insts {
        let (d, u) = mi.defs_uses();
        out.extend(d.into_iter().chain(u).filter(|r| !matches!(r, Reg::V(_))));
    }
    out
}

// TRLC-LINKS: REQ-TC-510
/// The DAG of an index register (`None` for others).
fn dag(r: Reg) -> Option<bool> {
    match r {
        Reg::I(n) => Some(n >= 8),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-510
/// Whether `v` on `r2` instead of `r` needs no extra instructions: a pointer that changes DAG
/// must not be loaded or stored through a register of its new DAG (one DAG cannot give both
/// the address and the datum, PGR 9-13) nor be the other side of a MODIFY between registers
/// (that becomes a move and a MODIFY across DAGs). `trial`: the assignment so far.
fn same_cost(mf: &MFunc, (trial, v): (&BTreeMap<u32, Reg>, u32), (r, r2): (Reg, Reg)) -> bool {
    let to = dag(r2);
    if dag(r) == to {
        return true;
    }
    let fin = |x: &Reg| match x {
        Reg::V(n) => trial.get(n).copied().and_then(dag),
        p => dag(*p),
    };
    let me = Reg::V(v);
    let ok = |m: &MI| match m {
        MI::Ld(x, _, a) | MI::St(x, _, a) if *x == me => base(a).is_none_or(|b| fin(&b) != to),
        MI::Modify(d, s, _) | MI::ModifyM(d, s, _) if *d == me || *s == me => {
            let other = if *d == me { s } else { d };
            *other == me || fin(other) == to
        }
        _ => true,
    };
    mf.insts.iter().all(|mi| match mi {
        MI::Multi(parts) => parts.iter().all(ok),
        m => ok(m),
    })
}

// TRLC-LINKS: REQ-TC-510
/// The index register an address goes through (a stack slot: I6).
fn base(a: &Addr) -> Option<Reg> {
    match a {
        Addr::Off(b, _) | Addr::PostImm(b, _) | Addr::Post(b, _) | Addr::PreM(b, _) => Some(*b),
        Addr::Slot(..) => Some(Reg::I(6)),
        Addr::Abs(..) => None,
    }
}

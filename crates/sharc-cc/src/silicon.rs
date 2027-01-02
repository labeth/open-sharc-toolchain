// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Workarounds for the silicon anomalies that compiled code can meet. Which of them a processor
//! has is in its description ([`sharc_isa::chip::Anomalies`]), from the lists NR003347G
//! (ADSP-21371/21375, revision 0.0), NR003870L (ADSP-21467/21469, revisions 0.0 and 0.2) and
//! NR004008L (ADSP-21483/21486/21487/21488/21489, revisions 0.2 and 0.3), January 2018:
//!
//! - 09000018: a multiplier operation with MRF or MRB as its destination is no part of an
//!   instruction with an access to external memory ([`split`]);
//! - 09000021 / 15000003: an access to a memory-mapped register does not directly follow such an
//!   access;
//! - 09000022 / 15000004: a write of MODE1, MODE2, MMASK, ASTATx/y or STKYx/y takes effect one
//!   instruction later for such an access, so it is none of the two that follow the write;
//! - 15000010: the result of an enhanced MODIFY is not for the next instruction
//!   ([`pad_modifies`]).
//!
//! Compiled code has no conditional access in a delay slot (09000014), leaves an interrupt
//! handler by a plain `RTI` (09000015), loads LCNTR from a data register only (09000023) and
//! never loads PCSTK (09000024). The other anomalies of the list concern the emulation counter,
//! code in external memory and the arbitration of the external port; docs/abi.md names them.
//!
//! After register allocation the pointers of [`crate::extmem`] are gone, so an access counts as
//! external unless it goes through I6 or I7, to a memory-mapped register or to a global of this
//! module in internal memory. With `-finternal-pointers` a function without a known external
//! access needs nothing. Inline assembly is the author's.
//!
//! Other entries, including VISA-only hazards and the multiplier-status/bit-FIFO conditions
//! absent from MIR, are audited in docs/abi.md.

use crate::mir::{Addr, MFunc, Reg, Sys, MI, REGISTERS_END};
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-091
/// The instructions of a bundle, or the instruction itself.
fn parts(mi: &MI) -> &[MI] {
    match mi {
        MI::Multi(v) => v,
        other => std::slice::from_ref(other),
    }
}

// TRLC-LINKS: REQ-TC-091
fn address(mi: &MI) -> Option<&Addr> {
    match mi {
        MI::Ld(_, _, a) | MI::St(_, _, a) | MI::LdC(_, _, a) | MI::StC(_, _, a) => Some(a),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-091
/// No code of its own.
fn pseudo(mi: &MI) -> bool {
    matches!(
        mi,
        MI::Label(_) | MI::LoopEnd(_) | MI::Use(_) | MI::Def(_) | MI::Loc(..) | MI::Vol(_)
    )
}

// TRLC-LINKS: REQ-TC-091
/// The address of a memory-mapped register ([`crate::mir::register`]).
fn is_register(a: &Addr) -> bool {
    matches!(a, Addr::Abs(s, n) if s.is_empty() && (0..REGISTERS_END as i32).contains(n))
}

// TRLC-LINKS: REQ-TC-091
/// The access may be one to a memory-mapped register: at its address, or a volatile one through
/// a pointer.
fn may_be_register(mi: &MI) -> bool {
    let volatile = parts(mi).iter().any(|p| matches!(p, MI::Vol(_)));
    parts(mi).iter().filter_map(address).any(|a| match a {
        Addr::Abs(..) => is_register(a),
        Addr::Off(i, _) | Addr::Post(i, _) | Addr::PostImm(i, _) | Addr::PreM(_, i) => {
            volatile && !matches!(i, Reg::I(6 | 7))
        }
        _ => false,
    })
}

// TRLC-LINKS: REQ-TC-091
/// One of the multiplier results registers is the destination of a computation of `mi`.
fn sets_mr(mi: &MI) -> bool {
    matches!(mi, MI::Comp(..)) && mi.defs_uses().0.iter().any(|r| matches!(r, Reg::Mr(_)))
}

// TRLC-LINKS: REQ-TC-091
/// `mi` writes a register whose effect latency an external access lengthens (09000022).
fn writes_mode(mi: &MI) -> bool {
    let listed = |s: &Sys| {
        matches!(
            s,
            Sys::Mode1
                | Sys::Mode2
                | Sys::Mmask
                | Sys::Astatx
                | Sys::Astaty
                | Sys::Stkyx
                | Sys::Stkyy
        )
    };
    match mi {
        MI::Bit(_, s, _) => listed(s),
        MI::Mov(_, Reg::Sys(s), _) | MI::Li(Reg::Sys(s), _) | MI::Ld(Reg::Sys(s), ..) => listed(s),
        MI::PopSts => true,
        MI::Multi(v) => v.iter().any(writes_mode),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-091
/// Whether the workarounds may let `mi` stand in a delay slot, where nothing can be put before
/// it and it cannot be split.
pub fn slot_ok(mi: &MI) -> bool {
    let a = crate::target::cpu().chip().anomalies;
    let any = |has: fn(&MI) -> bool| parts(mi).iter().any(has);
    let register = a.around_external && may_be_register(mi);
    let late_result = a.modify_result && any(enhanced_modify);
    let product_beside_access = a.mr_with_external && any(|p| address(p).is_some()) && any(sets_mr);
    !(register || late_result || product_beside_access)
}

/// Which accesses of a function may be external.
struct Reach {
    places: crate::extmem::Places,
    /// An access through a pointer register.
    pointers: bool,
}

impl Reach {
    // TRLC-LINKS: REQ-TC-091
    fn external(&self, mi: &MI) -> bool {
        parts(mi).iter().filter_map(address).any(|a| match a {
            Addr::Abs(s, _) if s.is_empty() => !is_register(a) && self.places.beyond(a),
            Addr::Abs(..) => self.places.beyond(a),
            Addr::Off(i, _) | Addr::Post(i, _) | Addr::PostImm(i, _) | Addr::PreM(_, i) => {
                self.pointers && !matches!(i, Reg::I(6 | 7))
            }
            _ => false,
        })
    }
}

// TRLC-LINKS: REQ-TC-091
/// Applies the workarounds the processor needs ([`sharc_isa::chip::Anomalies`]).
pub fn run(mf: &mut MFunc) {
    let chip = crate::target::cpu().chip();
    let a = chip.anomalies;
    if let Some(reach) = reach(mf, chip.external_simd).filter(|_| a != Default::default()) {
        if a.mr_with_external {
            split(&mut mf.insts, &reach);
        }
        if a.around_external {
            separate(&mut mf.insts, &reach);
        }
    }
    if a.modify_result {
        pad_modifies(mf);
    }
}

// TRLC-LINKS: REQ-TC-091
/// What of `mf` may be external; None: nothing, as far as is known. `reaches`: SIMD accesses
/// reach external memory, so a function without [`MFunc::places`] may use any.
fn reach(mf: &MFunc, reaches: bool) -> Option<Reach> {
    let known = mf.places.clone();
    let places = known.or_else(|| reaches.then(Default::default))?;
    let pointers = !places.assume_internal || !mf.far.is_empty();
    Some(Reach { places, pointers })
}

// TRLC-LINKS: REQ-TC-091
/// NR004008L p. 5, 15000010 applies only when destination and source differ. MIR has
/// enhanced MODIFY in immediate and register forms, but no enhanced BITREV.
fn enhanced_modify(mi: &MI) -> bool {
    matches!(mi, MI::Modify(d, s, _) | MI::ModifyM(d, s, _) if d != s)
}

// TRLC-LINKS: REQ-TC-091
/// 15000010: one independent instruction after enhanced MODIFY: the next one where it is
/// ([`independent`]), a NOP otherwise, and always at a loop's end for the back edge. If MODIFY ended a hardware loop, move that end onto the NOP so it runs
/// on every iteration, not just after the loop. Branch-target labels stay on MODIFY.
fn pad_modifies(mf: &mut MFunc) {
    let ends = end_labels(&mf.insts);
    let mut moved = BTreeMap::new();
    let mut out = Vec::with_capacity(mf.insts.len());
    // Keep this valid for MIR callers that supplied labels without using new_label().
    let labels = mf.insts.iter().filter_map(label);
    mf.next_label = labels.fold(mf.next_label, u32::max);
    let insts = std::mem::take(&mut mf.insts);
    for (k, mi) in insts.iter().enumerate() {
        let end = loop_ends_here(&out, &ends);
        out.push(mi.clone());
        let late = parts(mi).iter().any(enhanced_modify);
        if !late || (end.is_empty() && independent(mi, &insts[k + 1..])) {
            continue;
        }
        // A jump to an old loop-end label must still execute MODIFY. Only the DO
        // changes target; its new end label names the following separator.
        for old in end {
            let new = mf.new_label();
            moved.insert(old, new);
            out.push(MI::Label(new));
        }
        out.push(MI::Nop);
    }
    move_loop_ends(&mut out, &moved);
    mf.insts = out;
}

// TRLC-LINKS: REQ-TC-091
/// Lets each hardware loop whose end label `moved` renames end at the new label.
fn move_loop_ends(insts: &mut [MI], moved: &BTreeMap<u32, u32>) {
    for mi in insts {
        if let MI::Do(_, l) = mi {
            *l = moved.get(l).copied().unwrap_or(*l);
        }
    }
}

// TRLC-LINKS: REQ-TC-091
fn label(mi: &MI) -> Option<u32> {
    match mi {
        MI::Label(l) => Some(*l),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-091
/// The labels of `ends` that the instruction after `out` gets.
fn loop_ends_here(out: &[MI], ends: &BTreeSet<u32>) -> Vec<u32> {
    let from = out.iter().rposition(|m| !pseudo(m)).map_or(0, |k| k + 1);
    out[from..]
        .iter()
        .filter_map(label)
        .filter(|l| ends.contains(l))
        .collect()
}

// TRLC-LINKS: REQ-TC-091
/// Whether the instruction that follows the enhanced MODIFY `mi` on every path is a plain one
/// that does not touch its result.
fn independent(mi: &MI, rest: &[MI]) -> bool {
    let result = |m: &MI| match m {
        MI::Modify(d, ..) | MI::ModifyM(d, ..) => Some(*d),
        _ => None,
    };
    rest.iter().find(|m| !pseudo(m)).is_some_and(|next| {
        crate::dagdist::simple(next)
            && parts(mi).iter().filter_map(result).all(|d| {
                let (defs, uses) = next.defs_uses();
                !defs.contains(&d) && !uses.contains(&d)
            })
    })
}

// TRLC-LINKS: REQ-TC-091
/// The labels that end a hardware loop: they mark its last instruction.
fn end_labels(insts: &[MI]) -> BTreeSet<u32> {
    let end = |m: &MI| match m {
        MI::Do(_, l) | MI::LoopEnd(l) => Some(*l),
        _ => None,
    };
    insts.iter().filter_map(end).collect()
}

// TRLC-LINKS: REQ-TC-091
/// Puts `mi` before the instruction that `out` is about to get: after the labels branches go to
/// and before a label that ends a hardware loop, so that it runs on every way there and the
/// loop keeps its last instruction.
fn put_before(out: &mut Vec<MI>, ends: &BTreeSet<u32>, mi: MI) {
    let from = out.iter().rposition(|m| !pseudo(m)).map_or(0, |k| k + 1);
    let is_end = |m: &MI| matches!(m, MI::Label(l) | MI::LoopEnd(l) if ends.contains(l));
    let (end, other): (Vec<MI>, Vec<MI>) = out.split_off(from).into_iter().partition(is_end);
    out.extend(other);
    out.push(mi);
    out.extend(end);
}

// TRLC-LINKS: REQ-TC-091
/// 09000018: the instructions with a multiplier operation into MRF or MRB and an external access
/// become several, in the order of the parts (a valid sequential reading, [`MI::Multi`]).
fn split(insts: &mut Vec<MI>, reach: &Reach) {
    let ends = end_labels(insts);
    let mut out = Vec::with_capacity(insts.len());
    for mi in std::mem::take(insts) {
        let MI::Multi(v) = &mi else {
            out.push(mi);
            continue;
        };
        if !(v.iter().any(sets_mr) && reach.external(&mi)) {
            out.push(mi);
            continue;
        }
        let moves = |m: &MI| address(m).is_some() || matches!(m, MI::Vol(_));
        let mut groups = v
            .chunk_by(|a, b| moves(a) == moves(b))
            .map(|g| match g {
                [one] => one.clone(),
                _ => MI::Multi(g.to_vec()),
            })
            .collect::<Vec<_>>();
        let last = groups.pop();
        for g in groups {
            put_before(&mut out, &ends, g);
        }
        out.extend(last);
    }
    *insts = out;
}

/// What the instructions before the next one mean for it.
#[derive(Clone, Copy, Default)]
struct Before {
    /// The previous instruction may access external memory, or is not known (after a label).
    external: bool,
    /// How many of the next instructions a write of a mode register reaches.
    mode: u32,
}

// TRLC-LINKS: REQ-TC-091
/// For each loop-end label how many instructions the mode writes of the loop's last two still
/// bar an external access. NR004008L 15000004 / NR003347G 09000022: a DO's first instruction
/// can follow its loop end. Only mode writes in the last two instructions can
/// reach it. Padding added later can only increase their distance.
fn back_edges(insts: &[MI], ends: &BTreeSet<u32>) -> BTreeMap<u32, u32> {
    let mut back_edges = BTreeMap::new();
    let mut left = 0;
    for (idx, mi) in insts.iter().enumerate() {
        if !pseudo(mi) {
            left = mode_after(mi, left);
            continue;
        }
        let end = label(mi).filter(|l| ends.contains(l));
        let last = insts[idx + 1..].iter().find(|m| !pseudo(m));
        if let (Some(l), Some(last)) = (end, last) {
            back_edges.insert(l, mode_after(last, left));
        }
    }
    back_edges
}

// TRLC-LINKS: REQ-TC-091
/// 09000021 and 09000022: NOPs between the instructions that must not follow each other. None
/// is needed in a delay slot: a register access does not stand there ([`slot_ok`]), and a mode
/// write is one instruction (its own NOP or the branch) and more away from it.
fn separate(insts: &mut Vec<MI>, reach: &Reach) {
    let ends = end_labels(insts);
    let back_edges = back_edges(insts, &ends);
    let mut out = Vec::with_capacity(insts.len());
    let mut before = Before::default();
    let mut slots = 0u32;
    for mi in std::mem::take(insts) {
        if pseudo(&mi) {
            before.external |= label(&mi).is_some_and(|l| !ends.contains(&l));
            out.push(mi);
            continue;
        }
        let external = reach.external(&mi);
        let nops = if slots > 0 {
            0
        } else {
            before.nops(&mi, external)
        };
        for _ in 0..nops {
            put_before(&mut out, &ends, MI::Nop);
        }
        slots = match mi {
            MI::Jump(_, _, true) | MI::JumpInd(_, _, true) => 2,
            _ => slots.saturating_sub(1),
        };
        let mode = mode_after(&mi, before.mode.saturating_sub(nops));
        before = match mi {
            // The first instruction of a loop also follows its last.
            MI::Do(_, l) => Before {
                external: true,
                mode: mode.max(back_edges.get(&l).copied().unwrap_or(2)),
            },
            _ => Before { external, mode },
        };
        out.push(mi);
    }
    *insts = out;
}

impl Before {
    // TRLC-LINKS: REQ-TC-091
    /// How many NOPs `mi`, an external access or not, needs before it.
    fn nops(&self, mi: &MI, external: bool) -> u32 {
        // A volatile unknown pointer can reach either external memory or IOP;
        // satisfying one hazard must not suppress the other (NR004008L pp. 3-4).
        let mode = if external { self.mode } else { 0 };
        mode.max(u32::from(self.external && may_be_register(mi)))
    }
}

// TRLC-LINKS: REQ-TC-091
/// How many instructions after `mi` a mode write still reaches, `left` of them before it.
fn mode_after(mi: &MI, left: u32) -> u32 {
    match mi {
        // `BIT CLR MODE1 ..` and its NOP or the instruction that took its place.
        MI::SimdOn(_, e) | MI::SimdOff(e) if e & crate::modefill::FILLED == 0 => 1,
        MI::SimdOn(..) | MI::SimdOff(_) => 2,
        _ if writes_mode(mi) => 2,
        _ => left.saturating_sub(1),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::extmem::Places;
    use crate::mir::{register, Imm};

    // TRLC-LINKS: REQ-TC-091
    fn after(assume_internal: bool, insts: Vec<MI>) -> Vec<MI> {
        let mut mf = MFunc {
            places: Some(Places {
                simd_reaches: false,
                assume_internal,
                near: BTreeSet::from(["_in".to_string()]),
                far: BTreeSet::from(["_ext".to_string()]),
            }),
            insts,
            ..MFunc::default()
        };
        crate::target::with(sharc_isa::target::Cpu::Adsp2137x, || run(&mut mf));
        mf.insts
    }

    // TRLC-LINKS: REQ-TC-091
    fn load(a: Addr) -> MI {
        MI::Ld(Reg::R(0), false, a)
    }

    // TRLC-LINKS: REQ-TC-091
    fn through(i: u8) -> MI {
        load(Addr::PostImm(Reg::I(i), 1))
    }

    // TRLC-LINKS: REQ-TC-091
    fn nops(insts: &[MI]) -> usize {
        insts.iter().filter(|m| matches!(m, MI::Nop)).count()
    }

    // TRLC-LINKS: REQ-TC-091
    #[test]
    fn a_register_access_keeps_its_distance() {
        let reg = || load(register(0x2450));
        let sym = |s: &str| load(Addr::Abs(s.into(), 0));
        let one = |first: MI| {
            nops(&after(
                false,
                vec![MI::Li(Reg::R(1), Imm::Num(0)), first, reg()],
            ))
        };
        for (access, gap) in [
            (through(4), 1),
            (sym("_ext"), 1),
            (through(6), 0),
            (sym("_in"), 0),
            (reg(), 0),
        ] {
            assert_eq!(one(access.clone()), gap, "{access:?}");
        }
        assert_eq!(nops(&after(true, vec![through(4), reg()])), 0);
    }

    // TRLC-LINKS: REQ-TC-091
    #[test]
    fn the_way_back_of_a_loop_keeps_the_distance_too() {
        // Its last instruction stays the last.
        let body = vec![
            MI::Do(Reg::R(1), 5),
            load(register(0x2450)),
            MI::Label(5),
            through(4),
            MI::Rti,
        ];
        let out = after(false, body);
        assert!(matches!(out[1], MI::Nop) && matches!(out[3], MI::Label(5)));
        assert_eq!(nops(&out), 1);
    }

    // TRLC-LINKS: REQ-TC-091
    #[test]
    fn volatile_accesses_keep_both_gaps_without_moving_delay_slots() {
        let indirect = || MI::Multi(vec![through(4), MI::Vol(0)]);
        let mode = MI::Bit("SET", Sys::Mode1, 1);
        assert_eq!(nops(&after(false, vec![mode, indirect()])), 2);
        let out = after(
            false,
            vec![MI::Jump(None, 5, true), through(3), through(4), indirect()],
        );
        assert!(matches!(
            out.as_slice(),
            [MI::Jump(..), MI::Ld(..), MI::Ld(..), MI::Nop, MI::Multi(_)]
        ));
    }

    // TRLC-LINKS: REQ-TC-091
    #[test]
    fn a_mode_write_is_three_instructions_before_an_external_access() {
        let off = || MI::SimdOff(0);
        assert_eq!(nops(&after(false, vec![off(), through(4)])), 1);
        assert_eq!(nops(&after(false, vec![off(), through(7)])), 0);
        let set = || MI::Bit("SET", Sys::Mode1, 1);
        assert_eq!(nops(&after(false, vec![set(), through(4)])), 2);
        let spaced = vec![set(), MI::Nop, MI::Nop, through(4)];
        assert_eq!(nops(&after(false, spaced)), 2);
        // Before the end of a loop the NOP comes before its last instruction.
        let out = after(
            false,
            vec![MI::Do(Reg::R(1), 5), off(), MI::Label(5), through(4)],
        );
        assert!(matches!(out[2], MI::Nop) && matches!(out[3], MI::Label(5)));
    }

    // TRLC-LINKS: REQ-TC-091
    #[test]
    fn the_multiplier_result_leaves_the_external_access() {
        use crate::mir::Comp;
        let clear = || MI::Comp(None, Comp::MrClear(Reg::Mr(false)));
        let both = |i| {
            vec![
                MI::Label(5),
                MI::Multi(vec![clear(), through(i), MI::Vol(0)]),
            ]
        };
        assert_eq!(after(false, both(6)).len(), 2);
        let mut looped = vec![MI::Do(Reg::R(1), 5)];
        looped.extend(both(4));
        let out = after(false, looped);
        assert!(matches!(out[1], MI::Comp(..)) && matches!(out[2], MI::Label(5)));
        assert!(matches!(&out[3], MI::Multi(v) if v.len() == 2));
    }
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Conservative function-wide `(PEx R0..R15, PEy S0..S15)` liveness across SIMD region
//! boundaries (`MI::SimdOn`, `MI::SimdOff`, `MI::FromS`, `MI::Swap`) for SIMD-region slot
//! filling and SIMD multifunction pairing (`REQ-TC-660`, `REQ-TC-661`).
//!
//! `S0..S15` are ABI scratch registers (`docs/abi.md`), so they are dead at normal function
//! returns and direct calls (not in interrupt handlers, indirect calls, or inline assembly).
//! `R0..R15` stay conservatively live at returns and calls so every rename preserves the
//! MIR validator's return/barrier state (`sharc-cc-tv`).

use crate::mir::{Comp, MFunc, Reg, Sys, BDCST1, BDCST9, MI, PEYEN};
use std::collections::BTreeMap;

/// Bitmasks of live PEx (`r`) and PEy (`s`) data registers (`R0..R15` / `S0..S15`).
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Live {
    r: u16,
    s: u16,
}

impl Live {
    const ALL: Live = Live {
        r: 0xFFFF,
        s: 0xFFFF,
    };

    // TRLC-LINKS: REQ-TC-660
    fn union(self, o: Live) -> Live {
        Live {
            r: self.r | o.r,
            s: self.s | o.s,
        }
    }

    // TRLC-LINKS: REQ-TC-660
    fn step(self, (g, k): (Live, Live)) -> Live {
        Live {
            r: (self.r & !k.r) | g.r,
            s: (self.s & !k.s) | g.s,
        }
    }
}

/// Per-instruction tracked SIMD execution mode.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Off,
    On,
    Unknown,
}

/// Static control-flow tables for backward liveness.
struct Cfg {
    labels: BTreeMap<u32, usize>,
    loops: BTreeMap<u32, Vec<usize>>,
    delayed: BTreeMap<usize, usize>,
}

/// Control-flow successor of an instruction.
#[derive(Clone, Copy)]
enum Succ {
    At(usize),
    Ret,
    Unknown,
}

/// Per-instruction `(gen, kill)` effect.
type Effect = (Live, Live);
/// Successor list of one instruction.
type Succs = Vec<Succ>;

// TRLC-LINKS: REQ-TC-660
/// Conservative `R0..R15 | S0..S15` live-out bitmask after each instruction of `mf`,
/// flowing across `SimdOn`/`SimdOff`/`FromS`/`Swap` while keeping `R0..R15` live at calls
/// and returns.
pub(super) fn live_out_simd(mf: &MFunc) -> Vec<u16> {
    let n = mf.insts.len();
    let succs = cfg_succs(mf);
    let modes = simd_modes(mf);
    let irq = mf.interrupt || mf.fast_interrupt;
    let effects: Vec<Effect> = mf
        .insts
        .iter()
        .enumerate()
        .map(|(i, mi)| inst_effect(mi, modes[i], irq))
        .collect();
    let mut live_in = vec![Live::default(); n];
    let mut live_out = vec![Live::default(); n];
    while liveness_round((&succs, &effects, irq), (&mut live_in, &mut live_out)) {}
    live_out.into_iter().map(|l| l.r | l.s).collect()
}

// TRLC-LINKS: REQ-TC-660
/// Whether `mi` (one non-bundle part) unconditionally overwrites `r` (and its PEy shadow
/// `S` when `simd` is true).
pub(super) fn part_full_r_def(mi: &MI, r: Reg, simd: bool) -> bool {
    match mi {
        MI::Comp(None, c) if !matches!(c, Comp::Dp(..) | Comp::Fixup(..)) => {
            mi.defs_uses().0.contains(&r)
        }
        MI::Ld(d, ..) => *d == r,
        MI::Mov(None, d, Reg::R(_)) => *d == r,
        MI::Li(d, _) | MI::Mov(None, d, _) if !simd => *d == r,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-660
/// Whether `mi` (one non-bundle part) can have its data-register reads safely rewritten
/// in SIMD mode (every `R` read acts symmetrically on PEx and PEy).
pub(super) fn simd_renamable_use(mi: &MI) -> bool {
    match mi {
        MI::Comp(_, c) => !matches!(c, Comp::Dp(..) | Comp::Fixup(..)),
        MI::Ld(..) | MI::St(..) => true,
        MI::Mov(_, Reg::R(_), Reg::R(_)) => true,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-660
fn rbit(r: Reg) -> u16 {
    match r {
        Reg::R(n) if n < 16 => 1u16 << n,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-660
fn reg_mask(regs: &[Reg]) -> u16 {
    regs.iter().fold(0u16, |acc, &r| acc | rbit(r))
}

// TRLC-LINKS: REQ-TC-660
/// Whether `extra` modifies only SIMD, broadcast, or 32-bit rounding bits of `MODE1`.
fn mode_bits_only(extra: u32) -> bool {
    const ALLOWED: u32 = PEYEN | BDCST1 | BDCST9 | (1 << 16);
    extra & !ALLOWED == 0
}

// TRLC-LINKS: REQ-TC-660
/// Tracks SIMD execution mode forward across `mf.insts` (conservative `Mode::Unknown`
/// after inline assembly, status pops, or direct `MODE1` writes).
fn simd_modes(mf: &MFunc) -> Vec<Mode> {
    let mut cur = Mode::Off;
    let mut out = Vec::with_capacity(mf.insts.len());
    for mi in &mf.insts {
        out.push(cur);
        cur = next_mode(mi, cur);
    }
    out
}

// TRLC-LINKS: REQ-TC-660
fn next_mode(mi: &MI, cur: Mode) -> Mode {
    match mi {
        MI::SimdOn(_, extra) => mode_if_only(*extra, Mode::On),
        MI::SimdOff(extra) => mode_if_only(*extra, Mode::Off),
        MI::Bit(op, Sys::Mode1, m) if m & PEYEN != 0 => bit_mode(op),
        MI::Raw(_) | MI::Asm(_) | MI::PopSts | MI::Rti | MI::Mov(_, Reg::Sys(Sys::Mode1), _) => {
            Mode::Unknown
        }
        _ => cur,
    }
}

// TRLC-LINKS: REQ-TC-660
fn mode_if_only(extra: u32, target: Mode) -> Mode {
    if mode_bits_only(extra) {
        target
    } else {
        Mode::Unknown
    }
}

// TRLC-LINKS: REQ-TC-660
fn bit_mode(op: &str) -> Mode {
    match op {
        "SET" => Mode::On,
        "CLR" => Mode::Off,
        _ => Mode::Unknown,
    }
}

// TRLC-LINKS: REQ-TC-660
fn succ_live(s: Succ, live_in: &[Live], irq: bool) -> Live {
    match s {
        Succ::At(j) => live_in[j],
        Succ::Ret if !irq => Live { r: 0xFFFF, s: 0 },
        Succ::Ret | Succ::Unknown => Live::ALL,
    }
}

// TRLC-LINKS: REQ-TC-660
fn liveness_round(
    (succs, effects, irq): (&[Succs], &[Effect], bool),
    (live_in, live_out): (&mut [Live], &mut [Live]),
) -> bool {
    let mut changed = false;
    for i in (0..succs.len()).rev() {
        let out = succs[i].iter().fold(Live::default(), |acc, &s| {
            acc.union(succ_live(s, live_in, irq))
        });
        let inp = out.step(effects[i]);
        if out != live_out[i] || inp != live_in[i] {
            live_out[i] = out;
            live_in[i] = inp;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-660
fn cfg_succs(mf: &MFunc) -> Vec<Succs> {
    let tbl = Cfg {
        labels: label_positions(&mf.insts),
        loops: loop_headers(&mf.insts),
        delayed: delayed_jumps(&mf.insts),
    };
    (0..mf.insts.len())
        .map(|i| inst_succs(&mf.insts, i, &tbl))
        .collect()
}

// TRLC-LINKS: REQ-TC-660
fn label_positions(insts: &[MI]) -> BTreeMap<u32, usize> {
    insts
        .iter()
        .enumerate()
        .filter_map(|(i, mi)| match mi {
            MI::Label(l) => Some((*l, i)),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-660
fn loop_headers(insts: &[MI]) -> BTreeMap<u32, Vec<usize>> {
    let mut out: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
    for (i, mi) in insts.iter().enumerate() {
        if let MI::Do(_, end) = mi {
            out.entry(*end).or_default().push(i + 1);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-660
fn delayed_jumps(insts: &[MI]) -> BTreeMap<usize, usize> {
    let mut out = BTreeMap::new();
    for (i, mi) in insts.iter().enumerate() {
        if matches!(mi, MI::Jump(_, _, true) | MI::JumpInd(_, _, true)) && i + 2 < insts.len() {
            out.insert(i + 2, i);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-660
fn next_succ(i: usize, len: usize) -> Succ {
    if i < len {
        Succ::At(i)
    } else {
        Succ::Unknown
    }
}

// TRLC-LINKS: REQ-TC-660
fn inst_succs(insts: &[MI], i: usize, tbl: &Cfg) -> Succs {
    if let Some(&j) = tbl.delayed.get(&i) {
        return jump_targets(&insts[j], (i + 1, insts.len()), &tbl.labels);
    }
    let next = next_succ(i + 1, insts.len());
    match &insts[i] {
        MI::Jump(_, _, false) => jump_targets(&insts[i], (i + 1, insts.len()), &tbl.labels),
        MI::Ret | MI::RestoreRet(_) | MI::JumpInd(Reg::M(14), Reg::I(12), false) => {
            vec![Succ::Ret]
        }
        MI::JumpInd(_, _, false) | MI::Rti => vec![Succ::Unknown],
        MI::LoopEnd(end) => loop_end_succs(next, insts.len(), tbl.loops.get(end)),
        _ => vec![next],
    }
}

// TRLC-LINKS: REQ-TC-660
fn loop_end_succs(next: Succ, len: usize, headers: Option<&Vec<usize>>) -> Succs {
    let mut v = vec![next];
    if let Some(hs) = headers {
        v.extend(hs.iter().map(|&h| next_succ(h, len)));
    }
    v
}

// TRLC-LINKS: REQ-TC-660
fn jump_targets(mi: &MI, (fall, len): (usize, usize), labels: &BTreeMap<u32, usize>) -> Succs {
    if matches!(mi, MI::JumpInd(Reg::M(14), Reg::I(12), _)) {
        return vec![Succ::Ret];
    }
    let MI::Jump(cc, lbl, _) = mi else {
        return vec![Succ::Unknown];
    };
    let mut v = vec![labels.get(lbl).copied().map_or(Succ::Unknown, Succ::At)];
    if cc.is_some() {
        v.push(next_succ(fall, len));
    }
    v
}

// TRLC-LINKS: REQ-TC-660
fn inst_effect(mi: &MI, mode: Mode, irq: bool) -> Effect {
    if mode == Mode::Unknown {
        return (Live::ALL, Live::default());
    }
    match mi {
        MI::Multi(parts) => parts
            .iter()
            .fold((Live::default(), Live::default()), |(g, k), p| {
                let (pg, pk) = atom_effect(p, mode, irq);
                (g.union(pg), k.union(pk))
            }),
        _ => atom_effect(mi, mode, irq),
    }
}

// TRLC-LINKS: REQ-TC-660
fn atom_effect(mi: &MI, mode: Mode, irq: bool) -> Effect {
    if !irq && matches!(mi, MI::Rframe | MI::JumpInd(Reg::M(14), Reg::I(12), true)) {
        return (Live::default(), Live::default());
    }
    if !irq && is_abi_call_or_ret(mi) {
        // ABI: R0..R15 conservatively live; S0..S15 are scratch (docs/abi.md).
        return (Live { r: 0xFFFF, s: 0 }, Live { r: 0, s: 0xFFFF });
    }
    if let Some(eff) = simd_ctrl_effect(mi, mode) {
        return eff;
    }
    if is_opaque(mi) {
        return (Live::ALL, Live::default());
    }
    data_effect(mi, mode == Mode::On)
}

// TRLC-LINKS: REQ-TC-660
fn is_abi_call_or_ret(mi: &MI) -> bool {
    matches!(
        mi,
        MI::Call(_)
            | MI::Ret
            | MI::RestoreRet(_)
            | MI::SaveRegs(_)
            | MI::JumpInd(Reg::M(14), Reg::I(12), false)
    )
}

// TRLC-LINKS: REQ-TC-660
fn simd_ctrl_effect(mi: &MI, mode: Mode) -> Option<Effect> {
    if let Some(eff) = simd_mode_ctrl(mi, mode) {
        return Some(eff);
    }
    match mi {
        MI::FromS(Reg::R(d), Reg::R(s)) if mode == Mode::Off => {
            Some((Live { r: 0, s: 1u16 << s }, Live { r: 1u16 << d, s: 0 }))
        }
        MI::Swap(x, y) => Some((
            Live {
                r: rbit(*x),
                s: rbit(*y),
            },
            Live::default(),
        )),
        MI::Use(rs) => {
            let m = reg_mask(rs);
            Some((Live { r: m, s: m }, Live::default()))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-660
fn simd_mode_ctrl(mi: &MI, mode: Mode) -> Option<Effect> {
    match mi {
        MI::SimdOn(pairs, extra) if mode == Mode::Off && mode_bits_only(*extra) => {
            Some(simd_on_effect(pairs))
        }
        MI::SimdOff(extra) if mode == Mode::On && mode_bits_only(*extra) => {
            Some((Live::default(), Live::default()))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-660
fn simd_on_effect(pairs: &[(Reg, Reg)]) -> Effect {
    let (mut gr, mut ks) = (0u16, 0u16);
    for &(d, s) in pairs {
        match (d, s) {
            (Reg::R(dn), Reg::R(sn)) if dn < 16 && sn < 16 => {
                gr |= 1u16 << sn;
                ks |= 1u16 << dn;
            }
            _ => return (Live::ALL, Live::default()),
        }
    }
    (Live { r: gr, s: 0 }, Live { r: 0, s: ks })
}

// TRLC-LINKS: REQ-TC-660
fn is_opaque(mi: &MI) -> bool {
    matches!(
        mi,
        MI::Raw(..)
            | MI::Asm(..)
            | MI::Call(_)
            | MI::CallInd(_)
            | MI::Ret
            | MI::Rti
            | MI::Rframe
            | MI::RestoreRet(_)
            | MI::SaveRegs(_)
            | MI::JumpInd(..)
            | MI::Bit(..)
            | MI::SimdOn(..)
            | MI::SimdOff(_)
            | MI::FromS(..)
            | MI::Comp(_, Comp::Dp(..))
    ) || matches!(mi, MI::Mov(_, a, b) if is_status(a) || is_status(b))
}

// TRLC-LINKS: REQ-TC-660
fn is_status(r: &Reg) -> bool {
    matches!(
        r,
        Reg::Sys(Sys::Astatx | Sys::Astaty | Sys::Stkyx | Sys::Stkyy)
    )
}

// TRLC-LINKS: REQ-TC-660
fn data_effect(mi: &MI, simd: bool) -> Effect {
    let (defs, uses) = mi.defs_uses();
    let masks = (reg_mask(&uses), reg_mask(&defs));
    let (gr, kr) = lane_rw(masks, (all_full_r(mi, &defs, false), true));
    let active_s = simd || matches!(mi, MI::LdC(..) | MI::StC(..));
    let full_s = all_full_r(mi, &defs, true) || matches!(mi, MI::LdC(Reg::R(_), ..));
    let (gs, ks) = if active_s {
        lane_rw(masks, (full_s, touches_pey(mi, simd)))
    } else {
        (0, 0)
    };
    (Live { r: gr, s: gs }, Live { r: kr, s: ks })
}

// TRLC-LINKS: REQ-TC-660
fn all_full_r(mi: &MI, defs: &[Reg], simd: bool) -> bool {
    let dm = reg_mask(defs);
    dm != 0
        && defs
            .iter()
            .all(|&r| rbit(r) == 0 || part_full_r_def(mi, r, simd))
}

// TRLC-LINKS: REQ-TC-660
fn lane_rw((um, dm): (u16, u16), (full, touches): (bool, bool)) -> (u16, u16) {
    if full {
        (um, dm)
    } else if touches {
        (um | dm, 0)
    } else {
        (0, 0)
    }
}

// TRLC-LINKS: REQ-TC-660
fn touches_pey(mi: &MI, simd: bool) -> bool {
    matches!(mi, MI::LdC(..) | MI::StC(..))
        || (simd
            && matches!(
                mi,
                MI::Comp(..) | MI::Ld(..) | MI::St(..) | MI::Mov(_, Reg::R(_), Reg::R(_))
            ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Addr, Imm, Op2};

    fn r(n: u8) -> Reg {
        Reg::R(n)
    }

    // TRLC-LINKS: REQ-TC-660
    /// `S10` read by `FromS` after `SimdOff` stays live at SIMD exit even when PEx `R10`
    /// is dead; `R14`/`S14` overwritten on PEx after `SimdOff` and unread on PEy is dead.
    #[test]
    fn tracks_pey_live_out_across_simd_off() {
        let mf = MFunc {
            name: "f".into(),
            insts: vec![
                MI::SimdOn(vec![(r(1), r(1))], 0),
                MI::Comp(None, Comp::Op2(Op2::FAdd, r(10), r(1), r(2))),
                MI::SimdOff(0),
                MI::FromS(r(0), r(10)),
                MI::Li(r(10), Imm::Num(0)),
                MI::Li(r(14), Imm::Num(0)),
                MI::St(r(0), false, Addr::Off(Reg::I(4), 0)),
                MI::Ret,
            ],
            ..Default::default()
        };
        let lo = live_out_simd(&mf);
        // Right before SimdOff (index 1): R10 is live because S10 is read by FromS, while
        // R14 is dead (R14 overwritten by Li and S14 is ABI scratch at Ret).
        assert_ne!(lo[1] & (1 << 10), 0, "S10 must keep bit 10 live");
        assert_eq!(lo[1] & (1 << 14), 0, "dead R14/S14 should be clear");
        assert_eq!(
            lo[1] & (1 << 0),
            0,
            "R0 overwritten by FromS and S0 scratch"
        );
    }
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! Post-allocation intra-run register renaming and Kempe-chain swapping for multifunction
//! MUL+ALU pairing on ADSP-2146x and SHARC+ (`PGR figure 3-9`, `docs/abi.md`).
//!
//! After [`crate::regalloc`] has placed all spills and constants, many independent `FMUL` and
//! ALU operations in a straight-line run still cannot join a multifunction instruction only
//! because one or more of their operands landed outside the required four-register operand
//! bank (`R0..R3`, `R4..R7`, `R8..R11`, `R12..R15`; PGR figure 3-9).
//!
//! For each straight-line run, this module computes accurate function-wide `(R, S)` liveness
//! (restricting rename targets to registers already written by `mf` so callee-saved sets and
//! `-fipa-ra` clobber sets stay unchanged), partitions intra-run register lifetimes into webs
//! ([`super::webs`]), and moves or Kempe-swaps mismatched operands of co-issuable `(MUL, ALU)`
//! pairs (including latency-0 WAR pairs) into legal banks with zero extra moves or spills.

use super::webs::{self, Webs};
use super::{deps, Cx};
use crate::bundle;
use crate::mir::{Comp, MFunc, Op2, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// Search window (in flattened operations) when pairing a MUL and an ALU operation.
const PAIR_WINDOW: usize = 32;

/// Physical data register liveness masks (`r`: PEx `R0..R15`, `s`: PEy `S0..S15`).
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub(crate) struct Live {
    pub r: u16,
    pub s: u16,
}

impl Live {
    /// Both PEx and PEy conservatively live at opaque instructions and indirect jumps.
    const ALL: Live = Live {
        r: 0xFFFF,
        s: 0xFFFF,
    };

    // TRLC-LINKS: REQ-TC-500, REQ-TC-502
    fn union(self, o: Live) -> Live {
        Live {
            r: self.r | o.r,
            s: self.s | o.s,
        }
    }

    // TRLC-LINKS: REQ-TC-500, REQ-TC-502
    pub(super) fn mask(self, simd: bool) -> u16 {
        if simd {
            self.r | self.s
        } else {
            self.r
        }
    }

    // TRLC-LINKS: REQ-TC-500, REQ-TC-502
    fn step(self, (g, k): (Live, Live)) -> Live {
        Live {
            r: (self.r & !k.r) | g.r,
            s: (self.s & !k.s) | g.s,
        }
    }
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn rbit(r: Reg) -> u16 {
    match r {
        Reg::R(n) if n < 16 => 1u16 << n,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-640
/// Bitmask of `R0..R15` already written by `mf` (excluding shared save/restore stubs):
/// restricting rename targets to this set preserves callee-saved areas and `-fipa-ra` sets.
pub(crate) fn allowed_r_mask(mf: &MFunc) -> u16 {
    if mf.interrupt || mf.fast_interrupt {
        return 0;
    }
    let mut mask = 0u16;
    for mi in &mf.insts {
        if matches!(mi, MI::SaveRegs(_) | MI::RestoreRet(_)) {
            continue;
        }
        for r in mi.defs_uses().0 {
            mask |= rbit(r);
        }
    }
    mask
}

/// Conservative backward liveness of `R0..R15` and `S0..S15` after each instruction in `mf`.
// TRLC-LINKS: REQ-TC-500, REQ-TC-502, REQ-TC-640
pub(crate) fn live_out_table(mf: &MFunc, simd: &[bool]) -> Vec<Live> {
    let n = mf.insts.len();
    let succs = cfg_succs(mf);
    let effects: Vec<(Live, Live)> = mf
        .insts
        .iter()
        .enumerate()
        .map(|(i, mi)| inst_gen_kill(mi, simd[i]))
        .collect();
    let mut live_in = vec![Live::default(); n];
    let mut live_out = vec![Live::default(); n];
    while live_pass((&succs, &effects), (&mut live_in, &mut live_out)) {}
    live_out
}

/// Successor list of one instruction (`None` = exit / opaque jump).
type Succs = Vec<Option<usize>>;
/// Per-instruction `(gen, kill)` liveness effect.
type Effect = (Live, Live);

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn live_pass(
    (succs, effects): (&[Succs], &[Effect]),
    (live_in, live_out): (&mut [Live], &mut [Live]),
) -> bool {
    let mut changed = false;
    for i in (0..succs.len()).rev() {
        let out = succ_live(&succs[i], live_in);
        let inp = out.step(effects[i]);
        if out != live_out[i] || inp != live_in[i] {
            live_out[i] = out;
            live_in[i] = inp;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn succ_live(succs: &[Option<usize>], live_in: &[Live]) -> Live {
    succs.iter().fold(Live::default(), |acc, &s| {
        acc.union(s.map_or(Live::ALL, |j| live_in[j]))
    })
}

/// Static control-flow tables for `mf.insts`.
struct CfgTables {
    labels: BTreeMap<u32, usize>,
    loops: BTreeMap<u32, Vec<usize>>,
    delayed: BTreeMap<usize, usize>,
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn cfg_succs(mf: &MFunc) -> Vec<Vec<Option<usize>>> {
    let tbl = CfgTables {
        labels: label_positions(&mf.insts),
        loops: loop_headers(&mf.insts),
        delayed: delayed_jumps(&mf.insts),
    };
    (0..mf.insts.len())
        .map(|i| inst_succs(&mf.insts, i, &tbl))
        .collect()
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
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

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn loop_headers(insts: &[MI]) -> BTreeMap<u32, Vec<usize>> {
    let mut out: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
    for (i, mi) in insts.iter().enumerate() {
        if let MI::Do(_, end) = mi {
            out.entry(*end).or_default().push(i + 1);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn delayed_jumps(insts: &[MI]) -> BTreeMap<usize, usize> {
    let mut out = BTreeMap::new();
    for (i, mi) in insts.iter().enumerate() {
        if matches!(mi, MI::Jump(_, _, true) | MI::JumpInd(_, _, true)) && i + 2 < insts.len() {
            out.insert(i + 2, i);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502, REQ-TC-640
fn inst_succs(insts: &[MI], i: usize, tbl: &CfgTables) -> Vec<Option<usize>> {
    if let Some(&j) = tbl.delayed.get(&i) {
        return jump_targets(&insts[j], (i + 1, insts.len()), &tbl.labels);
    }
    let next = (i + 1 < insts.len()).then_some(i + 1);
    match &insts[i] {
        MI::Jump(_, _, false) => jump_targets(&insts[i], (i + 1, insts.len()), &tbl.labels),
        MI::Ret | MI::RestoreRet(_) => Vec::new(),
        MI::JumpInd(_, _, false) | MI::Rti => vec![None],
        MI::LoopEnd(end) => loop_end_succs(next, insts.len(), tbl.loops.get(end)),
        _ => vec![next],
    }
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn loop_end_succs(
    next: Option<usize>,
    len: usize,
    hdrs: Option<&Vec<usize>>,
) -> Vec<Option<usize>> {
    let mut v = vec![next];
    if let Some(hs) = hdrs {
        v.extend(hs.iter().map(|&h| (h < len).then_some(h)));
    }
    v
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn jump_targets(
    mi: &MI,
    (fall, len): (usize, usize),
    labels: &BTreeMap<u32, usize>,
) -> Vec<Option<usize>> {
    let MI::Jump(cc, lbl, _) = mi else {
        return vec![None];
    };
    let mut v = vec![labels.get(lbl).copied()];
    if cc.is_some() {
        v.push((fall < len).then_some(fall));
    }
    v
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn inst_gen_kill(mi: &MI, simd: bool) -> (Live, Live) {
    match mi {
        MI::Multi(parts) => parts
            .iter()
            .fold((Live::default(), Live::default()), |(g, k), p| {
                let (pg, pk) = atom_gen_kill(p, simd);
                (g.union(pg), k.union(pk))
            }),
        _ => atom_gen_kill(mi, simd),
    }
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502, REQ-TC-640
fn atom_gen_kill(mi: &MI, simd: bool) -> (Live, Live) {
    if is_all_opaque(mi) {
        return (Live::ALL, Live::default());
    }
    match mi {
        MI::Swap(x, y) => (
            Live {
                r: rbit(*x),
                s: rbit(*y),
            },
            Live::default(),
        ),
        MI::Use(rs) => {
            let m = rs.iter().fold(0u16, |a, &r| a | rbit(r));
            (Live { r: m, s: m }, Live::default())
        }
        _ => simple_gen_kill(mi, simd),
    }
}

/// Instructions that act as barriers or may observe arbitrary `R0..R15`/`S0..S15` values
/// (matching the MIR validator's barrier set so every rename is provably equivalent).
// TRLC-LINKS: REQ-TC-500, REQ-TC-502, REQ-TC-640
fn is_all_opaque(mi: &MI) -> bool {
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
            | MI::LdC(..)
            | MI::StC(..)
            | MI::Comp(_, Comp::Dp(..))
    ) || matches!(mi, MI::Mov(_, a, b) if is_status(a) || is_status(b))
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-640
fn is_status(r: &Reg) -> bool {
    matches!(
        r,
        Reg::Sys(
            crate::mir::Sys::Astatx
                | crate::mir::Sys::Astaty
                | crate::mir::Sys::Stkyx
                | crate::mir::Sys::Stkyy
        )
    )
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn simple_gen_kill(mi: &MI, simd: bool) -> (Live, Live) {
    let (defs, uses) = mi.defs_uses();
    let um = uses.iter().fold(0u16, |a, &r| a | rbit(r));
    let dm = defs.iter().fold(0u16, |a, &r| a | rbit(r));
    let full = unconditional_full_r_def(mi, false).is_some();
    let gm = if full { um } else { um | dm };
    let km = if full { dm } else { 0 };
    if !simd {
        return (Live { r: gm, s: 0 }, Live { r: km, s: 0 });
    }
    let full_s = unconditional_full_r_def(mi, true).is_some();
    let gs = if full_s { um } else { um | dm };
    let ks = if full_s { dm } else { 0 };
    (Live { r: gm, s: gs }, Live { r: km, s: ks })
}

/// Returns `Some(n)` when `mi` unconditionally overwrites `Reg::R(n)` (and `S(n)` when
/// `simd` is true) and its destination register may be freely renamed to any other `R0..R15`.
// TRLC-LINKS: REQ-TC-500, REQ-TC-502
pub(super) fn unconditional_full_r_def(mi: &MI, simd: bool) -> Option<u8> {
    let r = match mi {
        MI::Comp(None, c) if !matches!(c, Comp::Dp(..) | Comp::Fixup(..)) => {
            let (d, _) = mi.defs_uses();
            (d.len() == 1).then(|| d[0])?
        }
        MI::Ld(r, _, _) => *r,
        MI::Mov(None, r @ Reg::R(_), Reg::R(_)) => *r,
        MI::Li(r, _) | MI::Mov(None, r, _) if !simd => *r,
        _ => return None,
    };
    match r {
        Reg::R(n) if n < 16 => Some(n),
        _ => None,
    }
}

/// Whether `mi` can have its data-register reads safely rewritten to another `R0..R15`.
// TRLC-LINKS: REQ-TC-500, REQ-TC-502
pub(super) fn renamable_use(mi: &MI, simd: bool) -> bool {
    match mi {
        MI::Comp(_, c) => !matches!(c, Comp::Dp(..) | Comp::Fixup(..)),
        MI::Ld(..) | MI::St(..) => true,
        MI::Mov(_, Reg::R(_), Reg::R(_)) => true,
        MI::Li(..) | MI::Mov(..) => !simd,
        _ => false,
    }
}

/// Local reachability tables within [`PAIR_WINDOW`] distinguishing latency-0 WAR edges.
struct Reach {
    any: Vec<u64>,
    pos: Vec<u64>,
    len2: Vec<u64>,
}

impl Reach {
    // TRLC-LINKS: REQ-TC-640
    fn build(n: usize, edges: &[(usize, usize, i32)]) -> Self {
        let succ = local_succs(n, edges);
        let mut r = Self {
            any: vec![0u64; n],
            pos: vec![0u64; n],
            len2: vec![0u64; n],
        };
        for i in (0..n).rev() {
            for &(t, lat) in &succ[i] {
                r.add_edge(i, t, lat);
            }
        }
        r
    }

    // TRLC-LINKS: REQ-TC-640
    fn add_edge(&mut self, i: usize, t: usize, lat: i32) {
        let limit = (1u64 << (PAIR_WINDOW + 1)) - 1;
        let d = t - i;
        let tail = (self.any[t] << d) & limit;
        self.any[i] |= (1u64 << d) | tail;
        self.len2[i] |= tail;
        let p = if lat >= 1 {
            (1u64 << d) | tail
        } else {
            (self.pos[t] << d) & limit
        };
        self.pos[i] |= p;
    }

    // TRLC-LINKS: REQ-TC-640
    /// True when `a` and `b` are independent or connected only by a direct latency-0 WAR edge.
    fn coissuable(&self, a: usize, b: usize) -> bool {
        let (lo, hi) = (a.min(b), a.max(b));
        let d = hi - lo;
        if d == 0 || d > PAIR_WINDOW {
            return false;
        }
        let bit = 1u64 << d;
        (self.any[lo] & bit) == 0 || ((self.pos[lo] & bit) == 0 && (self.len2[lo] & bit) == 0)
    }
}

// TRLC-LINKS: REQ-TC-640
fn local_succs(n: usize, edges: &[(usize, usize, i32)]) -> Vec<Vec<(usize, i32)>> {
    let mut succ = vec![Vec::new(); n];
    for &(f, t, lat) in edges {
        if t > f && t - f <= PAIR_WINDOW {
            succ[f].push((t, lat));
        }
    }
    succ
}

/// Mutable state held across a straight-line run while pairing MUL and ALU operations.
struct RenameState {
    flat: Vec<MI>,
    inst_of: Vec<usize>,
    matched: Vec<bool>,
    webs: Webs,
    reach: Reach,
    allowed_r: u16,
}

/// Rewrites `ops` (flattened from `sched`) so nearby co-issuable MUL and ALU operations land
/// in legal multifunction operand banks via free registers or Kempe swaps; returns `None` if
/// no pair was unlocked.
// TRLC-LINKS: REQ-TC-500, REQ-TC-502, REQ-TC-606, REQ-TC-640
pub(crate) fn rename_for_mf(
    cx: &Cx,
    sched: &[MI],
    (live_out, allowed_r): (Live, u16),
) -> Option<Vec<MI>> {
    if allowed_r == 0 {
        return None;
    }
    let (flat, locked, inst_of) = flatten_with_mf_locks(sched);
    if !has_both_unlocked(&flat, &locked) {
        return None;
    }
    let deps_edges = deps::graph(cx, &flat)?;
    let reach = Reach::build(flat.len(), &deps_edges);
    let locked_defs = existing_mf_defs(&flat, &locked, cx.simd);
    let webs = webs::build_webs(&flat, (cx.simd, live_out), &locked_defs);
    let mut st = RenameState {
        flat,
        inst_of,
        matched: locked,
        webs,
        reach,
        allowed_r,
    };
    let mut changed = 0usize;
    for x in 0..st.flat.len() {
        if !st.matched[x] && bundle::pair_unit(&st.flat[x]) == Some(false) && st.try_pair_mul(x) {
            changed += 1;
        }
    }
    (changed > 0).then_some(st.flat)
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502, REQ-TC-640
pub(super) fn flatten_with_mf_locks(sched: &[MI]) -> (Vec<MI>, Vec<bool>, Vec<usize>) {
    let (mut flat, mut locked, mut inst_of) = (Vec::new(), Vec::new(), Vec::new());
    for (idx, mi) in sched.iter().enumerate() {
        push_sched_inst((idx, mi), (&mut flat, &mut locked, &mut inst_of));
    }
    (flat, locked, inst_of)
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn push_sched_inst(
    (idx, mi): (usize, &MI),
    (flat, locked, inst_of): (&mut Vec<MI>, &mut Vec<bool>, &mut Vec<usize>),
) {
    let MI::Multi(parts) = mi else {
        flat.push(mi.clone());
        locked.push(false);
        inst_of.push(idx);
        return;
    };
    let mf = has_mf_comp_pair(parts);
    flat.extend(parts.iter().cloned());
    locked.extend(std::iter::repeat_n(mf, parts.len()));
    inst_of.extend(std::iter::repeat_n(idx, parts.len()));
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn has_mf_comp_pair(parts: &[MI]) -> bool {
    parts
        .iter()
        .filter(|p| bundle::pair_unit(p).is_some())
        .count()
        >= 2
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn has_both_unlocked(flat: &[MI], locked: &[bool]) -> bool {
    let (mut mul, mut alu) = (false, false);
    for (i, mi) in flat.iter().enumerate() {
        if locked[i] {
            continue;
        }
        match bundle::pair_unit(mi) {
            Some(false) => mul = true,
            Some(true) => alu = true,
            None => {}
        }
    }
    mul && alu
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502, REQ-TC-640
pub(super) fn existing_mf_defs(flat: &[MI], locked: &[bool], simd: bool) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    for (i, mi) in flat.iter().enumerate() {
        if locked[i] {
            record_reaching_defs((flat, simd), (i, mi), &mut out);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn record_reaching_defs(
    (flat, simd): (&[MI], bool),
    (i, mi): (usize, &MI),
    out: &mut BTreeSet<usize>,
) {
    for r in mi.defs_uses().1 {
        let Reg::R(n) = r else { continue };
        if let Some(d) = reaching_def(flat, (i, n), simd) {
            out.insert(d);
        }
    }
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn reaching_def(flat: &[MI], (use_i, reg): (usize, u8), simd: bool) -> Option<usize> {
    for i in (0..use_i).rev() {
        if flat[i].defs_uses().0.contains(&Reg::R(reg)) {
            return (unconditional_full_r_def(&flat[i], simd) == Some(reg)).then_some(i);
        }
    }
    None
}

/// Operand `(reg_num, inst_idx, target_bank)` requirement for a MUL/ALU pair.
type Req = (u8, usize, u8);
/// One Kempe swap step `(set_a, set_b, old_reg, new_reg)`.
type SwapStep = (Vec<usize>, Vec<usize>, u8, u8);

/// Outcome of attempting to pair `(x, y)` via bank renaming or Kempe swapping.
enum PairOutcome {
    Renamed,
    AlreadyLegal,
    Failed,
}

impl RenameState {
    // TRLC-LINKS: REQ-TC-500, REQ-TC-502, REQ-TC-640
    fn try_pair_mul(&mut self, x: usize) -> bool {
        let cands = self.alu_candidates(x);
        for y in cands {
            match self.try_rename_pair(x, y) {
                PairOutcome::Renamed => {
                    self.matched[x] = true;
                    self.matched[y] = true;
                    return true;
                }
                PairOutcome::AlreadyLegal => {
                    self.matched[x] = true;
                    self.matched[y] = true;
                    return false;
                }
                PairOutcome::Failed => {}
            }
        }
        false
    }

    // TRLC-LINKS: REQ-TC-640
    fn alu_candidates(&self, x: usize) -> Vec<usize> {
        let lo = x.saturating_sub(PAIR_WINDOW);
        let hi = (x + PAIR_WINDOW + 1).min(self.flat.len());
        let mut cands: Vec<usize> = (lo..hi).filter(|&y| self.alu_candidate(x, y)).collect();
        cands.sort_by_key(|&y| (self.inst_of[y].abs_diff(self.inst_of[x]), y.abs_diff(x)));
        cands
    }

    // TRLC-LINKS: REQ-TC-640
    fn alu_candidate(&self, x: usize, y: usize) -> bool {
        if self.matched[y] || bundle::pair_unit(&self.flat[y]) != Some(true) {
            return false;
        }
        if !self.reach.coissuable(x, y) || same_def(&self.flat[x], &self.flat[y]) {
            return false;
        }
        can_form_pair(&self.flat[x], &self.flat[y])
    }

    // TRLC-LINKS: REQ-TC-640
    fn try_rename_pair(&mut self, x: usize, y: usize) -> PairOutcome {
        let plans = bank_plans(&self.flat[x], &self.flat[y], (x, y));
        for reqs in &plans {
            if let Some((web_ids, swaps)) = self.solve_plan(reqs) {
                return self.commit_plan(web_ids, &swaps);
            }
        }
        PairOutcome::Failed
    }

    // TRLC-LINKS: REQ-TC-640
    fn commit_plan(&mut self, web_ids: Vec<usize>, swaps: &[SwapStep]) -> PairOutcome {
        for (sa, sb, ra, rb) in swaps {
            webs::rewrite_flat(&mut self.flat, &self.webs, ((sa, sb), (*ra, *rb)));
        }
        for w in web_ids {
            self.webs.items[w].pinned = true;
        }
        if swaps.is_empty() {
            PairOutcome::AlreadyLegal
        } else {
            PairOutcome::Renamed
        }
    }

    // TRLC-LINKS: REQ-TC-640
    fn solve_plan(&mut self, reqs: &[Req]) -> Option<(Vec<usize>, Vec<SwapStep>)> {
        let web_ids: Vec<usize> = reqs
            .iter()
            .map(|&(reg, op_i, _)| webs::find_web_for(&self.webs, op_i, reg))
            .collect::<Option<Vec<_>>>()?;
        let mut pinned = BTreeSet::new();
        let mut swaps: Vec<SwapStep> = Vec::new();
        for (&w_id, &(_, _, bank)) in web_ids.iter().zip(reqs) {
            if !self.ensure_bank((w_id, bank), &pinned, &mut swaps) {
                self.rollback_swaps(&swaps);
                return None;
            }
            pinned.insert(w_id);
        }
        Some((web_ids, swaps))
    }

    // TRLC-LINKS: REQ-TC-640
    fn ensure_bank(
        &mut self,
        (w_id, bank): (usize, u8),
        pinned: &BTreeSet<usize>,
        swaps: &mut Vec<SwapStep>,
    ) -> bool {
        if self.webs.items[w_id].reg / 4 == bank {
            return true;
        }
        let Some(step) = pick_best_swap(&self.webs, (w_id, bank), (pinned, self.allowed_r)) else {
            return false;
        };
        self.webs.swap_regs((&step.0, &step.1), (step.2, step.3));
        swaps.push(step);
        true
    }

    // TRLC-LINKS: REQ-TC-640
    fn rollback_swaps(&mut self, swaps: &[SwapStep]) {
        for (sa, sb, ra, rb) in swaps.iter().rev() {
            self.webs.swap_regs((sa, sb), (*rb, *ra));
        }
    }
}

// TRLC-LINKS: REQ-TC-640
/// Chooses the best free register or smallest unpinned Kempe swap moving `w_id` into `bank`.
fn pick_best_swap(
    webs: &Webs,
    (w_id, bank): (usize, u8),
    (pinned, allowed_r): (&BTreeSet<usize>, u16),
) -> Option<SwapStep> {
    let ra = webs.items[w_id].reg;
    let lo = bank * 4;
    let mut best: Option<((usize, usize), SwapStep)> = None;
    for cand in lo..lo + 4 {
        if cand == ra || (allowed_r & (1u16 << cand)) == 0 {
            continue;
        }
        let Some((sa, sb)) = webs::kempe_chain(webs, (w_id, cand), pinned) else {
            continue;
        };
        let score = (usize::from(!sb.is_empty()), sa.len() + sb.len());
        if best.as_ref().is_none_or(|b| score < b.0) {
            best = Some((score, (sa, sb, ra, cand)));
        }
    }
    best.map(|b| b.1)
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn can_form_pair(a: &MI, b: &MI) -> bool {
    bundle::comps_pair(a, b) && !bundle::dual_add_sub(a, b) && bundle::groups_possible(a, b)
}

// TRLC-LINKS: REQ-TC-640
fn same_def(a: &MI, b: &MI) -> bool {
    let da = a.defs_uses().0;
    let db = b.defs_uses().0;
    da.iter().any(|r| db.contains(r))
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn bank_plans(mul: &MI, alu: &MI, (x, y): (usize, usize)) -> Vec<Vec<Req>> {
    let Some((m0, m1)) = r_pair(mul) else {
        return Vec::new();
    };
    let alu_opts = alu_bank_opts(alu, y);
    let mul_opts = [[(m0, x, 0), (m1, x, 1)], [(m0, x, 1), (m1, x, 0)]];
    let mut plans = Vec::new();
    for mo in mul_opts {
        for ao in &alu_opts {
            let mut v = Vec::with_capacity(4);
            v.extend_from_slice(&mo);
            v.extend_from_slice(ao);
            plans.push(v);
        }
    }
    plans.sort_by_key(|p| p.iter().filter(|&&(r, _, b)| r / 4 != b).count());
    plans
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn r_pair(mi: &MI) -> Option<(u8, u8)> {
    let (_, u) = mi.defs_uses();
    match u.as_slice() {
        [Reg::R(a), Reg::R(b)] if *a < 16 && *b < 16 => Some((*a, *b)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
fn alu_bank_opts(alu: &MI, y: usize) -> Vec<Vec<Req>> {
    let MI::Comp(None, c) = alu else {
        return Vec::new();
    };
    match c {
        Comp::Op2(op, _, Reg::R(a), Reg::R(b)) if *a < 16 && *b < 16 => {
            if matches!(op, Op2::Add | Op2::FAdd) {
                vec![vec![(*a, y, 2), (*b, y, 3)], vec![(*a, y, 3), (*b, y, 2)]]
            } else {
                vec![vec![(*a, y, 2), (*b, y, 3)]]
            }
        }
        Comp::Op1(_, _, Reg::R(a)) if *a < 16 => vec![vec![(*a, y, 2)]],
        _ => Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Addr, Comp, Op2};
    use crate::peep::Objs;

    fn fmul(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FMul, Reg::R(d), Reg::R(a), Reg::R(b)))
    }

    fn fadd(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FAdd, Reg::R(d), Reg::R(a), Reg::R(b)))
    }

    fn ld(d: u8, off: i32) -> MI {
        MI::Ld(Reg::R(d), false, Addr::Off(Reg::I(0), off))
    }

    fn cx<'a>(mf: &'a MFunc, objs: &'a Objs, simd: bool) -> Cx<'a> {
        Cx {
            mf,
            objs,
            private: false,
            excl: BTreeMap::new(),
            simd,
        }
    }

    // TRLC-LINKS: REQ-TC-500, REQ-TC-502, REQ-TC-606
    /// Renames a dead-after-use intra-run web (`R4 -> R8`) so `FMUL` and `FADD` pair into
    /// one SHARC+ multifunction instruction with zero extra moves or spills.
    #[test]
    fn renames_intra_run_web_to_unlock_mf_pair() {
        crate::target::with(sharc_isa::target::Cpu::Adsp2156x, || {
            let mf = MFunc::default();
            let objs = Objs::new();
            let c = cx(&mf, &objs, false);
            let run = vec![
                fadd(4, 1, 2),
                MI::Li(Reg::R(0), crate::mir::Imm::Num(1)),
                fmul(3, 0, 7),
                fadd(4, 4, 12),
                fadd(8, 3, 4),
            ];
            let live_out = Live { r: 0x0100, s: 0 };
            let renamed = rename_for_mf(&c, &run, (live_out, 0xFFFF)).expect("should rename R4");
            let sched = super::super::bundles(&c, &renamed);
            let has_mf = sched.iter().any(|mi| match mi {
                MI::Multi(parts) => has_mf_comp_pair(parts),
                _ => false,
            });
            assert!(has_mf, "expected MF pair after rename: {sched:?}");
        });
    }

    // TRLC-LINKS: REQ-TC-640
    /// Swaps two simultaneously live intra-run webs (`R6 <-> R11`) when every bank is full,
    /// unlocking an MF pair with zero free registers.
    #[test]
    fn kempe_swap_unlocks_pair_with_zero_free_regs() {
        crate::target::with(sharc_isa::target::Cpu::Adsp2156x, || {
            let mf = MFunc::default();
            let objs = Objs::new();
            let c = cx(&mf, &objs, false);
            // Banks 1 and 2 are fully occupied: R4,R5,R7 and R8,R9,R10 are live-out, while
            // R6 (in bank 1, wanted by FADD in bank 2) and R11 (in bank 2, wanted by FMUL in
            // bank 1) are both intra-run webs that swap cleanly.
            let run = vec![
                ld(11, 0),
                MI::Li(Reg::R(6), crate::mir::Imm::Num(2)),
                fmul(1, 0, 11),
                fadd(2, 6, 12),
                fadd(3, 1, 2),
            ];
            let live_out = Live {
                r: 0b0000_0111_1011_1000,
                s: 0,
            };
            let renamed =
                rename_for_mf(&c, &run, (live_out, 0xFFFF)).expect("should swap R6<->R11");
            let sched = super::super::bundles(&c, &renamed);
            let has_mf = sched.iter().any(|mi| match mi {
                MI::Multi(parts) => has_mf_comp_pair(parts),
                _ => false,
            });
            assert!(has_mf, "expected MF pair after Kempe swap: {sched:?}");
        });
    }

    // TRLC-LINKS: REQ-TC-500, REQ-TC-502
    /// Refuses renaming when every register of the target bank (`R8..R11`) is live-out.
    #[test]
    fn respects_live_out_registers() {
        crate::target::with(sharc_isa::target::Cpu::Adsp2156x, || {
            let mf = MFunc::default();
            let objs = Objs::new();
            let c = cx(&mf, &objs, false);
            let run = vec![
                ld(4, 0),
                ld(12, 1),
                ld(0, 2),
                ld(7, 3),
                fmul(0, 0, 7),
                fadd(4, 4, 12),
            ];
            let live_out = Live { r: 0x0F00, s: 0 };
            assert!(rename_for_mf(&c, &run, (live_out, 0xFFFF)).is_none());
        });
    }

    // TRLC-LINKS: REQ-TC-500, REQ-TC-502
    /// Inside SIMD regions, PEy liveness (`S8..S11`) blocks renaming into `R8..R11` even when
    /// PEx `R8..R11` are dead.
    #[test]
    fn respects_simd_pey_liveness() {
        crate::target::with(sharc_isa::target::Cpu::Adsp2156x, || {
            let mf = MFunc::default();
            let objs = Objs::new();
            let c = cx(&mf, &objs, true);
            let run = vec![
                ld(4, 0),
                ld(12, 1),
                ld(0, 2),
                ld(7, 3),
                fmul(0, 0, 7),
                fadd(4, 4, 12),
            ];
            let live_out = Live { r: 0, s: 0x0F00 };
            assert!(rename_for_mf(&c, &run, (live_out, 0xFFFF)).is_none());
        });
    }

    // TRLC-LINKS: REQ-TC-640
    /// Post-allocation Kempe-swap MF pairing runs on ADSP-2146x as well as SHARC+ while
    /// preserving consecutive ALU flag order.
    #[test]
    fn adsp_2146x_forms_mf_pair_via_kempe_swap() {
        crate::target::with(sharc_isa::target::Cpu::Adsp2146x, || {
            let mut mf = MFunc {
                insts: vec![
                    ld(11, 0),
                    MI::Li(Reg::R(6), crate::mir::Imm::Num(2)),
                    fmul(1, 0, 11),
                    fadd(2, 6, 12),
                    fadd(3, 1, 2),
                    MI::Li(Reg::R(6), crate::mir::Imm::Num(0)),
                    MI::Li(Reg::R(11), crate::mir::Imm::Num(0)),
                    MI::Ret,
                ],
                ..Default::default()
            };
            super::super::run(&mut mf);
            let has_mf = mf.insts.iter().any(|mi| match mi {
                MI::Multi(parts) => has_mf_comp_pair(parts),
                _ => false,
            });
            assert!(has_mf, "expected 2146x MF pair: {:?}", mf.insts);
        });
    }
}

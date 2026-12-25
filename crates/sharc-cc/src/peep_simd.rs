// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Outer hardware-loop SIMD hoisting (REQ-TC-600): when a counted outer hardware `DO` loop
//! wraps an inner pipelined SLP-SIMD loop with loop-invariant trip-count guards and
//! consecutive lane-pair output stores, hoist the invariant guards and `PEYEN`/`BDCST`
//! switch outside the outer loop, store each lane pair with a single SIMD post-modify
//! store (`DM(I, 2) = R`), wrap the invariant broadcast pointer with a circular buffer
//! (`B/L`), and peel the last inner tap to post-modify stepping pointers into the next
//! outer group with zero DAG stalls.

use crate::mir::{Addr, Cc, Comp, Imm, MFunc, Op1, Op2, Reg, Sys, MI};
use std::collections::BTreeSet;

/// Parsed trip-count / guard structure before the inner `SimdOn`.
#[derive(Clone, Debug)]
enum InnerTrip {
    /// Constant pipelined inner loop count (`LCNTR = const_piped`).
    Const { piped: u32 },
    /// Variable inner trip count: `r_k0 < r_bound` (or zero-start `PASS r_bound; IF EQ JUMP`
    /// when `r_k0` is `None`), `trip = r_bound - r_k0`, `trip >= min_trip`,
    /// `inner_cnt = trip - sub_val`.
    Dynamic {
        r_k0: Option<Reg>,
        r_bound: Reg,
        min_trip: u32,
        sub_val: u32,
        l_skip: u32,
    },
}

/// Stepping pointer initialized from `i_base` with constant offset `off` before the inner
/// loop, post-modified once per inner tap by `m_step` (step `step_in` in `{-1, +1}`).
#[derive(Clone, Copy, Debug)]
struct StepPtr {
    reg: Reg,
    off: i32,
    step_in: i32,
}

/// Invariant pointer (e.g., `I9` from `I2`) post-modified by `+1` once per inner tap.
#[derive(Clone, Copy, Debug)]
struct BroadcastPtr {
    reg: Reg,
    b_num: u8,
    src: Reg,
}

/// Complete matched outer-DO + inner-SLP-SIMD loop descriptor.
#[derive(Clone)]
struct OuterSimd {
    outer_do: usize,
    outer_end: usize,
    outer_cnt: Reg,
    inner_cnt: Reg,
    extra_mode: u32,
    r_init: Reg,
    pairs: Vec<(Reg, Reg)>,
    trip: InnerTrip,
    pro: Vec<MI>,
    body: Vec<MI>,
    epi: Vec<MI>,
    i_base: Reg,
    i_out: Reg,
    pm_out: bool,
    stride: i32,
    step_ptrs: Vec<StepPtr>,
    bcast: BroadcastPtr,
    m_rebase: Reg,
    i_p0: Reg,
    orig_defs: BTreeSet<Reg>,
}

/// Liveness sets at the outer loop boundaries.
struct LoopLive {
    at_do: BTreeSet<Reg>,
    after_end: BTreeSet<Reg>,
}

// TRLC-LINKS: REQ-TC-600
fn try_hoist_at(mf: &mut MFunc, pos: usize) -> Option<usize> {
    let outer_end = outer_do_end(&mf.insts, pos)?;
    let plan = analyse_outer(mf, pos, outer_end)?;
    let live = compute_loop_live(mf, pos, outer_end);
    let repl = build_replacement(mf, &plan, &live)?;
    let next = pos + repl.len();
    mf.insts.splice(pos..=outer_end, repl);
    Some(next)
}

// TRLC-LINKS: REQ-TC-600
/// Hoists eligible outer-DO + inner-SLP-SIMD loops in `mf` (disabled for `-Os` or when
/// `SHARC_CC_NO_OUTER_SIMD=1`). It copies loop bodies, so not where memory is volatile.
pub(super) fn hoist_outer_simd(mf: &mut MFunc) {
    if mf.opt_size || mf.has_volatile || std::env::var_os("SHARC_CC_NO_OUTER_SIMD").is_some() {
        return;
    }
    let mut pos = 0;
    while pos < mf.insts.len() {
        pos = try_hoist_at(mf, pos).unwrap_or(pos + 1);
    }
}

// TRLC-LINKS: REQ-TC-600
/// Returns the `LoopEnd` index matching `MI::Do(_, l)` at `start`, if any.
fn outer_do_end(insts: &[MI], start: usize) -> Option<usize> {
    let MI::Do(_, l) = insts[start] else {
        return None;
    };
    (start + 1..insts.len()).find(|&k| matches!(insts[k], MI::LoopEnd(x) if x == l))
}

// TRLC-LINKS: REQ-TC-600
/// Rejects outer bodies with calls, returns, raw asm, or stack accesses.
fn body_is_safe(slice: &[MI]) -> bool {
    slice.iter().all(|mi| match mi {
        MI::Call(_)
        | MI::CallInd(_)
        | MI::Ret
        | MI::Rti
        | MI::RestoreRet(_)
        | MI::JumpInd(..)
        | MI::Raw(_)
        | MI::SlotAddr(..)
        | MI::Bit(..) => false,
        _ => !touches_stack(mi),
    })
}

// TRLC-LINKS: REQ-TC-600
fn touches_stack(mi: &MI) -> bool {
    match mi {
        MI::Multi(v) => v.iter().any(touches_stack),
        MI::Ld(_, _, a) | MI::St(_, _, a) | MI::LdC(_, _, a) | MI::StC(_, _, a) => matches!(
            a,
            Addr::Slot(..)
                | Addr::Off(Reg::I(6 | 7), _)
                | Addr::Post(Reg::I(6 | 7), _)
                | Addr::PostImm(Reg::I(6 | 7), _)
                | Addr::PreM(Reg::I(6 | 7), _)
        ),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-600
/// Analyses one outer hardware `DO` loop `[outer_do ..= outer_end]` for SIMD hoisting.
fn analyse_outer(mf: &MFunc, outer_do: usize, outer_end: usize) -> Option<OuterSimd> {
    let MI::Do(outer_cnt, _) = mf.insts[outer_do] else {
        return None;
    };
    let slice = &mf.insts[outer_do + 1..outer_end];
    if !body_is_safe(slice) {
        return None;
    }
    let simd_on_rel = slice.iter().position(|m| matches!(m, MI::SimdOn(..)))?;
    let simd_off_rel = slice[simd_on_rel + 1..]
        .iter()
        .position(|m| matches!(m, MI::SimdOff(_)))
        .map(|k| simd_on_rel + 1 + k)?;
    let (pairs, extra_mode) = parse_simd_on(&slice[simd_on_rel], &slice[simd_off_rel])?;
    let inner = parse_inner_simd(&slice[simd_on_rel + 1..simd_off_rel])?;
    let tail = parse_tail(&slice[simd_off_rel + 1..], &pairs)?;
    let pre = parse_pre(&slice[..simd_on_rel], &pairs, (&tail, inner.inner_cnt))?;
    if let InnerTrip::Dynamic { l_skip, .. } = &pre.trip {
        if tail.skip_lbl != Some(*l_skip) {
            return None;
        }
    }
    let ptrs = analyse_ptrs(mf, &pre, (&inner, &tail))?;
    let orig_defs = collect_defs(slice);
    Some(OuterSimd {
        outer_do,
        outer_end,
        outer_cnt,
        inner_cnt: inner.inner_cnt,
        extra_mode,
        r_init: pre.r_init,
        pairs,
        trip: pre.trip,
        pro: inner.pro,
        body: inner.body,
        epi: inner.epi,
        i_base: tail.i_base,
        i_out: tail.i_out,
        pm_out: tail.pm_out,
        stride: tail.stride,
        step_ptrs: ptrs.step_ptrs,
        bcast: ptrs.bcast,
        m_rebase: ptrs.m_rebase,
        i_p0: ptrs.i_p0,
        orig_defs,
    })
}

// TRLC-LINKS: REQ-TC-600
fn valid_lane_pair((ax, ay): (Reg, Reg), seen: &mut BTreeSet<Reg>) -> bool {
    let both_r = matches!((ax, ay), (Reg::R(_), Reg::R(_))) && ax != ay;
    both_r && seen.insert(ax) && seen.insert(ay)
}

// TRLC-LINKS: REQ-TC-600
fn parse_simd_on(on: &MI, off: &MI) -> Option<(Vec<(Reg, Reg)>, u32)> {
    let (MI::SimdOn(copies, extra), MI::SimdOff(off_extra)) = (on, off) else {
        return None;
    };
    if copies.is_empty() || extra != off_extra {
        return None;
    }
    let mut seen = BTreeSet::new();
    let ok = copies.iter().all(|&p| valid_lane_pair(p, &mut seen));
    ok.then(|| (copies.clone(), *extra))
}

struct InnerParts {
    inner_cnt: Reg,
    pro: Vec<MI>,
    body: Vec<MI>,
    epi: Vec<MI>,
}

// TRLC-LINKS: REQ-TC-600
/// Splits the instructions inside `SimdOn .. SimdOff` into prologue, single inner `DO` body,
/// and epilogue. Rejects branches or nested loops inside the SIMD region.
fn parse_inner_simd(region: &[MI]) -> Option<InnerParts> {
    let do_pos = region.iter().position(|m| matches!(m, MI::Do(..)))?;
    let MI::Do(inner_cnt, inner_lbl) = region[do_pos] else {
        return None;
    };
    let end_pos = region[do_pos + 1..]
        .iter()
        .position(|m| matches!(m, MI::LoopEnd(l) if *l == inner_lbl))
        .map(|k| do_pos + 1 + k)?;
    let pro = clean_straight(&region[..do_pos])?;
    let body = clean_straight(&region[do_pos + 1..end_pos])?;
    let epi = clean_epi(&region[end_pos + 1..])?;
    if body.is_empty() {
        return None;
    }
    Some(InnerParts {
        inner_cnt,
        pro,
        body,
        epi,
    })
}

// TRLC-LINKS: REQ-TC-600
fn clean_straight(s: &[MI]) -> Option<Vec<MI>> {
    let mut out = Vec::with_capacity(s.len());
    for mi in s {
        match mi {
            MI::Loc(..) | MI::Use(_) | MI::Def(_) => {}
            MI::Do(..) | MI::LoopEnd(_) | MI::Label(_) | MI::SimdOn(..) | MI::SimdOff(_) => {
                return None;
            }
            m if m.is_branch() => return None,
            m => out.push(m.clone()),
        }
    }
    Some(out)
}

// TRLC-LINKS: REQ-TC-600
/// Epilogue allows a trailing join label right before `SimdOff` (target of short-trip loop).
fn clean_epi(s: &[MI]) -> Option<Vec<MI>> {
    let mut out = Vec::with_capacity(s.len());
    let mut saw_label = false;
    for mi in s {
        match mi {
            MI::Loc(..) | MI::Use(_) | MI::Def(_) => {}
            MI::Label(_) => saw_label = true,
            MI::Do(..) | MI::LoopEnd(_) | MI::SimdOn(..) | MI::SimdOff(_) => return None,
            m if m.is_branch() || saw_label => return None,
            m => out.push(m.clone()),
        }
    }
    Some(out)
}

struct TailParts {
    skip_lbl: Option<u32>,
    short_lbl: Option<u32>,
    i_out: Reg,
    pm_out: bool,
    i_base: Reg,
    stride: i32,
}

// TRLC-LINKS: REQ-TC-600
/// Parses everything after `SimdOff` up to `LoopEnd(outer)`: optional short-trip fallback,
/// `FromS` copies for every pair, consecutive `DM/PM(0..2k-1, i_out)` stores, and outer
/// `MODIFY(i_base, 2k)` + `MODIFY(i_out, 2k)`.
fn parse_tail(after: &[MI], pairs: &[(Reg, Reg)]) -> Option<TailParts> {
    let (idx, short_lbl) = skip_short_fallback(after)?;
    let (idx, from_s_ok) = consume_from_s(after, idx, pairs);
    if !from_s_ok {
        return None;
    }
    let (idx, skip_lbl) = skip_to_stores(after, idx)?;
    let (idx, i_out, pm_out) = match_pair_stores(after, idx, pairs)?;
    let stride = 2 * pairs.len() as i32;
    let i_base = match_outer_modifies(&after[idx..], i_out, stride)?;
    Some(TailParts {
        skip_lbl,
        short_lbl,
        i_out,
        pm_out,
        i_base,
        stride,
    })
}

// TRLC-LINKS: REQ-TC-600
/// Skips an optional `JUMP L_after; L_short: ...; JUMP L_join; L_after:` block after `SimdOff`.
fn skip_short_fallback(after: &[MI]) -> Option<(usize, Option<u32>)> {
    let mut i = skip_meta(after, 0);
    let MI::Jump(None, after_lbl, false) = after.get(i)? else {
        return Some((i, None));
    };
    i += 1;
    let MI::Label(short_lbl) = after.get(i)? else {
        return None;
    };
    let end = after[i + 1..]
        .iter()
        .position(|m| matches!(m, MI::Label(l) if *l == *after_lbl))
        .map(|k| i + 1 + k)?;
    Some((end + 1, Some(*short_lbl)))
}

// TRLC-LINKS: REQ-TC-600
fn skip_meta(s: &[MI], mut i: usize) -> usize {
    while matches!(s.get(i), Some(MI::Loc(..) | MI::Use(_) | MI::Def(_))) {
        i += 1;
    }
    i
}

// TRLC-LINKS: REQ-TC-600
fn consume_from_s(after: &[MI], mut i: usize, pairs: &[(Reg, Reg)]) -> (usize, bool) {
    let mut want: BTreeSet<(Reg, Reg)> = pairs.iter().copied().collect();
    while !want.is_empty() {
        i = skip_meta(after, i);
        let Some(MI::FromS(ay, ax)) = after.get(i) else {
            return (i, false);
        };
        if !want.remove(&(*ax, *ay)) {
            return (i, false);
        }
        i += 1;
    }
    (i, true)
}

// TRLC-LINKS: REQ-TC-600
fn is_next_label(after: &[MI], i: usize, target: u32) -> bool {
    matches!(after.get(i + 1), Some(MI::Label(l)) if *l == target)
}

// TRLC-LINKS: REQ-TC-600
fn skip_to_stores(after: &[MI], mut i: usize) -> Option<(usize, Option<u32>)> {
    let mut lbl = None;
    loop {
        i = skip_meta(after, i);
        match after.get(i) {
            Some(MI::Label(l)) => {
                lbl = Some(*l);
                i += 1;
            }
            Some(MI::Jump(None, target, false)) if is_next_label(after, i, *target) => i += 1,
            Some(MI::Jump(None, _, false)) => return None,
            _ => return Some((i, lbl)),
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn match_one_store(after: &[MI], i: usize, (slot, reg): (i32, Reg)) -> Option<(usize, Reg, bool)> {
    let k = skip_meta(after, i);
    let Some(MI::St(r, pm, Addr::Off(ptr, off))) = after.get(k) else {
        return None;
    };
    let ok = *r == reg && *off == slot && valid_out_ptr(*ptr, *pm);
    ok.then_some((k + 1, *ptr, *pm))
}

// TRLC-LINKS: REQ-TC-600
fn match_pair_stores(
    after: &[MI],
    mut i: usize,
    pairs: &[(Reg, Reg)],
) -> Option<(usize, Reg, bool)> {
    let mut out_info: Option<(Reg, bool)> = None;
    let slots = pairs
        .iter()
        .enumerate()
        .flat_map(|(p, &(ax, ay))| [(2 * p as i32, ax), (2 * p as i32 + 1, ay)]);
    for (slot, reg) in slots {
        let (next, ptr, pm) = match_one_store(after, i, (slot, reg))?;
        if *out_info.get_or_insert((ptr, pm)) != (ptr, pm) {
            return None;
        }
        i = next;
    }
    let (i_out, pm_out) = out_info?;
    Some((i, i_out, pm_out))
}

// TRLC-LINKS: REQ-TC-600
fn valid_out_ptr(ptr: Reg, pm: bool) -> bool {
    match ptr {
        Reg::I(n) if !pm => n < 8 && n != 6 && n != 7,
        Reg::I(n) if pm => (8..16).contains(&n),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-600
fn record_outer_modify(
    d: Reg,
    i_out: Reg,
    (saw_out, i_base): (&mut bool, &mut Option<Reg>),
) -> bool {
    if d == i_out {
        let fresh = !*saw_out;
        *saw_out = true;
        return fresh;
    }
    let valid_base = matches!(d, Reg::I(n) if n != 6 && n != 7) && i_base.is_none();
    if valid_base {
        *i_base = Some(d);
    }
    valid_base
}

// TRLC-LINKS: REQ-TC-600
fn step_outer_modify(
    mi: &MI,
    (i_out, stride): (Reg, i32),
    state: (&mut bool, &mut Option<Reg>),
) -> bool {
    match mi {
        MI::Loc(..) | MI::Use(_) | MI::Def(_) => true,
        MI::Modify(d, s, c) if d == s && *c == stride => record_outer_modify(*d, i_out, state),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-600
fn match_outer_modifies(rest: &[MI], i_out: Reg, stride: i32) -> Option<Reg> {
    let mut saw_out = false;
    let mut i_base = None;
    for mi in rest {
        if !step_outer_modify(mi, (i_out, stride), (&mut saw_out, &mut i_base)) {
            return None;
        }
    }
    saw_out.then_some(i_base).flatten()
}

struct PreParts {
    r_init: Reg,
    trip: InnerTrip,
    ptr_inits: Vec<(Reg, Reg, i32)>,
}

struct PreAccum<'a> {
    acc_regs: BTreeSet<Reg>,
    acc_inits: BTreeSet<Reg>,
    r_init: Option<Reg>,
    ptr_inits: Vec<(Reg, Reg, i32)>,
    rest: Vec<&'a MI>,
}

// TRLC-LINKS: REQ-TC-600
fn record_acc_init(
    (d, s): (Reg, Reg),
    (r_init, acc_inits): (&mut Option<Reg>, &mut BTreeSet<Reg>),
) -> bool {
    if *r_init.get_or_insert(s) != s {
        return false;
    }
    acc_inits.insert(d);
    true
}

// TRLC-LINKS: REQ-TC-600
fn step_pre_inst<'a>(mi: &'a MI, acc: &mut PreAccum<'a>) -> bool {
    match mi {
        MI::Label(_) | MI::Loc(..) | MI::Use(_) | MI::Def(_) => true,
        MI::Mov(None, d, s @ Reg::R(_)) if acc.acc_regs.contains(d) => {
            record_acc_init((*d, *s), (&mut acc.r_init, &mut acc.acc_inits))
        }
        MI::Mov(None, d @ Reg::I(_), s @ Reg::I(_)) => {
            acc.ptr_inits.push((*d, *s, 0));
            true
        }
        MI::Modify(d @ Reg::I(_), s @ Reg::I(_), off) => {
            acc.ptr_inits.push((*d, *s, *off));
            true
        }
        m => {
            acc.rest.push(m);
            true
        }
    }
}

// TRLC-LINKS: REQ-TC-600
/// Parses the pre-SIMD instructions inside the outer `DO` loop: accumulator inits,
/// pointer inits, and either constant or dynamic inner trip-count setup.
fn parse_pre(
    pre: &[MI],
    pairs: &[(Reg, Reg)],
    (tail, inner_cnt): (&TailParts, Reg),
) -> Option<PreParts> {
    let mut acc = PreAccum {
        acc_regs: pairs.iter().flat_map(|&(x, y)| [x, y]).collect(),
        acc_inits: BTreeSet::new(),
        r_init: None,
        ptr_inits: Vec::new(),
        rest: Vec::new(),
    };
    if !pre.iter().all(|mi| step_pre_inst(mi, &mut acc)) || acc.acc_inits != acc.acc_regs {
        return None;
    }
    let trip = parse_pre_trip(&acc.rest, tail, inner_cnt)?;
    Some(PreParts {
        r_init: acc.r_init?,
        trip,
        ptr_inits: acc.ptr_inits,
    })
}

// TRLC-LINKS: REQ-TC-600
fn parse_pre_trip(rest: &[&MI], tail: &TailParts, inner_cnt: Reg) -> Option<InnerTrip> {
    if let Some(piped) = parse_const_trip(rest, inner_cnt) {
        return (tail.short_lbl.is_none() && piped >= 2).then_some(InnerTrip::Const { piped });
    }
    parse_dynamic_trip(rest, tail, inner_cnt)
}

// TRLC-LINKS: REQ-TC-600
fn parse_const_trip(rest: &[&MI], inner_cnt: Reg) -> Option<u32> {
    let mut piped = None;
    for mi in rest {
        let MI::Li(r, Imm::Num(v)) = mi else {
            return None;
        };
        if *r == inner_cnt {
            piped = Some(*v);
        }
    }
    piped
}

// TRLC-LINKS: REQ-TC-600
fn match_dyn_skip(rest: &[&MI]) -> Option<(Option<Reg>, Reg, Reg, u32)> {
    match rest {
        [MI::Mov(None, r_k, r_k0 @ Reg::R(_)), MI::Comp(None, Comp::CompU(c1a, c1b @ Reg::R(_))), MI::Jump(Some(Cc::Ge), l_skip, false), MI::Comp(None, Comp::Op2(Op2::Sub, r_trip, sub1a, sub1b))]
            if c1a == r_k && sub1a == c1b && sub1b == r_k =>
        {
            Some((Some(*r_k0), *c1b, *r_trip, *l_skip))
        }
        [MI::Comp(None, Comp::Op1(Op1::Pass, Reg::R(_), r_bound @ Reg::R(_))), MI::Jump(Some(Cc::Eq), l_skip, false)] => {
            Some((None, *r_bound, *r_bound, *l_skip))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
fn match_dyn_short(
    rest: &[&MI],
    (r_trip, inner_cnt, short_lbl): (Reg, Reg, Option<u32>),
) -> Option<(u32, u32)> {
    let [MI::Li(r_min, Imm::Num(min_trip)), MI::Comp(None, Comp::CompU(c2a, c2b)), MI::Jump(Some(Cc::Lt), l_short, false), MI::Li(r_sub, Imm::Num(sub_val)), MI::Comp(None, Comp::Op2(Op2::Sub, d_cnt, sub2a, sub2b))] =
        rest
    else {
        return None;
    };
    let cmp_ok = *c2a == r_trip && c2b == r_min && short_lbl == Some(*l_short);
    let sub_ok = *d_cnt == inner_cnt && *sub2a == r_trip && sub2b == r_sub;
    (cmp_ok && sub_ok).then_some((*min_trip, *sub_val))
}

// TRLC-LINKS: REQ-TC-600
/// Matches the canonical `isel` + `sched::pipeline` inner-loop guard sequence (either the
/// 4-instruction `r_k = r_k0; COMPU; IF GE JUMP; Sub` form or the 2-instruction zero-start
/// `PASS r_bound; IF EQ JUMP` form) followed by the 5-instruction short-trip guard.
fn parse_dynamic_trip(rest: &[&MI], tail: &TailParts, inner_cnt: Reg) -> Option<InnerTrip> {
    let skip_len = match rest.len() {
        9 => 4,
        7 => 2,
        _ => return None,
    };
    let (r_k0, r_bound, r_trip, l_skip) = match_dyn_skip(&rest[..skip_len])?;
    let (min_trip, sub_val) =
        match_dyn_short(&rest[skip_len..], (r_trip, inner_cnt, tail.short_lbl))?;
    Some(InnerTrip::Dynamic {
        r_k0,
        r_bound,
        min_trip,
        sub_val,
        l_skip,
    })
}

struct PtrPlan {
    step_ptrs: Vec<StepPtr>,
    bcast: BroadcastPtr,
    m_rebase: Reg,
    i_p0: Reg,
}

/// Accumulator while classifying inner pointer streams.
struct PtrScan {
    step_ptrs: Vec<StepPtr>,
    bcast: Option<BroadcastPtr>,
    expected_pro: Option<u32>,
}

// TRLC-LINKS: REQ-TC-600
fn classify_bcast_ptr(mf: &MFunc, (reg, src, steps): (Reg, Reg, u32), scan: &mut PtrScan) -> bool {
    let Reg::I(b_num) = reg else { return false };
    let free = scan.bcast.is_none() && reg != src && !has_lreg(mf, b_num);
    if !free || *scan.expected_pro.get_or_insert(steps) != steps {
        return false;
    }
    scan.bcast = Some(BroadcastPtr { reg, b_num, src });
    true
}

// TRLC-LINKS: REQ-TC-600
fn is_reserved_ptr(reg: Reg, tail: &TailParts) -> bool {
    reg == tail.i_base || reg == tail.i_out || matches!(reg, Reg::I(6 | 7))
}

// TRLC-LINKS: REQ-TC-600
fn record_step_ptr(
    (reg, off, step_in): (Reg, i32, i32),
    (pro_c, epi_c): (u32, u32),
    scan: &mut PtrScan,
) -> bool {
    let ok = epi_c == 0 && *scan.expected_pro.get_or_insert(pro_c) == pro_c;
    if ok {
        scan.step_ptrs.push(StepPtr { reg, off, step_in });
    }
    ok
}

// TRLC-LINKS: REQ-TC-600
fn classify_ptr_init(
    (mf, inner, tail): (&MFunc, &InnerParts, &TailParts),
    (reg, src, off): (Reg, Reg, i32),
    scan: &mut PtrScan,
) -> bool {
    if is_reserved_ptr(reg, tail) {
        return false;
    }
    let Some((pro_c, body_c, epi_c, _, step_in)) = count_ptr_steps(inner, reg) else {
        return false;
    };
    if body_c != 1 {
        return false;
    }
    if src == tail.i_base {
        return record_step_ptr((reg, off, step_in), (pro_c, epi_c), scan);
    }
    off == 0 && step_in == 1 && classify_bcast_ptr(mf, (reg, src, pro_c + epi_c), scan)
}

// TRLC-LINKS: REQ-TC-600
/// Verifies every inner-loop pointer stream and derives circular-wrap and rebase metadata.
fn analyse_ptrs(
    mf: &MFunc,
    pre: &PreParts,
    (inner, tail): (&InnerParts, &TailParts),
) -> Option<PtrPlan> {
    let mut scan = PtrScan {
        step_ptrs: Vec::new(),
        bcast: None,
        expected_pro: None,
    };
    let all_ok = pre
        .ptr_inits
        .iter()
        .all(|&p| classify_ptr_init((mf, inner, tail), p, &mut scan));
    if !all_ok {
        return None;
    }
    let bcast = scan.bcast?;
    let pro_steps = scan.expected_pro?;
    if matches!(pre.trip, InnerTrip::Dynamic { sub_val, .. } if pro_steps != sub_val) {
        return None;
    }
    if scan.step_ptrs.is_empty() || !all_same_dag_and_step(&scan.step_ptrs) {
        return None;
    }
    let i_p0 = scan.step_ptrs.iter().find(|p| p.off == 0)?.reg;
    let m_rebase = rebase_mreg(scan.step_ptrs[0].reg)?;
    if inner_uses_or_defs(inner, m_rebase)
        || !all_inner_ptrs_accounted(inner, &scan.step_ptrs, bcast.reg)
    {
        return None;
    }
    Some(PtrPlan {
        step_ptrs: scan.step_ptrs,
        bcast,
        m_rebase,
        i_p0,
    })
}

// TRLC-LINKS: REQ-TC-600
fn has_lreg(mf: &MFunc, n: u8) -> bool {
    let sys = [Reg::Sys(Sys::L(n)), Reg::Sys(Sys::B(n))];
    mf.insts.iter().any(|mi| {
        let (d, u) = mi.defs_uses();
        d.iter().chain(&u).any(|r| sys.contains(r))
    })
}

// TRLC-LINKS: REQ-TC-600
fn all_same_dag_and_step(ptrs: &[StepPtr]) -> bool {
    let dag = |r: Reg| matches!(r, Reg::I(n) if n >= 8);
    let d0 = dag(ptrs[0].reg);
    let s0 = ptrs[0].step_in;
    ptrs.iter().all(|p| dag(p.reg) == d0 && p.step_in == s0)
}

// TRLC-LINKS: REQ-TC-600
fn rebase_mreg(ptr: Reg) -> Option<Reg> {
    match ptr {
        Reg::I(0..=7) => Some(Reg::M(4)),
        Reg::I(8..=15) => Some(Reg::M(12)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
fn const_m_step(m: Reg) -> Option<i32> {
    match m {
        Reg::M(6 | 14) => Some(1),
        Reg::M(7 | 15) => Some(-1),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
/// Counts post-modify accesses through `ptr` in `(pro, body, epi)` and verifies all use
/// the same constant ABI `M` step register (`M6/M7/M14/M15`).
fn count_ptr_steps(inner: &InnerParts, ptr: Reg) -> Option<(u32, u32, u32, Reg, i32)> {
    let mut m_step = None;
    let pro = count_steps_in(&inner.pro, ptr, &mut m_step)?;
    let body = count_steps_in(&inner.body, ptr, &mut m_step)?;
    let epi = count_steps_in(&inner.epi, ptr, &mut m_step)?;
    let m = m_step?;
    let step = const_m_step(m)?;
    Some((pro, body, epi, m, step))
}

// TRLC-LINKS: REQ-TC-600
fn count_steps_in(insts: &[MI], ptr: Reg, m_step: &mut Option<Reg>) -> Option<u32> {
    let mut count = 0;
    for mi in insts {
        count += count_steps_mi(mi, ptr, m_step)?;
    }
    Some(count)
}

// TRLC-LINKS: REQ-TC-600
fn count_steps_mi(mi: &MI, ptr: Reg, m_step: &mut Option<Reg>) -> Option<u32> {
    match mi {
        MI::Multi(parts) => {
            let mut n = 0;
            for p in parts {
                n += count_steps_mi(p, ptr, m_step)?;
            }
            Some(n)
        }
        MI::Ld(_, _, Addr::Post(i, m)) if *i == ptr => {
            if *m_step.get_or_insert(*m) != *m {
                return None;
            }
            Some(1)
        }
        m => {
            let (d, u) = m.defs_uses();
            if d.contains(&ptr) || u.contains(&ptr) {
                return None;
            }
            Some(0)
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn inner_uses_or_defs(inner: &InnerParts, reg: Reg) -> bool {
    inner
        .pro
        .iter()
        .chain(&inner.body)
        .chain(&inner.epi)
        .any(|m| {
            let (d, u) = m.defs_uses();
            d.contains(&reg) || u.contains(&reg)
        })
}

// TRLC-LINKS: REQ-TC-600
/// Ensures no other index register is touched inside the inner SIMD loop.
fn all_inner_ptrs_accounted(inner: &InnerParts, steps: &[StepPtr], bcast: Reg) -> bool {
    let known: BTreeSet<Reg> = steps
        .iter()
        .map(|s| s.reg)
        .chain(std::iter::once(bcast))
        .collect();
    inner
        .pro
        .iter()
        .chain(&inner.body)
        .chain(&inner.epi)
        .all(|m| {
            let (d, u) = m.defs_uses();
            d.iter()
                .chain(&u)
                .all(|r| !matches!(r, Reg::I(_)) || known.contains(r))
        })
}

// TRLC-LINKS: REQ-TC-600
fn collect_defs(slice: &[MI]) -> BTreeSet<Reg> {
    slice.iter().flat_map(|m| m.defs_uses().0).collect()
}

// TRLC-LINKS: REQ-TC-600
fn block_live_in(
    mf: &MFunc,
    (s, e): (usize, usize),
    (succs, live_in): (&[usize], &[BTreeSet<Reg>]),
) -> BTreeSet<Reg> {
    let mut cur = BTreeSet::new();
    for &su in succs {
        cur.extend(&live_in[su]);
    }
    for mi in mf.insts[s..e].iter().rev() {
        step_live_back(mi, &mut cur);
    }
    cur
}

// TRLC-LINKS: REQ-TC-600
fn sweep_loop_live(mf: &MFunc, cfg: &crate::regalloc::Cfg, live_in: &mut [BTreeSet<Reg>]) -> bool {
    let mut changed = false;
    for b in (0..cfg.blocks.len()).rev() {
        let cur = block_live_in(mf, cfg.blocks[b], (&cfg.succs[b], live_in));
        if cur != live_in[b] {
            live_in[b] = cur;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-600
/// Conservative backward physical-register liveness at `outer_do` and `outer_end + 1`.
fn compute_loop_live(mf: &MFunc, outer_do: usize, outer_end: usize) -> LoopLive {
    let cfg = crate::regalloc::cfg(mf);
    let mut live_in: Vec<BTreeSet<Reg>> = vec![BTreeSet::new(); cfg.blocks.len()];
    while sweep_loop_live(mf, &cfg, &mut live_in) {}
    LoopLive {
        at_do: live_at_idx(mf, (&cfg, &live_in), outer_do),
        after_end: live_at_idx(mf, (&cfg, &live_in), outer_end + 1),
    }
}

// TRLC-LINKS: REQ-TC-600
fn insert_callee_saved(cur: &mut BTreeSet<Reg>) {
    cur.insert(Reg::R(0));
    let all = (0..16u8).flat_map(|n| [Reg::R(n), Reg::I(n), Reg::M(n)]);
    cur.extend(all.filter(|&r| !crate::regalloc::caller_saved(r)));
}

// TRLC-LINKS: REQ-TC-600
fn step_live_back(mi: &MI, cur: &mut BTreeSet<Reg>) {
    match mi {
        MI::Ret | MI::Rti | MI::RestoreRet(_) | MI::JumpInd(..) => insert_callee_saved(cur),
        MI::Call(_) | MI::CallInd(_) => {
            cur.retain(|r| !crate::regalloc::caller_saved(*r));
            cur.extend([Reg::R(4), Reg::R(8), Reg::R(12)]);
        }
        _ => {
            let (d, u) = mi.defs_uses();
            for r in d {
                cur.remove(&r);
            }
            cur.extend(u);
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn live_at_idx(
    mf: &MFunc,
    (cfg, live_in): (&crate::regalloc::Cfg, &[BTreeSet<Reg>]),
    idx: usize,
) -> BTreeSet<Reg> {
    if idx >= mf.insts.len() {
        return BTreeSet::new();
    }
    let Some(b) = cfg.blocks.iter().position(|&(s, e)| idx >= s && idx < e) else {
        return BTreeSet::new();
    };
    block_live_in(mf, (idx, cfg.blocks[b].1), (&cfg.succs[b], live_in))
}

// TRLC-LINKS: REQ-TC-600
/// True when `r` is caller-saved or already saved on the stack frame by `frame::finish`.
fn reg_available(mf: &MFunc, plan: &OuterSimd, r: Reg) -> bool {
    if crate::regalloc::caller_saved(r) || plan.orig_defs.contains(&r) {
        return true;
    }
    mf.insts.iter().any(|mi| match mi {
        MI::St(sr, false, Addr::Off(Reg::I(6), _)) => *sr == r,
        MI::Multi(v) => v
            .iter()
            .any(|p| matches!(p, MI::St(sr, false, Addr::Off(Reg::I(6), _)) if *sr == r)),
        _ => false,
    })
}

// TRLC-LINKS: REQ-TC-600
fn inner_cnt_reusable(plan: &OuterSimd, live: &LoopLive, touched: &BTreeSet<Reg>) -> bool {
    let r = plan.inner_cnt;
    let dead = !live.at_do.contains(&r) && !live.after_end.contains(&r);
    dead && r != plan.outer_cnt && !touched.contains(&r)
}

// TRLC-LINKS: REQ-TC-600
/// Picks a register for the hoisted inner loop counter: reuses `plan.inner_cnt` when it
/// does not collide with `outer_cnt` or `live.at_do`, otherwise allocates a dead register
/// outside `inner_defs` and `live`.
fn resolve_inner_cnt(mf: &MFunc, plan: &OuterSimd, live: &LoopLive) -> Option<Reg> {
    let inner_touched: BTreeSet<Reg> = plan
        .pro
        .iter()
        .chain(&plan.body)
        .chain(&plan.epi)
        .flat_map(|m| {
            let (d, u) = m.defs_uses();
            d.into_iter().chain(u)
        })
        .collect();
    if inner_cnt_reusable(plan, live, &inner_touched) {
        return Some(plan.inner_cnt);
    }
    let mut forbidden = live.at_do.clone();
    forbidden.extend(&live.after_end);
    forbidden.extend(&inner_touched);
    forbidden.extend([plan.outer_cnt, plan.r_init]);
    if let InnerTrip::Dynamic { r_k0, r_bound, .. } = plan.trip {
        forbidden.extend(r_k0);
        forbidden.insert(r_bound);
    }
    [0u8, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]
        .into_iter()
        .map(Reg::R)
        .find(|&r| reg_available(mf, plan, r) && !forbidden.contains(&r))
}

// TRLC-LINKS: REQ-TC-600
/// Verifies liveness invariants and builds the hoisted fast outer loop (plus guarded
/// original fallback when `trip` is dynamic).
fn build_replacement(mf: &mut MFunc, plan: &OuterSimd, live: &LoopLive) -> Option<Vec<MI>> {
    let inner_cnt = resolve_inner_cnt(mf, plan, live)?;
    let plan = OuterSimd {
        inner_cnt,
        ..plan.clone()
    };
    if !liveness_ok(&plan, live) {
        return None;
    }
    let scratch = pick_scratch(mf, &plan, live)?;
    let mut out = Vec::new();
    let slow_done = emit_trip_setup(mf, (&plan, scratch), &mut out);
    emit_ptr_and_simd_setup(&plan, &mut out);
    emit_fast_outer_loop(mf, &plan, &mut out);
    emit_post_outer(&plan, live, &mut out);
    if let Some((slow_lbl, done_lbl)) = slow_done {
        out.push(MI::Jump(None, done_lbl, false));
        out.push(MI::Label(slow_lbl));
        mf.guards.push((slow_lbl, 2));
        out.extend(mf.insts[plan.outer_do..=plan.outer_end].iter().cloned());
        out.push(MI::Label(done_lbl));
    }
    Some(out)
}

// TRLC-LINKS: REQ-TC-600
fn entry_regs_clean(plan: &OuterSimd, live: &LoopLive) -> bool {
    let fixed = [plan.inner_cnt, plan.m_rebase, plan.bcast.reg];
    let fixed_ok = fixed.iter().all(|r| !live.at_do.contains(r));
    let step_ok = plan.step_ptrs.iter().all(|p| !live.at_do.contains(&p.reg));
    let cnt_ok =
        plan.inner_cnt != plan.outer_cnt && plan.pairs.iter().all(|&(ax, _)| ax != plan.outer_cnt);
    fixed_ok && step_ok && cnt_ok
}

// TRLC-LINKS: REQ-TC-600
fn fast_written_regs(plan: &OuterSimd, mut writes: BTreeSet<Reg>) -> BTreeSet<Reg> {
    writes.extend([plan.inner_cnt, plan.m_rebase, plan.bcast.reg]);
    writes.extend(plan.step_ptrs.iter().map(|p| p.reg));
    writes.extend(plan.pairs.iter().flat_map(|&(ax, ay)| [ax, ay]));
    writes
}

// TRLC-LINKS: REQ-TC-600
fn liveness_ok(plan: &OuterSimd, live: &LoopLive) -> bool {
    let inner_defs: BTreeSet<Reg> = plan
        .pro
        .iter()
        .chain(&plan.body)
        .chain(&plan.epi)
        .flat_map(|m| m.defs_uses().0)
        .collect();
    if inner_defs.contains(&plan.inner_cnt) || inner_defs.contains(&plan.r_init) {
        return false;
    }
    if !entry_regs_clean(plan, live) {
        return false;
    }
    if live.after_end.contains(&plan.m_rebase) || live.after_end.contains(&plan.bcast.reg) {
        return false;
    }
    let fast_writes = fast_written_regs(plan, inner_defs);
    let preserved = |r: &Reg| *r == plan.i_base || *r == plan.i_out;
    !fast_writes
        .iter()
        .any(|r| !preserved(r) && live.after_end.contains(r))
}

// TRLC-LINKS: REQ-TC-600
/// Picks 2 dead R registers (`r_taps`, `r_tmp`) that are caller-saved or already saved by
/// the function.
fn pick_scratch(mf: &MFunc, plan: &OuterSimd, live: &LoopLive) -> Option<(Reg, Reg)> {
    let mut forbidden = live.at_do.clone();
    forbidden.extend(&live.after_end);
    forbidden.extend([plan.outer_cnt, plan.inner_cnt, plan.r_init]);
    if let InnerTrip::Dynamic { r_k0, r_bound, .. } = plan.trip {
        forbidden.extend(r_k0);
        forbidden.insert(r_bound);
    }
    let mut free = (0..16u8)
        .map(Reg::R)
        .filter(|&r| reg_available(mf, plan, r) && !forbidden.contains(&r));
    Some((free.next()?, free.next()?))
}

// TRLC-LINKS: REQ-TC-600
/// Number of inner-loop taps peeled after the inner `DO` loop: 1 on 2146x (for the final
/// pointer-rebasing tap), and enough on SHARC+ so the inner loop ends at least 11
/// instructions before the outer loop end, letting `sharc-as` mark the outer loop
/// F1-active (0 exit flush cycles instead of 11, PRM 4-37).
fn peel_count(plan: &OuterSimd) -> u32 {
    let plus = crate::target::cpu().core() == sharc_isa::target::Core::SharcPlus;
    if !plus || plan.body.is_empty() {
        return 1;
    }
    let after_taps = plan.epi.len() + plan.pairs.len().saturating_sub(1);
    let need = 12usize.saturating_sub(after_taps);
    let blen = plan.body.len();
    let mut peel = need.div_ceil(blen).max(1) as u32;
    peel = peel.min(6);
    if let InnerTrip::Const { piped } = plan.trip {
        if peel >= piped {
            peel = 1;
        }
    }
    peel
}

// TRLC-LINKS: REQ-TC-600
/// Whether `mi` contains any computation instruction.
fn has_comp(mi: &MI) -> bool {
    match mi {
        MI::Comp(..) => true,
        MI::Multi(v) => v.iter().any(has_comp),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-600
/// Whether the last pair's accumulator reset (`ax = PASS r_init`) can move to the top of
/// the outer loop and pack into `pro[0]`'s empty compute slot.
fn pack_last_in_pro0(plan: &OuterSimd) -> bool {
    let Some(&(ax_last, _)) = plan.pairs.last() else {
        return false;
    };
    let Some(first) = plan.pro.first() else {
        return false;
    };
    if has_comp(first) {
        return false;
    }
    let (d, u) = first.defs_uses();
    !d.contains(&ax_last) && !u.contains(&ax_last) && !d.contains(&plan.r_init)
}

// TRLC-LINKS: REQ-TC-600
fn step_zero_reg(mi: &MI, r: Reg, z: bool) -> bool {
    if !mi.defs_uses().0.contains(&r) {
        return z;
    }
    matches!(mi, MI::Li(d, Imm::Num(0)) if *d == r)
}

// TRLC-LINKS: REQ-TC-600
fn transfer_zero_block(mf: &MFunc, (s, e): (usize, usize), (r, z0): (Reg, bool)) -> bool {
    mf.insts[s..e]
        .iter()
        .fold(z0, |z, mi| step_zero_reg(mi, r, z))
}

// TRLC-LINKS: REQ-TC-600
fn propagate_zero_succs(succs: &[usize], z: bool, zero_in: &mut [Option<bool>]) -> bool {
    let mut changed = false;
    for &succ in succs {
        let merged = Some(zero_in[succ].map_or(z, |prev| prev && z));
        if merged != zero_in[succ] {
            zero_in[succ] = merged;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-600
/// True if `r` is provably constant `0` at instruction `at` on every CFG path.
fn is_zero_at(mf: &MFunc, at: usize, r: Reg) -> bool {
    let cfg = crate::regalloc::cfg(mf);
    let mut zero_in: Vec<Option<bool>> = vec![None; cfg.blocks.len()];
    zero_in[0] = Some(false);
    let mut changed = true;
    while changed {
        changed = false;
        for b in 0..cfg.blocks.len() {
            let Some(z0) = zero_in[b] else { continue };
            let z = transfer_zero_block(mf, cfg.blocks[b], (r, z0));
            changed |= propagate_zero_succs(&cfg.succs[b], z, &mut zero_in);
        }
    }
    let Some(b) = cfg.blocks.iter().position(|&(s, e)| at >= s && at < e) else {
        return false;
    };
    zero_in[b].is_some_and(|z0| transfer_zero_block(mf, (cfg.blocks[b].0, at), (r, z0)))
}

// TRLC-LINKS: REQ-TC-600
fn emit_dynamic_trip_setup(
    mf: &mut MFunc,
    (plan, r_taps, r_tmp): (&OuterSimd, Reg, Reg),
    (step_in, peel, out): (i32, u32, &mut Vec<MI>),
) -> (u32, u32) {
    let InnerTrip::Dynamic {
        r_k0,
        r_bound,
        min_trip,
        sub_val,
        ..
    } = plan.trip
    else {
        unreachable!();
    };
    let slow_lbl = mf.new_label();
    let done_lbl = mf.new_label();
    let min_fast = (sub_val + peel + 1).max(min_trip);
    let r_taps = match r_k0 {
        Some(k0) if !is_zero_at(mf, plan.outer_do, k0) => {
            out.push(MI::Comp(None, Comp::CompU(k0, r_bound)));
            out.push(MI::Jump(Some(Cc::Ge), slow_lbl, false));
            out.push(MI::Comp(None, Comp::Op2(Op2::Sub, r_taps, r_bound, k0)));
            r_taps
        }
        _ => r_bound,
    };
    out.push(MI::Li(r_tmp, Imm::Num(min_fast)));
    out.push(MI::Comp(None, Comp::CompU(r_taps, r_tmp)));
    out.push(MI::Jump(Some(Cc::Lt), slow_lbl, false));
    out.push(MI::Li(r_tmp, Imm::Num(sub_val + peel)));
    out.push(MI::Comp(
        None,
        Comp::Op2(Op2::Sub, plan.inner_cnt, r_taps, r_tmp),
    ));
    emit_dynamic_rebase(plan, (r_taps, r_tmp, step_in), out);
    out.push(MI::Mov(
        None,
        Reg::Sys(Sys::B(plan.bcast.b_num)),
        plan.bcast.src,
    ));
    out.push(MI::Mov(None, Reg::Sys(Sys::L(plan.bcast.b_num)), r_taps));
    (slow_lbl, done_lbl)
}

// TRLC-LINKS: REQ-TC-600
/// Emits the invariant guard (for dynamic taps), `inner_cnt`, `m_rebase`, and circular
/// `B/L` setup for `bcast`. Returns `Some((slow_lbl, done_lbl))` when guarded.
fn emit_trip_setup(
    mf: &mut MFunc,
    (plan, (r_taps, r_tmp)): (&OuterSimd, (Reg, Reg)),
    out: &mut Vec<MI>,
) -> Option<(u32, u32)> {
    let step_in = plan.step_ptrs[0].step_in;
    let peel = peel_count(plan);
    match plan.trip {
        InnerTrip::Const { piped } => {
            let taps_const = piped + count_bcast_pro_epi(plan);
            let rebase = plan.stride - (taps_const as i32 - 1) * step_in;
            out.push(MI::Li(plan.inner_cnt, Imm::Num(piped - peel)));
            out.push(MI::Li(plan.m_rebase, Imm::Num(rebase as u32)));
            out.push(MI::Mov(
                None,
                Reg::Sys(Sys::B(plan.bcast.b_num)),
                plan.bcast.src,
            ));
            out.push(MI::Li(
                Reg::Sys(Sys::L(plan.bcast.b_num)),
                Imm::Num(taps_const),
            ));
            None
        }
        InnerTrip::Dynamic { .. } => Some(emit_dynamic_trip_setup(
            mf,
            (plan, r_taps, r_tmp),
            (step_in, peel, out),
        )),
    }
}

// TRLC-LINKS: REQ-TC-600
fn count_bcast_pro_epi(plan: &OuterSimd) -> u32 {
    let mut m = None;
    let p = count_steps_in(&plan.pro, plan.bcast.reg, &mut m).unwrap_or(0);
    let e = count_steps_in(&plan.epi, plan.bcast.reg, &mut m).unwrap_or(0);
    p + e
}

// TRLC-LINKS: REQ-TC-600
fn emit_dynamic_rebase(
    plan: &OuterSimd,
    (r_taps, r_tmp, step_in): (Reg, Reg, i32),
    out: &mut Vec<MI>,
) {
    if step_in == -1 {
        out.push(MI::Li(r_tmp, Imm::Num((plan.stride - 1) as u32)));
        out.push(MI::Comp(None, Comp::Op2(Op2::Add, r_tmp, r_taps, r_tmp)));
    } else {
        out.push(MI::Li(r_tmp, Imm::Num((plan.stride + 1) as u32)));
        out.push(MI::Comp(None, Comp::Op2(Op2::Sub, r_tmp, r_tmp, r_taps)));
    }
    out.push(MI::Mov(None, plan.m_rebase, r_tmp));
}

// TRLC-LINKS: REQ-TC-600
fn emit_ptr_and_simd_setup(plan: &OuterSimd, out: &mut Vec<MI>) {
    for p in &plan.step_ptrs {
        if p.off == 0 {
            out.push(MI::Mov(None, p.reg, plan.i_base));
        } else {
            out.push(MI::Modify(p.reg, plan.i_base, p.off));
        }
    }
    let skip_last = pack_last_in_pro0(plan);
    let init_len = plan.pairs.len() - usize::from(skip_last);
    let mut simd_copies = Vec::with_capacity(init_len + 1);
    for &(ax, _) in &plan.pairs[..init_len] {
        out.push(MI::Mov(None, ax, plan.r_init));
        simd_copies.push((ax, plan.r_init));
    }
    simd_copies.push((plan.r_init, plan.r_init));
    out.push(MI::SimdOn(simd_copies, plan.extra_mode));
}

// TRLC-LINKS: REQ-TC-600
fn emit_fast_outer_loop(mf: &mut MFunc, plan: &OuterSimd, out: &mut Vec<MI>) {
    let fast_outer = mf.new_label();
    let fast_inner = mf.new_label();
    let peel = peel_count(plan);
    let pack_last = pack_last_in_pro0(plan);
    out.push(MI::Do(plan.outer_cnt, fast_outer));
    if pack_last {
        let ax_last = plan.pairs.last().unwrap().0;
        out.push(MI::Comp(None, Comp::Op1(Op1::Pass, ax_last, plan.r_init)));
    }
    out.extend(plan.pro.iter().cloned());
    out.push(MI::Do(plan.inner_cnt, fast_inner));
    out.extend(plan.body.iter().cloned());
    out.push(MI::LoopEnd(fast_inner));
    for _ in 1..peel {
        out.extend(plan.body.iter().cloned());
    }
    for mi in &plan.body {
        out.push(rewrite_peeled_tap(mi, &plan.step_ptrs, plan.m_rebase));
    }
    out.extend(plan.epi.iter().cloned());
    for (idx, &(ax, _)) in plan.pairs.iter().enumerate() {
        out.push(MI::St(ax, plan.pm_out, Addr::PostImm(plan.i_out, 2)));
        let is_last = idx + 1 == plan.pairs.len();
        if !(pack_last && is_last) {
            out.push(MI::Comp(None, Comp::Op1(Op1::Pass, ax, plan.r_init)));
        }
    }
    out.push(MI::LoopEnd(fast_outer));
}

// TRLC-LINKS: REQ-TC-600
fn rewrite_peeled_tap(mi: &MI, step_ptrs: &[StepPtr], m_rebase: Reg) -> MI {
    match mi {
        MI::Multi(parts) => MI::Multi(
            parts
                .iter()
                .map(|p| rewrite_peeled_tap(p, step_ptrs, m_rebase))
                .collect(),
        ),
        MI::Ld(r, pm, Addr::Post(i, _)) if step_ptrs.iter().any(|p| p.reg == *i) => {
            MI::Ld(*r, *pm, Addr::Post(*i, m_rebase))
        }
        other => other.clone(),
    }
}

// TRLC-LINKS: REQ-TC-600
fn emit_post_outer(plan: &OuterSimd, live: &LoopLive, out: &mut Vec<MI>) {
    out.push(MI::SimdOff(plan.extra_mode));
    out.push(MI::Li(Reg::Sys(Sys::L(plan.bcast.b_num)), Imm::Num(0)));
    if live.after_end.contains(&plan.i_base) {
        out.push(MI::Mov(None, plan.i_base, plan.i_p0));
    }
}

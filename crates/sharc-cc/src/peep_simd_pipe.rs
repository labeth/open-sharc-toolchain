// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Software-pipelined 129-cycle rotated outer SIMD loop for SHARC+ 4-way FIR kernels
//! (REQ-TC-600). Overlaps group `g`'s epilogue and PM-bus SIMD pair stores with group
//! `g + 1`'s first three taps so every MAC cycle stays saturated (`2*taps + 1` cycles per
//! 4 outputs, F1-active with zero E2 exit flush).

use super::{
    count_bcast_pro_epi, emit_post_outer, reg_available, rewrite_peeled_tap, InnerTrip, LoopLive,
    OuterSimd,
};
use crate::mir::{Addr, Cc, Comp, Imm, MFunc, Op1, Op2, Reg, Sys, MI};
use std::collections::BTreeSet;

/// Decoded 4-way SHARC+ inner MAC loop matching the 2-instruction body shape.
struct Mac4Shape {
    ax0: Reg,
    ax1: Reg,
    r_zero_alu: Reg,
    xor_zero_in_pro0: bool,
    saved_alu: Option<(Reg, Reg)>,
    i_out_pm: Reg,
    r_outer_m1: Reg,
    outer_in_place: bool,
    r_taps: Reg,
    r_tmp: Reg,
    pro6: Vec<MI>,
    ov_epi2: MI,
    ov_st0: MI,
    ov_add1: MI,
    ov_st1: MI,
}

/// Shared context passed to rotated-loop helpers.
struct PipeCtx<'a> {
    plan: &'a OuterSimd,
    sh: &'a Mac4Shape,
    live: &'a LoopLive,
}

const PEEL: u32 = 3;

// TRLC-LINKS: REQ-TC-600
/// Tries to emit the rotated software-pipelined outer SIMD loop for SHARC+ 4-way MAC
/// nests. Returns `None` if the loop shape or register availability does not qualify.
pub(super) fn try_build_pipelined(
    mf: &mut MFunc,
    plan: &OuterSimd,
    live: &LoopLive,
) -> Option<Vec<MI>> {
    if crate::target::cpu().core() != sharc_isa::target::Core::SharcPlus {
        return None;
    }
    let sh = match_mac4(mf, plan, live)?;
    let mut out = Vec::new();
    let slow_lbl = mf.new_label();
    let done_lbl = mf.new_label();
    let ctx = PipeCtx {
        plan,
        sh: &sh,
        live,
    };
    emit_pipe_guard_and_setup(mf, &ctx, (slow_lbl, &mut out));
    emit_pipe_loop(mf, (plan, &sh), &mut out);
    emit_pipe_epilogue(&ctx, &mut out);
    out.push(MI::Jump(None, done_lbl, false));
    out.push(MI::Label(slow_lbl));
    mf.guards.push((slow_lbl, 2));
    out.extend(mf.insts[plan.outer_do..=plan.outer_end].iter().cloned());
    out.push(MI::Label(done_lbl));
    Some(out)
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
pub(super) fn is_zero_at(mf: &MFunc, at: usize, r: Reg) -> bool {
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
fn mac4_shape_ok(plan: &OuterSimd) -> bool {
    let counts = plan.pairs.len() == 2 && !plan.pm_out && plan.pro.len() == 4;
    let body_epi = plan.body.len() == 2 && plan.epi.len() == 3;
    let trip_ok = match plan.trip {
        InnerTrip::Const { piped } => piped > PEEL + 2,
        InnerTrip::Dynamic { .. } => true,
    };
    counts && body_epi && trip_ok
}

// TRLC-LINKS: REQ-TC-600
fn mac4_body_ok(plan: &OuterSimd, (ax0, ax1): (Reg, Reg)) -> bool {
    if !is_alu_grp(ax0) || !is_alu_grp(ax1) {
        return false;
    }
    let Some((_, has_pm0)) = check_body_slot(&plan.body[0], ax1) else {
        return false;
    };
    let Some((_, has_pm1)) = check_body_slot(&plan.body[1], ax0) else {
        return false;
    };
    has_pm0 && !has_pm1
}

// TRLC-LINKS: REQ-TC-600
fn build_overlaps(
    mf: &MFunc,
    plan: &OuterSimd,
    (ax0, ax1, r_zero, r_hold, i_out_pm): (Reg, Reg, Reg, Reg, Reg),
) -> Option<(MI, MI, MI, MI)> {
    let ov_epi2 = rewrite_fadd(&plan.body[0], (ax1, r_hold, ax1))?;
    let ov_add1 = rewrite_fadd(&plan.body[0], (ax1, ax1, r_zero))?;
    let ov_st0_base = rewrite_fadd(&plan.body[1], (ax0, ax0, r_zero))?;
    let ov_st0 = prepend_pm_store(mf, &ov_st0_base, (ax0, i_out_pm))?;
    let ov_st1 = prepend_pm_store(mf, &plan.body[1], (r_hold, i_out_pm))?;
    (bundle_valid(mf, &ov_epi2) && bundle_valid(mf, &ov_add1))
        .then_some((ov_epi2, ov_st0, ov_add1, ov_st1))
}

// TRLC-LINKS: REQ-TC-600
fn match_mac4(mf: &MFunc, plan: &OuterSimd, live: &LoopLive) -> Option<Mac4Shape> {
    if !mac4_shape_ok(plan) {
        return None;
    }
    let (ax0, ax1) = (plan.pairs[0].0, plan.pairs[1].0);
    if !mac4_body_ok(plan, (ax0, ax1)) || !m12_free(plan, live) {
        return None;
    }
    let (r_zero_alu, r_hold, need_save) = pick_alu_regs(mf, (plan, live), (ax0, ax1))?;
    let i_out_pm = pick_pm_out_reg(plan, live)?;
    let (r_outer_m1, outer_in_place, r_taps, r_tmp) =
        pick_pipe_scratch(mf, (plan, live), (r_zero_alu, r_hold))?;
    let saved_alu = match need_save {
        Some(alu) => Some((
            alu,
            pick_save_reg(mf, (plan, live), (r_zero_alu, r_hold, r_outer_m1, i_out_pm))?,
        )),
        None => None,
    };
    let (pro6, xor_zero_in_pro0) = build_pro6(mf, plan, (ax0, ax1, r_zero_alu))?;
    let (ov_epi2, ov_st0, ov_add1, ov_st1) =
        build_overlaps(mf, plan, (ax0, ax1, r_zero_alu, r_hold, i_out_pm))?;
    Some(Mac4Shape {
        ax0,
        ax1,
        r_zero_alu,
        xor_zero_in_pro0,
        saved_alu,
        i_out_pm,
        r_outer_m1,
        outer_in_place,
        r_taps,
        r_tmp,
        pro6,
        ov_epi2,
        ov_st0,
        ov_add1,
        ov_st1,
    })
}

// TRLC-LINKS: REQ-TC-600
fn is_alu_grp(r: Reg) -> bool {
    matches!(r, Reg::R(8..=11))
}

// TRLC-LINKS: REQ-TC-600
fn fadd_other(p: &MI, acc: Reg) -> Option<Reg> {
    let MI::Comp(None, Comp::Op2(Op2::FAdd, d, a, b)) = p else {
        return None;
    };
    if *d != acc {
        return None;
    }
    if *a == acc {
        Some(*b)
    } else if *b == acc {
        Some(*a)
    } else {
        None
    }
}

// TRLC-LINKS: REQ-TC-600
/// Checks that `mi` is a `Multi` containing `FAdd(acc, acc, p)` and `FMul`, and reports
/// `(p, has_pm_access)`.
fn check_body_slot(mi: &MI, acc: Reg) -> Option<(Reg, bool)> {
    let MI::Multi(parts) = mi else {
        return None;
    };
    let prod = parts.iter().find_map(|p| fadd_other(p, acc))?;
    let has_mul = parts
        .iter()
        .any(|p| matches!(p, MI::Comp(None, Comp::Op2(Op2::FMul, ..))));
    let has_pm = parts
        .iter()
        .any(|p| matches!(p, MI::Ld(_, true, _) | MI::St(_, true, _)));
    has_mul.then_some((prod, has_pm))
}

// TRLC-LINKS: REQ-TC-600
fn setup_read_regs(plan: &OuterSimd, (ax0, ax1): (Reg, Reg)) -> BTreeSet<Reg> {
    let mut s = BTreeSet::from([ax0, ax1, plan.outer_cnt, plan.inner_cnt, plan.r_init]);
    if let InnerTrip::Dynamic { r_k0, r_bound, .. } = plan.trip {
        s.extend(r_k0);
        s.insert(r_bound);
    }
    s
}

// TRLC-LINKS: REQ-TC-600
/// Picks `(r_zero_alu, r_hold, opt_live_alu)` in `R8..=11`; allows at most one live-through
/// register that will be saved/restored outside the outer loop.
fn pick_alu_regs(
    mf: &MFunc,
    (plan, live): (&OuterSimd, &LoopLive),
    accs: (Reg, Reg),
) -> Option<(Reg, Reg, Option<Reg>)> {
    let inner_touched = inner_regs(plan);
    let blocked = setup_read_regs(plan, accs);
    let cands: Vec<Reg> = (8..=11u8)
        .map(Reg::R)
        .filter(|r| {
            reg_available(mf, plan, *r) && !blocked.contains(r) && !inner_touched.contains(r)
        })
        .collect();
    let (free, live_through): (Vec<Reg>, Vec<Reg>) = cands
        .into_iter()
        .partition(|r| !live.at_do.contains(r) && !live.after_end.contains(r));
    if free.len() >= 2 {
        Some((free[0], free[1], None))
    } else if free.len() == 1 && !live_through.is_empty() {
        let alu = live_through[0];
        Some((free[0], alu, live.after_end.contains(&alu).then_some(alu)))
    } else {
        None
    }
}

// TRLC-LINKS: REQ-TC-600
/// Picks a register free after the slow-path guards to preserve one live-through ALU register
/// across the rotated outer loop (prefers `R` registers, falls back to caller-saved 32-bit
/// `I` registers such as `I12`/`I13`/`I4`).
fn pick_save_reg(
    mf: &MFunc,
    (plan, live): (&OuterSimd, &LoopLive),
    used: (Reg, Reg, Reg, Reg),
) -> Option<Reg> {
    let (r_zero, r_hold, r_outer_m1, i_out_pm) = used;
    let mut forbidden = live.after_end.clone();
    forbidden.extend(inner_regs(plan));
    forbidden.extend([
        plan.inner_cnt,
        plan.r_init,
        r_zero,
        r_hold,
        r_outer_m1,
        i_out_pm,
        plan.i_out,
        plan.i_base,
        plan.bcast.reg,
        plan.bcast.src,
    ]);
    forbidden.extend(plan.step_ptrs.iter().map(|p| p.reg));
    let avail = |r: Reg| reg_available(mf, plan, r) && !forbidden.contains(&r);
    (0..16u8).map(Reg::R).find(|&r| avail(r)).or_else(|| {
        [Reg::I(12), Reg::I(13), Reg::I(4)]
            .into_iter()
            .find(|&r| avail(r))
    })
}

// TRLC-LINKS: REQ-TC-600
fn reg_free_for_pm_out(
    plan: &OuterSimd,
    live: &LoopLive,
    (r, touched): (Reg, &BTreeSet<Reg>),
) -> bool {
    let not_bcast = r != plan.bcast.reg && r != plan.bcast.src;
    let not_live = !live.at_do.contains(&r) && !live.after_end.contains(&r);
    not_bcast && not_live && !touched.contains(&r)
}

// TRLC-LINKS: REQ-TC-600
fn pick_pm_out_reg(plan: &OuterSimd, live: &LoopLive) -> Option<Reg> {
    let touched = inner_regs(plan);
    [Reg::I(13), Reg::I(12)]
        .into_iter()
        .find(|&r| reg_free_for_pm_out(plan, live, (r, &touched)))
}

// TRLC-LINKS: REQ-TC-600
fn m12_free(plan: &OuterSimd, live: &LoopLive) -> bool {
    let m = Reg::M(12);
    !inner_regs(plan).contains(&m) && !live.at_do.contains(&m) && !live.after_end.contains(&m)
}

// TRLC-LINKS: REQ-TC-600
fn inner_regs(plan: &OuterSimd) -> BTreeSet<Reg> {
    plan.pro
        .iter()
        .chain(&plan.body)
        .chain(&plan.epi)
        .flat_map(|m| {
            let (d, u) = m.defs_uses();
            d.into_iter().chain(u)
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-600
fn scratch_forbidden(
    plan: &OuterSimd,
    live: &LoopLive,
    (r_zero, r_hold): (Reg, Reg),
) -> BTreeSet<Reg> {
    let mut f = live.at_do.clone();
    f.extend(&live.after_end);
    f.extend([plan.outer_cnt, plan.inner_cnt, plan.r_init, r_zero, r_hold]);
    if let InnerTrip::Dynamic { r_k0, r_bound, .. } = plan.trip {
        f.extend(r_k0);
        f.insert(r_bound);
    }
    f
}

// TRLC-LINKS: REQ-TC-600
fn pick_outer_m1(
    mf: &MFunc,
    (plan, live): (&OuterSimd, &LoopLive),
    (forbidden, touched): (&mut BTreeSet<Reg>, &BTreeSet<Reg>),
) -> Option<(Reg, bool)> {
    let cand = (0..16u8)
        .map(Reg::R)
        .find(|r| reg_available(mf, plan, *r) && !forbidden.contains(r) && !touched.contains(r));
    if let Some(r) = cand {
        forbidden.insert(r);
        return Some((r, false));
    }
    let in_place = !live.after_end.contains(&plan.outer_cnt) && !touched.contains(&plan.outer_cnt);
    in_place.then_some((plan.outer_cnt, true))
}

// TRLC-LINKS: REQ-TC-600
fn pick_pipe_scratch(
    mf: &MFunc,
    (plan, live): (&OuterSimd, &LoopLive),
    alu: (Reg, Reg),
) -> Option<(Reg, bool, Reg, Reg)> {
    let mut forbidden = scratch_forbidden(plan, live, alu);
    let touched = inner_regs(plan);
    let (r_outer_m1, in_place) = pick_outer_m1(mf, (plan, live), (&mut forbidden, &touched))?;
    let mut rest = (0..16u8)
        .map(Reg::R)
        .filter(|&r| reg_available(mf, plan, r) && !forbidden.contains(&r));
    Some((r_outer_m1, in_place, rest.next()?, rest.next()?))
}

// TRLC-LINKS: REQ-TC-600
fn pack_xor_in_pro0(mf: &MFunc, pro0: &MI, r_zero: Reg) -> (MI, bool) {
    let mut parts = vec![MI::Comp(None, Comp::Op2(Op2::Xor, r_zero, r_zero, r_zero))];
    match pro0 {
        MI::Multi(v) => parts.extend(v.iter().cloned()),
        m => parts.push(m.clone()),
    }
    match crate::bundle::realize(mf, &parts) {
        Some(packed) => (MI::Multi(packed), true),
        None => (pro0.clone(), false),
    }
}

// TRLC-LINKS: REQ-TC-600
/// Builds the 6-instruction group-0 prologue (`pro[0..3]`, `pro[3]` with `ax0 = r_zero + p0`,
/// `body[0]` with `ax1 = r_zero + p1`, `body[1]`). When `r_init` is provably `0`, packs
/// `r_zero = r_zero XOR r_zero` into `pro[0]`'s empty compute slot to zero both SIMD lanes.
fn build_pro6(
    mf: &MFunc,
    plan: &OuterSimd,
    (ax0, ax1, r_zero): (Reg, Reg, Reg),
) -> Option<(Vec<MI>, bool)> {
    let p3 = rewrite_fadd(&plan.pro[3], (ax0, ax0, r_zero))?;
    let p4 = rewrite_fadd(&plan.body[0], (ax1, ax1, r_zero))?;
    if !bundle_valid(mf, &p3) || !bundle_valid(mf, &p4) {
        return None;
    }
    let (p0, xor_in_pro0) = if is_zero_at(mf, plan.outer_do, plan.r_init) {
        pack_xor_in_pro0(mf, &plan.pro[0], r_zero)
    } else {
        (plan.pro[0].clone(), false)
    };
    let seq = vec![
        p0,
        plan.pro[1].clone(),
        plan.pro[2].clone(),
        p3,
        p4,
        plan.body[1].clone(),
    ];
    Some((seq, xor_in_pro0))
}

// TRLC-LINKS: REQ-TC-600
fn rewrite_fadd_part(p: &MI, (old_acc, new_dst, new_src): (Reg, Reg, Reg)) -> Option<MI> {
    let other = fadd_other(p, old_acc)?;
    Some(MI::Comp(
        None,
        Comp::Op2(Op2::FAdd, new_dst, new_src, other),
    ))
}

// TRLC-LINKS: REQ-TC-600
/// Rewrites `FAdd(old_acc, old_acc, p)` inside `mi` to `FAdd(new_dst, new_src, p)`.
fn rewrite_fadd(mi: &MI, regs: (Reg, Reg, Reg)) -> Option<MI> {
    let MI::Multi(parts) = mi else {
        return None;
    };
    let mut found = false;
    let mut out = Vec::with_capacity(parts.len());
    for p in parts {
        if let Some(rewritten) = rewrite_fadd_part(p, regs) {
            out.push(rewritten);
            found = true;
        } else {
            out.push(p.clone());
        }
    }
    found.then_some(MI::Multi(out))
}

// TRLC-LINKS: REQ-TC-600
/// Prepends `PM(i_out_pm, M12) = val` to `mi` (sequential order: store reads old `val`
/// before any compute writes it) and verifies bundle encodability.
fn prepend_pm_store(mf: &MFunc, mi: &MI, (val, i_out_pm): (Reg, Reg)) -> Option<MI> {
    let MI::Multi(parts) = mi else {
        return None;
    };
    let mut next = Vec::with_capacity(parts.len() + 1);
    next.push(MI::St(val, true, Addr::Post(i_out_pm, Reg::M(12))));
    next.extend(parts.iter().cloned());
    crate::bundle::realize(mf, &next).map(MI::Multi)
}

// TRLC-LINKS: REQ-TC-600
fn bundle_valid(mf: &MFunc, mi: &MI) -> bool {
    match mi {
        MI::Multi(parts) => crate::bundle::realize(mf, parts).is_some(),
        _ => true,
    }
}

// TRLC-LINKS: REQ-TC-600
/// Emits `[a, b]` packed into a single `MI::Multi` when `bundle::realize` accepts them,
/// otherwise emits them sequentially.
fn push_packed(mf: &MFunc, (a, b): (MI, MI), out: &mut Vec<MI>) {
    if let Some(packed) = crate::bundle::realize(mf, &[a.clone(), b.clone()]) {
        out.push(MI::Multi(packed));
    } else {
        out.push(a);
        out.push(b);
    }
}

// TRLC-LINKS: REQ-TC-600
/// Emits the outer_cnt >= 2 guard, optionally packing `save = alu` into the decrement.
/// Returns `true` if `saved_alu` was already saved.
fn emit_outer_guard(mf: &MFunc, ctx: &PipeCtx<'_>, (slow_lbl, out): (u32, &mut Vec<MI>)) -> bool {
    let guard_dst = if ctx.sh.outer_in_place {
        ctx.sh.r_tmp
    } else {
        ctx.sh.r_outer_m1
    };
    let dec = MI::Comp(None, Comp::Op1(Op1::Dec, guard_dst, ctx.plan.outer_cnt));
    let can_pack = ctx
        .sh
        .saved_alu
        .filter(|&(_, save)| !ctx.live.at_do.contains(&save) && save != guard_dst);
    let saved = if let Some((alu, save)) = can_pack {
        push_packed(mf, (dec, MI::Mov(None, save, alu)), out);
        true
    } else {
        out.push(dec);
        false
    };
    out.push(MI::Jump(Some(Cc::Eq), slow_lbl, false));
    saved
}

// TRLC-LINKS: REQ-TC-600
fn emit_const_trip(ctx: &PipeCtx<'_>, (piped, step_in): (u32, i32), out: &mut Vec<MI>) {
    let taps_const = piped + count_bcast_pro_epi(ctx.plan);
    let rebase = ctx.plan.stride - (taps_const as i32 - 1) * step_in;
    out.push(MI::Li(ctx.plan.inner_cnt, Imm::Num(piped - PEEL - 2)));
    out.push(MI::Li(ctx.plan.m_rebase, Imm::Num(rebase as u32)));
    out.push(MI::Mov(
        None,
        Reg::Sys(Sys::B(ctx.plan.bcast.b_num)),
        ctx.plan.bcast.src,
    ));
    out.push(MI::Li(
        Reg::Sys(Sys::L(ctx.plan.bcast.b_num)),
        Imm::Num(taps_const),
    ));
    out.push(MI::Mov(None, ctx.sh.i_out_pm, ctx.plan.i_out));
}

// TRLC-LINKS: REQ-TC-600
fn emit_taps_guard(
    mf: &MFunc,
    ctx: &PipeCtx<'_>,
    (r_taps, min_fast, sub_k, slow_lbl, out): (Reg, u32, u32, u32, &mut Vec<MI>),
) {
    let sub_inner = MI::Comp(
        None,
        Comp::Op2(Op2::Sub, ctx.plan.inner_cnt, r_taps, ctx.sh.r_tmp),
    );
    let mov_out = MI::Mov(None, ctx.sh.i_out_pm, ctx.plan.i_out);
    if min_fast == sub_k + 1 {
        out.push(MI::Li(ctx.sh.r_tmp, Imm::Num(sub_k)));
        push_packed(mf, (sub_inner, mov_out), out);
        out.push(MI::Jump(Some(Cc::Le), slow_lbl, false));
        return;
    }
    out.push(MI::Li(ctx.sh.r_tmp, Imm::Num(min_fast)));
    out.push(MI::Comp(None, Comp::CompU(r_taps, ctx.sh.r_tmp)));
    out.push(MI::Jump(Some(Cc::Lt), slow_lbl, false));
    out.push(MI::Li(ctx.sh.r_tmp, Imm::Num(sub_k)));
    push_packed(mf, (sub_inner, mov_out), out);
}

// TRLC-LINKS: REQ-TC-600
fn emit_dyn_rebase_and_bcast(
    mf: &MFunc,
    ctx: &PipeCtx<'_>,
    (r_taps, step_in, out): (Reg, i32, &mut Vec<MI>),
) -> bool {
    let (imm, comp) = if step_in == -1 {
        (
            (ctx.plan.stride - 1) as u32,
            MI::Comp(
                None,
                Comp::Op2(Op2::Add, ctx.sh.r_tmp, r_taps, ctx.sh.r_tmp),
            ),
        )
    } else {
        (
            (ctx.plan.stride + 1) as u32,
            MI::Comp(
                None,
                Comp::Op2(Op2::Sub, ctx.sh.r_tmp, ctx.sh.r_tmp, r_taps),
            ),
        )
    };
    out.push(MI::Li(ctx.sh.r_tmp, Imm::Num(imm)));
    let step0_done = if let Some(p0) = ctx.plan.step_ptrs.iter().find(|p| p.off == 0) {
        push_packed(mf, (comp, MI::Mov(None, p0.reg, ctx.plan.i_base)), out);
        true
    } else {
        out.push(comp);
        false
    };
    out.push(MI::Mov(
        None,
        Reg::Sys(Sys::B(ctx.plan.bcast.b_num)),
        ctx.plan.bcast.src,
    ));
    out.push(MI::Mov(
        None,
        Reg::Sys(Sys::L(ctx.plan.bcast.b_num)),
        r_taps,
    ));
    step0_done
}

// TRLC-LINKS: REQ-TC-600
fn emit_dynamic_trip(
    mf: &MFunc,
    ctx: &PipeCtx<'_>,
    (r_k0, r_bound, min_trip, sub_val, slow_lbl, out): (
        Option<Reg>,
        Reg,
        u32,
        u32,
        u32,
        &mut Vec<MI>,
    ),
) -> bool {
    let r_taps = match r_k0 {
        Some(k0) if !is_zero_at(mf, ctx.plan.outer_do, k0) => {
            out.push(MI::Comp(None, Comp::CompU(k0, r_bound)));
            out.push(MI::Jump(Some(Cc::Ge), slow_lbl, false));
            out.push(MI::Comp(
                None,
                Comp::Op2(Op2::Sub, ctx.sh.r_taps, r_bound, k0),
            ));
            ctx.sh.r_taps
        }
        _ => r_bound,
    };
    let sub_k = sub_val + PEEL + 2;
    let min_fast = (sub_k + 1).max(min_trip);
    emit_taps_guard(mf, ctx, (r_taps, min_fast, sub_k, slow_lbl, out));
    emit_dyn_rebase_and_bcast(mf, ctx, (r_taps, ctx.plan.step_ptrs[0].step_in, out))
}

// TRLC-LINKS: REQ-TC-600
fn emit_step_ptrs(ctx: &PipeCtx<'_>, step0_done: bool, out: &mut Vec<MI>) {
    out.push(MI::Li(Reg::M(12), Imm::Num(2)));
    for p in &ctx.plan.step_ptrs {
        if p.off != 0 {
            out.push(MI::Modify(p.reg, ctx.plan.i_base, p.off));
        } else if !step0_done {
            out.push(MI::Mov(None, p.reg, ctx.plan.i_base));
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn emit_step_ptrs_and_simd(
    ctx: &PipeCtx<'_>,
    (step0_done, alu_saved): (bool, bool),
    out: &mut Vec<MI>,
) {
    emit_step_ptrs(ctx, step0_done, out);
    if !alu_saved {
        if let Some((alu, save)) = ctx.sh.saved_alu {
            out.push(MI::Mov(None, save, alu));
        }
    }
    if ctx.sh.xor_zero_in_pro0 {
        out.push(MI::SimdOn(Vec::new(), ctx.plan.extra_mode));
    } else {
        out.push(MI::Mov(None, ctx.sh.r_zero_alu, ctx.plan.r_init));
        out.push(MI::SimdOn(
            vec![(ctx.sh.r_zero_alu, ctx.plan.r_init)],
            ctx.plan.extra_mode,
        ));
    }
}

// TRLC-LINKS: REQ-TC-600
fn emit_pipe_guard_and_setup(mf: &MFunc, ctx: &PipeCtx<'_>, (slow_lbl, out): (u32, &mut Vec<MI>)) {
    let alu_saved = emit_outer_guard(mf, ctx, (slow_lbl, out));
    let (step0_done, mut m_pending) = match ctx.plan.trip {
        InnerTrip::Const { piped } => {
            emit_const_trip(ctx, (piped, ctx.plan.step_ptrs[0].step_in), out);
            (false, false)
        }
        InnerTrip::Dynamic {
            r_k0,
            r_bound,
            min_trip,
            sub_val,
            ..
        } => {
            let done =
                emit_dynamic_trip(mf, ctx, (r_k0, r_bound, min_trip, sub_val, slow_lbl, out));
            (done, true)
        }
    };
    if ctx.sh.outer_in_place {
        let dec = MI::Comp(
            None,
            Comp::Op1(Op1::Dec, ctx.sh.r_outer_m1, ctx.plan.outer_cnt),
        );
        if m_pending {
            push_packed(
                mf,
                (dec, MI::Mov(None, ctx.plan.m_rebase, ctx.sh.r_tmp)),
                out,
            );
            m_pending = false;
        } else {
            out.push(dec);
        }
    }
    if m_pending {
        out.push(MI::Mov(None, ctx.plan.m_rebase, ctx.sh.r_tmp));
    }
    emit_step_ptrs_and_simd(ctx, (step0_done, alu_saved), out);
}

// TRLC-LINKS: REQ-TC-600
fn emit_pipe_loop(mf: &mut MFunc, (plan, sh): (&OuterSimd, &Mac4Shape), out: &mut Vec<MI>) {
    let outer_end = mf.new_label();
    let inner_end = mf.new_label();
    let last_inner_end = mf.new_label();
    out.extend(sh.pro6.iter().cloned());
    out.push(MI::Do(sh.r_outer_m1, outer_end));
    out.extend(plan.body.iter().cloned());
    out.push(MI::Do(plan.inner_cnt, inner_end));
    out.extend(plan.body.iter().cloned());
    out.push(MI::LoopEnd(inner_end));
    emit_peeled_taps(plan, out);
    out.push(plan.body[0].clone());
    out.push(plan.body[1].clone());
    out.push(sh.ov_epi2.clone());
    out.push(sh.ov_st0.clone());
    out.push(sh.ov_add1.clone());
    out.push(sh.ov_st1.clone());
    out.push(MI::LoopEnd(outer_end));
    emit_final_group(mf, (plan, sh, last_inner_end), out);
}

// TRLC-LINKS: REQ-TC-600
fn emit_final_group(
    mf: &MFunc,
    (plan, sh, last_inner_end): (&OuterSimd, &Mac4Shape, u32),
    out: &mut Vec<MI>,
) {
    out.push(MI::Do(plan.inner_cnt, last_inner_end));
    out.extend(plan.body.iter().cloned());
    out.push(MI::LoopEnd(last_inner_end));
    for _ in 0..PEEL {
        out.extend(plan.body.iter().cloned());
    }
    for mi in &plan.body {
        out.push(rewrite_peeled_tap(mi, &plan.step_ptrs, plan.m_rebase));
    }
    let st0 = MI::St(sh.ax0, true, Addr::Post(sh.i_out_pm, Reg::M(12)));
    let st1 = MI::St(sh.ax1, true, Addr::Post(sh.i_out_pm, Reg::M(12)));
    out.push(plan.epi[0].clone());
    out.push(plan.epi[1].clone());
    push_packed(mf, (plan.epi[2].clone(), st0), out);
    out.push(st1);
}

// TRLC-LINKS: REQ-TC-600
fn emit_peeled_taps(plan: &OuterSimd, out: &mut Vec<MI>) {
    for _ in 1..PEEL {
        out.extend(plan.body.iter().cloned());
    }
    for mi in &plan.body {
        out.push(rewrite_peeled_tap(mi, &plan.step_ptrs, plan.m_rebase));
    }
}

// TRLC-LINKS: REQ-TC-600
fn emit_pipe_epilogue(ctx: &PipeCtx<'_>, out: &mut Vec<MI>) {
    emit_post_outer(ctx.plan, ctx.live, out);
    if ctx.live.after_end.contains(&ctx.plan.i_out) {
        out.push(MI::Mov(None, ctx.plan.i_out, ctx.sh.i_out_pm));
    }
    if let Some((alu, save)) = ctx.sh.saved_alu {
        out.push(MI::Mov(None, alu, save));
    }
}

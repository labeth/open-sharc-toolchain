// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Modulo-schedule planning, body rewrites (copy coalescing, twin pointer split) and
//! prologue/kernel/epilogue/fallback emission for hardware DO loops (docs/architecture.md,
//! docs/perf.md, PGR 4-94).

use super::alias::{
    alias_check, alias_pairs, msteps, norm, record_entry_twins, trip_test, versioning_pays,
    AliasPair, Assume, CheckEmit, Indep, MSteps,
};
use super::deps::{build, Edge, Op};
use super::ims::{search_ii, search_limit, slot_order};
use super::{
    body_ops, entry, fold_post_modify, mark_apart, mark_varied, plain, postmod, MAX_PIPELINE_OPS,
    MAX_STAGES, SKIPPED_LARGE, STRICT_GROUPS,
};
use crate::bundle;
use crate::mir::{Addr, Cc, Class, Comp, Imm, MFunc, Op1, Op2, Reg, MI};
use crate::regs::Regs;
use std::collections::{BTreeMap, BTreeSet};

/// Where an emitted instance lies: prologue at absolute time T (iteration 0 starts at 0),
/// kernel, or epilogue at time T' after the kernel's last instruction.
#[derive(Clone, Copy)]
enum Phase {
    Prologue(i32),
    Kernel,
    Epilogue(i32),
}

// TRLC-LINKS: REQ-TC-053
/// Ceiling integer division `ceil(a / b)` for positive `b`.
fn ceil_div(a: i32, b: i32) -> i32 {
    a.div_euclid(b) + (a.rem_euclid(b) != 0) as i32
}

/// Read-only view of a modulo schedule for emitting rebased operations and bundles.
struct EmitSched<'a> {
    ops: &'a [Op],
    t: &'a [i32],
    ii: i32,
}

impl<'a> EmitSched<'a> {
    // TRLC-LINKS: REQ-TC-053
    /// The operation with its `DM(o, b)` offset adjusted for the base MODIFY instances that
    /// have executed before it. Instance j of the access wants `base0 + j * c + o`; the base
    /// then holds `base0 + E * c` with E the number of MODIFY instances (of existing
    /// iterations 0..N) issued in earlier instructions, so the offset becomes
    /// `o - c * (E - j)`.
    fn rebased(&self, me: usize, ph: Phase) -> MI {
        let op = &self.ops[me];
        let Some((m, c)) = op.rebase else {
            return op.mi.clone();
        };
        let (tx, tm) = (self.t[me], self.t[m]);
        let ii = self.ii;
        let e_minus_j = match ph {
            // E = #{j' >= 0 : tm + j' II < T}, j = (T - tx) / II.
            Phase::Prologue(tt) => ceil_div(tt - tm, ii).max(0) - (tt - tx) / ii,
            // Steady state: no iteration boundary is reached.
            Phase::Kernel => ceil_div(tx - tm, ii),
            // T = N II + T': E = min(N, N + ceil((T' - tm) / II)), j = N + (T' - tx) / II.
            Phase::Epilogue(tt) => ceil_div(tt - tm, ii).min(0) - (tt - tx).div_euclid(ii),
        };
        let mut mi = op.mi.clone();
        if let MI::Ld(_, _, Addr::Off(_, o)) | MI::St(_, _, Addr::Off(_, o)) = &mut mi {
            *o -= c * e_minus_j;
        }
        mi
    }
}

/// Per-iteration renaming state for stage-local temporaries during prologue/epilogue emission.
struct StageRenamer<'a> {
    mf: &'a mut MFunc,
    local: &'a BTreeSet<Reg>,
    map: BTreeMap<(bool, i32, Reg), Reg>,
}

impl EmitSched<'_> {
    // TRLC-LINKS: REQ-TC-053, REQ-TC-623
    /// Emits `members` as one instruction (single op or `MI::Multi` bundle) at phase `ph`,
    /// renaming stage-local temporaries in prologue/epilogue per iteration so they do not
    /// stretch live intervals into or out of the kernel.
    fn bundle_of(&self, members: &[usize], ph: Phase, ren: &mut StageRenamer<'_>) -> Option<MI> {
        let mut mi_of = |m: usize| {
            let mut mi = self.rebased(m, ph);
            let (epi, tm) = match ph {
                Phase::Kernel => return mi,
                Phase::Prologue(tm) => (false, tm),
                Phase::Epilogue(tm) => (true, tm),
            };
            let iter_id = (tm - self.t[m]).div_euclid(self.ii);
            mi.map_regs(&mut |r, _| {
                if ren.local.contains(&r) {
                    fresh_stage_reg(ren.mf, &mut ren.map, (epi, iter_id, r))
                } else {
                    r
                }
            });
            mi
        };
        match members {
            [] => None,
            [m] => Some(mi_of(*m)),
            ms => Some(MI::Multi(ms.iter().map(|m| mi_of(*m)).collect())),
        }
    }
}

// TRLC-LINKS: REQ-TC-623
/// Allocates or reuses a fresh virtual register for stage-local register `r` in a single
/// prologue/epilogue iteration, preserving its class, width and bank preference.
fn fresh_stage_reg(
    mf: &mut MFunc,
    map: &mut BTreeMap<(bool, i32, Reg), Reg>,
    key @ (_, _, r): (bool, i32, Reg),
) -> Reg {
    *map.entry(key).or_insert_with(|| {
        let nr = mf.vreg_like(r);
        if let (Reg::V(old), Reg::V(new)) = (r, nr) {
            if let Some(&mask) = mf.prefs.get(&old) {
                mf.prefs.insert(new, mask);
            }
        }
        nr
    })
}

// TRLC-LINKS: REQ-TC-053
/// The value of a register whose only definition in the function is a constant load.
pub(crate) fn const_reg(mf: &MFunc, r: Reg) -> Option<u32> {
    let mut v = None;
    for mi in &mf.insts {
        if !mi.defs_uses().0.contains(&r) {
            continue;
        }
        match (mi, v) {
            (MI::Li(_, Imm::Num(n)), None) => v = Some(*n),
            _ => return None,
        }
    }
    v
}

// TRLC-LINKS: REQ-TC-053
/// The register preferences the bundler wants for the kernel instructions `slots`
/// (bundle::loop_prefs), narrowed into `mf.prefs` where they leave a register.
fn set_loop_prefs(mf: &mut MFunc, ops: &[Op], slots: &[Vec<usize>]) {
    let bundles: Vec<Vec<&MI>> = slots
        .iter()
        .map(|s| s.iter().map(|m| &ops[*m].mi).collect())
        .collect();
    for (r, mask) in bundle::loop_prefs(&bundles) {
        let Reg::V(v) = r else { continue };
        let p = mf.prefs.entry(v).or_insert(0xFFFF);
        if *p & mask != 0 {
            *p &= mask;
        }
    }
}

// TRLC-LINKS: REQ-TC-053
/// A body of `n` operations is worth pipelining: at least 2, at most [`MAX_PIPELINE_OPS`]
/// (a larger one is counted in `skipped_large`).
fn pipeline_size(n: usize) -> bool {
    if n > MAX_PIPELINE_OPS {
        SKIPPED_LARGE.with(|c| c.set(c.get() + 1));
    }
    (2..=MAX_PIPELINE_OPS).contains(&n)
}

/// A loop body's modulo schedule: operations, dependences, the schedule found (II, times,
/// stages), the alias checks it assumes, and the search limit.
struct Plan {
    ops: Vec<Op>,
    edges: Vec<Edge>,
    found: Option<(i32, Vec<i32>, i32)>,
    checks: Vec<AliasPair>,
    greedy: i32,
    /// Base pairs into different globals were taken as independent (the driver's retry tests
    /// them like other pairs, [`super::set_tested`]: the freer schedule may need more
    /// registers).
    apart: bool,
}

/// What a loop's schedules are planned with: the known registers at its entry, the access
/// width (2 in a SIMD loop), the passes per entry for the versioning cost, the stage bound,
/// and whether its body may be rewritten (`set_plain` turns that off).
pub(super) struct PlanCx {
    pub(super) ms: MSteps,
    pub(super) width: i64,
    pub(super) trip: i32,
    /// `trip` is the loop's constant count.
    pub(super) counted: bool,
    pub(super) max_stages: i32,
    pub(super) vary: bool,
    /// The loop: DO index, LoopEnd index, end label.
    pub(super) span: (usize, usize, u32),
    /// Straight-line code (`straight_deps`): only the dependences within one pass
    /// (distance 0) are wanted.
    pub(super) straight: bool,
    /// PX is a resource the moves of 40-bit floats reserve in turn ([`super::pxweb`]), not a
    /// register whose moves keep their order.
    pub(super) px_webs: bool,
}

impl PlanCx {
    // TRLC-LINKS: REQ-TC-053
    /// The context of straight-line code (no loop): one-word accesses, nothing known.
    pub(super) fn scalar() -> PlanCx {
        PlanCx {
            ms: MSteps::default(),
            width: 1,
            trip: 1,
            counted: true,
            max_stages: MAX_STAGES,
            vary: false,
            span: (0, 0, 0),
            straight: true,
            px_webs: false,
        }
    }
}

// TRLC-LINKS: REQ-TC-053
/// The planning context of the loop `(DO at d, count, end label)`.
fn plan_cx(mf: &MFunc, (d, e, end): (usize, usize, u32), (cnt, simd): (Reg, bool)) -> PlanCx {
    let width = if simd { 2 } else { 1 };
    // For short recursive envelopes a split multiplier/ALU bundle can cost
    // more than the entire pipeline fill. Don't plan impossible groups.
    let short = crate::target::five_stage()
        && const_reg(mf, cnt).is_some_and(|n| n <= 32)
        && mf.insts[d + 1..e]
            .iter()
            .any(|m| matches!(m, MI::Comp(None, Comp::Op2(Op2::FSub, ..))));
    STRICT_GROUPS.with(|g| g.set(simd || short));
    let vary = !plain(end);
    PlanCx {
        ms: msteps(mf, d),
        width,
        // Passes per entry for the versioning cost of a SIMD loop (versioning_pays): the
        // constant count, else 16 (a 32-sample block, its count often halved).
        trip: const_reg(mf, cnt).map_or(32 / width as i32, |k| k.min(1 << 20) as i32),
        counted: const_reg(mf, cnt).is_some(),
        // The plain retry of a SIMD loop: one stage (no value lives across passes), as the
        // allocation of a deeper pipeline in a SIMD region may need stack accesses.
        max_stages: if simd && !vary { 1 } else { MAX_STAGES },
        vary,
        span: (d, e, end),
        straight: false,
        px_webs: true,
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-623, REQ-TC-1562
/// The shortest kernel of `body` up to the in-order length, then, when pointers through
/// different bases may alias, again assuming they do not (loop versioning: kept, guarded by
/// run-time checks with the original loop as the fallback, if the kernel is shorter). A
/// body with moves of 40-bit values is planned with PX as a resource and as a register.
fn plan_of(mf: &MFunc, body: &[MI], cx: &PlanCx) -> Plan {
    let free = plan_in(mf, (body, None), cx);
    if !cx.px_webs || !body.iter().any(super::px_op) {
        return free;
    }
    // The moves of PX in their order as well, searched below the kernel found and taken
    // when there is one: the search with reservations is not exact.
    let ordered = PlanCx {
        ms: cx.ms.clone(),
        px_webs: false,
        ..*cx
    };
    let below = free.found.as_ref().map(|f| f.0);
    let ordered = plan_in(mf, (body, below), &ordered);
    if ordered.found.is_some() && below.is_some() {
        ordered
    } else {
        free
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-623, REQ-TC-1562
/// [`plan_of`] with PX as `cx` has it; with `below`, only kernels shorter than that.
fn plan_in(mf: &MFunc, (body, below): (&[MI], Option<i32>), cx: &PlanCx) -> Plan {
    let (apart, pairs): (Vec<AliasPair>, Vec<AliasPair>) =
        if std::env::var_os("SHARC_CC_NOALIAS").is_some() {
            (Vec::new(), Vec::new())
        } else {
            alias_pairs(mf, body, cx).into_iter().partition(|p| {
                !super::tested(cx.span.2)
                    && (mf.streams.contains(&cx.span.2) || super::alias::pair_apart(mf, p))
            })
        };
    // Bases into different globals never meet: independent without a test.
    let free: Assume = apart
        .iter()
        .map(|p| (norm(p.b1, p.b2), Indep::Full))
        .collect();
    let (ops, edges, fres) = build(mf, body, (&free, cx));
    let greedy = search_limit(mf, &ops, &edges);
    let limit = below.map_or(greedy, |b| b.min(greedy));
    let mut found = search_ii(mf, (&ops, &edges, &fres), (limit, cx.max_stages));
    let mut checks: Vec<AliasPair> = Vec::new();
    let mut edges = edges;
    if !pairs.is_empty() {
        let mut assume: Assume = pairs.iter().map(|p| (norm(p.b1, p.b2), p.kind())).collect();
        assume.extend(free.iter().map(|(k, v)| (*k, *v)));
        let (_, opt_edges, opt_fres) = build(mf, body, (&assume, cx));
        let limit = found.as_ref().map_or(greedy, |f| f.0);
        // A short scalar loop can spend more on pointer checks than it
        // saves, especially with a separate source per interleaved lane.
        let short = cx.counted && cx.trip <= 8;
        let pays = |f: &(i32, Vec<i32>, i32)| {
            let test = trip_test(f.2, cx.counted);
            (cx.width == 1 && !short) || versioning_pays(&pairs, limit - f.0, (cx.trip, test))
        };
        if let Some(f) =
            search_ii(mf, (&ops, &opt_edges, &opt_fres), (limit, cx.max_stages)).filter(pays)
        {
            (found, checks, edges) = (Some(f), pairs, opt_edges);
        }
    }
    Plan {
        ops,
        edges,
        found,
        checks,
        greedy,
        apart: !free.is_empty(),
    }
}

/// The body to pipeline, its plan, and the twin pointer copy `(twin, pointer)` it needs.
type Chosen = (Vec<MI>, Plan, Option<(Reg, Reg)>);

/// A body (and whether it was rewritten), its plan, and the twin pointer copy it needs.
type Twinned = ((Vec<MI>, bool), Plan, Option<(Reg, Reg)>);

// TRLC-LINKS: REQ-TC-053
/// The plan's initiation interval (`i32::MAX`: none found).
fn ii_of(p: &Plan) -> i32 {
    p.found.as_ref().map_or(i32::MAX, |f| f.0)
}

// TRLC-LINKS: REQ-TC-052
/// The body to pipeline and its plan: as it is, or rewritten where that gives a shorter
/// kernel (carried copies coalesced, an in-place read through a twin pointer, whose
/// `(twin, pointer)` is returned for the copy before the loop). Records for the allocation
/// driver whether a plainer alternative exists (`varied`).
fn choose_plan(mf: &mut MFunc, body: Vec<MI>, cx: &PlanCx) -> Option<Chosen> {
    let ((body, varied), plan, twin_init) = best_plan(mf, body, cx)?;
    let deep_simd = cx.width == 2 && plan.found.as_ref().is_some_and(|f| f.2 > 1);
    mark_varied(cx.span.2, varied || deep_simd);
    mark_apart(cx.span.2, plan.apart);
    Some((body, plan, twin_init))
}

// TRLC-LINKS: REQ-TC-052
/// The shortest of the plans [`choose_plan`] chooses among, with its body (and whether that
/// was rewritten) and twin pointer copy.
fn best_plan(mf: &mut MFunc, body: Vec<MI>, cx: &PlanCx) -> Option<Twinned> {
    let plan = plan_of(mf, &body, cx);
    let (body, plan) =
        match coalesced_plan(mf, &body, cx).filter(|(_, cp)| ii_of(cp) < ii_of(&plan)) {
            Some((cb, cp)) => ((cb, true), cp),
            None => ((body, false), plan),
        };
    twin_plan(mf, (body, plan), cx)
}

// TRLC-LINKS: REQ-TC-1591
/// The kernel length [`transform`] would give the loop `d..=e` of `mf` (a scratch copy: the
/// plan may add a register), in instructions per pass: that of the plan it would choose, or
/// the length of the body where it would leave the loop alone. `None`: no straight-line
/// body. The planning state of the loop (`varied`, `took_apart`, the operand-group mode)
/// is left as it was.
pub(super) fn planned_ii(
    mf: &mut MFunc,
    (d, e): (usize, usize),
    (cnt, end): (Reg, u32),
) -> Option<i32> {
    let simd = is_simd_loop(mf, (d, e));
    let (mut body, _) = body_ops(mf, d, e)?;
    fold_post_modify(mf, &mut body);
    postmod::fold_chains(mf, &mut body, &mut |_, _| None);
    let len = body.len() as i32;
    // As [`transform`]: a loop it leaves alone keeps its body.
    let exits = simd || matches!(mf.insts.get(e + 1), Some(MI::Jump(None, _, false)));
    if !exits || !(2..=MAX_PIPELINE_OPS).contains(&body.len()) {
        return Some(len);
    }
    let strict = STRICT_GROUPS.with(std::cell::Cell::get);
    let mut cx = plan_cx(mf, (d, e, end), (cnt, simd));
    record_entry_twins(mf, (d, &body), &mut cx.ms);
    let found = best_plan(mf, body, &cx).and_then(|(_, plan, _)| plan.found);
    STRICT_GROUPS.with(|g| g.set(strict));
    Some(found.map_or(len, |f| f.0))
}

// TRLC-LINKS: REQ-TC-052
/// The body with an in-place read through a twin pointer (post_modify_split) and its plan,
/// if that gives a shorter kernel; else the body and plan as given.
fn twin_plan(
    mf: &mut MFunc,
    ((body, varied), plan): ((Vec<MI>, bool), Plan),
    cx: &PlanCx,
) -> Option<Twinned> {
    let given = ii_of(&plan);
    if let Some(better) = interleaved_plan(mf, &body, cx).filter(|t| ii_of(&t.1) < given) {
        return Some(better);
    }
    let Some((j, p, post)) = post_modify_split(mf, &body, &cx.ms).filter(|_| cx.vary) else {
        return Some(((body, varied), plan, None));
    };
    let q = mf.vreg(mf.class_of(p)?);
    let ub = split_post_modify(&body, (j, q, post));
    let mut cx2 = PlanCx {
        ms: cx.ms.clone(),
        ..*cx
    };
    cx2.ms.twin.insert(q, p);
    let up = plan_of(mf, &ub, &cx2);
    if !varied && crate::target::five_stage() {
        let best = ii_of(&up).min(given);
        if let Some((cb, cp)) = state_split_plan(mf, (&ub, best), &cx2) {
            return Some(((cb, true), cp, Some((q, p))));
        }
    }
    if ii_of(&up) < given {
        return Some(((ub, true), up, Some((q, p))));
    }
    Some(((body, varied), plan, None))
}

// TRLC-LINKS: REQ-TC-053
/// The body of an internal interleave with its output through DAG2 ([`interleave_pm`]) and
/// its plan.
fn interleaved_plan(mf: &mut MFunc, body: &[MI], cx: &PlanCx) -> Option<Twinned> {
    let end = cx.span.2;
    if !cx.vary || !mf.streams.contains(&end) || super::tested(end) {
        return None;
    }
    let (other, init) = interleave_pm(mf, body, cx.span)?;
    let plan = plan_of(mf, &other, cx);
    Some(((other, true), plan, Some(init)))
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-053
/// The pointer recurrence can mask the benefit of eliminating a carried state
/// copy. Retry with separate read/write cursors (still aliases). Budget nine
/// cycles for the deeper pipeline: three extra save/restore pairs and
/// three setup/drain cycles in the interleaved one-pole loop. A scalar
/// gain envelope has the same dependence through the in-place buffer.
/// `best` is the kernel length so far.
fn state_split_plan(
    mf: &mut MFunc,
    (body, best): (&[MI], i32),
    cx: &PlanCx,
) -> Option<(Vec<MI>, Plan)> {
    let pays = |(_, cp): &(Vec<MI>, Plan)| i64::from(best - ii_of(cp)) * i64::from(cx.trip) > 9;
    let coalesced = coalesced_plan(mf, body, cx).filter(pays);
    if coalesced.is_some() || (best, cx.width, cx.counted) != (4, 1, true) {
        return coalesced;
    }
    split_gain_plan(mf, body, cx).filter(pays)
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-053
/// In `s += a * (b - s); p[i] *= s`, the next update and this sample's
/// multiply need the same state in disjoint ALU and multiplier register
/// groups. A copy can share a slot with the subtract, leaving the original
/// on the recurrence. The normal allocation trial also tries the unsplit loop.
fn split_gain_plan(mf: &mut MFunc, body: &[MI], cx: &PlanCx) -> Option<(Vec<MI>, Plan)> {
    let [MI::Comp(None, Comp::Op2(Op2::FSub, _, _, state)), _, MI::Comp(None, Comp::Op2(Op2::FAdd, dst, ..)), ref rest @ ..] =
        *body
    else {
        return None;
    };
    let [MI::Ld(input, ..), MI::Comp(None, Comp::Op2(Op2::FMul, out, x, y)), ..] = *rest else {
        return None;
    };
    let scales = [(input, state), (state, input)].contains(&(x, y));
    let carried = state == dst && ![input, out].contains(&state);
    let narrow = state.is_virtual() && !mf.is_wide(state);
    if !(scales && carried && narrow) {
        return None;
    }
    let copy = mf.vreg(Class::R);
    let mut split = body.to_vec();
    rename_reg(&mut split[4], state, copy);
    split.insert(3, MI::Mov(None, copy, state));
    let plan = plan_of(mf, &split, cx);
    Some((split, plan))
}

// TRLC-LINKS: REQ-TC-053
/// Use DAG2 for the output of an internal interleave. Register modifiers
/// allow a DM read and PM write in one instruction. The twin replaces all
/// updates of the output, so its final value must be dead.
fn interleave_pm(
    mf: &mut MFunc,
    body: &[MI],
    (d, e, _): (usize, usize, u32),
) -> Option<(Vec<MI>, (Reg, Reg))> {
    let MI::St(_, false, Addr::PostImm(dst, 1)) = *body.last()? else {
        return None;
    };
    let mut outside = mf.insts[..=d].iter().chain(&mf.insts[e + 1..]);
    let read_later = outside.any(|m| m.defs_uses().1.contains(&dst));
    if read_later || !dst.is_virtual() || crate::extmem::leaves(mf, body) {
        return None;
    }
    let pm = mf.vreg(Class::I2);
    let other: Option<Vec<MI>> = body.iter().map(|mi| with_pm_output(mi, dst, pm)).collect();
    Some((other?, (pm, dst)))
}

// TRLC-LINKS: REQ-TC-053
/// `mi` of an interleave with its output through `pm` instead of `dst`; `None` for anything
/// but its loads, stores and conversions.
fn with_pm_output(mi: &MI, dst: Reg, pm: Reg) -> Option<MI> {
    match *mi {
        MI::Ld(r, false, Addr::PostImm(src, 1)) if src != dst => {
            Some(MI::Ld(r, false, Addr::Post(src, Reg::M(6))))
        }
        MI::St(r, false, Addr::PostImm(p, 1)) if p == dst => {
            Some(MI::St(r, true, Addr::Post(pm, Reg::M(14))))
        }
        MI::Comp(None, Comp::Op1(..)) if !mi.defs_uses().1.contains(&dst) => Some(mi.clone()),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-052
/// The body with its carried copies coalesced and its plan, if any copy goes
/// (`SHARC_CC_NOCOALESCE`: never).
fn coalesced_plan(mf: &MFunc, body: &[MI], cx: &PlanCx) -> Option<(Vec<MI>, Plan)> {
    if !cx.vary || std::env::var_os("SHARC_CC_NOCOALESCE").is_some() {
        return None;
    }
    let mut cb = body.to_vec();
    coalesce_carried_copies(mf, &mut cb, (cx.span.0, cx.span.1));
    (cb.len() < body.len()).then(|| {
        let cp = plan_of(mf, &cb, cx);
        (cb, cp)
    })
}

// TRLC-LINKS: REQ-TC-052
/// An in-place body `x = DM(0, p); ..; DM(p, c) = y` (one earlier access at offset 0, the
/// pointer's only step the post-modify of a later access, no other use): the step feeds the
/// next iteration's read, so the whole data path between the two accesses is a recurrence.
/// Returns the index of the earlier access, the pointer and the later access's address:
/// [`split_post_modify`] moves the read to a twin pointer.
fn post_modify_split(mf: &MFunc, body: &[MI], ms: &MSteps) -> Option<(usize, Reg, Addr)> {
    (0..body.len()).find_map(|k| {
        let (p, a) = stepping_access(&body[k], ms)?;
        let uses: Vec<usize> = (0..body.len())
            .filter(|i| {
                let (d, u) = body[*i].defs_uses();
                d.contains(&p) || u.contains(&p)
            })
            .collect();
        let [j, kk] = uses[..] else { return None };
        let fits = kk == k && reads_at_zero(&body[j], p) && p.is_virtual();
        (fits && !mf.is_circ(p)).then_some((j, p, a))
    })
}

// TRLC-LINKS: REQ-TC-052
/// The pointer and address of an access that steps its pointer by a known constant
/// (post-modify by an immediate, a constant M register or one `ms` knows).
fn stepping_access(mi: &MI, ms: &MSteps) -> Option<(Reg, Addr)> {
    let (MI::Ld(_, _, a) | MI::St(_, _, a)) = mi else {
        return None;
    };
    match a {
        Addr::PostImm(p, _) => Some((*p, a.clone())),
        Addr::Post(p, m) => {
            let known = matches!(m, Reg::M(5..=7 | 13..=15)) || ms.m.contains_key(m);
            known.then(|| (*p, a.clone()))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-052
/// `mi` accesses word 0 of `p` and moves another register.
fn reads_at_zero(mi: &MI, p: Reg) -> bool {
    matches!(mi, MI::Ld(r, _, Addr::Off(q, 0)) | MI::St(r, _, Addr::Off(q, 0)) if *q == p && *r != p)
}

// TRLC-LINKS: REQ-TC-052
/// The body of [`post_modify_split`] with the earlier access through the twin pointer `q`
/// (`q = p` before the loop), post-modified by the same step: both pointers then step in
/// their own access, and [`MSteps::twin`] keeps the memory order of the two exact.
fn split_post_modify(body: &[MI], (j, q, post): (usize, Reg, Addr)) -> Vec<MI> {
    let mut out = body.to_vec();
    let post_q = match post {
        Addr::PostImm(_, c) => Addr::PostImm(q, c),
        Addr::Post(_, m) => Addr::Post(q, m),
        a => a,
    };
    if let MI::Ld(_, _, a) | MI::St(_, _, a) = &mut out[j] {
        *a = post_q;
    }
    out
}

// TRLC-LINKS: REQ-TC-053
/// `SHARC_CC_DUMP`: the loop's operations, dependences and schedule.
fn dump_plan(mf: &MFunc, end: u32, plan: &Plan) {
    if std::env::var_os("SHARC_CC_DUMP").is_none() {
        return;
    }
    let found = plan.found.as_ref().map(|f| (f.0, f.2));
    let (n, greedy) = (plan.ops.len(), plan.greedy);
    eprintln!(
        "sched {} loop {}: {} ops, greedy {}, result {:?}",
        mf.name, end, n, greedy, found
    );
    for (k, o) in plan.ops.iter().enumerate() {
        eprintln!("  {:2} {}", k, o.mi.asm(&mf.name));
    }
    for e in &plan.edges {
        eprintln!(
            "  edge {} -> {} lat {} dist {}",
            e.from, e.to, e.lat, e.dist
        );
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-553
/// Records the fallback `fbl` of a pipelined loop. Only its tests jump there: a versioning
/// guard for timing analysis (crate::wcet), disjoint with alias tests, else a range test;
/// a fallback behind the trip-count test alone is also a short fallback, cold in the
/// execution estimate (crate::regalloc::cold_blocks).
fn record_fallback(mf: &mut MFunc, fbl: u32, trip_only: bool) {
    mf.guards.push((fbl, if trip_only { 3 } else { 2 }));
    if trip_only {
        mf.short_fallbacks.push(fbl);
    }
}

/// Identifies a hardware DO loop in `mf.insts`.
#[derive(Clone, Copy)]
struct LoopSpan {
    d: usize,
    e: usize,
    cnt: Reg,
    end: u32,
}

// TRLC-LINKS: REQ-TC-053
/// Whether the loop at `d..=e` is directly wrapped in `SimdOn .. SimdOff`.
fn is_simd_loop(mf: &MFunc, (d, e): (usize, usize)) -> bool {
    d > 0
        && matches!(mf.insts[d - 1], MI::SimdOn(..))
        && matches!(mf.insts.get(e + 1), Some(MI::SimdOff(_)))
}

// TRLC-LINKS: REQ-TC-053
/// Exit label after a loop at `e`: the target of a following jump, or a fresh join label
/// for a SIMD loop.
fn loop_exit(mf: &mut MFunc, e: usize, simd: bool) -> Option<u32> {
    match mf.insts.get(e + 1) {
        Some(MI::Jump(None, x, false)) => Some(*x),
        _ if simd => Some(mf.new_label()),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-053
/// Listed operation order for each kernel instruction `0..ii`.
fn build_slots(
    mf: &MFunc,
    (ops, edges): (&[Op], &[Edge]),
    (t, ii): (&[i32], i32),
) -> Option<Vec<Vec<usize>>> {
    let tt: Vec<Option<i32>> = t.iter().map(|x| Some(*x)).collect();
    let mut slots: Vec<Vec<usize>> = Vec::new();
    for c in 0..ii {
        let members: Vec<usize> = (0..ops.len())
            .filter(|m| t[*m].rem_euclid(ii) == c)
            .collect();
        slots.push(slot_order(mf, (ops, edges, ii), (&tt, &members))?);
    }
    Some(slots)
}

/// Parameters for emitting run-time alias and trip-count guards before a pipelined loop.
struct GuardSpec<'a> {
    checks: &'a [AliasPair],
    cnt: Reg,
    stages: i32,
    known: Option<u32>,
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-427, REQ-TC-553, REQ-TC-622
/// Emits alias and trip-count guards into `pre`, returning `(fallback, precomputed_kcnt)`.
fn emit_guards(
    mf: &mut MFunc,
    pre: &mut Vec<MI>,
    spec: &GuardSpec<'_>,
) -> (Option<u32>, Option<Reg>) {
    let need_trip = spec.stages > 1 && spec.known.is_none();
    if !need_trip && spec.checks.is_empty() {
        return (None, None);
    }
    let fbl = mf.new_label();
    if !spec.checks.is_empty() {
        let mut em = CheckEmit::new(mf, pre);
        for p in spec.checks {
            alias_check(&mut em, p, (spec.cnt, spec.stages, fbl));
        }
    }
    let pre_kcnt = need_trip
        .then(|| emit_trip_guard(mf, pre, (spec.cnt, spec.stages, fbl)))
        .flatten();
    record_fallback(mf, fbl, spec.checks.is_empty());
    (Some(fbl), pre_kcnt)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-622
/// Emits the minimum-trip-count branch to `fbl`. For a 2-stage loop (`cnt >= 1` is invariant
/// at `MI::Do`), computes `k = cnt - 1` and branches on `EQ` (`cnt == 1`), returning `Some(k)`.
fn emit_trip_guard(
    mf: &mut MFunc,
    pre: &mut Vec<MI>,
    (cnt, stages, fbl): (Reg, i32, u32),
) -> Option<Reg> {
    if stages == 2 {
        let k = mf.vreg(Class::R);
        pre.push(MI::Comp(None, Comp::Op1(Op1::Dec, k, cnt)));
        pre.push(MI::Jump(Some(Cc::Eq), fbl, false));
        return Some(k);
    }
    let s = mf.vreg(Class::R);
    pre.push(MI::Li(s, Imm::Num(stages as u32)));
    pre.push(MI::Comp(None, Comp::CompU(cnt, s)));
    pre.push(MI::Jump(Some(Cc::Lt), fbl, false));
    None
}

// TRLC-LINKS: REQ-TC-053
/// Computes the kernel loop count `cnt - (stages - 1)` in `pre` when `stages > 1`.
fn emit_kernel_count(
    mf: &mut MFunc,
    pre: &mut Vec<MI>,
    (cnt, stages, known): (Reg, i32, Option<u32>),
) -> Reg {
    if stages <= 1 {
        return cnt;
    }
    let k = mf.vreg(Class::R);
    if let Some(n) = known {
        pre.push(MI::Li(k, Imm::Num(n - (stages as u32 - 1))));
        return k;
    }
    if stages == 2 {
        pre.push(MI::Comp(None, Comp::Op1(Op1::Dec, k, cnt)));
    } else {
        let s1 = mf.vreg(Class::R);
        pre.push(MI::Li(s1, Imm::Num(stages as u32 - 1)));
        pre.push(MI::Comp(None, Comp::Op2(Op2::Sub, k, cnt, s1)));
    }
    k
}

/// Schedule data needed to emit the prologue, kernel and epilogue of a pipelined loop.
struct PipeBody<'a> {
    es: EmitSched<'a>,
    slots: &'a [Vec<usize>],
    stages: i32,
    end: u32,
    marks: &'a [MI],
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-623
/// Emits prologue, hardware DO kernel and epilogue instructions for `pb`.
fn emit_pipelined(
    mf: &mut MFunc,
    pb: &PipeBody<'_>,
    (kcnt, local): (Reg, &BTreeSet<Reg>),
) -> Vec<MI> {
    let ii = pb.es.ii;
    let stage_span = (pb.stages - 1) * ii;
    let mut new: Vec<MI> = Vec::new();
    let mut ren = StageRenamer {
        mf,
        local,
        map: BTreeMap::new(),
    };
    for tm in 0..stage_span {
        let members: Vec<usize> = pb.slots[tm.rem_euclid(ii) as usize]
            .iter()
            .copied()
            .filter(|m| pb.es.t[*m] <= tm)
            .collect();
        new.extend(pb.es.bundle_of(&members, Phase::Prologue(tm), &mut ren));
    }
    new.push(MI::Do(kcnt, pb.end));
    new.extend(pb.marks.iter().cloned());
    for s in pb.slots {
        new.extend(pb.es.bundle_of(s, Phase::Kernel, &mut ren));
    }
    new.push(MI::LoopEnd(pb.end));
    for tm in 0..stage_span {
        let members: Vec<usize> = pb.slots[tm.rem_euclid(ii) as usize]
            .iter()
            .copied()
            .filter(|m| pb.es.t[*m] >= tm + ii)
            .collect();
        new.extend(pb.es.bundle_of(&members, Phase::Epilogue(tm), &mut ren));
    }
    new
}

// TRLC-LINKS: REQ-TC-623
/// Loop-local virtual registers whose every definition and use in `pl.plan.ops` lies in a
/// single modulo-schedule stage, so prologue and epilogue iterations never share a value
/// with the kernel through them.
fn stage_local_regs(mf: &MFunc, pl: &PlannedLoop, (t, ii): (&[i32], i32)) -> BTreeSet<Reg> {
    let mut outside = regs_outside(mf, (pl.span.d, pl.span.e));
    if let Some((q, p)) = pl.twin_init {
        outside.insert(q);
        outside.insert(p);
    }
    loop_local_regs(&pl.body, &outside)
        .into_iter()
        .filter(|r| !matches!(r, Reg::V(v) if mf.circ.contains(v)))
        .filter(|r| is_single_stage(*r, &pl.plan.ops, (t, ii)))
        .collect()
}

// TRLC-LINKS: REQ-TC-623
/// Whether `r` is referenced in `ops` only within a single stage `t[m].div_euclid(ii)` and
/// its earliest definition in `ops` is unconditional.
fn is_single_stage(r: Reg, ops: &[Op], (t, ii): (&[i32], i32)) -> bool {
    let mut stage: Option<i32> = None;
    let mut earliest_def: Option<(i32, bool)> = None;
    for (m, op) in ops.iter().enumerate() {
        let (dd, uu) = op.mi.defs_uses();
        let is_def = dd.contains(&r);
        if !is_def && !uu.contains(&r) {
            continue;
        }
        let st = t[m].div_euclid(ii);
        if stage.is_some_and(|s| s != st) {
            return false;
        }
        stage = Some(st);
        if is_def && earliest_def.is_none_or(|(et, _)| t[m] < et) {
            earliest_def = Some((t[m], is_conditional(&op.mi)));
        }
    }
    matches!(earliest_def, Some((_, false)))
}

/// Information for emitting the fallback loop copy and splicing the pipelined loop into `mf`.
struct FallbackCtx<'a> {
    span: LoopSpan,
    body: &'a [MI],
    marks: &'a [MI],
    exit: u32,
    fb: Option<u32>,
}

// TRLC-LINKS: REQ-TC-053
/// Appends the original loop body as a fallback `DO .. UNTIL LCE` loop and returns its end
/// label.
fn push_fallback_loop(mf: &mut MFunc, out: &mut Vec<MI>, ctx: &FallbackCtx<'_>) -> u32 {
    let fe = mf.new_label();
    out.push(MI::Do(ctx.span.cnt, fe));
    out.extend(ctx.marks.iter().cloned());
    out.extend(rename_locals(mf, ctx.body, (ctx.span.d, ctx.span.e)));
    out.push(MI::LoopEnd(fe));
    fe
}

// TRLC-LINKS: REQ-TC-053
/// Splices a pipelined SIMD loop (`pre; SimdOn; pipelined; join: SimdOff; ...`) into `mf`.
fn splice_simd(
    mf: &mut MFunc,
    (pre, new): (Vec<MI>, Vec<MI>),
    ctx: &FallbackCtx<'_>,
) -> Option<u32> {
    // pre; SimdOn; pipelined loop; join: SimdOff; goto after;
    // fallback: SimdOn; original loop; goto join; after:
    let on = mf.insts[ctx.span.d - 1].clone();
    let off = mf.insts[ctx.span.e + 1].clone();
    let after = mf.new_label();
    let mut out = pre;
    out.push(on.clone());
    out.extend(new);
    out.push(MI::Label(ctx.exit));
    out.push(off);
    let mut fb_end = None;
    if let Some(fbl) = ctx.fb {
        out.push(MI::Jump(None, after, false));
        out.push(MI::Label(fbl));
        out.push(on);
        fb_end = Some(push_fallback_loop(mf, &mut out, ctx));
        out.push(MI::Jump(None, ctx.exit, false));
        out.push(MI::Label(after));
    }
    mf.insts.splice(ctx.span.d - 1..=ctx.span.e + 1, out);
    fb_end
}

// TRLC-LINKS: REQ-TC-053
/// Splices a pipelined scalar loop (with optional fallback) into `mf`.
fn splice_scalar(
    mf: &mut MFunc,
    (mut pre, mut new): (Vec<MI>, Vec<MI>),
    ctx: &FallbackCtx<'_>,
) -> Option<u32> {
    let mut fb_end = None;
    if let Some(fbl) = ctx.fb {
        new.push(MI::Jump(None, ctx.exit, false));
        new.push(MI::Label(fbl));
        fb_end = Some(push_fallback_loop(mf, &mut new, ctx));
    }
    pre.extend(new);
    mf.insts.splice(ctx.span.d..=ctx.span.e, pre);
    fb_end
}

/// Inputs to [`emit_plan`] after scheduling and slot ordering succeed.
struct PlannedLoop {
    span: LoopSpan,
    simd: bool,
    exit: u32,
    body: Vec<MI>,
    locs: Vec<MI>,
    twin_init: Option<(Reg, Reg)>,
    plan: Plan,
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-427
/// Builds the pre-loop instructions (twin copy, line markers, alias/trip guards, kernel
/// count) and returns `(pre, marks, fb, kcnt)`.
fn emit_pre(
    mf: &mut MFunc,
    pl: &PlannedLoop,
    (checks, stages): (Vec<AliasPair>, i32),
) -> (Vec<MI>, Vec<MI>, Option<u32>, Reg) {
    let (marks, locs): (Vec<MI>, Vec<MI>) = pl
        .locs
        .iter()
        .cloned()
        .partition(|m| m.wcet_loop().is_some());
    let mut pre: Vec<MI> = pl
        .twin_init
        .map(|(q, p)| MI::Mov(None, q, p))
        .into_iter()
        .chain(locs)
        .collect();
    let checks: Vec<AliasPair> = checks
        .into_iter()
        .filter(|p| p.needed(stages) && !entry::apart_by_entry(mf, (pl.span.d, stages), p))
        .collect();
    let known = const_reg(mf, pl.span.cnt).filter(|k| *k >= stages as u32);
    let spec = GuardSpec {
        checks: &checks,
        cnt: pl.span.cnt,
        stages,
        known,
    };
    let (fb, pre_kcnt) = emit_guards(mf, &mut pre, &spec);
    let kcnt =
        pre_kcnt.unwrap_or_else(|| emit_kernel_count(mf, &mut pre, (pl.span.cnt, stages, known)));
    (pre, marks, fb, kcnt)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-427
/// Emits guards, kernel count, pipelined loop and optional fallback for a planned loop.
fn emit_plan(mf: &mut MFunc, pl: PlannedLoop) -> Option<Option<u32>> {
    let (ii, t, stages) = pl.plan.found.clone()?;
    let slots = build_slots(mf, (&pl.plan.ops, &pl.plan.edges), (&t, ii))?;
    set_loop_prefs(mf, &pl.plan.ops, &slots);
    let (pre, marks, fb, kcnt) = emit_pre(mf, &pl, (pl.plan.checks.clone(), stages));
    let local = stage_local_regs(mf, &pl, (&t, ii));
    let es = EmitSched {
        ops: &pl.plan.ops,
        t: &t,
        ii,
    };
    let pb = PipeBody {
        es,
        slots: &slots,
        stages,
        end: pl.span.end,
        marks: &marks,
    };
    let new = emit_pipelined(mf, &pb, (kcnt, &local));
    let ctx = FallbackCtx {
        span: pl.span,
        body: &pl.body,
        marks: &marks,
        exit: pl.exit,
        fb,
    };
    Some(if pl.simd {
        splice_simd(mf, (pre, new), &ctx)
    } else {
        splice_scalar(mf, (pre, new), &ctx)
    })
}

// TRLC-LINKS: REQ-TC-053
/// Replaces the loop by one of two samples per pass where its body allows it.
fn sample_pairs(mf: &mut MFunc, span: LoopSpan, code: (&[MI], &[MI])) -> Option<()> {
    square_pairs(mf, span, code).or_else(|| gather_pairs(mf, span, code))
}

// TRLC-LINKS: REQ-TC-053
/// A square needs the same input in both multiplier groups to issue beside an
/// add (PGR figure 3-9). Copy every second input beside the preceding add.
/// The loop carries one pending odd product; additions stay in source order.
fn square_pairs(mf: &mut MFunc, span: LoopSpan, (body, locs): (&[MI], &[MI])) -> Option<()> {
    let [MI::Ld(x, _, Addr::PostImm(_, 1)), MI::Comp(None, Comp::Op2(Op2::FMul, even, a, b)), MI::Comp(None, Comp::Op2(Op2::FAdd, sum, left, right))] =
        *body
    else {
        return None;
    };
    let square = (a, b) == (x, x) && [(sum, even), (even, sum)].contains(&(left, right));
    if !square || !square_regs(mf, [x, even, sum]) {
        return None;
    }
    if referenced_outside(mf, even, (span.d, span.e)) {
        return None;
    }
    let n = const_reg(mf, span.cnt)?;
    if n < 12 || n % 2 != 0 {
        return None;
    }
    let cnt = Reg::LoopImm(u16::try_from(n / 2 - 2).ok()?);
    let code = square_pairs_code(mf, (body, locs), (cnt, span.end));
    mf.insts.splice(span.d..=span.e, code);
    Some(())
}

// TRLC-LINKS: REQ-TC-053
/// Whether the input, its square and the sum are different narrow registers of one class.
fn square_regs(mf: &MFunc, [x, even, sum]: [Reg; 3]) -> bool {
    let narrow = ![sum, x, even].iter().any(|&r| mf.is_wide(r));
    let one_class = same_class_vregs(mf, x, even) && same_class_vregs(mf, sum, even);
    sum != x && narrow && one_class
}

// TRLC-LINKS: REQ-TC-053
/// The loop of [`square_pairs`] with `cnt` passes, its fill and its drain, for the body
/// `[load x, even = x * x, sum += even]`.
fn square_pairs_code(
    mf: &mut MFunc,
    (body, locs): (&[MI], &[MI]),
    (cnt, end): (Reg, u32),
) -> Vec<MI> {
    let (x, even) = (body[0].defs_uses().0[0], body[1].defs_uses().0[0]);
    // The pending product is read in the same cycle its register receives
    // the next odd sample (PGR 3-34). No second scratch register is needed.
    let twin = mf.vreg(Class::R);
    let load = body[0].clone();
    let square = MI::Multi(vec![body[1].clone(), load.clone()]);
    let copy = MI::Mov(None, twin, x);
    let mul = MI::Comp(None, Comp::Op2(Op2::FMul, twin, x, twin));
    let add = body[2].clone();
    let mut pending = add.clone();
    rename_reg(&mut pending, even, twin);
    for (r, mask) in bundle::loop_prefs(&[vec![&mul, &add, &load]]) {
        if let Reg::V(v) = r {
            mf.prefs.insert(v, mask);
        }
    }
    let absorb = MI::Multi(vec![pending.clone(), copy.clone()]);
    let mut code = vec![
        load.clone(),
        square.clone(),
        MI::Multi(vec![add.clone(), copy]),
        MI::Multi(vec![mul.clone(), load.clone()]),
        MI::Do(cnt, end),
    ];
    code.extend_from_slice(locs);
    code.extend([
        square.clone(),
        absorb.clone(),
        MI::Multi(vec![mul.clone(), add.clone(), load]),
        MI::LoopEnd(end),
        square,
        absorb,
        MI::Multi(vec![mul, add]),
        pending,
    ]);
    code
}

// TRLC-LINKS: REQ-TC-053
/// Pipeline a read-only masked gather with two alternating modifiers. The
/// next index can issue before the preceding load reads its modifier. Each
/// modifier has four cycles to settle and the additions remain serial.
fn gather_pairs(mf: &mut MFunc, span: LoopSpan, (body, locs): (&[MI], &[MI])) -> Option<()> {
    let [MI::Ld(age, _, Addr::PostImm(cursor, 1)), MI::Comp(None, Comp::Op2(Op2::Sub, diff, head, x)), MI::Comp(None, Comp::Op2(Op2::And, idx, y, mask)), MI::Mov(None, m, z), MI::Ld(val, _, Addr::PreM(base, offset)), MI::Comp(None, Comp::Op2(Op2::FAdd, sum, a, b))] =
        *body
    else {
        return None;
    };
    let chain = (x, y, z, offset) == (age, diff, idx, m);
    let sums = [(sum, val), (val, sum)].contains(&(a, b));
    let written = [age, diff, idx, m, val, sum];
    let regs: BTreeSet<Reg> = written
        .into_iter()
        .chain([head, mask, cursor, base])
        .collect();
    let plain = |&r: &Reg| r.is_virtual() && !mf.is_wide(r);
    if !(chain && sums) || regs.len() != 10 {
        return None;
    }
    if !written.iter().all(plain) {
        return None;
    }
    let n = const_reg(mf, span.cnt)?;
    if n < 13 || n % 2 == 0 {
        return None;
    }
    let cnt = Reg::LoopImm(u16::try_from((n - 3) / 2).ok()?);
    let alt = mf.vreg(mf.class_of(m)?);
    let code = gather_pairs_code((body, locs), (m, alt), (cnt, span.end))?;
    mf.insts.splice(span.d..=span.e, code);
    Some(())
}

// TRLC-LINKS: REQ-TC-053
/// The loop of [`gather_pairs`] with `cnt` passes, its fill and its drain: the modifiers `m`
/// and `alt` alternate.
fn gather_pairs_code(
    (body, locs): (&[MI], &[MI]),
    (m, alt): (Reg, Reg),
    (cnt, end): (Reg, u32),
) -> Option<Vec<MI>> {
    let [load, sub, and, set, read, add] = body else {
        return None;
    };
    let mut set_alt = set.clone();
    let mut read_alt = read.clone();
    rename_reg(&mut set_alt, m, alt);
    rename_reg(&mut read_alt, m, alt);
    let pair = |a: &MI, b: &MI| MI::Multi(vec![a.clone(), b.clone()]);
    // Prime one modifier, one masked offset and one raw age.
    let mut code = vec![
        load.clone(),
        sub.clone(),
        pair(and, load),
        pair(sub, set),
        pair(and, load),
        MI::Do(cnt, end),
    ];
    code.extend_from_slice(locs);
    code.extend([
        pair(sub, &set_alt),
        pair(and, read),
        pair(add, load),
        pair(sub, set),
        pair(and, &read_alt),
        pair(add, load),
        MI::LoopEnd(end),
        pair(sub, &set_alt),
        pair(and, read),
        pair(add, set),
        read_alt,
        add.clone(),
        read.clone(),
        add.clone(),
    ]);
    Some(code)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-427, REQ-TC-428
/// Rewrites the loop at `d..=e`; `None` if it was left alone, else the fallback loop's end
/// label when one was made.
pub(super) fn transform(
    mf: &mut MFunc,
    (d, e): (usize, usize),
    (cnt, end): (Reg, u32),
) -> Option<Option<u32>> {
    // A SIMD loop (crate::simd): `SimdOn; DO ..; SimdOff`. The trip-count test and the
    // counter arithmetic then go before SimdOn (a conditional branch in SIMD mode tests both
    // processing elements, PGR 4-94), and the fallback loop runs in its own SIMD region.
    let simd = is_simd_loop(mf, (d, e));
    let exit = loop_exit(mf, e, simd)?;
    let (mut body, locs) = body_ops(mf, d, e)?;
    fold_post_modify(mf, &mut body);
    postmod::fold_chains(mf, &mut body, &mut |_, _| None);
    if !pipeline_size(body.len()) {
        return None;
    }
    let mut cx = plan_cx(mf, (d, e, end), (cnt, simd));
    record_entry_twins(mf, (d, &body), &mut cx.ms);
    let (body, plan, twin_init) = choose_plan(mf, body, &cx)?;
    dump_plan(mf, end, &plan);
    let span = LoopSpan { d, e, cnt, end };
    super::mark(&super::PAIRED, end, false);
    let scalar = !simd && twin_init.is_none();
    let pairs = scalar && cx.vary && crate::target::five_stage();
    if pairs && sample_pairs(mf, span, (&body, &locs)).is_some() {
        super::mark(&super::PAIRED, end, true);
        mark_varied(end, true);
        return Some(None);
    }
    emit_plan(
        mf,
        PlannedLoop {
            span,
            simd,
            exit,
            body,
            locs,
            twin_init,
            plan,
        },
    )
}

// TRLC-LINKS: REQ-TC-052
/// Coalesces the copies that carry a value to the next iteration (`y = ..; ..; x = y`, with
/// `x` the loop-carried register): `y` becomes `x` and the copy goes. The copy would sit on
/// the recurrence (one more instruction per pass) and its anti dependences bound the
/// lifetimes of both registers; the phi copies of one-pole filters and of lane-paired
/// recurrences have this shape (crate::slp).
///
/// Conditions: both virtual registers of one class; `y` defined once in the body, before the
/// copy, by an operation defining nothing else that is not a pointer, never read before its
/// definition or after the copy, and not referenced outside the loop `d..=e`; `x` defined in
/// the body only by the copy and not read strictly between `y`'s definition and the copy
/// (it then holds the old value there). Every read of `y` then sees the same value as `x`.
fn coalesce_carried_copies(mf: &MFunc, body: &mut Vec<MI>, span: (usize, usize)) {
    coalesce_selected_copy(mf, body, span);
    let mut k = 0;
    while k < body.len() {
        match carried_copy(mf, (body, k), span) {
            Some((x, y)) => {
                body.remove(k);
                body.iter_mut().for_each(|mi| rename_reg(mi, y, x));
            }
            None => k += 1,
        }
    }
}

// TRLC-LINKS: REQ-TC-052
/// Coalesces `t = a; compare; IF cc t = ..; a = t` at the end of the body.
/// A compare may still read the old accumulator between its redundant
/// copy and the first conditional write: both registers agree until then.
fn coalesce_selected_copy(mf: &MFunc, body: &mut Vec<MI>, span: (usize, usize)) {
    let [ref before @ .., MI::Mov(None, t, a), MI::Comp(None, Comp::FComp(_, _)), MI::Mov(Some(cc), dest, src), MI::Mov(None, out, val)] =
        body[..]
    else {
        return;
    };
    if !crate::target::five_stage() || (dest, val, out) != (t, t, a) {
        return;
    }
    let touched = before.iter().any(|mi| super::touches_reg(mi, t));
    if touched || !same_class_vregs(mf, a, t) || referenced_outside(mf, t, span) {
        return;
    }
    let i = before.len();
    body[i + 2] = MI::Mov(Some(cc), a, if src == t { a } else { src });
    rename_reg(&mut body[i + 1], t, a);
    body.pop();
    body.remove(i);
}

// TRLC-LINKS: REQ-TC-052
/// The copy `x = y` at `k` if it can be coalesced ([`coalesce_carried_copies`]).
fn carried_copy(mf: &MFunc, (body, k): (&[MI], usize), span: (usize, usize)) -> Option<(Reg, Reg)> {
    let MI::Mov(None, x, y) = body[k] else {
        return None;
    };
    let ok = same_class_vregs(mf, x, y) && coalescible(body, k, (x, y));
    (ok && !referenced_outside(mf, y, span)).then_some((x, y))
}

// TRLC-LINKS: REQ-TC-052
/// `mi` with register `from` renamed `to`.
fn rename_reg(mi: &mut MI, from: Reg, to: Reg) {
    mi.map_regs(&mut |r, _| if r == from { to } else { r });
}

// TRLC-LINKS: REQ-TC-052
/// Whether an instruction outside `d..=e` refers to `r`.
fn referenced_outside(mf: &MFunc, r: Reg, (d, e): (usize, usize)) -> bool {
    let touches = |mi: &MI| {
        let (dd, uu) = mi.defs_uses();
        dd.contains(&r) || uu.contains(&r)
    };
    mf.insts
        .iter()
        .enumerate()
        .any(|(k, mi)| (k < d || k > e) && touches(mi))
}

// TRLC-LINKS: REQ-TC-052
/// Two different virtual registers of one class.
fn same_class_vregs(mf: &MFunc, x: Reg, y: Reg) -> bool {
    let virt = x.is_virtual() && y.is_virtual();
    virt && x != y && mf.class_of(x).is_some_and(|c| mf.class_of(y) == Some(c))
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-623
/// The register conditions of [`coalesce_carried_copies`] for the copy `x = y` at `k`.
/// Allows `y` to be defined by an unconditional first definition `j0` followed by optional
/// conditional refinements (e.g. `y = a; IF cc y = b; x = y`).
fn coalescible(body: &[MI], k: usize, (x, y): (Reg, Reg)) -> bool {
    let du: Vec<(Regs, Regs)> = body.iter().map(|m| m.defs_uses()).collect();
    let defs_of =
        |r: Reg| -> Vec<usize> { (0..body.len()).filter(|i| du[*i].0.contains(&r)).collect() };
    let ydefs = defs_of(y);
    let Some(&j0) = ydefs.first() else {
        return false;
    };
    if defs_of(x) != [k] || is_conditional(&body[j0]) {
        return false;
    }
    if ydefs
        .iter()
        .any(|&j| j >= k || !defines_only(&body[j], &du[j].0, y))
    {
        return false;
    }
    let reads =
        |r: Reg, range: std::ops::Range<usize>| range.into_iter().any(|i| du[i].1.contains(&r));
    !reads(y, 0..j0) && !reads(y, k + 1..body.len()) && !reads(x, j0 + 1..k)
}

// TRLC-LINKS: REQ-TC-623
/// Whether `mi` writes its destination only conditionally.
fn is_conditional(mi: &MI) -> bool {
    matches!(
        mi,
        MI::Comp(Some(_), _) | MI::Mov(Some(_), ..) | MI::LdC(..) | MI::StC(..)
    )
}

// TRLC-LINKS: REQ-TC-052
/// `mi` (not a bundle) writes `y` and at most a post-modified pointer (`defs` its
/// definitions).
fn defines_only(mi: &MI, defs: &[Reg], y: Reg) -> bool {
    let load = matches!(mi, MI::Ld(..));
    !matches!(mi, MI::Multi(_)) && defs.iter().all(|r| *r == y || load)
}

// TRLC-LINKS: REQ-TC-053
/// All registers defined or used outside `d..=e`.
fn regs_outside(mf: &MFunc, (d, e): (usize, usize)) -> BTreeSet<Reg> {
    let mut outside: BTreeSet<Reg> = BTreeSet::new();
    for (k, mi) in mf.insts.iter().enumerate() {
        if k >= d && k <= e {
            continue;
        }
        let (dd, uu) = mi.defs_uses();
        outside.extend(dd);
        outside.extend(uu);
    }
    outside
}

// TRLC-LINKS: REQ-TC-053
/// Records virtual registers whose first reference in `body` is a definition in `dd` and
/// that do not appear in `outside`.
fn record_local_defs(
    dd: Regs,
    outside: &BTreeSet<Reg>,
    (seen, local): (&mut BTreeSet<Reg>, &mut BTreeSet<Reg>),
) {
    for x in dd {
        if x.is_virtual() && !seen.contains(&x) && !outside.contains(&x) {
            local.insert(x);
        }
        seen.insert(x);
    }
}

// TRLC-LINKS: REQ-TC-053
/// Sorted list of virtual registers local to one iteration of `body`.
fn loop_local_regs(body: &[MI], outside: &BTreeSet<Reg>) -> Vec<Reg> {
    let mut seen: BTreeSet<Reg> = BTreeSet::new();
    let mut local: BTreeSet<Reg> = BTreeSet::new();
    for mi in body {
        let (dd, uu) = mi.defs_uses();
        seen.extend(uu);
        record_local_defs(dd, outside, (&mut seen, &mut local));
    }
    local.into_iter().collect()
}

// TRLC-LINKS: REQ-TC-053
/// The body with fresh virtual registers for values that live only inside one iteration
/// (first reference a definition, no reference outside the loop), so the fallback copy does
/// not lengthen their live ranges.
fn rename_locals(mf: &mut MFunc, body: &[MI], span: (usize, usize)) -> Vec<MI> {
    let outside = regs_outside(mf, span);
    let local = loop_local_regs(body, &outside);
    let mut map: BTreeMap<Reg, Reg> = BTreeMap::new();
    for r in &local {
        map.insert(*r, mf.vreg_like(*r));
    }
    body.iter()
        .map(|mi| {
            let mut m = mi.clone();
            m.map_regs(&mut |r, _| map.get(&r).copied().unwrap_or(r));
            m
        })
        .collect()
}

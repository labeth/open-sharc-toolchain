// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Register-aware Cone-Wave Swing Modulo Scheduler (`KSYN_SWING`, REQ-TC-911..913):
//! builds cone-local node orders, places ops in a backward cone-wave with guard anchors and
//! PM-first table placement off record rows, ranks feasible schedules with an exact
//! register/group evaluator matching `crate::color`, and repairs over-capacity rows locally.

pub(crate) mod addr_fix;
pub(crate) mod color_fix;
pub(crate) mod eval;
pub(crate) mod exit_fix;
mod order;
pub(crate) mod orient;
pub(crate) mod pack_repair;
pub(crate) mod packed;
mod pair;
mod pair_live;
mod pair_match;
pub(crate) mod prune;
pub(crate) mod reload_fix;
pub(crate) mod repair;
mod stage;
pub(crate) mod wave;

use eval::EvalScore;
use order::OrderKind;

use crate::ims::{Carry, Ims};
use crate::ir::Unit;
use crate::prep::Ctx;
use crate::rows::{Params, Rows};

/// Top distinct feasible schedules retained for local register repair.
const TOP_REPAIR: usize = 2;

/// Target description context, initiation interval, and scheduling parameters.
type SwingTarget<'c, 'a> = (&'c Ctx<'a>, i32, &'c Params);

/// Tight-packing pair-slack threshold at or below which composite pair units run first.
const TIGHT_PACK_SLACK: i32 = 6;
/// Maximum `file_excess + grp_excess` for an immediate `carry-patch` return without `build_fresh`.
const CARRY_FAST_EXCESS: usize = 40;
/// `file_excess` threshold above which loose-slack cone-wave invokes composite pair-unit rescue.
const PAIR_BLOWUP_EXCESS: usize = 200;

/// Deterministic pair-unit candidates tried at tight compute IIs:
/// `(order, place_mode, high_slack_match)`.
const PAIR_CANDIDATES: [(OrderKind, pair::PlaceMode, bool); 4] = [
    (OrderKind::LoadGrouped, pair::PlaceMode::FwdCone, false),
    (OrderKind::LoadGrouped, pair::PlaceMode::FwdCone, true),
    (OrderKind::Backward, pair::PlaceMode::BwdCone, false),
    (OrderKind::LoadGrouped, pair::PlaceMode::LstWave, true),
];

/// Deterministic candidate portfolio: `(order_kind, urgency_margin, use_opt_pref)`.
const CANDIDATES: [(OrderKind, i32, bool); 8] = [
    (OrderKind::LoadGrouped, 0, true),
    (OrderKind::LoadGrouped, 4, true),
    (OrderKind::LoadGrouped, 12, true),
    (OrderKind::Backward, 4, true),
    (OrderKind::SplitAware, 8, true),
    (OrderKind::LoadGrouped, 0, false),
    (OrderKind::Backward, 4, false),
    (OrderKind::LlosaSms, 4, false),
];

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-913
/// Build a swing-scheduled `Ims` at `ii` (before `split_loads`, ready for `carry_placed`,
/// `split_loads`, and `color`). When `carry` holds a prior placement of the same `Desc`
/// (e.g. after `Why::Apart`), patches it in place under the new `p` and keeps whichever of
/// the patched carry or fresh portfolio scores best.
pub(crate) fn build<'c, 'a>(
    cx: &'c Ctx<'a>,
    (ii, p): (i32, &'c Params),
    (carry, log): (Option<&Carry>, bool),
) -> Result<Ims<'c, 'a>, String> {
    let tgt = (cx, ii, p);
    let is_rewrite = carry.is_some_and(|c| c.aligned(&cx.d.stmts).iter().any(Option::is_none));
    let patched = crate::phase::time(crate::phase::Phase::Carry, || try_carry(tgt, carry, log));
    if carry_good_enough(&patched, p.apart.is_empty() || is_rewrite) {
        return Ok(patched.expect("checked").0);
    }
    let skip_fallback = patched.is_some();
    match build_fresh(cx, (ii, p), (log, skip_fallback)) {
        Ok((s, sc)) => Ok(best_of(patched, (s, sc))),
        Err(note) => patched.map(|(s, _)| s).ok_or(note),
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-971, REQ-TC-973
/// Whether a carried patch is already colourable, close enough to capacity (`<= 40`), or a
/// conflict-free incremental reload patch (`apart_empty`, skipping redundant fresh rebuilds).
fn carry_good_enough(patched: &Option<(Ims<'_, '_>, EvalScore)>, apart_empty: bool) -> bool {
    let Some((ps, sc)) = patched.as_ref() else {
        return false;
    };
    if eval::fits_color_bounds(*sc) && color_fix::is_colorable(ps) {
        return true;
    }
    sc.0 == 0 && (sc.1 <= CARRY_FAST_EXCESS || apart_empty)
}

// TRLC-LINKS: REQ-TC-913
/// Attempt carry-preserving patch by aligning `carry` onto `cx.d.stmts` (preserving shared
/// ops across `Apart`, `Again`, `Full`, and `Address` repair rounds).
fn try_carry<'c, 'a>(
    (cx, ii, p): SwingTarget<'c, 'a>,
    carry: Option<&Carry>,
    log: bool,
) -> Option<(Ims<'c, 'a>, EvalScore)> {
    let prev = carry?.aligned(&cx.d.stmts);
    if prev.len() != cx.g.ops.len() {
        return None;
    }
    let (s, sc) = repair::patch_carry(cx, (ii, p), &prev)?;
    if log {
        eprintln!("swing {ii}: carry-patch -> {sc:?}");
    }
    Some((s, sc))
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-918
/// Pick the better schedule between an optional patched carry and a fresh schedule,
/// preferring a proven-colourable schedule over an uncolourable one.
fn best_of<'c, 'a>(
    patched: Option<(Ims<'c, 'a>, EvalScore)>,
    fresh: (Ims<'c, 'a>, EvalScore),
) -> Ims<'c, 'a> {
    let Some((ps, psc)) = patched else {
        return fresh.0;
    };
    let pok = eval::fits_color_bounds(psc) && color_fix::is_colorable(&ps);
    let fok = eval::fits_color_bounds(fresh.1) && color_fix::is_colorable(&fresh.0);
    if (!pok, psc) <= (!fok, fresh.1) {
        ps
    } else {
        fresh.0
    }
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-913
/// Run the fresh cone-wave portfolio (+ eviction fallbacks unless `skip_fallback`) and
/// repair the top candidates.
fn build_fresh<'c, 'a>(
    cx: &'c Ctx<'a>,
    (ii, p): (i32, &'c Params),
    (log, skip_fallback): (bool, bool),
) -> Result<(Ims<'c, 'a>, EvalScore), String> {
    let tgt = (cx, ii, p);
    let anchors = swing_anchors(cx, ii, p);
    let opt_pref = orient::opt_mul_alu_pref(cx, &p.apart);
    let slack_pref = orient::slack_mul_alu_pref(cx, ii, &p.apart);
    let mut top: Vec<(Ims<'c, 'a>, EvalScore)> = Vec::new();
    let mut notes = (
        String::new(),
        String::from("swing: recurrence leaves a node no time"),
    );
    run_portfolio(
        tgt,
        (&anchors, &opt_pref, &slack_pref),
        (&mut top, &mut notes),
    );
    if top.is_empty() && !skip_fallback {
        run_fallbacks(
            tgt,
            (&anchors, &opt_pref, &slack_pref),
            (&mut top, &mut notes),
        );
    }
    if top.is_empty() {
        log_first_fail(ii, &notes.0, log);
        return Err(notes.1);
    }
    Ok(pick_repaired(top, ii, log))
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-913, REQ-TC-973
/// Run the deterministic cone-wave and composite pair-unit portfolio (stopping early on
/// zero overflow); prioritizes pre-matched pair units when compute packing slack is tight and
/// skips redundant cone-wave sweeps when the tightest cone-wave candidate cannot place.
fn run_portfolio<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, opt_pref, slack_pref): (&[Option<i32>], &[u16], &[u16]),
    (top, notes): (&mut Vec<(Ims<'c, 'a>, EvalScore)>, &mut (String, String)),
) {
    let slack = orient::pack_slack(tgt.0, tgt.1, opt_pref);
    let (done, cone_ok) = run_primary_portfolio(tgt, (anchors, opt_pref, slack), (top, notes));
    if done || !cone_ok {
        return;
    }
    if slack_pref != opt_pref {
        run_slack_candidates(tgt, (anchors, slack_pref), (top, notes));
    }
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-973
/// Run pair-unit and cone-wave candidates in tight-slack or cone-first order; returns
/// `(zero_overflow_done, cone_wave_placed_any)`.
fn run_primary_portfolio<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, opt_pref, slack): (&[Option<i32>], &[u16], i32),
    (top, notes): (&mut Vec<(Ims<'c, 'a>, EvalScore)>, &mut (String, String)),
) -> (bool, bool) {
    if slack <= TIGHT_PACK_SLACK {
        return run_tight_primary(tgt, (anchors, opt_pref, slack), (top, notes));
    }
    run_loose_primary(tgt, (anchors, opt_pref), (top, notes))
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-973
/// Tight-slack primary portfolio: pair units first, then cone-wave only if the first cone-wave
/// probe succeeds (avoiding 24+ failing `wave::run` eviction exhaustions).
fn run_tight_primary<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, opt_pref, slack): (&[Option<i32>], &[u16], i32),
    (top, notes): (&mut Vec<(Ims<'c, 'a>, EvalScore)>, &mut (String, String)),
) -> (bool, bool) {
    let done = run_pair_candidates(tgt, (anchors, opt_pref), (top, notes));
    if done || (slack < 5 && !top.is_empty()) {
        return (done, false);
    }
    run_cone_candidates_probed(tgt, (anchors, opt_pref, slack <= 2), (top, notes))
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-973, REQ-TC-977
/// Loose-slack primary portfolio: run all cone-wave candidates first, also running composite
/// pair-unit candidates when cone-wave failed to place or left large file overflow (`> 40`,
/// e.g. DM-bus wrap collisions on 2-cycle SHARC+ kernels).
fn run_loose_primary<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, opt_pref): (&[Option<i32>], &[u16]),
    (top, notes): (&mut Vec<(Ims<'c, 'a>, EvalScore)>, &mut (String, String)),
) -> (bool, bool) {
    let (done, placed) = run_cone_slice(tgt, (anchors, opt_pref), (&CANDIDATES, top, notes));
    if done {
        return (true, placed);
    }
    let need_pair = top.is_empty() || top[0].1 .2 > PAIR_BLOWUP_EXCESS;
    let pdone = need_pair && run_pair_candidates(tgt, (anchors, opt_pref), (top, notes));
    (pdone, placed)
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-973
/// Probe `CANDIDATES[0]` first; when it fails to place (and either `top` is already non-empty or
/// `probe_only` is set at ultra-tight slack), skip the remaining 7 cone-wave candidates.
fn run_cone_candidates_probed<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, opt_pref, probe_only): (&[Option<i32>], &[u16], bool),
    (top, notes): (&mut Vec<(Ims<'c, 'a>, EvalScore)>, &mut (String, String)),
) -> (bool, bool) {
    let probe_a = if probe_only {
        &anchors[..anchors.len().min(1)]
    } else {
        anchors
    };
    let (done, ok0) = run_cone_slice(tgt, (probe_a, opt_pref), (&CANDIDATES[..1], top, notes));
    if done {
        return (true, ok0);
    }
    let stop_on_miss = probe_only || !top.is_empty();
    if !ok0 && stop_on_miss {
        return (false, false);
    }
    let (done2, ok1) = run_cone_slice(tgt, (anchors, opt_pref), (&CANDIDATES[1..], top, notes));
    (done2, ok0 || ok1)
}

/// Candidate slice and mutable `(top, notes)` accumulators for cone-wave sweeps.
type ConeBatch<'b, 'c, 'a> = (
    &'b [(OrderKind, i32, bool)],
    &'b mut Vec<(Ims<'c, 'a>, EvalScore)>,
    &'b mut (String, String),
);

// TRLC-LINKS: REQ-TC-911, REQ-TC-912
/// Run a slice of cone-wave candidates; returns `(zero_overflow_done, placed_any)`.
fn run_cone_slice<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, opt_pref): (&[Option<i32>], &[u16]),
    (cands, top, notes): ConeBatch<'_, 'c, 'a>,
) -> (bool, bool) {
    let mut placed = false;
    for &(kind, margin, use_opt) in cands {
        let pref = use_opt.then_some(opt_pref);
        let res = try_candidate(tgt, anchors, (kind, margin, pref));
        placed |= res.is_ok();
        if accept_candidate(res, top, notes) {
            return (true, placed);
        }
    }
    (false, placed)
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-970, REQ-TC-1064
/// Run pre-matched composite `(Mul, Alu)` pair-unit candidates; `true` on zero-overflow exit.
fn run_pair_candidates<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, opt_pref): (&[Option<i32>], &[u16]),
    (top, notes): (&mut Vec<(Ims<'c, 'a>, EvalScore)>, &mut (String, String)),
) -> bool {
    let mut memo = pair::Matched::new();
    for &(kind, mode, high_slack) in &PAIR_CANDIDATES {
        let res = try_pair_candidate(
            tgt,
            (anchors, &mut memo),
            (kind, mode, high_slack, opt_pref),
        );
        if accept_candidate(res, top, notes) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-970, REQ-TC-973, REQ-TC-1064
/// Try one composite pair-unit `(kind, mode, high_slack, opt_pref)` across `anchors`, trying
/// the unanchored (`None`) guard first for forward waves so tight IIs do not burn seconds
/// exhausting anchored stages before reaching `None`.
fn try_pair_candidate<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, memo): (&[Option<i32>], &mut pair::Matched),
    (kind, mode, high_slack, opt_pref): (OrderKind, pair::PlaceMode, bool, &[u16]),
) -> Result<(Ims<'c, 'a>, EvalScore), String> {
    let mut note = String::from("swing: pair-unit placement failed");
    let exit_g = tgt.0.d.exit_guard();
    for anchor in pair_anchor_order(anchors, mode, exit_g) {
        let Some(mut s) = make_ims(tgt, anchor, Some(opt_pref)) else {
            continue;
        };
        let ord = order::compute(&s, kind);
        let placed = crate::phase::time(crate::phase::Phase::PairPlace, || {
            pair::run(
                &mut s,
                (opt_pref, mode, high_slack),
                (&ord, (kind, anchor), memo),
            )
        });
        if placed {
            return Ok(finalize_candidate(s));
        }
        note = format!("pair anchor {anchor:?}: {}", wave::diagnose_fail(&s));
    }
    Err(note)
}

// TRLC-LINKS: REQ-TC-970, REQ-TC-973, REQ-TC-919
/// Anchor try order for `mode`: unanchored `None` first for forward modes (`FwdCone`, `LstWave`)
/// on non-exit kernels; anchored mid-iteration split first on exit-guard kernels and `BwdCone`.
fn pair_anchor_order(
    anchors: &[Option<i32>],
    mode: pair::PlaceMode,
    exit_guard: bool,
) -> Vec<Option<i32>> {
    if anchors.len() <= 1 {
        return anchors.to_vec();
    }
    if mode == pair::PlaceMode::BwdCone || exit_guard {
        return vec![anchors[0], None];
    }
    let mut out = vec![None];
    out.extend(anchors.iter().copied().filter(Option::is_some));
    out
}

// TRLC-LINKS: REQ-TC-912
/// Try slack-partition cone-wave candidates when `slack_pref` differs from `opt_pref`.
fn run_slack_candidates<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, slack_pref): (&[Option<i32>], &[u16]),
    (top, notes): (&mut Vec<(Ims<'c, 'a>, EvalScore)>, &mut (String, String)),
) {
    let extra = [
        (OrderKind::LoadGrouped, 0),
        (OrderKind::LoadGrouped, 4),
        (OrderKind::Backward, 4),
    ];
    for (kind, margin) in extra {
        let res = try_candidate(tgt, anchors, (kind, margin, Some(slack_pref)));
        if accept_candidate(res, top, notes) {
            return;
        }
    }
}

// TRLC-LINKS: REQ-TC-911
/// Log the first failing candidate diagnostic under `KSYN_CLIMBLOG`.
fn log_first_fail(ii: i32, first: &str, log: bool) {
    if log && !first.is_empty() {
        eprintln!("swing {ii}: first-fail {first}");
    }
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-913, REQ-TC-973
/// Run bounded eviction fallbacks when every cone-wave candidate failed to place; skipped at
/// ultra-tight slack (`<= 2`) where composite pair units already failed to pack.
fn run_fallbacks<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, opt_pref, slack_pref): (&[Option<i32>], &[u16], &[u16]),
    (top, notes): (&mut Vec<(Ims<'c, 'a>, EvalScore)>, &mut (String, String)),
) {
    if orient::pack_slack(tgt.0, tgt.1, opt_pref) <= 2 {
        return;
    }
    let mut prefs: Vec<Option<&[u16]>> = vec![Some(opt_pref)];
    if slack_pref != opt_pref {
        prefs.push(Some(slack_pref));
    }
    prefs.push(None);
    for pref in prefs {
        let res = try_evict_fallback(tgt, anchors, pref);
        if accept_candidate(res, top, notes) || !top.is_empty() {
            return;
        }
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-918
/// Repair top candidates when the best raw schedule overflows bounds or fails exact colouring.
fn pick_repaired<'c, 'a>(
    top: Vec<(Ims<'c, 'a>, EvalScore)>,
    ii: i32,
    log: bool,
) -> (Ims<'c, 'a>, EvalScore) {
    let raw_sc = top[0].1;
    if eval::fits_color_bounds(raw_sc) && color_fix::is_colorable(&top[0].0) {
        return top.into_iter().next().expect("non-empty top");
    }
    let (s, sc) = crate::phase::time(crate::phase::Phase::PlaceRepair, || repair_candidates(top));
    if log {
        eprintln!("swing {ii}: repair {raw_sc:?} -> {sc:?}");
    }
    (s, sc)
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-918
/// Run local register & UNSAT-core repair on each candidate in `top`, stopping on colourability.
fn repair_candidates<'c, 'a>(top: Vec<(Ims<'c, 'a>, EvalScore)>) -> (Ims<'c, 'a>, EvalScore) {
    let mut best: Option<(Ims<'c, 'a>, EvalScore, bool)> = None;
    for (mut s, _) in top {
        let sc = repair::repair(&mut s);
        let ok = eval::fits_color_bounds(sc) && color_fix::is_colorable(&s);
        if best.as_ref().is_none_or(|b| (!ok, sc) < (!b.2, b.1)) {
            best = Some((s, sc, ok));
        }
        if ok {
            break;
        }
    }
    let (s, sc, _) = best.expect("non-empty top");
    (s, sc)
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-913
/// Tight-II feasibility fallback tried only when every cone-wave candidate failed to place:
/// tries both `backward = true` and `backward = false` with partner-preferring `Ims::run`.
fn try_evict_fallback<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    anchors: &[Option<i32>],
    opt_pref: Option<&[u16]>,
) -> Result<(Ims<'c, 'a>, EvalScore), String> {
    let mut note = String::from("swing: fallback eviction failed");
    for &anchor in anchors {
        match try_evict_anchor(tgt, anchor, opt_pref) {
            Ok(got) => return Ok(got),
            Err(Some(msg)) => note = msg,
            Err(None) => {}
        }
    }
    Err(note)
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-913
/// Try eviction fallback at one `anchor` with `backward = true` then `false`.
fn try_evict_anchor<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    anchor: Option<i32>,
    opt_pref: Option<&[u16]>,
) -> Result<(Ims<'c, 'a>, EvalScore), Option<String>> {
    let mut note = None;
    for backward in [true, false] {
        if !backward && anchor.is_none() {
            continue;
        }
        let Some(mut s) = make_ims(tgt, anchor, opt_pref) else {
            continue;
        };
        if crate::phase::time(crate::phase::Phase::Evict, || {
            wave::run_evict_only(&mut s, backward)
        }) {
            return Ok(finalize_candidate(s));
        }
        note = Some(format!(
            "fallback anchor {anchor:?} bw={backward}: {}",
            wave::diagnose_fail(&s)
        ));
    }
    Err(note)
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912
/// Construct `Ims` at `(ii, anchor)` with optional hard `optMF` partition enabled on `Rows`.
fn make_ims<'c, 'a>(
    (cx, ii, p): SwingTarget<'c, 'a>,
    anchor: Option<i32>,
    opt_pref: Option<&[u16]>,
) -> Option<Ims<'c, 'a>> {
    let mut rows = Rows::new(cx, p, ii);
    if let Some(pref) = opt_pref {
        rows.set_opt_pref(pref.to_vec());
    }
    Ims::new(rows, anchor)
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-913, REQ-TC-919
/// Apply cheap stage shifts, balanced MF orientation, and exact pressure evaluation to `s`.
fn finalize_candidate<'c, 'a>(mut s: Ims<'c, 'a>) -> (Ims<'c, 'a>, EvalScore) {
    addr_fix::center_schedule_stage(&mut s);
    stage::shift(&mut s);
    orient::refresh_hints(&mut s);
    let sc = eval::evaluate(&s).score;
    (s, sc)
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-913
/// Insert one candidate into `top` (sorted, capped at `TOP_REPAIR`); `true` when zero overflow.
fn accept_candidate<'c, 'a>(
    res: Result<(Ims<'c, 'a>, EvalScore), String>,
    top: &mut Vec<(Ims<'c, 'a>, EvalScore)>,
    notes: &mut (String, String),
) -> bool {
    match res {
        Ok((s, sc)) => {
            let done =
                eval::fits_color_bounds(sc) && color_fix::greedy_colorable(&eval::evaluate(&s));
            insert_top(top, (s, sc));
            done
        }
        Err(note) => {
            if notes.0.is_empty() {
                notes.0 = note.clone();
            }
            notes.1 = note;
            false
        }
    }
}

// TRLC-LINKS: REQ-TC-913
/// Keep up to `TOP_REPAIR` lowest-scoring distinct candidates in ascending [`EvalScore`] order.
fn insert_top<'c, 'a>(top: &mut Vec<(Ims<'c, 'a>, EvalScore)>, cand: (Ims<'c, 'a>, EvalScore)) {
    if top.iter().any(|b| b.1 == cand.1) {
        return;
    }
    let pos = top.iter().position(|b| cand.1 < b.1).unwrap_or(top.len());
    top.insert(pos, cand);
    top.truncate(TOP_REPAIR);
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-919
/// Guard anchor times tried in deterministic order (`None` alone when the loop has no guard).
/// On exit-guard descriptions, places mid-iteration anchors first so pre-guard and post-guard
/// subgraphs fit cleanly inside one stage (`0..ii`) without overlapping across iterations.
fn swing_anchors(cx: &Ctx, ii: i32, p: &Params) -> Vec<Option<i32>> {
    let has_guard = (0..cx.g.ops.len()).any(|o| cx.unit(o) == Unit::Call);
    if !has_guard {
        return vec![None];
    }
    if cx.d.exit_guard() {
        return exit_swing_anchors(cx, ii, p);
    }
    let tail = cx.m.call_tail() + 1;
    let mut out = Vec::with_capacity(3);
    if p.stages >= 2 {
        out.push(Some(2 * ii - tail));
    }
    out.push(Some(ii - tail));
    out.push(None);
    out
}

// TRLC-LINKS: REQ-TC-919, REQ-TC-1012
/// Guard anchor times for exit-guard descriptions: tries the 2-stage cross-overlap anchor first
/// when `pre_need + post_need + 4 > ii` (so post-guard ALUs can pack onto pre-guard Muls across
/// stages), otherwise tries the balanced 1-stage midpoint, boundary splits, 2-stage, and free.
fn exit_swing_anchors(cx: &Ctx, ii: i32, p: &Params) -> Vec<Option<i32>> {
    let Some(g) = (0..cx.g.ops.len()).find(|&o| cx.unit(o) == Unit::Call) else {
        return vec![None];
    };
    let (pre_need, post_need) = exit_half_demands(cx, g);
    let hi = (ii - 1).max(1);
    let a_pre = pre_need.clamp(1, hi);
    let a_post = (ii - post_need).clamp(1, hi);
    let a_mid = ((a_pre + a_post) / 2).clamp(1, hi);
    let mut out = Vec::with_capacity(6);
    if p.stages >= 2 && pre_need + post_need + 4 > ii {
        push_unique_anchor(&mut out, Some(ii + a_mid));
    }
    for a in [Some(a_mid), Some(a_pre), Some(a_post)] {
        push_unique_anchor(&mut out, a);
    }
    if p.stages >= 2 {
        push_unique_anchor(&mut out, Some(ii + a_mid));
    }
    out.push(None);
    out
}

// TRLC-LINKS: REQ-TC-919
/// Append guard anchor `a` to `out` if not already present.
fn push_unique_anchor(out: &mut Vec<Option<i32>>, a: Option<i32>) {
    if !out.contains(&a) {
        out.push(a);
    }
}

// TRLC-LINKS: REQ-TC-919
/// Estimate `(pre_guard_rows, post_guard_rows)` needed on each side of exit guard `g`.
fn exit_half_demands(cx: &Ctx, g: usize) -> (i32, i32) {
    (pre_guard_rows(cx, g), post_guard_rows(cx, g))
}

// TRLC-LINKS: REQ-TC-919
/// Estimate rows needed before exit guard `g` from compute counts and critical latency depth.
fn pre_guard_rows(cx: &Ctx, g: usize) -> i32 {
    let depth_g = exit_guard_depth(cx, g);
    let (mut pm, mut pa, mut pl) = (0i32, 0i32, 0i32);
    for o in 0..g {
        match cx.unit(o) {
            Unit::Mul => pm += 1,
            Unit::Alu => pa += 1,
            Unit::Move => pl += 1,
            Unit::Sel => pl += 2,
            _ => {}
        }
    }
    (pm.max(pa) + pl + 2).max(depth_g + 1)
}

// TRLC-LINKS: REQ-TC-919, REQ-TC-1012
/// Estimate rows needed after exit guard `g` from post-guard compute, DM memory, and latency depth.
fn post_guard_rows(cx: &Ctx, g: usize) -> i32 {
    let depth = post_guard_depth(cx, g);
    let (mut qm, mut qa, mut qdm) = (0i32, 0i32, 0i32);
    for o in (g + 1)..cx.g.ops.len() {
        match cx.unit(o) {
            Unit::Mul => qm += 1,
            Unit::Alu => qa += 1,
            Unit::Mem | Unit::Via | Unit::Gather => qdm += post_dm_weight(cx, o),
            _ => {}
        }
    }
    qm.max(qa).max(qdm).max(depth + 1).max(1)
}

// TRLC-LINKS: REQ-TC-1012
/// Latency-weighted longest same-iteration path from exit guard `g` to any post-guard op.
fn post_guard_depth(cx: &Ctx, g: usize) -> i32 {
    let n = cx.g.ops.len();
    let mut d = vec![0i32; n];
    for o in g..n {
        let same_iter_later = cx.outs[o]
            .iter()
            .map(|&ei| cx.g.edges[ei])
            .filter(|e| e.dist == 0 && e.to > o);
        for e in same_iter_later {
            d[e.to] = d[e.to].max(d[o] + e.lat);
        }
    }
    d[g + 1..].iter().copied().max().unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-919
/// Post-guard DM-bus row weight of one memory/via/gather op `o`.
fn post_dm_weight(cx: &Ctx, o: usize) -> i32 {
    let dm_only =
        crate::rows::region_of(cx, o).is_some_and(|r| cx.d.regions[r].bus == crate::desc::Bus::Dm);
    i32::from(dm_only) + i32::from(cx.unit(o) != Unit::Mem)
}

// TRLC-LINKS: REQ-TC-919
/// Latency-weighted longest same-iteration path to exit guard `g`.
fn exit_guard_depth(cx: &Ctx, g: usize) -> i32 {
    let mut d = vec![0i32; cx.g.ops.len()];
    for o in 0..=g {
        relax_guard_edges(cx, (o, g), &mut d);
    }
    d[g]
}

// TRLC-LINKS: REQ-TC-919
/// Relax same-iteration outgoing edges of node `o` toward exit guard `g`.
fn relax_guard_edges(cx: &Ctx, (o, g): (usize, usize), d: &mut [i32]) {
    for &ei in &cx.outs[o] {
        let e = cx.g.edges[ei];
        if e.dist == 0 && e.to > o && e.to <= g {
            d[e.to] = d[e.to].max(d[o] + e.lat);
        }
    }
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-913, REQ-TC-977
/// Try one `(kind, margin, opt_pref)` across `anchors`, returning immediately on the first
/// feasible schedule with `file_excess <= CARRY_FAST_EXCESS`, or the best anchor when the
/// first feasible anchor leaves large file overflow (e.g. DM-saturated multi-stage wrap).
fn try_candidate<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    anchors: &[Option<i32>],
    cfg: (OrderKind, i32, Option<&[u16]>),
) -> Result<(Ims<'c, 'a>, EvalScore), String> {
    let mut note = String::from("swing: recurrence leaves a node no time");
    let mut best: Option<(Ims<'c, 'a>, EvalScore)> = None;
    for &anchor in anchors {
        let cand = match run_one_anchor(tgt, anchor, cfg) {
            Ok(cand) => cand,
            Err(msg) => {
                note = msg.unwrap_or(note);
                continue;
            }
        };
        let good = cand.1 .2 <= CARRY_FAST_EXCESS;
        update_best_candidate(&mut best, cand);
        if good {
            break;
        }
    }
    best.ok_or(note)
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-913, REQ-TC-977
/// Run one cone-wave candidate at `anchor`; `Err(None)` if `Ims::new` rejected the anchor.
fn run_one_anchor<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    anchor: Option<i32>,
    (kind, margin, opt_pref): (OrderKind, i32, Option<&[u16]>),
) -> Result<(Ims<'c, 'a>, EvalScore), Option<String>> {
    let Some(mut s) = make_ims(tgt, anchor, opt_pref) else {
        return Err(None);
    };
    let ord = order::compute(&s, kind);
    if crate::phase::time(crate::phase::Phase::Wave, || {
        wave::run(&mut s, &ord, (opt_pref, margin))
    }) {
        return Ok(finalize_candidate(s));
    }
    Err(Some(format!(
        "anchor {anchor:?}: {}",
        wave::diagnose_fail(&s)
    )))
}

// TRLC-LINKS: REQ-TC-977
/// Keep `cand` in `best` if `best` is empty or `cand` has a strictly better [`EvalScore`].
fn update_best_candidate<'c, 'a>(
    best: &mut Option<(Ims<'c, 'a>, EvalScore)>,
    cand: (Ims<'c, 'a>, EvalScore),
) {
    if best.as_ref().is_none_or(|b| cand.1 < b.1) {
        *best = Some(cand);
    }
}

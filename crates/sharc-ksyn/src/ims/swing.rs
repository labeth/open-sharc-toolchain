// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Register-aware Cone-Wave Swing Modulo Scheduler (`KSYN_SWING`, REQ-TC-911..913):
//! builds cone-local node orders, places ops in a backward cone-wave with guard anchors and
//! PM-first table placement off record rows, ranks feasible schedules with an exact
//! register/group evaluator matching `crate::color`, and repairs over-capacity rows locally.

pub(crate) mod addr_fix;
pub(crate) mod color_fix;
pub(crate) mod eval;
mod order;
pub(crate) mod orient;
pub(crate) mod pack_repair;
mod pair;
mod pair_live;
mod pair_match;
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
    let patched = try_carry(tgt, carry, log);
    if carry_good_enough(&patched) {
        return Ok(patched.expect("checked").0);
    }
    let skip_fallback = patched.is_some();
    match build_fresh(cx, (ii, p), (log, skip_fallback)) {
        Ok((s, sc)) => Ok(best_of(patched, (s, sc))),
        Err(note) => patched.map(|(s, _)| s).ok_or(note),
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-971
/// Whether a carried patch is already colourable or close enough to capacity (with no new
/// `apart` constraints) that rebuilding from scratch cannot beat incremental reload repair.
fn carry_good_enough(patched: &Option<(Ims<'_, '_>, EvalScore)>) -> bool {
    let Some((ps, sc)) = patched.as_ref() else {
        return false;
    };
    if eval::fits_color_bounds(*sc) && color_fix::is_colorable(ps) {
        return true;
    }
    sc.0 == 0 && sc.1 <= CARRY_FAST_EXCESS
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

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-913
/// Run the deterministic cone-wave and composite pair-unit portfolio (stopping early on
/// zero overflow); prioritizes pre-matched pair units when compute packing slack is tight.
fn run_portfolio<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, opt_pref, slack_pref): (&[Option<i32>], &[u16], &[u16]),
    (top, notes): (&mut Vec<(Ims<'c, 'a>, EvalScore)>, &mut (String, String)),
) {
    let slack = orient::pack_slack(tgt.0, tgt.1, opt_pref);
    if run_primary_portfolio(tgt, (anchors, opt_pref, slack), (top, notes)) {
        return;
    }
    if slack_pref != opt_pref {
        run_slack_candidates(tgt, (anchors, slack_pref), (top, notes));
    }
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912
/// Run pair-unit and cone-wave candidates in tight-slack or cone-first order.
fn run_primary_portfolio<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, opt_pref, slack): (&[Option<i32>], &[u16], i32),
    (top, notes): (&mut Vec<(Ims<'c, 'a>, EvalScore)>, &mut (String, String)),
) -> bool {
    if slack <= TIGHT_PACK_SLACK {
        let done = run_pair_candidates(tgt, (anchors, opt_pref), (top, notes));
        if done || (slack < 5 && !top.is_empty()) {
            return done;
        }
        return run_cone_candidates(tgt, (anchors, opt_pref), (top, notes));
    }
    run_cone_candidates(tgt, (anchors, opt_pref), (top, notes))
        || (top.is_empty() && run_pair_candidates(tgt, (anchors, opt_pref), (top, notes)))
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912
/// Run the standard cone-wave candidate list; `true` on early zero-overflow exit.
fn run_cone_candidates<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, opt_pref): (&[Option<i32>], &[u16]),
    (top, notes): (&mut Vec<(Ims<'c, 'a>, EvalScore)>, &mut (String, String)),
) -> bool {
    for &(kind, margin, use_opt) in &CANDIDATES {
        let pref = use_opt.then_some(opt_pref);
        let res = try_candidate(tgt, anchors, (kind, margin, pref));
        if accept_candidate(res, top, notes) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-970
/// Run pre-matched composite `(Mul, Alu)` pair-unit candidates; `true` on zero-overflow exit.
fn run_pair_candidates<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, opt_pref): (&[Option<i32>], &[u16]),
    (top, notes): (&mut Vec<(Ims<'c, 'a>, EvalScore)>, &mut (String, String)),
) -> bool {
    for &(kind, mode, high_slack) in &PAIR_CANDIDATES {
        let res = try_pair_candidate(tgt, anchors, (kind, mode, high_slack, opt_pref));
        if accept_candidate(res, top, notes) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-970
/// Try one composite pair-unit `(kind, mode, high_slack, opt_pref)` across `anchors`.
fn try_pair_candidate<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    anchors: &[Option<i32>],
    (kind, mode, high_slack, opt_pref): (OrderKind, pair::PlaceMode, bool, &[u16]),
) -> Result<(Ims<'c, 'a>, EvalScore), String> {
    let mut note = String::from("swing: pair-unit placement failed");
    for &anchor in anchors {
        let Some(mut s) = make_ims(tgt, anchor, Some(opt_pref)) else {
            continue;
        };
        let ord = order::compute(&s, kind);
        if pair::run(&mut s, &ord, (opt_pref, mode, high_slack)) {
            return Ok(finalize_candidate(s));
        }
        note = format!("pair anchor {anchor:?}: {}", wave::diagnose_fail(&s));
    }
    Err(note)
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

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-913
/// Run bounded eviction fallbacks when every cone-wave candidate failed to place.
fn run_fallbacks<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    (anchors, opt_pref, slack_pref): (&[Option<i32>], &[u16], &[u16]),
    (top, notes): (&mut Vec<(Ims<'c, 'a>, EvalScore)>, &mut (String, String)),
) {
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
    let (s, sc) = repair_candidates(top);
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
        if wave::run_evict_only(&mut s, backward) {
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

// TRLC-LINKS: REQ-TC-911, REQ-TC-913
/// Apply cheap stage shifts, balanced MF orientation, and exact pressure evaluation to `s`.
fn finalize_candidate<'c, 'a>(mut s: Ims<'c, 'a>) -> (Ims<'c, 'a>, EvalScore) {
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

// TRLC-LINKS: REQ-TC-911
/// Guard anchor times tried in deterministic order (`None` alone when the loop has no guard).
fn swing_anchors(cx: &Ctx, ii: i32, p: &Params) -> Vec<Option<i32>> {
    let has_guard = (0..cx.g.ops.len()).any(|o| cx.unit(o) == Unit::Call);
    if !has_guard {
        return vec![None];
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

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-913
/// Try one `(kind, margin, opt_pref)` across `anchors`, returning the first feasible schedule
/// scored by the exact evaluator.
fn try_candidate<'c, 'a>(
    tgt: SwingTarget<'c, 'a>,
    anchors: &[Option<i32>],
    (kind, margin, opt_pref): (OrderKind, i32, Option<&[u16]>),
) -> Result<(Ims<'c, 'a>, EvalScore), String> {
    let mut note = String::from("swing: recurrence leaves a node no time");
    for &anchor in anchors {
        let Some(mut s) = make_ims(tgt, anchor, opt_pref) else {
            continue;
        };
        let ord = order::compute(&s, kind);
        if wave::run(&mut s, &ord, (opt_pref, margin)) {
            return Ok(finalize_candidate(s));
        }
        note = format!("anchor {anchor:?}: {}", wave::diagnose_fail(&s));
    }
    Err(note)
}

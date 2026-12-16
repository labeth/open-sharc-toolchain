// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Exact pre-colouring addressing check and repair for `KSYN_SWING` (REQ-TC-914):
//! builds a pre-colour [`Schedule`] matching `color::Color::schedule` bit-for-bit on part
//! times, kinds and buses, evaluates it with `crate::layout::layout` and
//! `crate::addr::addressing` directly (no second model), and repairs addressing shortfalls
//! before `color()` via partner relocation, `Rows::set_form` (`Shared -> Near/Bare`),
//! level-run timing shifts, and level-run membership drops (`Params::hot`).

use std::collections::BTreeSet;

use super::eval::{self, EvalScore};
use super::{color_fix, orient, repair, wave};
use crate::addr::{self, Shortfall};
use crate::desc::Opc;
use crate::ims::{Carry, Ims};
use crate::ir::{gather_lead, Kind, Unit};
use crate::laid::{self, Laid, Run};
use crate::layout;
use crate::mrt::Bus;
use crate::prep::Ctx;
use crate::rows::{region_of, Access, Claim, Params, Rows};
use crate::sched::{Part, PartKind, Schedule};

/// Maximum deterministic addressing-repair moves tried before returning `Err`.
const MAX_ADDR_MOVES: usize = 48;
/// Maximum candidate destination rows tried per single op relocation.
const DEST_ROW_CAP: usize = 20;
/// Maximum record objects dropped from split level runs in one outer repair round.
const LEVEL_DROP_BATCH: usize = 2;

/// One addressing-repair context snapshot for the failing bus.
struct AddrCtx<'a> {
    sched: &'a Schedule,
    laid: Option<Laid>,
    bus: Bus,
    short: Option<Shortfall>,
    base_score: EvalScore,
}

/// Register acceptance gate `(base_score, strictness_tier)`.
type ScoreGate = (EvalScore, u8);
/// Window `(op, cur_row, lo, hi)` for one op in a 2-op bus swap.
type SwapWindow = (usize, i32, i32, i32);

/// Ranked candidate destination for partner relocation, ordered nearest row first so
/// addressing moves preserve register lifetimes before trading off bus pairing.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct DestCand {
    dist: i32,
    earlier: bool,
    tier: u8,
    changed: bool,
    row: i32,
    bus: Bus,
}

/// Query parameters for relocating a taken memory op off a hot or shared row.
#[derive(Clone, Copy)]
struct PartnerReq {
    op: usize,
    old: i32,
    orig_bus: Bus,
    target_bus: Bus,
    win: (i32, i32),
}

// TRLC-LINKS: REQ-TC-914
/// Check `s` with the exact `layout` + `addr::addressing` builder and repair addressing
/// shortfalls in place before handing `s` to `color()`.
pub(crate) fn ensure(s: &mut Ims, log: bool) -> Result<(), String> {
    center_schedule_stage(s);
    if check(s).is_ok() {
        return Ok(());
    }
    let start_score = eval::evaluate(s).score;
    match run_addr_loop(s) {
        Ok(moves) => finish_ok(s, (moves, start_score), log),
        Err((moves, err)) => {
            if log {
                eprintln!("swing {}: addr-fix ({moves} moves) -> {err}", s.rows.ii);
            }
            Err(err)
        }
    }
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919
/// Translate a placed unanchored schedule left by one whole `II` stage when it sits jammed
/// against the upper stage limit (`>= (stages - 1) * II`) with stage 0 completely unused:
/// preserves every modulo row, lifetime, and edge identically while opening right-side window
/// slack for post-guard register and addressing repair.
pub(crate) fn center_schedule_stage(s: &mut Ims) {
    if s.anchor.is_some() || s.rows.p.stages < 3 {
        return;
    }
    let ii = s.rows.ii;
    let max_t = s.rows.t.iter().flatten().copied().max().unwrap_or(0);
    if max_t < (s.rows.p.stages - 1) * ii {
        return;
    }
    let can_shift = (0..s.rows.cx.g.ops.len())
        .all(|o| s.rows.t[o].is_none_or(|t| t >= ii + s.est[o].max(s.rows.lead(o))));
    if !can_shift {
        return;
    }
    let snap = snapshot_all(&s.rows);
    let shifted: Vec<_> = snap
        .0
        .into_iter()
        .map(|(o, t, claims, form)| {
            let sc = claims.into_iter().map(|(ct, cl)| (ct - ii, cl)).collect();
            (o, t - ii, sc, form)
        })
        .collect();
    restore_all(s, (shifted, snap.1));
}

// TRLC-LINKS: REQ-TC-914
/// Run bounded pre-colouring addressing repair iterations until `layout` + `addressing` passes.
fn run_addr_loop(s: &mut Ims) -> Result<usize, (usize, String)> {
    let mut moves = 0usize;
    for _ in 0..MAX_ADDR_MOVES {
        let sched = pre_color_schedule(s);
        let l = layout::layout(s.rows.cx, &sched);
        let Err(e) = addr::addressing(s.rows.cx, &sched, &l) else {
            return Ok(moves);
        };
        if !repair_one_step(s, &sched, &e) {
            return Err((moves, e));
        }
        moves += 1;
    }
    check(s).map(|()| moves).map_err(|e| (moves, e))
}

/// Full placement, access-form, and orientation snapshot for lossless rollback.
type FullSnap = (
    Vec<(usize, i32, Vec<(i32, Claim)>, Access)>,
    Vec<Option<bool>>,
);

// TRLC-LINKS: REQ-TC-914, REQ-TC-918, REQ-TC-971
/// Re-polish registers when addressing moves raised pressure or broke exact colouring:
/// first runs zero-memory-move `compact_compute_only` with lossless rollback, then tries
/// locked-hot `repair::repair` with lossless rollback if addressing or register score regresses.
fn finish_ok(s: &mut Ims, (moves, start): (usize, EvalScore), log: bool) -> Result<(), String> {
    orient::refresh_hints(s);
    if moves > 0 && needs_post_repair(s, start) {
        try_compute_only_post_repair(s);
        try_locked_post_repair(s);
    }
    check(s)?;
    if log && moves > 0 {
        eprintln!("swing {}: addr-fix {moves} moves -> ok", s.rows.ii);
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-918
/// Whether post-addressing schedule `s` regressed register pressure or broke exact colouring.
fn needs_post_repair(s: &Ims, start: EvalScore) -> bool {
    let sc = eval::evaluate(s).score;
    sc > start || (eval::fits_color_bounds(sc) && !color_fix::is_colorable(s))
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-918, REQ-TC-971
/// Rank `(not_colorable, EvalScore)` minimized by post-addressing register repair.
fn repair_rank(s: &Ims) -> (bool, EvalScore) {
    let sc = eval::evaluate(s).score;
    let ok = eval::fits_color_bounds(sc) && color_fix::is_colorable(s);
    (!ok, sc)
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-918, REQ-TC-971
/// Run zero-memory-move `pack_repair::compact_compute_only` with lossless rollback unless
/// `(not_colorable, EvalScore)` strictly improves.
fn try_compute_only_post_repair(s: &mut Ims) {
    let base = repair_rank(s);
    if !base.0 {
        return;
    }
    let saved = snapshot_all(&s.rows);
    super::pack_repair::compact_compute_only(s);
    if check(s).is_err() || repair_rank(s) >= base {
        restore_all(s, saved);
    }
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-918, REQ-TC-971
/// Try full `repair::repair` with `Access::Near` locked on all alone hot ops; roll back
/// completely unless addressing stays valid and `(not_colorable, EvalScore)` strictly improves.
fn try_locked_post_repair(s: &mut Ims) {
    let base = repair_rank(s);
    if !base.0 {
        return;
    }
    let saved = snapshot_all(&s.rows);
    lock_all_alone_hot(s);
    repair::repair(s);
    let addr_ok = check(s).is_ok() || run_addr_loop(s).is_ok();
    if !addr_ok || repair_rank(s) >= base {
        restore_all(s, saved);
    }
}

// TRLC-LINKS: REQ-TC-914
/// Snapshot every placed node's `(op, time, claims, form)` and orientation hints.
fn snapshot_all(r: &Rows) -> FullSnap {
    let ops = (0..r.cx.g.ops.len())
        .filter_map(|o| r.snapshot(o).map(|(t, c)| (o, t, c, r.form_of(o))))
        .collect();
    (ops, r.orient_hints())
}

// TRLC-LINKS: REQ-TC-914
/// Losslessly restore a [`FullSnap`] of placements, access forms, and orientation hints onto `s`.
fn restore_all(s: &mut Ims, (ops, hints): FullSnap) {
    for o in 0..s.rows.cx.g.ops.len() {
        if s.rows.t[o].is_some() {
            s.rows.take(o);
        }
    }
    for (o, t, claims, form) in ops {
        s.rows.set_form(o, form);
        s.rows.restore(o, t, claims);
    }
    s.rows.set_orient_hints(hints);
}

// TRLC-LINKS: REQ-TC-914
/// Lock `Access::Near` on every currently `alone` hot laid access so post-addressing
/// `repair::repair` cannot re-share their rows.
fn lock_all_alone_hot(s: &mut Ims) {
    if !s.rows.p.chains {
        return;
    }
    let sched = pre_color_schedule(s);
    let laid = Laid::with_levels(s.rows.cx, (&sched.hot, sched.levels));
    let ops: Vec<usize> = sched
        .parts
        .iter()
        .enumerate()
        .filter(|&(k, p)| is_alone_hot_part(&s.rows, (&sched, &laid), (k, p)))
        .map(|(_, p)| p.op)
        .collect();
    for op in ops {
        lock_near_if_alone(s, op);
    }
}

// TRLC-LINKS: REQ-TC-914
/// Whether schedule part `(k, p)` is a hot laid memory access currently `alone` on its row.
fn is_alone_hot_part(r: &Rows, (sched, laid): (&Schedule, &Laid), (k, p): (usize, &Part)) -> bool {
    let mem = matches!(p.kind, PartKind::Mem(_)) && needs_solo(r, Some(laid), p.op);
    mem && addr::alone(sched, (k, p.t.rem_euclid(r.ii)))
}

// TRLC-LINKS: REQ-TC-914
/// Run the exact `layout::layout` + `addr::addressing` check on placed `Ims` `s`.
pub(crate) fn check(s: &Ims) -> Result<(), String> {
    let sched = pre_color_schedule(s);
    let l = layout::layout(s.rows.cx, &sched);
    addr::addressing(s.rows.cx, &sched, &l).map(|_| ())
}

// TRLC-LINKS: REQ-TC-914
/// Build a pre-colour [`Schedule`] from `s` matching `color::Color::schedule` on every part's
/// `(op, t, kind)`, `region_bus`, `chains`, `hot`, and `levels` (registers left dummy).
pub(crate) fn pre_color_schedule(s: &Ims) -> Schedule {
    let r = &s.rows;
    let mut parts = load_parts(s);
    for o in (0..r.cx.g.ops.len()).filter(|&o| !r.is_load(o) && r.t[o].is_some()) {
        parts.extend(non_load_parts(r, o, r.t[o].expect("checked")));
    }
    parts.sort_by_key(|p| p.t);
    Schedule {
        ii: r.ii,
        rotation: 0,
        parts,
        vis: Vec::new(),
        region_bus: schedule_region_bus(r),
        robust: true,
        wide: true,
        chains: r.p.chains,
        hot: r.p.hot.iter().copied().collect(),
        levels: r.p.chains && r.p.levels,
        swing: r.p.swing,
    }
}

// TRLC-LINKS: REQ-TC-914
/// Load parts matching `s.loads` (post-split) or `eval::simulate_loads(s)` (pre-split).
fn load_parts(s: &Ims) -> Vec<Part> {
    if !s.loads.is_empty() {
        return s
            .loads
            .iter()
            .map(|l| dummy_part(l.op, l.t, PartKind::Mem(l.bus)))
            .collect();
    }
    eval::simulate_loads(s)
        .into_iter()
        .map(|(op, t, bus, _)| dummy_part(op, t, PartKind::Mem(bus)))
        .collect()
}

// TRLC-LINKS: REQ-TC-914
/// Construct a register-free `Part` for exact layout and addressing evaluation.
fn dummy_part(op: usize, t: i32, kind: PartKind) -> Part {
    Part {
        op,
        t,
        kind,
        srcs: Vec::new(),
        vsrc: Vec::new(),
        dsts: Vec::new(),
        vdst: Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-914
/// Parts of non-load node `o` at time `t`, mirroring `color::Color::parts_of`.
fn non_load_parts(r: &Rows, o: usize, t: i32) -> Vec<Part> {
    match r.cx.unit(o) {
        Unit::Mul => vec![dummy_part(o, t, PartKind::Mul)],
        Unit::Alu => vec![dummy_part(o, t, PartKind::Alu)],
        Unit::Move => vec![dummy_part(o, t, PartKind::Move)],
        Unit::Call => vec![dummy_part(o, t, PartKind::Call)],
        Unit::Sel => sel_parts(r, o, t),
        _ => mem_parts(r, o, t),
    }
}

// TRLC-LINKS: REQ-TC-914
/// Parts of a `Select` node, mirroring `color::Color::sel_parts`.
fn sel_parts(r: &Rows, o: usize, t: i32) -> Vec<Part> {
    if !matches!(r.cx.g.ops[o].kind, Kind::Compute(Opc::Sel { .. })) {
        return Vec::new();
    }
    vec![
        dummy_part(o, t - 1, PartKind::Alu),
        dummy_part(o, t, PartKind::Cond),
    ]
}

// TRLC-LINKS: REQ-TC-914
/// Parts of a memory/via/gather node, mirroring `color::Color::mem_parts`.
fn mem_parts(r: &Rows, o: usize, t: i32) -> Vec<Part> {
    let k = &r.cx.g.ops[o].kind;
    let bus = |u: i32| PartKind::Mem(r.bus_at(o, u).unwrap_or(Bus::Dm));
    match r.cx.unit(o) {
        Unit::Via => vec![
            dummy_part(o, t - 1, bus(t - 1)),
            dummy_part(o, t, PartKind::Move),
        ],
        Unit::Gather => vec![
            dummy_part(o, t - gather_lead(&r.cx.m, k), PartKind::Move),
            dummy_part(o, t, PartKind::Mem(Bus::Dm)),
        ],
        _ if r.cx.tf_lane(o) => vec![dummy_part(o, t, bus(t))],
        _ if matches!(k, Kind::Store { lane: Some(_), .. }) => vec![
            dummy_part(o, t - 1, PartKind::Move),
            dummy_part(o, t, bus(t)),
        ],
        _ => vec![dummy_part(o, t, bus(t))],
    }
}

// TRLC-LINKS: REQ-TC-914
/// Region buses matching `color::Color::region_bus`.
fn schedule_region_bus(r: &Rows) -> Vec<Option<Bus>> {
    let mut out = vec![None; r.region_bus.len()];
    for o in 0..r.cx.g.ops.len() {
        if let Some(reg) = region_of(r.cx, o) {
            out[reg] = r.region_bus[reg];
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-914
/// Execute one pre-colouring addressing repair step on `s` across 5 graduated register-pressure
/// tiers (`+0`, `+4`, `+12`, `+28`, unconditional) so small-delta moves always precede long
/// wrap-around relocations.
fn repair_one_step(s: &mut Ims, sched: &Schedule, err: &str) -> bool {
    let bus = failing_bus(err);
    let ac = AddrCtx {
        sched,
        laid: s
            .rows
            .p
            .chains
            .then(|| Laid::with_levels(s.rows.cx, (&sched.hot, sched.levels))),
        bus,
        short: Shortfall::parse(err),
        base_score: eval::evaluate(s).score,
    };
    (0..=5u8).any(|tier| try_repairs(s, &ac, tier))
}

// TRLC-LINKS: REQ-TC-914
/// Try all addressing-repair levers at register strictness `tier` (0 strict, 1 +6, 2 any).
fn try_repairs(s: &mut Ims, ac: &AddrCtx, tier: u8) -> bool {
    let tab_ok = ac.bus == Bus::Dm && s.rows.p.chains;
    if tab_ok && try_move_hot_tab_to_pm(s, ac, tier) {
        return true;
    }
    if try_unshare_offenders(s, ac, tier) || try_bare_upgrades(s, ac, tier) {
        return true;
    }
    try_level_or_kick(s, ac, tier)
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-977, REQ-TC-919
/// Try level-run timing shifts (when `levels` is on), a same-bus hot-for-main swap when the
/// failing bus is saturated, a 2-op unsharing kick, or nudging a tight consumer later to open
/// a trapped post-guard load/partner window.
fn try_level_or_kick(s: &mut Ims, ac: &AddrCtx, tier: u8) -> bool {
    if s.rows.p.chains && s.rows.p.levels && try_level_shifts(s, ac, tier) {
        return true;
    }
    if try_swap_hot_with_main_same_bus(s, ac, tier) {
        return true;
    }
    if try_kick_unshare(s, ac, tier) {
        return true;
    }
    s.rows.p.swing && try_nudge_blocker_consumer(s, ac, tier)
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919
/// Unshare a trapped offender or opposite-bus partner whose narrow upper window is pinned by
/// 1–2 tight consumers (common right after `guard exit`) by nudging those consumers later.
fn try_nudge_blocker_consumer(s: &mut Ims, ac: &AddrCtx, tier: u8) -> bool {
    for (op, q) in shared_offenders(&s.rows, ac) {
        let sl = s.rows.mrt.at(q);
        let partner = if ac.bus == Bus::Dm { sl.pm } else { sl.dm };
        if partner
            .filter(|&m| m != op)
            .is_some_and(|m| nudge_consumers_and_move(s, (m, false), (ac, tier)))
        {
            lock_near_if_alone(s, op);
            return true;
        }
        if nudge_consumers_and_move(s, (op, true), (ac, tier)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919
/// Push `target`'s 1–2 tightest same-iteration consumers later within their windows and then
/// relocate `target` (as solo offender when `as_offender` is set, else as partner mem op).
fn nudge_consumers_and_move(
    s: &mut Ims,
    (target, as_offender): (usize, bool),
    (ac, tier): (&AddrCtx, u8),
) -> bool {
    let Some((t_old, tight)) = movable_tight_consumers(s, target) else {
        return false;
    };
    let saved = snapshot_all(&s.rows);
    if !shift_consumers_later(s, &tight, ac) {
        restore_all(s, saved);
        return false;
    }
    if move_nudged_target(s, (target, as_offender), (ac, tier)) && s.rows.t[target] != Some(t_old) {
        return true;
    }
    restore_all(s, saved);
    false
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919
/// Return `(t_old, tight_consumers)` when movable `target` has 1–2 movable pinning consumers.
fn movable_tight_consumers(s: &Ims, target: usize) -> Option<(i32, Vec<usize>)> {
    if !repair::movable_node(&s.rows, target) {
        return None;
    }
    let t_old = s.rows.t[target]?;
    let tight = tight_consumers(s, target);
    let ok = !tight.is_empty()
        && tight.len() <= 2
        && tight.iter().all(|&u| repair::movable_node(&s.rows, u));
    ok.then_some((t_old, tight))
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919
/// Relocate nudged `target` either as a solo offender or as a partner memory op.
fn move_nudged_target(
    s: &mut Ims,
    (target, as_offender): (usize, bool),
    (ac, tier): (&AddrCtx, u8),
) -> bool {
    if as_offender {
        move_op_to_near(s, target, (ac, tier))
    } else {
        relocate_partner_mem(s, target, (ac, tier))
    }
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919
/// Distinct same-iteration consumers pinning `target`'s upper window bound within `+2` cycles.
fn tight_consumers(s: &Ims, target: usize) -> Vec<usize> {
    let (_, hi) = s.window(target);
    let mut out = Vec::new();
    for &ei in &s.outs[target] {
        let e = s.edges[ei];
        if e.dist != 0 || e.to == target {
            continue;
        }
        if s.rows.t[e.to].is_some_and(|tu| tu - e.lat <= hi + 2) && !out.contains(&e.to) {
            out.push(e.to);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919
/// Move each consumer `u` in `tight` to the farthest legal later row up to `+24` cycles within
/// its window so the trapped producer's window opens past nearby hot rows.
fn shift_consumers_later(s: &mut Ims, tight: &[usize], ac: &AddrCtx) -> bool {
    tight.iter().all(|&u| shift_one_consumer_later(s, u, ac))
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919
/// Move one consumer `u` to the farthest legal later row up to `+24` cycles within its window.
fn shift_one_consumer_later(s: &mut Ims, u: usize, ac: &AddrCtx) -> bool {
    let Some((old, claims)) = s.rows.snapshot(u) else {
        return false;
    };
    let cap = s.window(u).1.min(old + 24);
    if cap <= old {
        return false;
    }
    s.rows.take(u);
    if try_put_consumer_later(s, (u, old, cap), ac) {
        return true;
    }
    s.rows.restore(u, old, claims);
    false
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919
/// Place taken consumer `u` at the latest legal row in `(old + 1..=cap)` avoiding hot rows for mems.
fn try_put_consumer_later(s: &mut Ims, (u, old, cap): (usize, i32, i32), ac: &AddrCtx) -> bool {
    let is_mem = matches!(s.rows.cx.unit(u), Unit::Mem | Unit::Via | Unit::Gather);
    for tu in (old + 1..=cap).rev() {
        if (is_mem && row_has_hot(&s.rows, ac.laid.as_ref(), tu)) || !s.rows.fits(u, tu) {
            continue;
        }
        if !s.rows.put(u, tu) {
            continue;
        }
        if s.edges_hold() {
            return true;
        }
        s.rows.take(u);
    }
    false
}

// TRLC-LINKS: REQ-TC-977
/// Swap a shared hot op on `ac.bus` with a movable `main` op on the same bus sitting on a row
/// whose opposite bus and control slots are free: absorbs a PM/DM collision onto `main_chain`
/// at zero empty rows on `ac.bus`.
fn try_swap_hot_with_main_same_bus(s: &mut Ims, ac: &AddrCtx, tier: u8) -> bool {
    let Some(laid) = ac.laid.as_ref() else {
        return false;
    };
    for (op, _) in shared_offenders(&s.rows, ac) {
        if swap_hot_with_same_bus_main(s, op, (ac, laid, tier)) {
            lock_near_if_alone(s, op);
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-977, REQ-TC-1012
/// Find a movable `main` op on `ac.bus` at a clean modulo row and swap modulo rows atomically
/// with hot `op` (matching congruent cycles across stages via `nearest_mod_in`).
fn swap_hot_with_same_bus_main(
    s: &mut Ims,
    op: usize,
    (ac, laid, tier): (&AddrCtx, &Laid, u8),
) -> bool {
    if !repair::movable_node(&s.rows, op) {
        return false;
    }
    let Some((t1, c1)) = s.rows.snapshot(op) else {
        return false;
    };
    let win1 = s.window(op);
    let mut mains: Vec<(i32, usize, i32, i32)> = (0..s.rows.cx.g.ops.len())
        .filter_map(|m| clean_same_bus_main(s, (op, t1, win1), (m, ac.bus, laid)))
        .collect();
    mains.sort_unstable();
    for (_, m, nt1, nt2) in mains.into_iter().take(DEST_ROW_CAP) {
        if commit_same_bus_swap(s, (op, t1, nt1, &c1), (m, nt2, ac, tier)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-977, REQ-TC-1012
/// Distance, op index, and target times `(dist, m, nt1, nt2)` if `m` is a movable `main` op on
/// `bus` at a clean modulo row reachable from `win1` whose own window reaches `t1 mod ii`.
fn clean_same_bus_main(
    s: &Ims,
    (op, t1, (lo1, hi1)): (usize, i32, (i32, i32)),
    (m, bus, laid): (usize, Bus, &Laid),
) -> Option<(i32, usize, i32, i32)> {
    if m == op || !repair::movable_node(&s.rows, m) {
        return None;
    }
    let t2 = s.rows.t[m]?;
    if !is_main_on_clean_row(&s.rows, (m, t2, bus), laid) {
        return None;
    }
    let ii = s.rows.ii;
    let nt1 = nearest_mod_in((t1, t2.rem_euclid(ii)), (lo1, hi1), ii)?;
    let nt2 = nearest_mod_in((t2, t1.rem_euclid(ii)), s.window(m), ii)?;
    let dist = (nt1 - t1).abs() + (nt2 - t2).abs();
    Some((dist, m, nt1, nt2))
}

// TRLC-LINKS: REQ-TC-1012
/// Nearest cycle in `lo..=hi` congruent to `q (mod ii)` relative to `target`.
fn nearest_mod_in((target, q): (i32, i32), (lo, hi): (i32, i32), ii: i32) -> Option<i32> {
    if lo > hi {
        return None;
    }
    let rem = (q - lo).rem_euclid(ii);
    let first = lo + rem;
    if first > hi {
        return None;
    }
    let k = ((target - first).max(0) / ii).min((hi - first) / ii);
    let a = first + k * ii;
    let b = a + ii;
    if b <= hi && (b - target).abs() < (a - target).abs() {
        Some(b)
    } else {
        Some(a)
    }
}

// TRLC-LINKS: REQ-TC-977
/// Whether `m` is a `main`-chain op placed on `bus` at clean row `t2`.
fn is_main_on_clean_row(r: &Rows, (m, t2, bus): (usize, i32, Bus), laid: &Laid) -> bool {
    if r.bus_at(m, t2) != Some(bus) {
        return false;
    }
    let is_main = laid::obj_of(r.cx, m).is_some_and(|obj| laid.main[obj]);
    is_main && other_side_clear(r, t2, bus)
}

// TRLC-LINKS: REQ-TC-977
/// Whether row `t` has the bus opposite `bus` plus move/call slots unoccupied.
fn other_side_clear(r: &Rows, t: i32, bus: Bus) -> bool {
    let sl = r.mrt.at(t);
    let other_free = match bus {
        Bus::Dm => sl.pm.is_none(),
        Bus::Pm => sl.dm.is_none(),
    };
    other_free && sl.mv.is_none() && sl.call.is_none()
}

// TRLC-LINKS: REQ-TC-977, REQ-TC-1012
/// Atomically swap hot `op` (`t1 -> nt1`) with same-bus `main` op `m` (`t2 -> nt2`).
fn commit_same_bus_swap(
    s: &mut Ims,
    (op, t1, nt1, c1): (usize, i32, i32, &[(i32, Claim)]),
    (m, nt2, ac, tier): (usize, i32, &AddrCtx, u8),
) -> bool {
    let Some((t2, c2)) = s.rows.snapshot(m) else {
        return false;
    };
    s.rows.take(op);
    s.rows.take(m);
    let ok = s.rows.put_on(op, nt1, ac.bus) && s.rows.put_on(m, nt2, ac.bus) && s.edges_hold();
    if ok && accept_addr_move(s, ac.base_score, tier) {
        return true;
    }
    s.rows.take(op);
    s.rows.take(m);
    s.rows.restore(op, t1, c1.to_vec());
    s.rows.restore(m, t2, c2);
    false
}

// TRLC-LINKS: REQ-TC-914
/// Move a hot flexible `Table` access off `DM` onto `PM` (directly if PM has room, else by
/// swapping buses with a `main` `Table` access on `PM`) so `TAB_dm` needs only its `main` chain.
fn try_move_hot_tab_to_pm(s: &mut Ims, ac: &AddrCtx, tier: u8) -> bool {
    let Some(laid) = &ac.laid else {
        return false;
    };
    let hots = hot_dm_flex_tabs(&s.rows, laid);
    for op in hots {
        if wave::pm_has_room(&s.rows) && move_tab_direct_pm(s, op, (ac, tier)) {
            return true;
        }
        if swap_hot_dm_with_main_pm(s, op, (ac, tier)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-914
/// Flexible `Table` ops currently placed on `DM` whose object is hot (not `main` or `level`).
fn hot_dm_flex_tabs(r: &Rows, laid: &Laid) -> Vec<usize> {
    (0..r.cx.g.ops.len())
        .filter(|&o| is_hot_dm_flex_tab(r, laid, o))
        .collect()
}

// TRLC-LINKS: REQ-TC-914
/// Whether `o` is a movable hot flexible `Table` op currently placed on `DM`.
fn is_hot_dm_flex_tab(r: &Rows, laid: &Laid, o: usize) -> bool {
    if !repair::movable_node(r, o) || !wave::is_flex_table(r, o) {
        return false;
    }
    r.t[o].is_some_and(|t| r.bus_at(o, t) == Some(Bus::Dm)) && needs_solo(r, Some(laid), o)
}

// TRLC-LINKS: REQ-TC-914
/// Move hot flexible `Table` op `op` from `DM` onto `PM` at a non-hot row in its window.
fn move_tab_direct_pm(s: &mut Ims, op: usize, (ac, tier): (&AddrCtx, u8)) -> bool {
    let Some((old, claims)) = s.rows.snapshot(op) else {
        return false;
    };
    let req = PartnerReq {
        op,
        old,
        orig_bus: Bus::Dm,
        target_bus: Bus::Pm,
        win: s.window(op),
    };
    s.rows.take(op);
    let targets = partner_dest_targets(&s.rows, req, (ac, false));
    if try_place_targets(s, op, (&targets, (ac.base_score, tier))) {
        return true;
    }
    s.rows.restore(op, old, claims);
    false
}

// TRLC-LINKS: REQ-TC-914
/// Swap bus assignments between hot `DM` `Table` op `hot_op` and a `main` `PM` `Table` op,
/// preferring `main` ops whose PM conflict set matches a non-hot row in `hot_op`'s window.
fn swap_hot_dm_with_main_pm(s: &mut Ims, hot_op: usize, (ac, tier): (&AddrCtx, u8)) -> bool {
    let Some(laid) = &ac.laid else {
        return false;
    };
    let h_win = s.window(hot_op);
    let h_sets = hot_pm_sets(&s.rows, h_win, ac.laid.as_ref());
    let mut mains: Vec<usize> = (0..s.rows.cx.g.ops.len())
        .filter(|&o| is_main_pm_flex_tab(&s.rows, laid, o))
        .collect();
    mains.sort_by_key(|&o| {
        let in_win = s.rows.t[o].is_some_and(|t| t >= h_win.0 && t <= h_win.1);
        let hit = s.rows.t[o].is_some_and(|t| h_sets.contains(&s.rows.mrt.pm_set(t)));
        (!in_win, !hit, o)
    });
    for m_op in mains.into_iter().take(24) {
        if try_bus_swap_pair(s, (hot_op, m_op), (ac, tier)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-914
/// PM conflict sets appearing at non-hot rows inside window `(lo, hi)`.
fn hot_pm_sets(r: &Rows, (lo, hi): (i32, i32), laid: Option<&Laid>) -> BTreeSet<usize> {
    (lo..=hi)
        .filter(|&t| !row_has_hot(r, laid, t))
        .map(|t| r.mrt.pm_set(t))
        .collect()
}

// TRLC-LINKS: REQ-TC-914
/// Whether `o` is a movable `main` flexible `Table` op currently placed on `PM`.
fn is_main_pm_flex_tab(r: &Rows, laid: &Laid, o: usize) -> bool {
    if !repair::movable_node(r, o) || !wave::is_flex_table(r, o) {
        return false;
    }
    let on_pm = r.t[o].is_some_and(|t| r.bus_at(o, t) == Some(Bus::Pm));
    on_pm && laid::obj_of(r.cx, o).is_some_and(|obj| laid.main[obj])
}

// TRLC-LINKS: REQ-TC-914
/// Atomically move `m_op` from `PM` to `DM` and `hot_op` from `DM` to `PM` in their windows.
fn try_bus_swap_pair(
    s: &mut Ims,
    (hot_op, m_op): (usize, usize),
    (ac, tier): (&AddrCtx, u8),
) -> bool {
    let (Some((ht, hc)), Some((mt, mc))) = (s.rows.snapshot(hot_op), s.rows.snapshot(m_op)) else {
        return false;
    };
    let (hlo, hhi) = s.window(hot_op);
    let (mlo, mhi) = s.window(m_op);
    s.rows.take(m_op);
    s.rows.take(hot_op);
    let ok = place_bus_swap(
        s,
        ((m_op, mt, mlo, mhi), (hot_op, ht, hlo, hhi)),
        (ac, tier),
    );
    if ok {
        return true;
    }
    s.rows.take(m_op);
    s.rows.take(hot_op);
    s.rows.restore(m_op, mt, mc);
    s.rows.restore(hot_op, ht, hc);
    false
}

// TRLC-LINKS: REQ-TC-914
/// Find valid `(DM, PM)` slots for taken pair `(m_op, hot_op)` and check edges and registers.
fn place_bus_swap(
    s: &mut Ims,
    ((m_op, mt, mlo, mhi), h_win): (SwapWindow, SwapWindow),
    (ac, tier): (&AddrCtx, u8),
) -> bool {
    let m_rows: Vec<i32> = wave::nearest_rows(mt, mlo, mhi)
        .into_iter()
        .filter(|&t| s.rows.plan_on(m_op, t, Bus::Dm).is_some())
        .take(3)
        .collect();
    for md in m_rows {
        if !s.rows.put_on(m_op, md, Bus::Dm) {
            continue;
        }
        if try_place_hot_pm(s, h_win, (ac, tier)) {
            return true;
        }
        s.rows.take(m_op);
    }
    false
}

// TRLC-LINKS: REQ-TC-914
/// Place `hot_op` on a non-hot `PM` row in `(hlo..=hhi)` and verify edges and registers.
fn try_place_hot_pm(
    s: &mut Ims,
    (hot_op, ht, hlo, hhi): SwapWindow,
    (ac, tier): (&AddrCtx, u8),
) -> bool {
    let h_rows: Vec<i32> = wave::nearest_rows(ht, hlo, hhi)
        .into_iter()
        .filter(|&t| !row_has_hot(&s.rows, ac.laid.as_ref(), t))
        .filter(|&t| s.rows.plan_on(hot_op, t, Bus::Pm).is_some())
        .take(4)
        .collect();
    for hd in h_rows {
        if s.rows.put_on(hot_op, hd, Bus::Pm)
            && s.edges_hold()
            && accept_addr_move(s, ac.base_score, tier)
        {
            return true;
        }
        s.rows.take(hot_op);
    }
    false
}

// TRLC-LINKS: REQ-TC-914
/// Determine which DAG bus failed from an `addr::addressing` error message.
fn failing_bus(err: &str) -> Bus {
    if err.contains("on Pm") {
        Bus::Pm
    } else {
        Bus::Dm
    }
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919
/// Shared hot/offset access `(op, q)` entries on `ac.bus` whose `Reach::No` spawns extra chains,
/// with broadcast loads ordered first (since each DAG has only one broadcast index register).
fn shared_offenders(r: &Rows, ac: &AddrCtx) -> Vec<(usize, i32)> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for (k, p) in ac.sched.parts.iter().enumerate() {
        if p.kind != PartKind::Mem(ac.bus) || !needs_solo(r, ac.laid.as_ref(), p.op) {
            continue;
        }
        let q = p.t.rem_euclid(r.ii);
        if !addr::alone(ac.sched, (k, q)) && seen.insert(p.op) {
            out.push((p.op, q));
        }
    }
    if r.p.swing {
        out.sort_by_key(|&(op, _)| {
            !matches!(
                r.cx.g.ops[op].kind,
                Kind::Load {
                    bcast: true,
                    via: false,
                    ..
                }
            )
        });
    }
    out
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919, REQ-TC-977
/// Whether op `o` benefits from being `alone` (`Reach::Imm6`/`Any`): hot laid objects,
/// producer-offset places, broadcast loads of laid objects (never on main/level chains), and
/// level accesses of regions whose multi-stretch level runs collapse under shared addressing.
fn needs_solo(r: &Rows, laid_opt: Option<&Laid>, o: usize) -> bool {
    let Some(obj) = laid::obj_of(r.cx, o) else {
        return false;
    };
    let Some(l) = laid_opt else {
        return true;
    };
    if matches!(
        r.cx.g.ops[o].kind,
        Kind::Load {
            bcast: true,
            via: false,
            ..
        }
    ) {
        return true;
    }
    if !l.main[obj] && !l.level[obj] {
        return true;
    }
    l.level[obj] && r.p.swing && region_levels_collapsed(r, l, r.cx.d.objs[obj].region)
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919, REQ-TC-977
/// Whether laid region `rg` has more than one level-run stretch in `r`, so `laid_place_shared`
/// collapses its level accesses onto shared window/exact addressing.
fn region_levels_collapsed(r: &Rows, laid: &Laid, rg: usize) -> bool {
    let stretches: usize = laid
        .runs
        .iter()
        .filter(|run| run.region == rg)
        .map(|run| count_descents(&run_positions(r, run)).max(1))
        .sum();
    stretches > 1
}

// TRLC-LINKS: REQ-TC-914
/// Whether row `t` already holds a hot or offset access that should stay `alone`.
fn row_has_hot(r: &Rows, laid_opt: Option<&Laid>, t: i32) -> bool {
    let sl = r.mrt.at(t);
    let check = |o: Option<usize>| o.is_some_and(|op| needs_solo(r, laid_opt, op));
    check(sl.dm) || check(sl.pm)
}

// TRLC-LINKS: REQ-TC-914
/// Try unsharing each shared hot/offset offender on `ac.bus` by moving its row partner away
/// or relocating the offender onto an `alone`-compatible row and locking `Access::Near`.
fn try_unshare_offenders(s: &mut Ims, ac: &AddrCtx, tier: u8) -> bool {
    let offenders = shared_offenders(&s.rows, ac);
    for (op, q) in offenders {
        if move_row_blocker(s, (op, q), (ac, tier)) {
            lock_near_if_alone(s, op);
            return true;
        }
        if move_op_to_near(s, op, (ac, tier)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-914
/// Move a memory or `Move` op sharing modulo row `q` with `op` to a clean row in its window.
fn move_row_blocker(s: &mut Ims, (op, q): (usize, i32), (ac, tier): (&AddrCtx, u8)) -> bool {
    let sl = s.rows.mrt.at(q);
    let other_mem = if ac.bus == Bus::Dm { sl.pm } else { sl.dm };
    if other_mem
        .filter(|&m| m != op)
        .is_some_and(|m| relocate_partner_mem(s, m, (ac, tier)))
    {
        return true;
    }
    relocate_row_move(s, (op, q), (ac, tier))
}

// TRLC-LINKS: REQ-TC-914
/// Relocate blocking memory op `m` off a hot row onto a `main`-paired or memory-free row
/// (taking `m` before checking `plan_on` so full PM cache sets see `m`'s freed slot, and
/// allowing a `main` `TAB_pm` op to demote to `TAB_dm` when `TAB` already has a DM main chain).
fn relocate_partner_mem(s: &mut Ims, m: usize, (ac, tier): (&AddrCtx, u8)) -> bool {
    if !repair::movable_node(&s.rows, m) {
        return false;
    }
    let Some((old, claims)) = s.rows.snapshot(m) else {
        return false;
    };
    let bus = s.rows.bus_at(m, old).unwrap_or(Bus::Pm);
    let req = PartnerReq {
        op: m,
        old,
        orig_bus: bus,
        target_bus: bus,
        win: s.window(m),
    };
    s.rows.take(m);
    let targets = partner_dest_targets(&s.rows, req, (ac, true));
    if try_place_targets(s, m, (&targets, (ac.base_score, tier))) {
        return true;
    }
    if bus == Bus::Pm && relocate_pm_via_set_demote(s, req, (ac, tier)) {
        return true;
    }
    s.rows.restore(m, old, claims);
    false
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-971
/// When PM conflict sets block nearby non-hot PM rows for already-taken `req.op`, demote one
/// movable `main` `TAB_pm` op in that PM set onto `Bus::Dm` (at 0 extra DM index regs) so
/// `req.op` can move a short distance off the hot DM row instead of jumping `>= 16` cycles.
fn relocate_pm_via_set_demote(s: &mut Ims, req: PartnerReq, (ac, tier): (&AddrCtx, u8)) -> bool {
    let Some(laid) = ac.laid.as_ref() else {
        return false;
    };
    let (lo, hi) = req.win;
    let cands: Vec<i32> = wave::nearest_rows(req.old, lo, hi)
        .into_iter()
        .filter(|&t| pm_set_blocked_non_hot(&s.rows, laid, (req.op, t)))
        .take(12)
        .collect();
    for t in cands {
        if try_demote_for_pm_row(s, (req.op, t), (ac, laid, tier)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-971
/// Whether non-hot row `t` has a free PM slot that only fails `plan_on` due to PM set capacity.
fn pm_set_blocked_non_hot(r: &Rows, laid: &Laid, (op, t): (usize, i32)) -> bool {
    let sl = r.mrt.at(t);
    if !sl.takes_mem() || sl.pm.is_some() {
        return false;
    }
    !row_has_hot(r, Some(laid), t) && r.plan_on(op, t, Bus::Pm).is_none()
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-971
/// Demote one `main` `TAB_pm` op in `pm_set(t)` to `Bus::Dm` and place taken `op` at `(t, Pm)`.
fn try_demote_for_pm_row(
    s: &mut Ims,
    (op, t): (usize, i32),
    (ac, laid, tier): (&AddrCtx, &Laid, u8),
) -> bool {
    let set = s.rows.mrt.pm_set(t);
    let victims: Vec<usize> = (0..s.rows.cx.g.ops.len())
        .filter(|&v| v != op && demotable_in_pm_set(&s.rows, (ac, laid), (v, set)))
        .take(6)
        .collect();
    for v in victims {
        if do_set_demote_move(s, (op, t, v), (ac, laid, tier)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-971
/// Whether `v` is a movable `main` `TAB_pm` op in PM set `set` whose region already has DM `main`.
fn demotable_in_pm_set(r: &Rows, (ac, laid): (&AddrCtx, &Laid), (v, set): (usize, usize)) -> bool {
    if !is_main_pm_flex_tab(r, laid, v) || !region_has_dm_main(r, laid, (ac.sched, v)) {
        return false;
    }
    r.t[v].is_some_and(|vt| r.mrt.pm_set(vt) == set)
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-971, REQ-TC-1012
/// Atomically move `v` from `PM` to a nearby DM row not holding a hot non-scratch op and place
/// `op` at `(t, Pm)`, restoring `v` and taking `op` on failure.
fn do_set_demote_move(
    s: &mut Ims,
    (op, t, v): (usize, i32, usize),
    (ac, laid, tier): (&AddrCtx, &Laid, u8),
) -> bool {
    let Some((vt, vclaims)) = s.rows.snapshot(v) else {
        return false;
    };
    let (vlo, vhi) = s.window(v);
    s.rows.take(v);
    let dm_rows: Vec<i32> = wave::nearest_rows(vt, vlo, vhi)
        .into_iter()
        .filter(|&d| {
            !row_has_hot_for(&s.rows, Some(laid), (d, ac.bus))
                && s.rows.plan_on(v, d, Bus::Dm).is_some()
        })
        .take(4)
        .collect();
    for vd in dm_rows {
        let ok = s.rows.put_on(v, vd, Bus::Dm) && s.rows.put_on(op, t, Bus::Pm) && s.edges_hold();
        if ok && accept_addr_move(s, ac.base_score, tier) {
            return true;
        }
        s.rows.take(op);
        s.rows.take(v);
    }
    s.rows.restore(v, vt, vclaims);
    false
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919
/// Candidate `(row, bus)` destinations for an already-taken memory op `req.op`, avoiding hot
/// rows and prioritizing `main`-paired rows then `mem_free` rows (including `TAB_pm -> TAB_dm`
/// demotion when `allow_demote` is set; hot `TAB_pm` ops demote only onto solo DM rows).
fn partner_dest_targets(
    r: &Rows,
    req: PartnerReq,
    (ac, allow_demote): (&AddrCtx, bool),
) -> Vec<(i32, Bus)> {
    let laid = ac.laid.as_ref();
    let mut entries: Vec<DestCand> = Vec::new();
    collect_bus_dests(r, (req, req.target_bus, laid, false), &mut entries);
    if allow_demote && can_demote_tab_to_dm(r, ac, (req.op, req.orig_bus)) {
        let solo_only = needs_solo(r, laid, req.op);
        collect_bus_dests(r, (req, Bus::Dm, laid, solo_only), &mut entries);
    }
    entries.sort_unstable();
    entries
        .into_iter()
        .take(DEST_ROW_CAP)
        .map(|e| (e.row, e.bus))
        .collect()
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919
/// Collect ranked non-hot candidate placements for taken op `req.op` on `bus` (requiring a solo
/// row when `solo_only` is set so demoted hot table ops stay `Reach::Imm6`).
fn collect_bus_dests(
    r: &Rows,
    (req, bus, laid, solo_only): (PartnerReq, Bus, Option<&Laid>, bool),
    out: &mut Vec<DestCand>,
) {
    let (lo, hi) = req.win;
    for t in lo..=hi {
        if let Some(cand) = bus_dest_cand(r, (req, bus, laid, solo_only), t) {
            out.push(cand);
        }
    }
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919
/// Build a [`DestCand`] for placing taken op `req.op` at `(t, bus)` if legal and non-hot.
fn bus_dest_cand(
    r: &Rows,
    (req, bus, laid, solo_only): (PartnerReq, Bus, Option<&Laid>, bool),
    t: i32,
) -> Option<DestCand> {
    let changed = bus != req.orig_bus;
    if !changed && t == req.old {
        return None;
    }
    if solo_only && !slot_allows_form(r.mrt.at(t), Access::Near) {
        return None;
    }
    if row_has_hot(r, laid, t) || r.plan_on(req.op, t, bus).is_none() {
        return None;
    }
    Some(DestCand {
        dist: (t - req.old).abs(),
        earlier: t < req.old,
        tier: partner_row_tier(r, t, bus),
        changed,
        row: t,
        bus,
    })
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-919
/// Whether `op` (currently on `orig_bus`) is a flexible `Table` op on `PM` that may demote onto
/// `DM` at 0 extra DM index registers (`main` when `TAB` has a DM `main` chain or on PM miss;
/// under `swing`, also hot `TAB_pm` ops onto solo DM rows when `TAB` already has a DM block).
fn can_demote_tab_to_dm(r: &Rows, ac: &AddrCtx, (op, orig_bus): (usize, Bus)) -> bool {
    if !is_pm_flex_table(r, op, orig_bus) {
        return false;
    }
    let Some(laid) = ac.laid.as_ref() else {
        return false;
    };
    let is_main = laid::obj_of(r.cx, op).is_some_and(|obj| laid.main[obj]);
    if is_main {
        return ac.bus == Bus::Pm || region_has_dm_main(r, laid, (ac.sched, op));
    }
    r.p.swing && ac.bus == Bus::Dm && region_has_dm_part(r, (ac.sched, op))
}

// TRLC-LINKS: REQ-TC-914
/// Whether `op` is a chained flexible `Table` op currently placed on `PM`.
fn is_pm_flex_table(r: &Rows, op: usize, orig_bus: Bus) -> bool {
    orig_bus == Bus::Pm && r.p.chains && wave::is_flex_table(r, op)
}

// TRLC-LINKS: REQ-TC-919
/// Whether `op`'s region already has at least one `Bus::Dm` access in `sched`.
fn region_has_dm_part(r: &Rows, (sched, op): (&Schedule, usize)) -> bool {
    let Some(rg) = region_of(r.cx, op) else {
        return false;
    };
    sched
        .parts
        .iter()
        .any(|p| p.kind == PartKind::Mem(Bus::Dm) && region_of(r.cx, p.op) == Some(rg))
}

// TRLC-LINKS: REQ-TC-914
/// Whether `op`'s region already has at least one `main`-chain access on `Bus::Dm` in `sched`.
fn region_has_dm_main(r: &Rows, laid: &Laid, (sched, op): (&Schedule, usize)) -> bool {
    let Some(rg) = region_of(r.cx, op) else {
        return false;
    };
    sched
        .parts
        .iter()
        .any(|p| is_dm_main_in_region(r, laid, (p, rg)))
}

// TRLC-LINKS: REQ-TC-914
/// Whether schedule part `p` is a `Bus::Dm` `main`-chain access belonging to region `rg`.
fn is_dm_main_in_region(r: &Rows, laid: &Laid, (p, rg): (&Part, usize)) -> bool {
    if p.kind != PartKind::Mem(Bus::Dm) || region_of(r.cx, p.op) != Some(rg) {
        return false;
    }
    laid::obj_of(r.cx, p.op).is_some_and(|obj| laid.main[obj])
}

// TRLC-LINKS: REQ-TC-914
/// Preference tier for placing a partner memory op on row `t`: 0 = paired with a `main` op on
/// the other bus, 1 = completely memory-free row, 2 = other non-hot row.
fn partner_row_tier(r: &Rows, t: i32, bus: Bus) -> u8 {
    let sl = r.mrt.at(t);
    let other = if bus == Bus::Pm { sl.dm } else { sl.pm };
    if r.p.chains && other.is_some() {
        0
    } else if sl.mem_free() {
        1
    } else {
        2
    }
}

// TRLC-LINKS: REQ-TC-914
/// Relocate a movable `Unit::Move` node sharing modulo row `q` with `op`.
fn relocate_row_move(s: &mut Ims, (op, q): (usize, i32), (ac, tier): (&AddrCtx, u8)) -> bool {
    let r = &s.rows;
    let mv = (0..r.cx.g.ops.len()).find(|&o| is_movable_row_move(r, o, (op, q)));
    let Some(m) = mv else {
        return false;
    };
    relocate_non_mem(s, m, (ac, tier))
}

// TRLC-LINKS: REQ-TC-914
/// Whether `o` is a movable `Unit::Move` node (distinct from `op`) on modulo row `q`.
fn is_movable_row_move(r: &Rows, o: usize, (op, q): (usize, i32)) -> bool {
    if o == op || r.cx.unit(o) != Unit::Move {
        return false;
    }
    repair::movable_node(r, o) && r.t[o].is_some_and(|t| t.rem_euclid(r.ii) == q)
}

// TRLC-LINKS: REQ-TC-914
/// Relocate movable non-memory node `m` to a row in its window that holds no hot memory access.
fn relocate_non_mem(s: &mut Ims, m: usize, (ac, tier): (&AddrCtx, u8)) -> bool {
    let Some((old, claims)) = s.rows.snapshot(m) else {
        return false;
    };
    let (lo, hi) = s.window(m);
    s.rows.take(m);
    let cand: Vec<i32> = wave::nearest_rows(old, lo, hi)
        .into_iter()
        .filter(|&t| t != old && !row_has_hot(&s.rows, ac.laid.as_ref(), t) && s.rows.fits(m, t))
        .take(DEST_ROW_CAP)
        .collect();
    if try_place_plain_rows(s, m, (&cand, (ac.base_score, tier))) {
        return true;
    }
    s.rows.restore(m, old, claims);
    false
}

// TRLC-LINKS: REQ-TC-914
/// Move offending hot/offset op `op` to an `alone`-compatible row in its window and lock `Near`.
fn move_op_to_near(s: &mut Ims, op: usize, (ac, tier): (&AddrCtx, u8)) -> bool {
    relocate_with_form(s, (op, Access::Near), (ac, tier))
}

// TRLC-LINKS: REQ-TC-914
/// Take `op`, find rows in its window accepting `form`, and place on the first legal row.
fn relocate_with_form(
    s: &mut Ims,
    (op, form): (usize, Access),
    (ac, tier): (&AddrCtx, u8),
) -> bool {
    if !repair::movable_node(&s.rows, op) {
        return false;
    }
    let Some((old, claims)) = s.rows.snapshot(op) else {
        return false;
    };
    let bus = s.rows.bus_at(op, old).unwrap_or(ac.bus);
    let old_form = s.rows.form_of(op);
    let win = s.window(op);
    s.rows.take(op);
    let cand = solo_dest_rows(&s.rows, (op, old, bus), (win, form));
    s.rows.set_form(op, form);
    if try_place_form_rows(s, (op, bus), (&cand, (ac.base_score, tier))) {
        return true;
    }
    s.rows.set_form(op, old_form);
    s.rows.restore(op, old, claims);
    false
}

// TRLC-LINKS: REQ-TC-914
/// Rows in `win` accepting already-taken `op` on `bus` in `form` (`Near` or `Bare`).
fn solo_dest_rows(
    r: &Rows,
    (op, old, bus): (usize, i32, Bus),
    ((lo, hi), form): ((i32, i32), Access),
) -> Vec<i32> {
    wave::nearest_rows(old, lo, hi)
        .into_iter()
        .filter(|&t| row_accepts_form(r, (op, t, bus), form))
        .take(DEST_ROW_CAP)
        .collect()
}

// TRLC-LINKS: REQ-TC-914
/// Whether row `t` accepts `op` on `bus` with `Access::Near` (solo) or `Access::Bare` (no compute).
fn row_accepts_form(r: &Rows, (op, t, bus): (usize, i32, Bus), form: Access) -> bool {
    if r.may_pair(op) {
        return r.plan_as(op, (t, bus), form).is_some();
    }
    slot_allows_form(r.mrt.at(t), form) && r.plan_on(op, t, bus).is_some()
}

// TRLC-LINKS: REQ-TC-914
/// Whether MRT slot `sl` is solo (no other mem/move/call) and compute-free when `Bare`.
fn slot_allows_form(sl: &crate::mrt::Slot, form: Access) -> bool {
    let solo = sl.mem_free() && sl.mv.is_none() && sl.call.is_none();
    solo && (form != Access::Bare || sl.compute_free())
}

// TRLC-LINKS: REQ-TC-914
/// Upgrade `op` in place to `Access::Near` if `op` is now `alone` and `may_pair(op)`.
fn lock_near_if_alone(s: &mut Ims, op: usize) {
    if !s.rows.may_pair(op) || s.rows.form_of(op) >= Access::Near {
        return;
    }
    let Some((t, claims)) = s.rows.snapshot(op) else {
        return;
    };
    let bus = s.rows.bus_at(op, t).unwrap_or(Bus::Dm);
    let old_form = s.rows.form_of(op);
    s.rows.take(op);
    s.rows.set_form(op, Access::Near);
    if !s.rows.put_on(op, t, bus) {
        s.rows.set_form(op, old_form);
        s.rows.restore(op, t, claims);
    }
}

// TRLC-LINKS: REQ-TC-914
/// Upgrade an offset or hot op on `ac.bus` from `Shared`/`Near` to `Access::Bare` (either by
/// moving `op` onto a bare row or moving compute off `op`'s row).
fn try_bare_upgrades(s: &mut Ims, ac: &AddrCtx, tier: u8) -> bool {
    let want_offsets = ac.short.is_some_and(|x| x.offsets > 0);
    let ops = bare_candidates(&s.rows, ac, want_offsets);
    for op in ops {
        if try_upgrade_one_bare(s, op, (ac, tier)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-914
/// Candidate ops on `ac.bus` eligible for upgrading to `Access::Bare`: producer-offset places,
/// or laid-out blocks whose hot words span more than one 64-word `Imm6` window.
fn bare_candidates(r: &Rows, ac: &AddrCtx, offsets_only: bool) -> Vec<usize> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for p in ac
        .sched
        .parts
        .iter()
        .filter(|p| p.kind == PartKind::Mem(ac.bus))
    {
        if can_upgrade_bare(r, ac, (p.op, offsets_only)) && seen.insert(p.op) {
            out.push(p.op);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-977
/// Whether op `op` is eligible for upgrading to `Access::Bare`.
fn can_upgrade_bare(r: &Rows, ac: &AddrCtx, (op, offsets_only): (usize, bool)) -> bool {
    let laid_hot = (!offsets_only || ac.laid.is_some()) && wide_laid_hot(r, ac.laid.as_ref(), op);
    let wide_need = r.offset(op) || laid_hot;
    wide_need && r.may_pair(op) && r.form_of(op) < Access::Bare
}

// TRLC-LINKS: REQ-TC-914
/// Whether `op` accesses a hot laid-out object in a region exceeding one `WINDOW` (64 words).
fn wide_laid_hot(r: &Rows, laid_opt: Option<&Laid>, op: usize) -> bool {
    let Some(l) = laid_opt else {
        return false;
    };
    let Some(rg) = region_of(r.cx, op) else {
        return false;
    };
    needs_solo(r, Some(l), op) && l.windows(rg) > 1
}

// TRLC-LINKS: REQ-TC-914
/// Move `op` onto a bare row (or upgrade in place if already bare) and lock `Access::Bare`.
fn try_upgrade_one_bare(s: &mut Ims, op: usize, (ac, tier): (&AddrCtx, u8)) -> bool {
    relocate_with_form(s, (op, Access::Bare), (ac, tier))
}

// TRLC-LINKS: REQ-TC-914
/// Try shifting an out-of-order access in a split level run (`descents > 1`) within its window.
fn try_level_shifts(s: &mut Ims, ac: &AddrCtx, tier: u8) -> bool {
    let Some(laid) = &ac.laid else {
        return false;
    };
    for run in &laid.runs {
        if run_bus(s.rows.cx, &s.rows, run) != ac.bus {
            continue;
        }
        if try_fix_one_run(s, run, (ac, tier)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-914
/// Shift an op adjacent to a descent in `run` to strictly reduce `run_descents`.
fn try_fix_one_run(s: &mut Ims, run: &Run, (ac, tier): (&AddrCtx, u8)) -> bool {
    let qs = run_positions(&s.rows, run);
    let base_desc = count_descents(&qs);
    if base_desc <= 1 {
        return false;
    }
    let m = qs.len();
    for j in 0..m {
        let next = (j + 1) % m;
        if qs[next] >= qs[j] {
            continue;
        }
        if try_shift_run_op(s, (run, j, base_desc), (ac, tier))
            || try_shift_run_op(s, (run, next, base_desc), (ac, tier))
        {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-914
/// Try moving `run.ops[idx]` to a row in its window that strictly lowers `base_desc`.
fn try_shift_run_op(
    s: &mut Ims,
    (run, idx, base_desc): (&Run, usize, usize),
    (ac, tier): (&AddrCtx, u8),
) -> bool {
    let op = run.ops[idx];
    if !repair::movable_node(&s.rows, op) {
        return false;
    }
    let Some((old, claims)) = s.rows.snapshot(op) else {
        return false;
    };
    let bus = s.rows.bus_at(op, old).unwrap_or(ac.bus);
    let qs = run_positions(&s.rows, run);
    let (lo, hi) = s.window(op);
    s.rows.take(op);
    let targets: Vec<(i32, Bus)> = wave::nearest_rows(old, lo, hi)
        .into_iter()
        .filter(|&t| lowers_descents(&qs, (idx, t.rem_euclid(s.rows.ii), base_desc)))
        .filter(|&t| s.rows.plan_on(op, t, bus).is_some())
        .take(DEST_ROW_CAP)
        .map(|t| (t, bus))
        .collect();
    if try_place_targets(s, op, (&targets, (ac.base_score, tier))) {
        return true;
    }
    s.rows.restore(op, old, claims);
    false
}

// TRLC-LINKS: REQ-TC-914
/// Two-op kick: move a shared hot op onto a row held by a movable `main` opposite-bus op,
/// moving that `main` op to a `main`-paired or `mem_free` row simultaneously.
fn try_kick_unshare(s: &mut Ims, ac: &AddrCtx, tier: u8) -> bool {
    let offenders = shared_offenders(&s.rows, ac);
    for (op, _) in offenders {
        if try_kick_one(s, op, (ac, tier)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-914
/// Execute a 2-op kick for stuck hot op `op` into a row occupied by a movable `main` partner.
fn try_kick_one(s: &mut Ims, op: usize, (ac, tier): (&AddrCtx, u8)) -> bool {
    if !repair::movable_node(&s.rows, op) {
        return false;
    }
    let Some((old, claims)) = s.rows.snapshot(op) else {
        return false;
    };
    let (lo, hi) = s.window(op);
    for t in wave::nearest_rows(old, lo, hi).into_iter().take(10) {
        let Some(victim) = kickable_partner(&s.rows, ac, (op, t)) else {
            continue;
        };
        if do_kick_swap(s, (op, old, &claims, t), (victim, ac, tier)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-914
/// A movable non-hot opposite-bus op sitting alone on row `t` that can be kicked for `op`.
fn kickable_partner(r: &Rows, ac: &AddrCtx, (op, t): (usize, i32)) -> Option<usize> {
    let sl = r.mrt.at(t);
    let (own_busy, other) = match ac.bus {
        Bus::Dm => (sl.dm, sl.pm),
        Bus::Pm => (sl.pm, sl.dm),
    };
    let other = other?;
    let clear = own_busy.is_none() && sl.mv.is_none() && sl.call.is_none();
    (clear && partner_is_kickable(r, ac, (op, other))).then_some(other)
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-1012
/// Whether opposite-bus op `other` is distinct from `op`, movable, and either non-hot or a
/// PM-fixed `Scratch` op while repairing a DM shortfall (PM has 7 iregs for small scratch blocks).
fn partner_is_kickable(r: &Rows, ac: &AddrCtx, (op, other): (usize, usize)) -> bool {
    let free_pm_scratch = ac.bus == Bus::Dm && is_pm_scratch_op(r, other);
    other != op
        && repair::movable_node(r, other)
        && not_hot_or_free(r, ac, (other, free_pm_scratch))
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-1012
/// Whether `other` needs no solo row, or is a PM-fixed `Scratch` op freed for a DM repair.
fn not_hot_or_free(r: &Rows, ac: &AddrCtx, (other, free_pm_scratch): (usize, bool)) -> bool {
    !needs_solo(r, ac.laid.as_ref(), other) || free_pm_scratch
}

// TRLC-LINKS: REQ-TC-1012
/// Whether `op` is a PM-fixed `Scratch` access under `Params::swing`.
fn is_pm_scratch_op(r: &Rows, op: usize) -> bool {
    r.p.swing
        && region_of(r.cx, op)
            .is_some_and(|rg| r.cx.d.regions[rg].kind == crate::desc::RegionKind::Scratch)
        && r.buses(op) == [Bus::Pm]
}

// TRLC-LINKS: REQ-TC-1012
/// Like [`row_has_hot`], except when repairing `Bus::Dm` a PM-fixed `Scratch` op does not block
/// pairing a DM `main` access onto its row.
fn row_has_hot_for(r: &Rows, laid_opt: Option<&Laid>, (t, bus): (i32, Bus)) -> bool {
    let sl = r.mrt.at(t);
    let dm_hot = sl.dm.is_some_and(|op| needs_solo(r, laid_opt, op));
    let pm_hot = sl.pm.is_some_and(|op| {
        needs_solo(r, laid_opt, op) && !(bus == Bus::Dm && is_pm_scratch_op(r, op))
    });
    dm_hot || pm_hot
}

// TRLC-LINKS: REQ-TC-914
/// Atomically relocate `victim` off `t` (allowing same-bus PM-set moves and `TAB_pm -> TAB_dm`
/// demotion), place `op` at `t` with `Access::Near`, and verify edges and registers.
fn do_kick_swap(
    s: &mut Ims,
    (op, old, claims, t): (usize, i32, &[(i32, Claim)], i32),
    (victim, ac, tier): (usize, &AddrCtx, u8),
) -> bool {
    let Some((vt, vclaims)) = s.rows.snapshot(victim) else {
        return false;
    };
    let vbus = s.rows.bus_at(victim, vt).unwrap_or(Bus::Pm);
    let vreq = PartnerReq {
        op: victim,
        old: vt,
        orig_bus: vbus,
        target_bus: vbus,
        win: s.window(victim),
    };
    let old_form = s.rows.form_of(op);
    s.rows.take(victim);
    s.rows.take(op);
    let dests = partner_dest_targets(&s.rows, vreq, (ac, true));
    s.rows.set_form(op, Access::Near);
    if try_kick_dests(s, (op, t, victim), (&dests, ac, tier)) {
        return true;
    }
    s.rows.set_form(op, old_form);
    s.rows.restore(victim, vt, vclaims);
    s.rows.restore(op, old, claims.to_vec());
    false
}

// TRLC-LINKS: REQ-TC-914
/// Try each `(vd, v_bus)` destination for taken `victim` while placing taken `op` at `t`.
fn try_kick_dests(
    s: &mut Ims,
    (op, t, victim): (usize, i32, usize),
    (dests, ac, tier): (&[(i32, Bus)], &AddrCtx, u8),
) -> bool {
    let q = t.rem_euclid(s.rows.ii);
    for &(vd, v_bus) in dests.iter().take(4) {
        if vd.rem_euclid(s.rows.ii) == q {
            continue;
        }
        let ok = s.rows.put_on(victim, vd, v_bus) && s.rows.put_on(op, t, ac.bus) && s.edges_hold();
        if ok && accept_addr_move(s, ac.base_score, tier) {
            return true;
        }
        s.rows.take(victim);
        s.rows.take(op);
    }
    false
}

// TRLC-LINKS: REQ-TC-914
/// Place already-taken memory node `op` at the first `(t, bus)` in `targets` passing edges and gate.
fn try_place_targets(
    s: &mut Ims,
    op: usize,
    (targets, (base, tier)): (&[(i32, Bus)], ScoreGate),
) -> bool {
    for &(t, bus) in targets {
        if s.rows.put_on(op, t, bus) && s.edges_hold() && accept_addr_move(s, base, tier) {
            return true;
        }
        s.rows.take(op);
    }
    false
}

// TRLC-LINKS: REQ-TC-914
/// Place already-taken non-memory node `op` at the first row in `cand` passing edges and gate.
fn try_place_plain_rows(s: &mut Ims, op: usize, (cand, (base, tier)): (&[i32], ScoreGate)) -> bool {
    for &t in cand {
        if s.rows.put(op, t) && s.edges_hold() && accept_addr_move(s, base, tier) {
            return true;
        }
        s.rows.take(op);
    }
    false
}

// TRLC-LINKS: REQ-TC-914
/// Place already-taken `op` (with its target `Access` form set) on `bus` at the first legal row.
fn try_place_form_rows(
    s: &mut Ims,
    (op, bus): (usize, Bus),
    (cand, (base, tier)): (&[i32], ScoreGate),
) -> bool {
    for &t in cand {
        if s.rows.put_on(op, t, bus) && s.edges_hold() && accept_addr_move(s, base, tier) {
            return true;
        }
        s.rows.take(op);
    }
    false
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-971
/// Evaluate whether `s` after an addressing move satisfies graduated pressure `tier`:
/// 0 = preserve zero-excess fit / `+0`, 1 = zero extra file overflow + `<= +4` total,
/// 2 = `<= +4` total, 3 = `<= +12`, 4 = `<= +28`, 5 = unconditional fallback.
fn accept_addr_move(s: &mut Ims, base: EvalScore, tier: u8) -> bool {
    if tier >= 5 {
        return true;
    }
    orient::refresh_hints(s);
    tier_accept(base, eval::evaluate(s).score, tier)
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-971
/// Check graduated pressure bound for `tier` (`0..=4`) comparing `sc` against `base`.
fn tier_accept(base: EvalScore, sc: EvalScore, tier: u8) -> bool {
    if tier == 0 {
        return tier0_accept(base, sc);
    }
    let cap = match tier {
        1 | 2 => 4,
        3 => 12,
        _ => 28,
    };
    let file_ok = tier > 1 || sc.2 <= base.2;
    sc.0 <= base.0 && file_ok && sc.1 <= base.1 + cap
}

// TRLC-LINKS: REQ-TC-914
/// Strict tier-0 register gate: preserve colour bounds if already met, else non-worsening excess.
fn tier0_accept(base: EvalScore, sc: EvalScore) -> bool {
    if eval::fits_color_bounds(base) {
        eval::fits_color_bounds(sc)
    } else {
        sc.0 <= base.0 && sc.1 <= base.1
    }
}

// TRLC-LINKS: REQ-TC-914
/// Choose up to [`LEVEL_DROP_BATCH`] record/scratch objects to take off split level runs
/// (by adding them to `Params::hot` in `core.rs`) when `levels` is active and addressing failed.
pub(crate) fn level_drops(
    (cx, ii, p): (&Ctx, i32, &Params),
    carry: &Option<Carry>,
    err: &str,
) -> Vec<usize> {
    let Some(c) = carry.as_ref() else {
        return Vec::new();
    };
    let Some(mut s) = Ims::new(Rows::new(cx, p, ii), None) else {
        return Vec::new();
    };
    let times = c.times();
    if times.len() != cx.g.ops.len() || !s.place(&times) {
        return Vec::new();
    }
    let bus = failing_bus(err);
    let hot: Vec<usize> = p.hot.iter().copied().collect();
    let laid = Laid::with_levels(cx, (&hot, true));
    pick_level_drops(&s.rows, &laid, bus)
}

// TRLC-LINKS: REQ-TC-914
/// Pick up to [`LEVEL_DROP_BATCH`] objects from split runs on `bus`, preferring objects whose
/// removal immediately lowers total stretch count, else objects of the shortest stretch.
fn pick_level_drops(r: &Rows, laid: &Laid, bus: Bus) -> Vec<usize> {
    let split: Vec<&Run> = laid
        .runs
        .iter()
        .filter(|run| run_bus(r.cx, r, run) == bus && count_descents(&run_positions(r, run)) > 1)
        .collect();
    if split.is_empty() {
        return Vec::new();
    }
    let mut dropped = Vec::new();
    for _ in 0..LEVEL_DROP_BATCH {
        let Some(obj) = best_drop_obj(r, &split, &dropped) else {
            break;
        };
        dropped.push(obj);
    }
    dropped
}

// TRLC-LINKS: REQ-TC-914
/// Select one object from `split` runs (not in `skip` or `r.p.hot`) giving the largest drop in
/// total stretches, falling back to the first object of the shortest stretch.
fn best_drop_obj(r: &Rows, split: &[&Run], skip: &[usize]) -> Option<usize> {
    let cands = split_run_objs(r, split, skip);
    let base: usize = split
        .iter()
        .map(|run| stretches_without(r, run, skip))
        .sum();
    let best = cands
        .iter()
        .copied()
        .map(|obj| {
            let mut next = skip.to_vec();
            next.push(obj);
            let after: usize = split
                .iter()
                .map(|run| stretches_without(r, run, &next))
                .sum();
            (after, obj)
        })
        .min();
    match best {
        Some((after, obj)) if after < base => Some(obj),
        _ => shortest_stretch_obj(r, split, skip),
    }
}

// TRLC-LINKS: REQ-TC-914
/// Distinct candidate objects appearing in `split` runs and not yet in `r.p.hot` or `skip`.
fn split_run_objs(r: &Rows, split: &[&Run], skip: &[usize]) -> Vec<usize> {
    let out: BTreeSet<usize> = split
        .iter()
        .flat_map(|run| run.objs.iter().copied())
        .filter(|obj| !r.p.hot.contains(obj) && !skip.contains(obj))
        .collect();
    out.into_iter().collect()
}

// TRLC-LINKS: REQ-TC-914
/// First available object of the shortest stretch among `split` runs (fallback when removing a
/// single object cannot lower `descents` on its own).
fn shortest_stretch_obj(r: &Rows, split: &[&Run], skip: &[usize]) -> Option<usize> {
    split
        .iter()
        .filter_map(|run| run_shortest_stretch(r, run, skip))
        .min()
        .map(|x| x.1)
}

// TRLC-LINKS: REQ-TC-914
/// Shortest monotonic segment `(len, first_obj)` of a still-split `run`, or `None`.
fn run_shortest_stretch(r: &Rows, run: &Run, skip: &[usize]) -> Option<(usize, usize)> {
    let kept: Vec<(usize, i32)> = run
        .objs
        .iter()
        .zip(&run.ops)
        .filter(|&(&obj, _)| !r.p.hot.contains(&obj) && !skip.contains(&obj))
        .map(|(&obj, &op)| (obj, r.t[op].unwrap_or(0).rem_euclid(r.ii)))
        .collect();
    let qs: Vec<i32> = kept.iter().map(|x| x.1).collect();
    if count_descents(&qs) <= 1 {
        return None;
    }
    split_segments(&kept)
        .into_iter()
        .map(|s| (s.len(), s[0]))
        .min()
}

// TRLC-LINKS: REQ-TC-914
/// Partition `(obj, q)` pairs into monotonic non-decreasing `q` segments (matching `stretches`).
fn split_segments(kept: &[(usize, i32)]) -> Vec<Vec<usize>> {
    let mut out: Vec<Vec<usize>> = Vec::new();
    for (j, &(obj, q)) in kept.iter().enumerate() {
        if j == 0 || q < kept[j - 1].1 {
            out.push(Vec::new());
        }
        if let Some(last) = out.last_mut() {
            last.push(obj);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-914
/// Stretch count of `run` after excluding objects in `r.p.hot` and `skip`.
fn stretches_without(r: &Rows, run: &Run, skip: &[usize]) -> usize {
    let qs: Vec<i32> = run
        .objs
        .iter()
        .zip(&run.ops)
        .filter(|&(&obj, _)| !r.p.hot.contains(&obj) && !skip.contains(&obj))
        .map(|(_, &op)| r.t[op].unwrap_or(0).rem_euclid(r.ii))
        .collect();
    let d = count_descents(&qs);
    if qs.is_empty() {
        0
    } else if d <= 1 {
        1
    } else {
        1 + (1..qs.len()).filter(|&j| qs[j] < qs[j - 1]).count()
    }
}

// TRLC-LINKS: REQ-TC-914
/// Bus of level run `run`.
fn run_bus(cx: &Ctx, r: &Rows, run: &Run) -> Bus {
    r.region_bus
        .get(run.region)
        .copied()
        .flatten()
        .or_else(|| match cx.d.regions[run.region].bus {
            crate::desc::Bus::Pm => Some(Bus::Pm),
            _ => Some(Bus::Dm),
        })
        .unwrap_or(Bus::Dm)
}

// TRLC-LINKS: REQ-TC-914
/// Body positions `q` of each access in `run`, in block order.
fn run_positions(r: &Rows, run: &Run) -> Vec<i32> {
    run.ops
        .iter()
        .map(|&op| r.t[op].unwrap_or(0).rem_euclid(r.ii))
        .collect()
}

// TRLC-LINKS: REQ-TC-914
/// Circular descent count of body positions `qs` (matching `addr::steps::stretches`).
fn count_descents(qs: &[i32]) -> usize {
    let n = qs.len();
    if n <= 1 {
        return 0;
    }
    (0..n).filter(|&j| qs[(j + 1) % n] < qs[j]).count()
}

// TRLC-LINKS: REQ-TC-914
/// Whether replacing `qs[idx]` with `new_q` strictly lowers circular descents below `base_desc`.
fn lowers_descents(qs: &[i32], (idx, new_q, base_desc): (usize, i32, usize)) -> bool {
    let mut trial = qs.to_vec();
    trial[idx] = new_q;
    count_descents(&trial) < base_desc
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::Model;
    use sharc_isa::target::Cpu;

    // TRLC-LINKS: REQ-TC-914
    /// Kernel using all 5 DM index regs (`S0..S2` + `REC` window + `TAB_dm` main chain) and
    /// 36 `TAB` objects (> 32 PM cache slots) so every PM conflict set saturates at 2/2.
    fn full_pm_ksd() -> String {
        let mut t = String::from(
            "kernel full_pm\nlanes 2\nregion REC record bus=dm\nregion TAB table bus=any\n\
             region S0 stream step=1 bus=dm\nregion S1 stream step=1 bus=dm\n\
             region S2 stream step=1 bus=dm\n",
        );
        for i in 0..4 {
            t += &format!("obj REC.r{i}\n");
        }
        for i in 0..36 {
            t += &format!("obj TAB.c{i} x=1.0 y=1.0\n");
        }
        t += "s0 = load S0@0\ns1 = load S1@0\n";
        for i in 0..4 {
            t += &format!("v{i} = load REC.r{i}\nk{i} = load TAB.c{i}\n");
            t += &format!("m{i} = fmul v{i} k{i}\na{i} = fadd m{i} s0\n");
        }
        t += "w0 = fadd s1 a3\nz0 = fadd s0 a2\n";
        for i in 4..20 {
            let j = i - 3;
            t += &format!("k{i} = load TAB.c{i}\nw{j} = fadd w{} k{i}\n", j - 1);
        }
        for i in 20..36 {
            let j = i - 19;
            t += &format!("k{i} = load TAB.c{i}\nz{j} = fadd z{} k{i}\n", j - 1);
        }
        t += "fin = fadd w16 z16\n";
        for i in (0..4).rev() {
            t += &format!("b{i} = fadd a{i} fin\nstore REC.r{i} b{i}\n");
        }
        t += "store S2@0 fin\n";
        t
    }

    // TRLC-LINKS: REQ-TC-914
    /// Inject two `main` `TAB_pm` ops onto two distinct hot `REC` objects in their matching PM
    /// sets (keeping `pm_count == 32`, 2/2 in all 16 sets) so two `Reach::No` objects cannot
    /// share offset 0 of the single `REC` window; returns the first `(tab_op, rec_row)`.
    fn inject_full_pm_collision(s: &mut Ims) -> (usize, i32) {
        let sched = pre_color_schedule(s);
        let laid = Laid::with_levels(s.rows.cx, (&sched.hot, sched.levels));
        let mut used_objs = BTreeSet::new();
        let mut first = None;
        for _ in 0..2 {
            let (m, t_rec, obj) =
                find_collision_pair(s, &laid, &used_objs).expect("collision pair at pm_count=32");
            used_objs.insert(obj);
            s.rows.take(m);
            assert!(s.rows.put_on(m, t_rec, Bus::Pm) && s.edges_hold());
            first = first.or(Some((m, t_rec)));
        }
        assert_eq!(s.rows.mrt.pm_count(), 32);
        first.expect("first pair")
    }

    // TRLC-LINKS: REQ-TC-914
    /// Find a `main` `TAB_pm` op and a hot `REC` row (for an unused `REC` object) in the same PM set.
    fn find_collision_pair(
        s: &Ims,
        laid: &Laid,
        used_objs: &BTreeSet<usize>,
    ) -> Option<(usize, i32, usize)> {
        let n = s.rows.cx.g.ops.len();
        let recs: Vec<(i32, usize)> = (0..n)
            .filter(|&o| needs_solo(&s.rows, Some(laid), o))
            .filter_map(|o| Some((s.rows.t[o]?, laid::obj_of(s.rows.cx, o)?)))
            .filter(|&(t, obj)| !used_objs.contains(&obj) && s.rows.mrt.at(t).pm.is_none())
            .collect();
        for m in (0..n).filter(|&o| is_main_pm_flex_tab(&s.rows, laid, o)) {
            let Some((t, obj)) = matching_rec_row(s, m, &recs) else {
                continue;
            };
            return Some((m, t, obj));
        }
        None
    }

    // TRLC-LINKS: REQ-TC-914
    /// First `(rec_row, rec_obj)` in `recs` sharing `m`'s PM set and lying inside `m`'s window.
    fn matching_rec_row(s: &Ims, m: usize, recs: &[(i32, usize)]) -> Option<(i32, usize)> {
        let old = s.rows.t[m]?;
        let set = s.rows.mrt.pm_set(old);
        let (lo, hi) = s.window(m);
        recs.iter()
            .copied()
            .find(|&(t, _)| t >= lo && t <= hi && s.rows.mrt.pm_set(t) == set)
    }

    // TRLC-LINKS: REQ-TC-914
    /// Verify `s` passes addressing, colours, emits, and passes the full validator.
    fn assert_validates(cx: &Ctx, s: &mut Ims) {
        assert!(check(s).is_ok(), "addressing must succeed after relocation");
        s.split_loads();
        let sched = crate::color::color(s).expect("colouring after addr_fix");
        let k = crate::emit::emit(cx, &sched).expect("emit after addr_fix");
        crate::validate::validate(cx, &sched, &k).expect("validate after addr_fix");
    }

    // TRLC-LINKS: REQ-TC-914
    /// With all 32 PM cache slots full (2/2 in all 16 sets), `relocate_partner_mem` must take
    /// `m` before querying `plan_on` so it moves `m` off a hot `REC` row cleanly.
    #[test]
    fn relocate_partner_mem_handles_full_pm_sets() {
        let d = crate::ksd::parse(&full_pm_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let p = Params {
            gap: 6,
            stages: 3,
            swing: true,
            chains: true,
            ..Params::default()
        };
        let mut s = super::super::build(&cx, (48, &p), (None, false)).expect("swing build");
        let (m, t_rec) = inject_full_pm_collision(&mut s);
        let sched = pre_color_schedule(&s);
        let ac = AddrCtx {
            sched: &sched,
            laid: Some(Laid::with_levels(&cx, (&sched.hot, sched.levels))),
            bus: Bus::Dm,
            short: None,
            base_score: eval::evaluate(&s).score,
        };
        assert!(relocate_partner_mem(&mut s, m, (&ac, 0)));
        assert!(s.rows.mrt.at(t_rec).pm.is_none());
        assert_validates(&cx, &mut s);
    }

    // TRLC-LINKS: REQ-TC-914
    /// When all 32 PM cache slots are full and no other row in `m`'s narrow window shares `m`'s
    /// PM conflict set, `relocate_partner_mem` demotes `main` `TAB_pm` to `TAB_dm` (0 extra DM regs).
    #[test]
    fn relocate_partner_mem_demotes_main_tab_pm_to_dm() {
        let d = crate::ksd::parse(&full_pm_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let p = Params {
            gap: 6,
            stages: 3,
            swing: true,
            chains: true,
            ..Params::default()
        };
        let mut s = super::super::build(&cx, (48, &p), (None, false)).expect("swing build");
        let (m, t_rec) = inject_full_pm_collision(&mut s);
        s.est[m] = t_rec - 7;
        s.lst[m] = t_rec + 7;
        let sched = pre_color_schedule(&s);
        let ac = AddrCtx {
            sched: &sched,
            laid: Some(Laid::with_levels(&cx, (&sched.hot, sched.levels))),
            bus: Bus::Dm,
            short: None,
            base_score: eval::evaluate(&s).score,
        };
        assert!(relocate_partner_mem(&mut s, m, (&ac, 0)));
        let moved_t = s.rows.t[m].expect("placed");
        assert_eq!(s.rows.bus_at(m, moved_t), Some(Bus::Dm));
        assert!(s.rows.mrt.at(t_rec).pm.is_none());
        assert_validates(&cx, &mut s);
    }

    // TRLC-LINKS: REQ-TC-971
    /// Tight-file `REC` + `TAB` + 4 DM stream kernel (`file_cap = 4`) where two `REC` ops share
    /// rows `6` and `7` with `TAB_pm` ops (`1 short` on DM) and relocating `k0` onto the nearest
    /// free row `5` (`dist = 1`, earlier) pushes `live[6]` to `5 > 4`, while row `8` (`dist = 2`,
    /// later) keeps `MaxLive <= 4`.
    fn pressure_addr_ksd() -> String {
        let mut t = String::from(
            "kernel press_addr\nlanes 2\nregion REC record bus=dm\nregion TAB table bus=any\n\
             region S0 stream step=40 bus=dm\nregion S1 stream step=41 bus=dm\n\
             region S2 stream step=42 bus=dm\nregion S3 stream step=43 bus=dm\n\
             obj REC.r0\nobj REC.r1\nobj REC.r2\n\
             obj TAB.t0 x=1.0 y=1.0\nobj TAB.t1 x=1.0 y=1.0\n",
        );
        for (i, r) in [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14]
            .into_iter()
            .enumerate()
        {
            t += &format!("pin p{i} r{r} 1.0\n");
        }
        t += "v0 = load REC.r0\nv1 = load REC.r1\nk0 = load TAB.t0\nk1 = load TAB.t1\n\
              s0 = load S0@0\ns1 = load S1@0\ns2 = load S2@0\n\
              d0 = fadd s0 s2\ne0 = fadd v0 d0\na2 = fadd s0 v0\n\
              g0 = fadd s1 a2\nb0 = fadd v1 k1\nb1 = fadd g0 b0\nc0 = fadd b1 k0\n\
              store REC.r0 e0\nstore REC.r1 b0\nstore S3@0 c0\n\
              v0b = load REC.r0\nstore REC.r2 v0b\n\
              v2 = load REC.r2\nstore REC.r2 v2\n";
        t
    }

    // TRLC-LINKS: REQ-TC-971
    /// Place `pressure_addr_ksd` at `II = 16` with `live[5] == live[6] == live[8] == 4 == file_cap`,
    /// hot `REC` ops on rows `6` and `7` sharing with `k0` and `k1` (`1 short` on DM): every
    /// `dist = 1` move overflows `file_cap`, leaving `k0: 6 -> 8` as the unique clean move.
    fn place_pressure_addr(s: &mut Ims) {
        let mem = [
            (0, 3, Bus::Dm),
            (1, 7, Bus::Dm),
            (2, 6, Bus::Pm),
            (3, 7, Bus::Pm),
            (4, 1, Bus::Dm),
            (5, 4, Bus::Dm),
            (6, 2, Bus::Dm),
            (14, 6, Bus::Dm),
            (15, 11, Bus::Dm),
            (16, 14, Bus::Dm),
            (17, 9, Bus::Dm),
            (18, 10, Bus::Dm),
            (19, 12, Bus::Dm),
            (20, 15, Bus::Dm),
        ];
        for (o, t, b) in mem {
            assert!(s.rows.put_on(o, t, b));
        }
        let comp = [(7, 3), (8, 5), (9, 6), (10, 7), (11, 8), (12, 10), (13, 13)];
        for (o, t) in comp {
            assert!(s.rows.put(o, t));
        }
        assert!(s.edges_hold());
    }

    // TRLC-LINKS: REQ-TC-971
    /// Graduated register-pressure gating in `addr_fix::ensure` rejects the closer `dist = 1`
    /// earlier row that overflows `file_cap = 4`, picking the `dist = 2` later row instead so
    /// the repaired schedule remains colourable and validates.
    #[test]
    fn addr_fix_rejects_file_overflow_move_and_preserves_colorability() {
        let d = crate::ksd::parse(&pressure_addr_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let p = Params {
            gap: 60,
            stages: 2,
            swing: true,
            chains: true,
            ..Params::default()
        };
        let mut s = Ims::new(Rows::new(&cx, &p, 16), None).expect("ims");
        place_pressure_addr(&mut s);
        orient::refresh_hints(&mut s);
        assert_eq!(eval::evaluate(&s).file_excess, 0);
        assert!(
            check(&s).is_err(),
            "shared REC+TAB must trigger DM shortfall"
        );
        ensure(&mut s, false).expect("pressure-respecting addr_fix");
        assert_eq!(
            eval::evaluate(&s).file_excess,
            0,
            "must not push MaxLive over file"
        );
        assert_eq!(
            s.rows.t[2],
            Some(8),
            "must skip overflowing row 5 and pick row 8"
        );
        assert_validates(&cx, &mut s);
    }

    // TRLC-LINKS: REQ-TC-914, REQ-TC-971
    /// When all 32 PM cache slots are full and a hot `TAB_pm` op sharing a hot `REC` row has a
    /// narrow window (`< 16` cycles, no same-PM-set row and cannot demote itself to DM),
    /// `relocate_pm_via_set_demote` demotes another `main` `TAB_pm` op in an adjacent PM set to
    /// `TAB_dm` so the hot op moves off the `REC` row on `PM` within its narrow window.
    #[test]
    fn relocate_pm_via_set_demote_unblocks_hot_pm_in_narrow_window() {
        let d = crate::ksd::parse(&full_pm_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let p = Params {
            gap: 6,
            stages: 3,
            swing: true,
            chains: true,
            ..Params::default()
        };
        let mut s = super::super::build(&cx, (48, &p), (None, false)).expect("swing build");
        let (m, t_rec) = inject_full_pm_collision(&mut s);
        let m_obj = laid::obj_of(&cx, m).expect("tab obj");
        s.est[m] = t_rec - 7;
        s.lst[m] = t_rec + 7;
        let sched = pre_color_schedule(&s);
        let ac = AddrCtx {
            sched: &sched,
            laid: Some(Laid::with_levels(&cx, (&[m_obj], false))),
            bus: Bus::Dm,
            short: None,
            base_score: eval::evaluate(&s).score,
        };
        assert!(relocate_partner_mem(&mut s, m, (&ac, 5)));
        let moved_t = s.rows.t[m].expect("placed");
        assert_eq!(s.rows.bus_at(m, moved_t), Some(Bus::Pm));
        assert!((moved_t - t_rec).abs() <= 7 && moved_t != t_rec);
        assert!(s.rows.mrt.at(t_rec).pm.is_none());
        assert_validates(&cx, &mut s);
    }
}

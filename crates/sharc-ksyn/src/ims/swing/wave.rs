// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Cone-wave backward placement, PM-first table placement off record rows, and bounded
//! monotonic-displacement eviction fallback (REQ-TC-911, REQ-TC-912, REQ-TC-914).

use std::collections::BTreeSet;

use super::orient::fits_pref;
use crate::desc::RegionKind;
use crate::ims::Ims;
use crate::ir::{Kind, Unit};
use crate::mrt::{Bus, Mrt};
use crate::prep::Ctx;
use crate::rows::{region_of, Claim, Rows};

/// Mutable state carried across the backward cone-wave sweep.
struct WaveState {
    left: Vec<usize>,
    needed: Vec<bool>,
    rem_mem: i32,
    min_est: i32,
}

/// Candidate entry sorted for row `t` in the backward cone-wave sweep.
struct ReadyOp {
    urgent: bool,
    is_load: bool,
    store_opens: bool,
    net_pos: bool,
    inv_rank: usize,
    lo: i32,
    hi: i32,
    op: usize,
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-914, REQ-TC-919
/// Schedule all nodes of `s` using `cone_order`, optional `opt_pref` packing filter, and
/// deadline urgency `margin`; returns `true` when every node is placed and every edge holds.
/// On exit-guard kernels with an anchored guard, places post-guard nodes forward right after the
/// guard first so post-guard stores finish early (leaving pre-guard recurrence windows open and
/// keeping guard-crossing lifetimes short) before running the backward pre-guard cone wave.
pub(crate) fn run(
    s: &mut Ims,
    cone_order: &[usize],
    (opt_pref, margin): (Option<&[u16]>, i32),
) -> bool {
    let cone_rank = build_cone_rank(&s.rows, cone_order);
    if !place_anchor(s) {
        return false;
    }
    if s.rows.cx.d.exit_guard() {
        forward_post_guard_wave(s, &cone_rank, opt_pref);
    }
    backward_wave(s, &cone_rank, (opt_pref, margin));
    compact_pairs(s, opt_pref);
    if !evict_remaining(s, opt_pref) {
        return false;
    }
    finish_schedule(s)
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-914
/// Post-placement tightening shared by cone-wave and pair-unit scheduling: sink producers,
/// hoist stores, unshare `TAB`/`REC` dual-bus rows, and verify all edges hold.
pub(super) fn finish_schedule(s: &mut Ims) -> bool {
    swing_sink(s);
    swing_hoist(s);
    swing_sink(s);
    unshare_tab_off_rec(s);
    if !s.edges_hold() {
        s.note = String::from("swing: loop-carried edge broken after sink/hoist");
        return false;
    }
    true
}

// TRLC-LINKS: REQ-TC-911
/// Eviction penalty added under `Params::swing` when evicting an op from a packed `(Mul, Alu)`
/// row so forced eviction displaces solo ops before shattering existing pairs.
pub(crate) fn packed_penalty(r: &Rows, x: usize) -> u32 {
    if !matches!(r.cx.unit(x), Unit::Mul | Unit::Alu) {
        return 0;
    }
    let Some(t) = r.t[x] else {
        return 0;
    };
    let sl = r.mrt.at(t);
    u32::from(sl.mul.is_some() && sl.alu.is_some()) * 2
}

// TRLC-LINKS: REQ-TC-911
/// Equal-cost tie-break for `Ims::forced` under `Params::swing`: prefer joining an existing
/// compatible partner (`0`), then avoiding shattering a packed pair (`1`), over breaking a pair (`2`).
pub(crate) fn forced_tie(r: &Rows, o: usize, t: i32) -> u8 {
    let sl = r.mrt.at(t);
    let packed = sl.mul.is_some() && sl.alu.is_some();
    let pref = (!r.opt_pref.is_empty()).then_some(r.opt_pref.as_slice());
    if !is_packable(r, o, pref) {
        return u8::from(packed);
    }
    if has_partner(r, o, t) && pref_allows_row(r, (o, t), pref) {
        return 0;
    }
    1 + u8::from(packed)
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912
/// Feasibility fallback for ultra-tight IIs: `Ims::run(backward)` with partner-preferring
/// `free_row` and hard `optMF` partition, followed by sink/hoist/unshare.
pub(crate) fn run_evict_only(s: &mut Ims, backward: bool) -> bool {
    if !s.run(backward) {
        return false;
    }
    swing_sink(s);
    swing_hoist(s);
    swing_sink(s);
    unshare_tab_off_rec(s);
    s.edges_hold()
}

// TRLC-LINKS: REQ-TC-912
/// Partner-preferring free-row lookup for packable `Mul`/`Alu` nodes during `Ims::iterate`:
/// tries compatible partner rows in `lo..=hi`, then any fit in `lo..=hi`, then partners in
/// `(hi + 1).max(lo)..=top` (always respecting `t >= lo`).
pub(crate) fn partner_fit(r: &Rows, o: usize, (lo, hi, top): (i32, i32, i32)) -> Option<i32> {
    if r.cx.roles[o].is_none() || !matches!(r.cx.unit(o), Unit::Mul | Unit::Alu) {
        return None;
    }
    let ok = |t: &i32| has_partner(r, o, *t) && r.fits(o, *t);
    let after = (hi + 1).max(lo);
    (lo..=hi)
        .find(ok)
        .or_else(|| (lo..=hi).find(|&t| r.fits(o, t)))
        .or_else(|| (after..=top).find(ok))
}

// TRLC-LINKS: REQ-TC-911
/// Map every node (including loads, mapped to their earliest consumer) to its `cone_order` rank.
pub(super) fn build_cone_rank(r: &Rows, cone_order: &[usize]) -> Vec<usize> {
    let n = r.cx.g.ops.len();
    let mut rank = vec![usize::MAX; n];
    for (i, &o) in cone_order.iter().enumerate() {
        let node = r.node_of(o).0;
        rank[node] = rank[node].min(i);
    }
    for o in (0..n).filter(|&o| r.is_node(o) && r.is_load(o)) {
        let v = r.cx.g.ops[o].dsts[0];
        let min_r = r.cx.g.uses[v]
            .iter()
            .map(|&(u, _)| rank[r.node_of(u).0])
            .min()
            .unwrap_or(0);
        rank[o] = min_r;
    }
    rank
}

// TRLC-LINKS: REQ-TC-911
/// Place the anchored guard first (never evicted); `false` if the anchor row does not fit.
pub(super) fn place_anchor(s: &mut Ims) -> bool {
    let Some(a) = s.anchor else {
        return true;
    };
    let guard = (0..s.rows.cx.g.ops.len()).find(|&o| s.rows.cx.unit(o) == Unit::Call);
    guard.is_none_or(|g| s.rows.put(g, a))
}

// TRLC-LINKS: REQ-TC-919
/// Forward cone-ordered sweep placing post-guard nodes right after an anchored exit guard so
/// crossing values die promptly and loop-carried store->load edges leave pre-guard slack open.
fn forward_post_guard_wave(s: &mut Ims, cone_rank: &[usize], opt_pref: Option<&[u16]>) {
    let n = s.rows.cx.g.ops.len();
    let Some(g) = (0..n).find(|&o| s.rows.cx.unit(o) == Unit::Call) else {
        return;
    };
    let Some(tg) = s.rows.t[g] else {
        return;
    };
    let mut left: Vec<usize> = (g + 1..n)
        .filter(|&o| s.rows.is_node(o) && s.rows.t[o].is_none())
        .collect();
    if left.is_empty() {
        return;
    }
    let mut rem_mem = left.iter().filter(|&&o| is_mem_node(s.rows.cx, o)).count() as i32;
    let stage_end = ((tg / s.rows.ii) + 1) * s.rows.ii - 1;
    for t in (tg + 1)..=s.limit() {
        if left.is_empty() {
            break;
        }
        let ready = post_ready_at(s, (g, t), (&left, cone_rank));
        let free_rows = (stage_end - t + 1).max(0).min(empty_mem_rows(&s.rows));
        let took = place_post_row(s, (t, free_rows, opt_pref), (&ready, &mut rem_mem));
        left.retain(|x| !took.contains(x));
    }
    compact_pairs(s, opt_pref);
}

// TRLC-LINKS: REQ-TC-919, REQ-TC-1012
/// Place ready post-guard ops at row `t`, updating remaining memory count and returning placed ops.
fn place_post_row(
    s: &mut Ims,
    (t, free_rows, opt_pref): (i32, i32, Option<&[u16]>),
    (ready, rem_mem): (&[PostReady], &mut i32),
) -> Vec<usize> {
    let mut took = Vec::new();
    for item in ready {
        let not_urgent = item.hi - t > 2;
        if !place_post_op(
            s,
            (item.op, item.lo, t, not_urgent),
            (opt_pref, *rem_mem, free_rows),
        ) {
            continue;
        }
        *rem_mem -= i32::from(is_mem_node(s.rows.cx, item.op));
        took.push(item.op);
    }
    took
}

/// Ready post-guard node sorted for row `t` in [`forward_post_guard_wave`].
struct PostReady {
    tier: u8,
    deadline: i32,
    is_load: bool,
    not_store: bool,
    cone_rank: usize,
    hi: i32,
    lo: i32,
    op: usize,
}

// TRLC-LINKS: REQ-TC-919, REQ-TC-1012
/// Collect ready post-guard nodes at row `t`: all same-iteration post-guard predecessors placed
/// and `t in [lo, hi]`, ordering tight-deadline nodes (`hi - t <= 24`) Earliest-Deadline-First
/// (so critical post-guard remat loads issue before loose stores), else stores, computes, loads.
fn post_ready_at(
    s: &Ims,
    (g, t): (usize, i32),
    (left, cone_rank): (&[usize], &[usize]),
) -> Vec<PostReady> {
    let mut out = Vec::new();
    for &o in left {
        if !post_preds_placed(s, g, o) {
            continue;
        }
        let (lo, hi) = s.window(o);
        if t < lo || t > hi {
            continue;
        }
        let tight = hi - t <= 24;
        let is_store = matches!(s.rows.cx.g.ops[o].kind, Kind::Store { .. });
        let is_load = s.rows.is_load(o);
        out.push(PostReady {
            tier: u8::from(!tight),
            deadline: if tight { hi } else { 0 },
            is_load: !tight && is_load,
            not_store: !is_store,
            cone_rank: cone_rank[o],
            hi,
            lo,
            op: o,
        });
    }
    out.sort_unstable_by_key(|r| {
        (
            r.tier,
            r.deadline,
            r.is_load,
            r.not_store,
            r.cone_rank,
            r.hi,
            r.lo,
            r.op,
        )
    });
    out
}

// TRLC-LINKS: REQ-TC-919
/// Whether every same-iteration post-guard predecessor of node `o` is already placed.
fn post_preds_placed(s: &Ims, g: usize, o: usize) -> bool {
    s.rows.cx.ins[o].iter().all(|&ei| {
        let e = s.rows.cx.g.edges[ei];
        if e.dist > 0 || e.from <= g {
            return true;
        }
        s.rows.t[s.rows.node_of(e.from).0].is_some()
    })
}

// TRLC-LINKS: REQ-TC-919
/// Place one ready post-guard node `o` at row `t` (or pack it onto an earlier partner row in
/// `lo..t`), respecting `opt_pref` and avoiding `TAB`/`REC` bus sharing while slack allows.
fn place_post_op(
    s: &mut Ims,
    (o, lo, t, not_urgent): (usize, i32, i32, bool),
    (opt_pref, rem_mem, free_rows): (Option<&[u16]>, i32, i32),
) -> bool {
    if try_pack_post_earlier(s, (o, lo, t), opt_pref) {
        return true;
    }
    let blocked = defer_table_off_rec(s, (o, t, !not_urgent), (rem_mem, free_rows))
        || !pref_allows_row(&s.rows, (o, t), opt_pref);
    !blocked && s.rows.put(o, t)
}

// TRLC-LINKS: REQ-TC-919
/// Try packing post-guard op `o` onto an earlier partner row in `lo..t` when `t` has no partner.
fn try_pack_post_earlier(
    s: &mut Ims,
    (o, lo, t): (usize, i32, i32),
    opt_pref: Option<&[u16]>,
) -> bool {
    if !is_packable(&s.rows, o, opt_pref) || has_partner(&s.rows, o, t) {
        return false;
    }
    let partner = (lo..t).rev().find(|&t2| {
        has_partner(&s.rows, o, t2)
            && pref_allows_row(&s.rows, (o, t2), opt_pref)
            && s.rows.fits(o, t2)
    });
    partner.is_some_and(|t2| s.rows.put(o, t2))
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-914
/// Backward row-by-row cone-wave sweep from `limit` down to `0`.
fn backward_wave(s: &mut Ims, cone_rank: &[usize], (opt_pref, margin): (Option<&[u16]>, i32)) {
    let mut ws = init_wave(s);
    for t in (0..=s.limit()).rev() {
        let ready = ready_at_row(s, (t, margin), (&ws, cone_rank));
        let free_rows = (t - ws.min_est + 1).max(1).min(empty_mem_rows(&s.rows));
        let took = place_wave_row(s, (t, free_rows, opt_pref), (&ready, &mut ws));
        if !took.is_empty() {
            ws.left.retain(|x| !took.contains(x));
        }
    }
}

// TRLC-LINKS: REQ-TC-911
/// Initialize the unplaced node list, backward live-demand bitset, and remaining memory count.
fn init_wave(s: &Ims) -> WaveState {
    let n = s.rows.cx.g.ops.len();
    let left: Vec<usize> = (0..n)
        .filter(|&o| s.rows.is_node(o) && s.rows.t[o].is_none())
        .collect();
    let mut needed = vec![false; s.rows.cx.g.prod.len()];
    for o in (0..n).filter(|&o| s.rows.t[o].is_some()) {
        for &v in &s.rows.cx.g.ops[o].srcs {
            needed[v] = true;
        }
    }
    let rem_mem = left.iter().filter(|&&o| is_mem_node(s.rows.cx, o)).count() as i32;
    let min_est = left.iter().map(|&o| s.est[o]).min().unwrap_or(0);
    WaveState {
        left,
        needed,
        rem_mem,
        min_est,
    }
}

// TRLC-LINKS: REQ-TC-911
/// Whether node `o` claims a data-memory bus slot.
pub(super) fn is_mem_node(cx: &Ctx, o: usize) -> bool {
    matches!(cx.unit(o), Unit::Mem | Unit::Via | Unit::Gather)
}

// TRLC-LINKS: REQ-TC-914
/// Whether op `o` accesses a `Record` region.
fn is_record_access(cx: &Ctx, o: usize) -> bool {
    region_of(cx, o).is_some_and(|rg| cx.d.regions[rg].kind == RegionKind::Record)
}

// TRLC-LINKS: REQ-TC-914
/// Whether op `o` accesses a `Table` region.
fn is_table_access(cx: &Ctx, o: usize) -> bool {
    region_of(cx, o).is_some_and(|rg| cx.d.regions[rg].kind == RegionKind::Table)
}

// TRLC-LINKS: REQ-TC-914
/// Whether op `o` is a flexible-bus `Table` access (can choose PM or DM).
pub(super) fn is_flex_table(r: &Rows, o: usize) -> bool {
    r.buses(o).len() > 1 && is_table_access(r.cx, o)
}

// TRLC-LINKS: REQ-TC-914
/// Whether row `t` currently holds a `Record` access on the DM bus.
fn dm_holds_record(r: &Rows, t: i32) -> bool {
    r.mrt.at(t).dm.is_some_and(|d| is_record_access(r.cx, d))
}

// TRLC-LINKS: REQ-TC-914
/// Whether row `t` currently holds a `Table` access on the PM bus.
fn pm_holds_table(r: &Rows, t: i32) -> bool {
    r.mrt.at(t).pm.is_some_and(|p| is_table_access(r.cx, p))
}

// TRLC-LINKS: REQ-TC-914
/// Number of modulo rows `0..ii` with both memory buses free and able to accept memory ops.
pub(super) fn empty_mem_rows(r: &Rows) -> i32 {
    (0..r.ii)
        .filter(|&q| {
            let sl = r.mrt.at(q);
            sl.mem_free() && sl.takes_mem()
        })
        .count() as i32
}

// TRLC-LINKS: REQ-TC-914
/// Whether the PM conflict cache still has unused capacity across the loop.
pub(super) fn pm_has_room(r: &Rows) -> bool {
    let pm = r.cx.m.pm();
    r.mrt.pm_count() < (pm.sets * pm.ways) as i32
}

// TRLC-LINKS: REQ-TC-914
/// Whether placing `o` at row `t` would share a `mod II` row between `Record` and `Table`
/// or force a flexible `Table` access onto DM while PM cache capacity still remains.
pub(super) fn shares_rec_tab(r: &Rows, o: usize, t: i32) -> bool {
    if is_flex_table(r, o) {
        return dm_holds_record(r, t) || (pm_has_room(r) && !r.mrt.bus_free(t, Bus::Pm));
    }
    is_record_access(r.cx, o) && pm_holds_table(r, t)
}

// TRLC-LINKS: REQ-TC-911
/// Collect and sort all unplaced nodes ready at row `t` in the backward cone-wave sweep.
fn ready_at_row(
    s: &Ims,
    (t, margin): (i32, i32),
    (ws, cone_rank): (&WaveState, &[usize]),
) -> Vec<ReadyOp> {
    let mut ready: Vec<ReadyOp> = ws
        .left
        .iter()
        .copied()
        .filter(|&o| s.succs_placed(o))
        .filter_map(|o| make_ready(s, (o, t, margin), (ws, cone_rank)))
        .collect();
    ready.sort_by_key(ready_sort_key);
    ready
}

// TRLC-LINKS: REQ-TC-911
/// Build a [`ReadyOp`] for `o` at row `t` if `t` lies inside `o`'s current `[lo, hi]` window.
fn make_ready(
    s: &Ims,
    (o, t, margin): (usize, i32, i32),
    (ws, cone_rank): (&WaveState, &[usize]),
) -> Option<ReadyOp> {
    let (lo, hi) = s.window(o);
    if t < lo || t > hi {
        return None;
    }
    let net = backward_net(s, o, &ws.needed);
    let is_store = matches!(s.rows.cx.g.ops[o].kind, Kind::Store { .. });
    Some(ReadyOp {
        urgent: t - lo <= margin,
        is_load: s.rows.is_load(o),
        store_opens: is_store && net > 0,
        net_pos: net > 0,
        inv_rank: usize::MAX - cone_rank[o],
        lo,
        hi,
        op: o,
    })
}

// TRLC-LINKS: REQ-TC-911
/// Net change in backward live-value demands if node `o` is placed now.
pub(super) fn backward_net(s: &Ims, o: usize, needed: &[bool]) -> i32 {
    let cx = s.rows.cx;
    let mut opens = 0i32;
    let mut seen = BTreeSet::new();
    for op in (0..cx.g.ops.len()).filter(|&k| s.rows.node_of(k).0 == o) {
        opens += count_new_srcs(cx, op, (needed, &mut seen));
    }
    let closes = cx.g.ops[o].dsts.iter().filter(|&&v| needed[v]).count() as i32;
    opens - closes
}

// TRLC-LINKS: REQ-TC-911
/// Count newly opened backward live-value demands read by op `op`.
fn count_new_srcs(cx: &Ctx, op: usize, (needed, seen): (&[bool], &mut BTreeSet<usize>)) -> i32 {
    let mut opens = 0i32;
    for &v in &cx.g.ops[op].srcs {
        if seen.insert(v) && !needed[v] && cx.g.prod[v].is_some() {
            opens += 1;
        }
    }
    opens
}

// TRLC-LINKS: REQ-TC-911
/// Deterministic sort key for ready ops at row `t`: urgent deadlines first, then loads, then
/// register-closing ops of the active cone (highest `cone_rank`).
fn ready_sort_key(r: &ReadyOp) -> (u8, bool, bool, bool, usize, std::cmp::Reverse<i32>, usize) {
    if r.urgent {
        (0, false, false, false, 0, std::cmp::Reverse(r.lo), r.op)
    } else {
        (
            1,
            !r.is_load,
            r.store_opens,
            r.net_pos,
            r.inv_rank,
            std::cmp::Reverse(r.lo),
            r.op,
        )
    }
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-914
/// Place eligible ready ops into row `t`, avoiding `TAB`-on-`REC` dual-bus sharing while
/// bus slack exists and optionally respecting `opt_pref`.
fn place_wave_row(
    s: &mut Ims,
    (t, rows_left, opt_pref): (i32, i32, Option<&[u16]>),
    (ready, ws): (&[ReadyOp], &mut WaveState),
) -> Vec<usize> {
    let mut took = Vec::new();
    for item in ready {
        if try_place_wave_op(s, (item, t, rows_left), (opt_pref, ws)) {
            took.push(item.op);
        }
    }
    took
}

// TRLC-LINKS: REQ-TC-912
/// Whether `o` is a packable MF compute op (matching `opt_pref` when active).
fn is_packable(r: &Rows, o: usize, opt_pref: Option<&[u16]>) -> bool {
    r.cx.roles[o].is_some() && opt_pref.is_none_or(|p| fits_pref(r.cx, o, p))
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-914
/// Try placing one ready op `item` on row `t` (or packing an MF compute op onto an existing
/// compatible partner row nearby in `[lo, hi]` so empty rows stay free for unpackable ops).
fn try_place_wave_op(
    s: &mut Ims,
    (item, t, rows_left): (&ReadyOp, i32, i32),
    (opt_pref, ws): (Option<&[u16]>, &mut WaveState),
) -> bool {
    let o = item.op;
    if let Some(t2) = pack_partner_row(s, (o, t, item.hi), opt_pref) {
        if s.rows.put(o, t2) {
            record_placed(s, o, ws);
            return true;
        }
    }
    let blocked = defer_table_off_rec(s, (o, t, item.urgent), (ws.rem_mem, rows_left))
        || !pref_allows_row(&s.rows, (o, t), opt_pref);
    if blocked || !s.rows.put(o, t) {
        return false;
    }
    record_placed(s, o, ws);
    true
}

// TRLC-LINKS: REQ-TC-912
/// Whether row `t` already holds the opposite MF compute op for `o`.
fn has_partner(r: &Rows, o: usize, t: i32) -> bool {
    let sl = r.mrt.at(t);
    match r.cx.unit(o) {
        Unit::Mul => sl.alu.is_some(),
        Unit::Alu => sl.mul.is_some(),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-912
/// If `o` is a packable MF compute op and row `t` has no partner yet, find the closest row in
/// `t + 1..=hi` holding a compatible partner so empty rows stay open for unpackable ops.
fn pack_partner_row(
    s: &Ims,
    (o, t, hi): (usize, i32, i32),
    opt_pref: Option<&[u16]>,
) -> Option<i32> {
    let r = &s.rows;
    if !is_packable(r, o, opt_pref) || has_partner(r, o, t) {
        return None;
    }
    (t + 1..=hi)
        .find(|&t2| has_partner(r, o, t2) && pref_allows_row(r, (o, t2), opt_pref) && r.fits(o, t2))
}

// TRLC-LINKS: REQ-TC-914
/// Defer a non-urgent `TAB`/`REC` access off a row holding the other region while enough
/// rows remain to absorb all remaining memory ops without dual-access sharing.
pub(super) fn defer_table_off_rec(
    s: &Ims,
    (o, t, urgent): (usize, i32, bool),
    (rem_mem, rows_left): (i32, i32),
) -> bool {
    if urgent || rem_mem > rows_left {
        return false;
    }
    shares_rec_tab(&s.rows, o, t)
}

// TRLC-LINKS: REQ-TC-912
/// When `opt_pref` is active, require a compute op joining a partner on row `t` to match `opt_pref`.
fn pref_allows_row(r: &Rows, (o, t): (usize, i32), opt_pref: Option<&[u16]>) -> bool {
    let Some(pref) = opt_pref else {
        return true;
    };
    let slot = r.mrt.at(t);
    let partner = match r.cx.unit(o) {
        Unit::Mul => slot.alu,
        Unit::Alu => slot.mul,
        _ => None,
    };
    let Some(other) = partner else {
        return true;
    };
    fits_pref(r.cx, o, pref) && fits_pref(r.cx, other, pref)
}

// TRLC-LINKS: REQ-TC-911
/// Update backward live demands and remaining memory count after placing `o`.
fn record_placed(s: &Ims, o: usize, ws: &mut WaveState) {
    let cx = s.rows.cx;
    if is_mem_node(cx, o) {
        ws.rem_mem -= 1;
    }
    for op in (0..cx.g.ops.len()).filter(|&k| s.rows.node_of(k).0 == o) {
        cx.g.ops[op].dsts.iter().for_each(|&v| ws.needed[v] = false);
        cx.g.ops[op].srcs.iter().for_each(|&v| ws.needed[v] = true);
    }
}

// TRLC-LINKS: REQ-TC-911
/// Place all nodes left unplaced by the backward wave via `Ims::iterate` urgency eviction.
pub(super) fn evict_remaining(s: &mut Ims, _opt_pref: Option<&[u16]>) -> bool {
    let n = s.rows.cx.g.ops.len();
    let queue: BTreeSet<(usize, usize)> = (0..n)
        .filter(|&o| s.rows.is_node(o) && s.rows.t[o].is_none())
        .map(|o| (s.rank[o], o))
        .collect();
    s.iterate(queue)
}

// TRLC-LINKS: REQ-TC-912
/// Zipper placed solo packable `Mul`s and `Alu`s onto each other's rows within their legal
/// windows so empty compute rows open up for unpackable/solo ops before eviction runs.
fn compact_pairs(s: &mut Ims, opt_pref: Option<&[u16]>) {
    for _ in 0..2 {
        let moved = compact_unit(s, Unit::Mul, opt_pref) | compact_unit(s, Unit::Alu, opt_pref);
        if !moved {
            break;
        }
    }
}

// TRLC-LINKS: REQ-TC-912
/// Move placed solo packable ops of `unit` onto existing compatible partner rows in `[lo, hi]`.
fn compact_unit(s: &mut Ims, unit: Unit, opt_pref: Option<&[u16]>) -> bool {
    let n = s.rows.cx.g.ops.len();
    let solos: Vec<usize> = (0..n)
        .filter(|&o| is_solo_packable(&s.rows, (o, unit), opt_pref))
        .collect();
    let mut moved = false;
    for o in solos {
        let Some(old) = s.rows.t[o].filter(|&t| !has_partner(&s.rows, o, t)) else {
            continue;
        };
        let (lo, hi) = s.window(o);
        if let Some(t2) = find_partner_free(s, (o, opt_pref), (lo..=hi).filter(|&t| t != old)) {
            s.rows.move_first(o, [t2]);
            moved = true;
        }
    }
    moved
}

// TRLC-LINKS: REQ-TC-912
/// Whether node `o` is a placed solo packable compute op of `unit`.
fn is_solo_packable(r: &Rows, (o, unit): (usize, Unit), opt_pref: Option<&[u16]>) -> bool {
    if !r.is_node(o) || r.cx.unit(o) != unit || r.cx.roles[o].is_none() {
        return false;
    }
    let Some(t) = r.t[o] else {
        return false;
    };
    !has_partner(r, o, t) && opt_pref.is_none_or(|p| fits_pref(r.cx, o, p))
}

// TRLC-LINKS: REQ-TC-912
/// First row in `rows` where packable MF compute op `o` pairs with an existing partner.
fn find_partner_free(
    s: &Ims,
    (o, opt_pref): (usize, Option<&[u16]>),
    rows: impl Iterator<Item = i32>,
) -> Option<i32> {
    let r = &s.rows;
    if r.cx.roles[o].is_none() || opt_pref.is_some_and(|p| !fits_pref(r.cx, o, p)) {
        return None;
    }
    rows.into_iter()
        .find(|&t| has_partner(r, o, t) && pref_allows_row(r, (o, t), opt_pref) && r.fits(o, t))
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-914
/// Sink producers as late as readers allow without sliding `TAB` onto `REC` rows (or vice versa).
fn swing_sink(s: &mut Ims) {
    let n = s.rows.cx.g.ops.len();
    let mut ord: Vec<usize> = (0..n)
        .filter(|&o| s.rows.is_node(o) && s.rows.cx.unit(o) != Unit::Call)
        .collect();
    ord.sort_by_key(|&o| (std::cmp::Reverse(s.rows.t[o]), o));
    for o in ord {
        let Some(old) = s.rows.t[o].filter(|_| s.sinks(o)) else {
            continue;
        };
        let hi = s.window(o).1;
        let rows: Vec<i32> = (old + 1..=hi)
            .rev()
            .filter(|&t| !shares_rec_tab(&s.rows, o, t))
            .collect();
        s.rows.move_first(o, rows);
    }
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-914
/// Hoist stores as early as operands allow without sliding `REC` stores onto `TAB` rows.
fn swing_hoist(s: &mut Ims) {
    let n = s.rows.cx.g.ops.len();
    let mut ord: Vec<usize> = (0..n)
        .filter(|&o| s.rows.is_node(o) && s.rows.cx.unit(o) == Unit::Mem && !s.rows.is_load(o))
        .collect();
    ord.sort_by_key(|&o| (s.rows.t[o], o));
    for o in ord {
        let Some(old) = s.rows.t[o] else {
            continue;
        };
        let lo = s.window(o).0;
        let rows: Vec<i32> = (lo..old)
            .filter(|&t| !shares_rec_tab(&s.rows, o, t))
            .collect();
        s.rows.move_first(o, rows);
    }
}

// TRLC-LINKS: REQ-TC-914
/// Unshare dual-bus `DM`+`PM` memory rows so `REC`, `SCRATCH`, and DM-`TAB` accesses keep
/// `Reach::Imm6` (`alone == true`) wherever free rows exist: moves flexible `TAB` loads onto
/// DM-free PM rows first, then moves remaining shared DM accesses onto PM-free DM rows.
pub(super) fn unshare_tab_off_rec(s: &mut Ims) {
    unshare_flex_tabs(s);
    unshare_dm_off_pm(s);
}

// TRLC-LINKS: REQ-TC-914
/// Move flexible `TAB` loads off DM-occupied rows (and off DM) onto DM-free PM rows.
fn unshare_flex_tabs(s: &mut Ims) {
    let n = s.rows.cx.g.ops.len();
    let tabs: Vec<usize> = (0..n)
        .filter(|&o| s.rows.is_node(o) && is_flex_table(&s.rows, o))
        .collect();
    for o in tabs {
        let needs = s.rows.t[o]
            .is_some_and(|t| s.rows.mrt.at(t).dm.is_some() || s.rows.bus_at(o, t) != Some(Bus::Pm));
        if needs {
            move_to_clean_bus_row(s, o, Bus::Pm);
        }
    }
}

// TRLC-LINKS: REQ-TC-914
/// Move DM memory ops currently sharing a modulo row with a PM access onto PM-free DM rows.
fn unshare_dm_off_pm(s: &mut Ims) {
    let n = s.rows.cx.g.ops.len();
    let dms: Vec<usize> = (0..n)
        .filter(|&o| s.rows.is_node(o) && s.rows.cx.unit(o) == Unit::Mem)
        .collect();
    for o in dms {
        let needs = s.rows.t[o]
            .is_some_and(|t| s.rows.bus_at(o, t) == Some(Bus::Dm) && s.rows.mrt.at(t).pm.is_some());
        if needs {
            move_to_clean_bus_row(s, o, Bus::Dm);
        }
    }
}

// TRLC-LINKS: REQ-TC-914
/// Take memory op `o` before querying `plan_on` (so full PM sets see `o`'s freed slot and
/// in-place DM->PM flips work), then place `o` on the nearest opposite-bus-free row on `bus`.
fn move_to_clean_bus_row(s: &mut Ims, o: usize, bus: Bus) {
    let Some((old, claims)) = s.rows.snapshot(o) else {
        return;
    };
    let (lo, hi) = s.window(o);
    let lo = if s.rows.p.chains { lo.max(old - 8) } else { lo };
    s.rows.take(o);
    let rows: Vec<i32> = nearest_rows(old, lo, hi)
        .into_iter()
        .filter(|&t| other_bus_free(&s.rows, t, bus) && s.rows.plan_on(o, t, bus).is_some())
        .collect();
    for t in rows {
        if s.rows.put_on(o, t, bus) && s.edges_hold() {
            return;
        }
        s.rows.take(o);
    }
    s.rows.restore(o, old, claims);
}

// TRLC-LINKS: REQ-TC-914
/// Whether the bus opposite `bus` is unoccupied on modulo row `t`.
fn other_bus_free(r: &Rows, t: i32, bus: Bus) -> bool {
    let sl = r.mrt.at(t);
    match bus {
        Bus::Pm => sl.dm.is_none(),
        Bus::Dm => sl.pm.is_none(),
    }
}

// TRLC-LINKS: REQ-TC-914
/// Candidate rows in `lo..=hi`, ordered closest to `old` (later first, shortening live ranges)
/// so a DM-placed `TAB` load can also flip onto PM in place at `old`.
pub(super) fn nearest_rows(old: i32, lo: i32, hi: i32) -> Vec<i32> {
    let mut rows: Vec<i32> = (lo..=hi).collect();
    rows.sort_by_key(|&t| ((t - old).abs(), t < old, t));
    rows
}

// TRLC-LINKS: REQ-TC-914
/// Choose a `(t, bus)` slot in `lo..=hi` (latest first) for a split load under `Params::swing`,
/// preferring `REC`/`TAB`-disjoint rows and PM for `TAB` loads.
pub(crate) fn again_slot(
    r: &Rows,
    (l, keep_clean): (usize, bool),
    (lo, hi): (i32, i32),
) -> Option<(i32, Bus)> {
    again_slot_on((&r.mrt, r), (l, keep_clean), (lo, hi))
}

// TRLC-LINKS: REQ-TC-914, REQ-TC-913
/// Identical to [`again_slot`] against an explicit `mrt` (used by `eval::simulate_loads` so
/// pre-`split_loads` evaluation is bit-for-bit identical to `Ims::split_loads`).
pub(super) fn again_slot_on(
    (mrt, r): (&Mrt, &Rows),
    (l, keep_clean): (usize, bool),
    (lo, hi): (i32, i32),
) -> Option<(i32, Bus)> {
    if let Some(slot) = empty_mem_split_slot((mrt, r), l, (lo, hi)) {
        return Some(slot);
    }
    if let Some(slot) = clean_split_slot_on((mrt, r), l, (lo, hi)) {
        return Some(slot);
    }
    if is_flex_table(r, l) || (keep_clean && is_record_access(r.cx, l)) {
        return None;
    }
    (lo..=hi).rev().find_map(|t| {
        let b = r
            .buses(l)
            .into_iter()
            .find(|&b| access_fits_mrt((mrt, r), l, (t, b)))?;
        Some((t, b))
    })
}

// TRLC-LINKS: REQ-TC-914
/// Latest completely memory-free row (`dm.is_none() && pm.is_none()`) in `lo..=hi` on `mrt`
/// so split loads preserve `Reach::Imm6` (`alone == true`) for both themselves and DM peers.
fn empty_mem_split_slot(
    (mrt, r): (&Mrt, &Rows),
    l: usize,
    (lo, hi): (i32, i32),
) -> Option<(i32, Bus)> {
    (lo..=hi).rev().find_map(|t| {
        if !mrt.at(t).mem_free() {
            return None;
        }
        let b = r
            .buses(l)
            .into_iter()
            .find(|&b| access_fits_mrt((mrt, r), l, (t, b)))?;
        Some((t, b))
    })
}

// TRLC-LINKS: REQ-TC-913
/// Whether access claims of load `l` at `(t, bus)` fit in `mrt`.
pub(super) fn access_fits_mrt((mrt, r): (&Mrt, &Rows), l: usize, (t, bus): (i32, Bus)) -> bool {
    r.access(l, t, bus)
        .iter()
        .all(|&(u, c)| claim_free_mrt(mrt, u, c))
}

// TRLC-LINKS: REQ-TC-913
/// Whether one access claim `(t, c)` is free in `mrt`.
fn claim_free_mrt(mrt: &Mrt, t: i32, c: Claim) -> bool {
    let sl = mrt.at(t);
    match c {
        Claim::Bus(b) => mrt.bus_free(t, b),
        Claim::Solo => sl.mem_free() && sl.control_free(),
        Claim::NoComp => sl.compute_free() && !sl.no_comp,
        _ => true,
    }
}

// TRLC-LINKS: REQ-TC-914
/// Latest `(t, bus)` in `lo..=hi` on `mrt` keeping `TAB` on PM off `REC` (or `REC` on DM off `TAB`).
fn clean_split_slot_on(
    (mrt, r): (&Mrt, &Rows),
    l: usize,
    (lo, hi): (i32, i32),
) -> Option<(i32, Bus)> {
    let fits = |t: i32, b: Bus| access_fits_mrt((mrt, r), l, (t, b));
    if is_flex_table(r, l) {
        return (lo..=hi)
            .rev()
            .find(|&t| !mrt_dm_rec(mrt, r.cx, t) && fits(t, Bus::Pm))
            .map(|t| (t, Bus::Pm));
    }
    if is_record_access(r.cx, l) {
        return (lo..=hi)
            .rev()
            .find(|&t| !mrt_pm_tab(mrt, r.cx, t) && fits(t, Bus::Dm))
            .map(|t| (t, Bus::Dm));
    }
    None
}

// TRLC-LINKS: REQ-TC-914
/// Whether `mrt` row `t` holds a `Record` access on DM.
fn mrt_dm_rec(mrt: &Mrt, cx: &Ctx, t: i32) -> bool {
    mrt.at(t).dm.is_some_and(|d| is_record_access(cx, d))
}

// TRLC-LINKS: REQ-TC-914
/// Whether `mrt` row `t` holds a `Table` access on PM.
fn mrt_pm_tab(mrt: &Mrt, cx: &Ctx, t: i32) -> bool {
    mrt.at(t).pm.is_some_and(|p| is_table_access(cx, p))
}

// TRLC-LINKS: REQ-TC-911
/// Classify why the first unplaced node of `s` failed to place (for `KSYN_CLIMBLOG` diagnostics).
pub(super) fn diagnose_fail(s: &Ims) -> String {
    let r = &s.rows;
    let unplaced: Vec<usize> = (0..r.cx.g.ops.len())
        .filter(|&o| r.is_node(o) && r.t[o].is_none())
        .collect();
    let Some(&op) = unplaced.first() else {
        return format!("post_check: {}", s.note);
    };
    let (lo, hi) = s.window(op);
    let reason = fail_category(r, op, (lo, hi));
    let (pk, sm, sa, em) = mrt_compute_counts(r);
    let u = r.cx.unit(op);
    format!(
        "{reason} op {op} ({u:?}, win={lo}..={hi}, left={}, mrt[pk={pk} sM={sm} sA={sa} em={em}]): {}",
        unplaced.len(),
        s.note
    )
}

// TRLC-LINKS: REQ-TC-911
/// Count `(packed, solo_mul, solo_alu, empty_compute)` modulo rows in `r.mrt`.
fn mrt_compute_counts(r: &Rows) -> (usize, usize, usize, usize) {
    let (mut pk, mut sm, mut sa, mut em) = (0, 0, 0, 0);
    for q in 0..r.ii {
        let sl = r.mrt.at(q);
        match (sl.mul.is_some(), sl.alu.is_some()) {
            (true, true) => pk += 1,
            (true, false) => sm += 1,
            (false, true) => sa += 1,
            (false, false) => em += usize::from(sl.control_free() && !sl.no_comp),
        }
    }
    (pk, sm, sa, em)
}

// TRLC-LINKS: REQ-TC-911
/// Reason category for unplaced node `op` across its current `[lo, hi]` window.
fn fail_category(r: &Rows, op: usize, (lo, hi): (i32, i32)) -> &'static str {
    if lo > hi {
        return "window_empty";
    }
    match r.cx.unit(op) {
        Unit::Mul | Unit::Alu => compute_fail_reason(r, op, (lo, hi)),
        Unit::Mem | Unit::Via | Unit::Gather => bus_fail_reason(r, op, (lo, hi)),
        _ => "slot_or_hazard",
    }
}

// TRLC-LINKS: REQ-TC-911
/// Distinguish `compute_full`, `mf_pair_reject`, and `hazard_or_quiet` for a Mul/Alu op.
fn compute_fail_reason(r: &Rows, op: usize, (lo, hi): (i32, i32)) -> &'static str {
    let is_mul = r.cx.unit(op) == Unit::Mul;
    let (mut field_open, mut pair_block) = (false, false);
    for t in lo..=hi.min(lo + r.ii - 1) {
        let (open, blocked) = row_compute_state(r, (op, is_mul), t);
        field_open |= open;
        pair_block |= blocked;
    }
    if !field_open {
        "compute_full"
    } else if pair_block {
        "mf_pair_reject"
    } else {
        "hazard_or_quiet"
    }
}

// TRLC-LINKS: REQ-TC-911
/// Check `(field_open, pair_rejected)` for compute op `op` on row `t`.
fn row_compute_state(r: &Rows, (op, is_mul): (usize, bool), t: i32) -> (bool, bool) {
    let sl = r.mrt.at(t);
    if is_mul {
        let open = sl.mul.is_none();
        (
            open,
            open && sl.alu.is_some() && !r.pair_ok(Some(op), sl.alu),
        )
    } else {
        let open = sl.alu.is_none();
        (
            open,
            open && sl.mul.is_some() && !r.pair_ok(sl.mul, Some(op)),
        )
    }
}

// TRLC-LINKS: REQ-TC-911
/// Distinguish `bus_full` vs `hazard_or_quiet` for a memory op.
fn bus_fail_reason(r: &Rows, op: usize, (lo, hi): (i32, i32)) -> &'static str {
    let buses = r.buses(op);
    let any_bus = (lo..=hi.min(lo + r.ii - 1)).any(|t| buses.iter().any(|&b| r.mrt.bus_free(t, b)));
    if any_bus {
        "hazard_or_quiet"
    } else {
        "bus_full"
    }
}

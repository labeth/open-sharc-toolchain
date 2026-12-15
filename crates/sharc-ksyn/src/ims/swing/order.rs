// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Deterministic cone-local and Swing Modulo Scheduling node orders (REQ-TC-911):
//! load-grouped min-live DFS, split-aware min-live DFS, backward min-live DFS, and
//! bidirectional Llosa SMS swing order.

use std::collections::BTreeSet;

use crate::ims::Ims;
use crate::ir::{Kind, Unit};
use crate::prep::Ctx;

/// The four deterministic node orderings tried by the swing scheduler.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OrderKind {
    /// Forward min-live DFS counting multi-use loads as live (clusters sibling load readers).
    LoadGrouped,
    /// Forward min-live DFS ignoring splittable loads (minimizes computed live set).
    SplitAware,
    /// Backward min-live DFS closing cones from stores and the guard.
    Backward,
    /// Bidirectional Llosa SMS swing order over the iteration DAG.
    LlosaSms,
}

/// Adjacency lists of the intra-iteration (`dist == 0`) non-load DAG.
struct Dag {
    ins: Vec<Vec<usize>>,
    outs: Vec<Vec<usize>>,
}

/// Forward min-live DFS mutable frontier state.
struct FwdState {
    rem_in: Vec<usize>,
    rem_uses: Vec<usize>,
    live_v: Vec<bool>,
    done: Vec<bool>,
    ready: BTreeSet<usize>,
}

// TRLC-LINKS: REQ-TC-911
/// Whether op `o` is a plain load (scheduled adjacent to its readers rather than as a cone root).
fn is_plain_load(cx: &Ctx, o: usize) -> bool {
    matches!(cx.g.ops[o].kind, Kind::Load { via: false, .. })
}

// TRLC-LINKS: REQ-TC-911
/// Build the intra-iteration (`dist == 0`) non-load DAG, including select else-ordering edges.
fn nonload_dag(cx: &Ctx) -> Dag {
    let n = cx.g.ops.len();
    let (mut ins, mut outs) = (vec![Vec::new(); n], vec![Vec::new(); n]);
    for e in &cx.g.edges {
        let keep = e.dist == 0 && e.from != e.to;
        if keep && !is_plain_load(cx, e.from) && !is_plain_load(cx, e.to) {
            ins[e.to].push(e.from);
            outs[e.from].push(e.to);
        }
    }
    add_select_edges(cx, (&mut ins, &mut outs));
    dedup_adj(&mut ins);
    dedup_adj(&mut outs);
    Dag { ins, outs }
}

// TRLC-LINKS: REQ-TC-911
/// Order each `Select` after the other non-load readers of its else operand.
fn add_select_edges(cx: &Ctx, (ins, outs): (&mut [Vec<usize>], &mut [Vec<usize>])) {
    for (v, uses) in cx.g.uses.iter().enumerate() {
        if cx.g.prod[v].is_none() {
            continue;
        }
        let sels: Vec<usize> = uses
            .iter()
            .filter(|&&(u, pos)| pos == 3 && cx.unit(u) == Unit::Sel)
            .map(|&(u, _)| u)
            .collect();
        for s in sels {
            link_else_readers((cx, s), uses, (ins, outs));
        }
    }
}

// TRLC-LINKS: REQ-TC-911
/// Add `u -> s` edges from non-load readers `u != s` of `s`'s else operand.
fn link_else_readers(
    (cx, s): (&Ctx, usize),
    uses: &[(usize, usize)],
    (ins, outs): (&mut [Vec<usize>], &mut [Vec<usize>]),
) {
    for &(u, _) in uses {
        if u != s && !is_plain_load(cx, u) && !is_plain_load(cx, s) {
            ins[s].push(u);
            outs[u].push(s);
        }
    }
}

// TRLC-LINKS: REQ-TC-911
/// Sort and deduplicate each adjacency list for deterministic iteration.
fn dedup_adj(adj: &mut [Vec<usize>]) {
    for list in adj {
        list.sort_unstable();
        list.dedup();
    }
}

// TRLC-LINKS: REQ-TC-911
/// Build the cone ordering `kind` of non-load ops for `s` (mapped onto node indices).
pub(crate) fn compute(s: &Ims, kind: OrderKind) -> Vec<usize> {
    let cx = s.rows.cx;
    let flag = s.rows.flag.map(|f| f.0);
    match kind {
        OrderKind::LoadGrouped => minlive_fwd(cx, flag, true),
        OrderKind::SplitAware => minlive_fwd(cx, flag, false),
        OrderKind::Backward => minlive_bwd(cx, flag),
        OrderKind::LlosaSms => llosa_sms(s),
    }
}

// TRLC-LINKS: REQ-TC-911
/// Forward min-live topological order of non-load ops (`group_loads`: count multi-use loads).
fn minlive_fwd(cx: &Ctx, flag: Option<usize>, group_loads: bool) -> Vec<usize> {
    let dag = nonload_dag(cx);
    let n = cx.g.ops.len();
    let rem_in: Vec<usize> = (0..n).map(|o| dag.ins[o].len()).collect();
    let ready: BTreeSet<usize> = (0..n)
        .filter(|&o| !is_plain_load(cx, o) && rem_in[o] == 0)
        .collect();
    let mut st = FwdState {
        rem_in,
        rem_uses: (0..cx.g.prod.len()).map(|v| cx.g.uses[v].len()).collect(),
        live_v: vec![false; cx.g.prod.len()],
        done: vec![false; n],
        ready,
    };
    let mut order = Vec::with_capacity(n);
    while let Some(&best) = st
        .ready
        .iter()
        .min_by_key(|&&o| fwd_key(cx, (o, flag, group_loads), (&dag, &st)))
    {
        advance_fwd(cx, (best, group_loads), (&dag, &mut st, &mut order));
    }
    order
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-970
/// Priority key for forward min-live DFS: prefer register-closing ops and open cones,
/// deferring pure leaf ops until they directly unblock a consumer; guard last.
fn fwd_key(
    cx: &Ctx,
    (o, flag, group_loads): (usize, Option<usize>, bool),
    (dag, st): (&Dag, &FwdState),
) -> (bool, bool, bool, bool, i32, i32, usize) {
    let (kills, opens_ld, touches) = fwd_src_delta(cx, (o, group_loads), st);
    let opens_self = cx.g.ops[o]
        .dsts
        .iter()
        .filter(|&&v| !cx.g.uses[v].is_empty())
        .count() as i32;
    let net = opens_self + opens_ld - kills;
    let is_store = matches!(cx.g.ops[o].kind, Kind::Store { .. });
    let is_guard = cx.unit(o) == Unit::Call;
    let defer_leaf = should_defer_leaf((dag, st), o, (is_store, net, touches));
    (
        is_guard,
        flag == Some(o),
        defer_leaf,
        !is_store && net > 0,
        net,
        -touches,
        o,
    )
}

// TRLC-LINKS: REQ-TC-970
/// Whether pure leaf op `o` should be deferred until it directly unblocks a consumer.
fn should_defer_leaf(
    (dag, st): (&Dag, &FwdState),
    o: usize,
    (is_store, net, touches): (bool, i32, i32),
) -> bool {
    if !dag.ins[o].is_empty() || is_store {
        return false;
    }
    if net <= 0 || touches != 0 {
        return false;
    }
    !dag.outs[o].iter().any(|&w| st.rem_in[w] <= 1)
}

// TRLC-LINKS: REQ-TC-911
/// Whether reading value `v` opens a shared multi-use plain load under `group_loads`.
fn opens_grouped_load(cx: &Ctx, (v, group_loads, has_more): (usize, bool, bool)) -> bool {
    group_loads && has_more && cx.g.prod[v].is_some_and(|p| is_plain_load(cx, p))
}

// TRLC-LINKS: REQ-TC-911
/// Count live values closed, multi-use loads opened, and already-live values touched by op `o`.
fn fwd_src_delta(cx: &Ctx, (o, group_loads): (usize, bool), st: &FwdState) -> (i32, i32, i32) {
    let (mut kills, mut opens_ld, mut touches) = (0, 0, 0);
    let mut seen = BTreeSet::new();
    for &v in &cx.g.ops[o].srcs {
        if !seen.insert(v) {
            continue;
        }
        let cnt = cx.g.ops[o].srcs.iter().filter(|&&x| x == v).count();
        if st.live_v[v] {
            touches += 1;
            kills += i32::from(st.rem_uses[v] <= cnt);
        } else if opens_grouped_load(cx, (v, group_loads, st.rem_uses[v] > cnt)) {
            opens_ld += 1;
        }
    }
    (kills, opens_ld, touches)
}

// TRLC-LINKS: REQ-TC-911
/// Emit `best` into `order` and update live-value tallies and newly ready successors.
fn advance_fwd(
    cx: &Ctx,
    (best, group_loads): (usize, bool),
    (dag, st, order): (&Dag, &mut FwdState, &mut Vec<usize>),
) {
    st.ready.remove(&best);
    st.done[best] = true;
    order.push(best);
    update_fwd_live(cx, (best, group_loads), st);
    unlock_fwd_succs(best, dag, st);
}

// TRLC-LINKS: REQ-TC-911
/// Update forward live-value flags when emitting `best`.
fn update_fwd_live(cx: &Ctx, (best, group_loads): (usize, bool), st: &mut FwdState) {
    for &v in &cx.g.ops[best].srcs {
        if opens_grouped_load(cx, (v, group_loads, st.rem_uses[v] > 1)) {
            st.live_v[v] = true;
        }
        st.rem_uses[v] = st.rem_uses[v].saturating_sub(1);
        st.live_v[v] &= st.rem_uses[v] > 0;
    }
    for &v in &cx.g.ops[best].dsts {
        st.live_v[v] |= !cx.g.uses[v].is_empty();
    }
}

// TRLC-LINKS: REQ-TC-911
/// Decrement predecessor counts of `best`'s successors and enqueue newly ready ops.
fn unlock_fwd_succs(best: usize, dag: &Dag, st: &mut FwdState) {
    for &u in &dag.outs[best] {
        st.rem_in[u] -= 1;
        if st.rem_in[u] == 0 && !st.done[u] {
            st.ready.insert(u);
        }
    }
}

// TRLC-LINKS: REQ-TC-911
/// Backward min-live topological order: starts from sinks/guard closing backward live demands,
/// reversed to forward cone rank.
fn minlive_bwd(cx: &Ctx, flag: Option<usize>) -> Vec<usize> {
    let dag = nonload_dag(cx);
    let n = cx.g.ops.len();
    let mut rem_out: Vec<usize> = (0..n).map(|o| dag.outs[o].len()).collect();
    let mut needed = vec![false; cx.g.prod.len()];
    let mut done = vec![false; n];
    let mut ready: BTreeSet<usize> = (0..n)
        .filter(|&o| !is_plain_load(cx, o) && rem_out[o] == 0)
        .collect();
    let mut rev = Vec::with_capacity(n);
    while let Some(&best) = ready
        .iter()
        .min_by_key(|&&o| bwd_key(cx, (o, flag), &needed))
    {
        ready.remove(&best);
        done[best] = true;
        rev.push(best);
        update_bwd_live(cx, best, &mut needed);
        unlock_bwd_preds(best, &dag, (&mut rem_out, &done, &mut ready));
    }
    rev.reverse();
    rev
}

// TRLC-LINKS: REQ-TC-911
/// Priority key for backward min-live DFS: guard/flag first, then smallest backward net delta.
fn bwd_key(
    cx: &Ctx,
    (o, flag): (usize, Option<usize>),
    needed: &[bool],
) -> (bool, bool, i32, usize) {
    let mut opens = 0i32;
    let mut seen = BTreeSet::new();
    for &v in &cx.g.ops[o].srcs {
        let computed = cx.g.prod[v].is_some_and(|p| !is_plain_load(cx, p));
        if seen.insert(v) && !needed[v] && computed {
            opens += 1;
        }
    }
    let closes = cx.g.ops[o].dsts.iter().filter(|&&v| needed[v]).count() as i32;
    (cx.unit(o) != Unit::Call, flag != Some(o), opens - closes, o)
}

// TRLC-LINKS: REQ-TC-911
/// Update backward live-demand bitset `needed` when scheduling `best` backwards.
fn update_bwd_live(cx: &Ctx, best: usize, needed: &mut [bool]) {
    cx.g.ops[best].dsts.iter().for_each(|&v| needed[v] = false);
    for &v in &cx.g.ops[best].srcs {
        if cx.g.prod[v].is_some_and(|p| !is_plain_load(cx, p)) {
            needed[v] = true;
        }
    }
}

// TRLC-LINKS: REQ-TC-911
/// Decrement unplaced successor counts of `best`'s predecessors and enqueue ready ones.
fn unlock_bwd_preds(
    best: usize,
    dag: &Dag,
    (rem_out, done, ready): (&mut [usize], &[bool], &mut BTreeSet<usize>),
) {
    for &p in &dag.ins[best] {
        rem_out[p] -= 1;
        if rem_out[p] == 0 && !done[p] {
            ready.insert(p);
        }
    }
}

// TRLC-LINKS: REQ-TC-911
/// Bidirectional Llosa SMS swing order over non-load ops: seeds with guard or smallest-mobility
/// op and alternates bottom-up / top-down connected frontier sweeps.
fn llosa_sms(s: &Ims) -> Vec<usize> {
    let cx = s.rows.cx;
    let dag = nonload_dag(cx);
    let n = cx.g.ops.len();
    let mut rem: BTreeSet<usize> = (0..n).filter(|&o| !is_plain_load(cx, o)).collect();
    let mut placed = vec![false; n];
    let mut order = Vec::with_capacity(rem.len());
    let mut bottom_up = true;
    while !rem.is_empty() {
        let next = pick_sms_next((s, &dag), (&rem, &placed), &mut bottom_up);
        rem.remove(&next);
        placed[next] = true;
        order.push(next);
    }
    order.reverse();
    order
}

// TRLC-LINKS: REQ-TC-911
/// Pick the next non-load op for Llosa SMS: connected frontier in `bottom_up` direction,
/// flipping direction when empty, or seeding a new component by tightest mobility.
fn pick_sms_next(
    (s, dag): (&Ims, &Dag),
    (rem, placed): (&BTreeSet<usize>, &[bool]),
    bottom_up: &mut bool,
) -> usize {
    if let Some(u) = sms_frontier((s, dag), (rem, placed), *bottom_up) {
        return u;
    }
    *bottom_up = !*bottom_up;
    if let Some(u) = sms_frontier((s, dag), (rem, placed), *bottom_up) {
        return u;
    }
    *bottom_up = true;
    *rem.iter()
        .min_by_key(|&&u| {
            let n = s.rows.node_of(u).0;
            (s.rows.cx.unit(u) != Unit::Call, s.lst[n] - s.est[n], u)
        })
        .unwrap()
}

// TRLC-LINKS: REQ-TC-911
/// Best node in the connected frontier adjacent to already-ordered nodes in `bottom_up` mode.
fn sms_frontier(
    (s, dag): (&Ims, &Dag),
    (rem, placed): (&BTreeSet<usize>, &[bool]),
    bottom_up: bool,
) -> Option<usize> {
    let adj = if bottom_up { &dag.outs } else { &dag.ins };
    rem.iter()
        .copied()
        .filter(|&u| adj[u].iter().any(|&v| placed[v]))
        .min_by_key(|&u| {
            let n = s.rows.node_of(u).0;
            let all_adj = adj[u].iter().all(|&v| placed[v]);
            let mob = s.lst[n] - s.est[n];
            let tie = if bottom_up { -s.est[n] } else { s.lst[n] };
            (!all_adj, mob, tie, u)
        })
}

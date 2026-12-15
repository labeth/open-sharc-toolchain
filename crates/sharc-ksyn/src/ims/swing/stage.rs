// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Cheap Eichenberger–Davidson stage scheduling for fixed modulo rows `q_i = t_i mod II`
//! (REQ-TC-911): exits in O(E) when no node can shift stages relative to the anchor (e.g.
//! guarded loops), and runs bounded coordinate descent to cut `MaxLive` on unguarded loops.

use crate::ims::{early, Ims};
use crate::ir::Unit;
use crate::rows::At;

/// Maximum coordinate-descent passes over free stage assignments.
const STAGE_PASSES: usize = 4;

/// Difference constraints `s[to] - s[from] >= weight` for fixed modulo rows `q`.
struct StageGraph {
    nodes: Vec<usize>,
    q: Vec<i32>,
    s_lo: Vec<i32>,
    s_hi: Vec<i32>,
    diffs: Vec<(usize, usize, i32)>,
}

// TRLC-LINKS: REQ-TC-911
/// Shift node stages `s_i = t_i div II` at fixed modulo rows `q_i = t_i mod II` to reduce
/// register pressure when unguarded nodes have stage freedom; no-op when none is free.
pub(crate) fn shift(s: &mut Ims) {
    let stages = s.rows.p.stages.max(1);
    if stages <= 1 {
        return;
    }
    let sg = build_stage_graph(s, stages);
    if !has_stage_freedom(s, &sg) {
        return;
    }
    let orig_s: Vec<i32> = s
        .rows
        .t
        .iter()
        .map(|t| t.map_or(0, |x| x.div_euclid(s.rows.ii)))
        .collect();
    let best_s = optimize_stages(s, &sg, orig_s.clone());
    if best_s != orig_s {
        apply_stages(s, &sg, &best_s);
    }
}

// TRLC-LINKS: REQ-TC-911
/// Build the stage bounds and difference edges for fixed modulo rows `q_i = t_i mod II`.
fn build_stage_graph(s: &Ims, stages: i32) -> StageGraph {
    let n = s.rows.cx.g.ops.len();
    let ii = s.rows.ii;
    let nodes: Vec<usize> = (0..n)
        .filter(|&o| s.rows.is_node(o) && s.rows.t[o].is_some())
        .collect();
    let q: Vec<i32> = s
        .rows
        .t
        .iter()
        .map(|t| t.map_or(0, |x| x.rem_euclid(ii)))
        .collect();
    let mut s_lo: Vec<i32> = (0..n)
        .map(|o| min_stage(s.rows.lead(o), q[o], ii))
        .collect();
    let mut s_hi = vec![stages - 1; n];
    let diffs = stage_diffs(s, &q);
    tighten_bounds(&diffs, (&mut s_lo, &mut s_hi), n);
    StageGraph {
        nodes,
        q,
        s_lo,
        s_hi,
        diffs,
    }
}

// TRLC-LINKS: REQ-TC-911
/// Minimum legal stage `s >= 0` such that `s * ii + q >= lead`.
fn min_stage(lead: i32, q: i32, ii: i32) -> i32 {
    if q < lead {
        (lead - q + ii - 1) / ii
    } else {
        0
    }
}

// TRLC-LINKS: REQ-TC-911
/// Convert every placed edge into a stage-difference lower bound `s[to] - s[from] >= c`.
fn stage_diffs(s: &Ims, q: &[i32]) -> Vec<(usize, usize, i32)> {
    let ii = s.rows.ii;
    s.edges
        .iter()
        .filter(|e| e.from != e.to && s.rows.t[e.from].is_some() && s.rows.t[e.to].is_some())
        .map(|e| {
            let num = q[e.from] - q[e.to] + e.lat;
            let c = (num + ii - 1).div_euclid(ii) - e.dist as i32;
            (e.from, e.to, c)
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-911
/// Bellman-Ford relaxation of stage intervals `[lo, hi]` over difference edges `diffs`.
fn tighten_bounds(diffs: &[(usize, usize, i32)], (lo, hi): (&mut [i32], &mut [i32]), limit: usize) {
    for _ in 0..=limit {
        if !relax_diffs(diffs, (lo, hi)) {
            break;
        }
    }
}

// TRLC-LINKS: REQ-TC-911
/// Single relaxation sweep over `diffs`; returns `true` when any bound tightened.
fn relax_diffs(diffs: &[(usize, usize, i32)], (lo, hi): (&mut [i32], &mut [i32])) -> bool {
    let mut changed = false;
    for &(u, v, c) in diffs {
        if lo[u] + c > lo[v] {
            lo[v] = lo[u] + c;
            changed = true;
        }
        if hi[v] - c < hi[u] {
            hi[u] = hi[v] - c;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-911
/// Whether any node has stage freedom relative to the anchor (false on guarded loops).
fn has_stage_freedom(s: &Ims, sg: &StageGraph) -> bool {
    let Some(&anchor) = sg
        .nodes
        .iter()
        .find(|&&o| s.rows.cx.unit(o) == Unit::Call)
        .or_else(|| sg.nodes.first())
    else {
        return false;
    };
    let (mut lo, mut hi) = (sg.s_lo.clone(), sg.s_hi.clone());
    let a_stage = s.rows.t[anchor].map_or(0, |t| t.div_euclid(s.rows.ii));
    (lo[anchor], hi[anchor]) = (a_stage, a_stage);
    let n = lo.len();
    tighten_bounds(&sg.diffs, (&mut lo, &mut hi), n);
    sg.nodes.iter().any(|&o| hi[o] > lo[o])
}

// TRLC-LINKS: REQ-TC-911
/// Coordinate descent over node stages minimizing `(max_file_live, sum_live)`.
fn optimize_stages(s: &Ims, sg: &StageGraph, mut st: Vec<i32>) -> Vec<i32> {
    let mut best_sc = stage_live_score(s, sg, &st);
    for _ in 0..STAGE_PASSES {
        if !optimize_stage_pass((s, sg), (&mut st, &mut best_sc)) {
            break;
        }
    }
    st
}

// TRLC-LINKS: REQ-TC-911
/// One coordinate-descent pass over all placed nodes; returns `true` on any strict gain.
fn optimize_stage_pass(
    (s, sg): (&Ims, &StageGraph),
    (st, best_sc): (&mut [i32], &mut (usize, i64)),
) -> bool {
    let mut improved = false;
    for &o in &sg.nodes {
        if try_shift_node((s, sg), o, (st, best_sc)) {
            improved = true;
        }
    }
    improved
}

// TRLC-LINKS: REQ-TC-911
/// Try every legal stage for node `o` given its neighbours' current stages; keep any strict gain.
fn try_shift_node(
    (s, sg): (&Ims, &StageGraph),
    o: usize,
    (st, best_sc): (&mut [i32], &mut (usize, i64)),
) -> bool {
    let (lo, hi) = node_stage_window(sg, o, st);
    if lo >= hi {
        return false;
    }
    let old = st[o];
    let mut best = old;
    for cand in lo..=hi {
        if cand == old {
            continue;
        }
        st[o] = cand;
        let sc = stage_live_score(s, sg, st);
        if sc < *best_sc {
            *best_sc = sc;
            best = cand;
        }
    }
    st[o] = best;
    best != old
}

// TRLC-LINKS: REQ-TC-911
/// Current legal stage range `[lo, hi]` of node `o` given neighbours' stages `st`.
fn node_stage_window(sg: &StageGraph, o: usize, st: &[i32]) -> (i32, i32) {
    let (mut lo, mut hi) = (sg.s_lo[o], sg.s_hi[o]);
    for &(u, v, c) in &sg.diffs {
        if v == o {
            lo = lo.max(st[u] + c);
        }
        if u == o {
            hi = hi.min(st[v] - c);
        }
    }
    (lo, hi)
}

// TRLC-LINKS: REQ-TC-911
/// Evaluate `(max_file_live, sum_live)` for candidate stage vector `st`.
fn stage_live_score(s: &Ims, sg: &StageGraph, st: &[i32]) -> (usize, i64) {
    let r = &s.rows;
    let ii = r.ii;
    let mut file = vec![0usize; ii as usize];
    let mut sum = 0i64;
    let at = |o: usize| {
        let (node, off) = r.node_of(o);
        st[node] * ii + sg.q[node] + off
    };
    for v in 0..r.cx.g.prod.len() {
        let Some(p) = r.cx.g.prod[v] else { continue };
        let w = at(p);
        let e = r.cx.g.uses[v]
            .iter()
            .map(|&(u, pos)| at(u) - early(r, u, pos))
            .max()
            .unwrap_or(w);
        if e > w {
            sum += i64::from(e - w);
            (w + 1..=e.min(w + ii)).for_each(|tau| file[tau.rem_euclid(ii) as usize] += 1);
        }
    }
    (file.into_iter().max().unwrap_or(0), sum)
}

// TRLC-LINKS: REQ-TC-911
/// Rebuild `s` at shifted stages `st`, rolling back to original times if a hazard check rejects.
fn apply_stages(s: &mut Ims, sg: &StageGraph, st: &[i32]) {
    let r = &s.rows;
    let n = r.cx.g.ops.len();
    let old_times: Vec<Option<At>> = (0..n)
        .map(|o| r.is_node(o).then(|| r.placed(o)).flatten())
        .collect();
    let new_times: Vec<Option<At>> = old_times
        .iter()
        .enumerate()
        .map(|(o, at)| at.map(|(_, bus, form)| (st[o] * r.ii + sg.q[o], bus, form)))
        .collect();
    if !s.place(&new_times) || !s.edges_hold() {
        let _ = s.place(&old_times);
    }
}

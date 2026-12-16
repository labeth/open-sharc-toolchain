// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Exit-guard post-guard subgraph sinking and partial-cut cone rematerialization under
//! `KSYN_SWING` (REQ-TC-919):
//!
//! 1. **Stage 1 (`apply_sink`, cache text `s0`)**: when `d` exits on fire (`guard exit` at `g`
//!    precedes every non-scratch store/scatter), sinks pure non-guard-ancestor `Stmt::Op`s and
//!    dead-before-guard unmodified `Table`/`Record` loads from `0..g` to immediately after `g`
//!    in original relative order. Never moves side effects, pin writes, gathers, stores, scatters,
//!    stream/ring/fixed/scratch/budget loads, or the guard.
//! 2. **Stage 2 (`apply_partial`, cache text `pVAL[:STOP...]`)**: splits remaining crossing
//!    unmodified `Table`/`Record` loads via post-guard loads before the first post-guard write,
//!    and greedily rematerializes small partial-cut compute cones after `guard exit` (stopping at
//!    pins/invariants, already-crossing values, explicit cut-shift stops, and unmodified
//!    `Table`/`Record` loads) while keeping `Bounds::of <= ii`, until crossing values leave
//!    comfortable register headroom (`<= file_cap - 4`).
//!
//! Both stages are deterministic description rewrites encoded in `Spill` rounds so `spill::text`,
//! `spill::parse`, `spill::apply_rounds`, `Ctx::rewritten`, and `core::replay` reproduce them
//! identically.

use std::collections::{BTreeMap, BTreeSet};

use crate::bound::Bounds;
use crate::check;
use crate::desc::{Desc, Opc, RegionKind, Stmt};
use crate::prep::Ctx;
use crate::rows::Params;
use crate::spill::{self, Spill};

/// Maximum compute ops cloned in one single-value partial-cut cone.
const MAX_PARTIAL_CONE: usize = 6;
/// Maximum compute ops per crossing child when evaluating a shared-ancestor cut-shift.
const MAX_CUT_SHIFT_CONE: usize = 3;
/// Minimum registers kept free at `guard exit` for post-guard temporaries during `plan`.
const CROSS_HEADROOM: usize = 4;
/// Extra headroom target pursued opportunistically with cheap remats.
const COMFORT_HEADROOM: usize = 8;
/// Target register headroom left free at `guard exit` after budgeted crossing-value spills
/// (`16 - 11 = 5` crossing values on a 16-register file).
const CROSS_SPILL_HEADROOM: usize = 11;
/// Minimum crossing count below which `pick_extra_remat` / `pick_crossing_spill` stops.
const MIN_EXTRA_CROSS: usize = 4;
/// Maximum `d_ops * 100 / drop` (`<= 1.5` compute ops per crossing eliminated) for cheap remat.
const MAX_CHEAP_OPS_PER_DROP: usize = 150;
/// Compute-bound margin preserved when applying cheap partial-cut remats.
const REMAT_COMPUTE_MARGIN: i32 = 12;
/// Compute-bound margin required before cloning deep (`> 2` ops/drop) partial-cut cones.
const DEEP_REMAT_MARGIN: i32 = 20;
/// Bound margin preserved when pre-spilling early-defined crossing values to `KSPILL`.
const SPILL_BUS_MARGIN: i32 = 4;

/// Candidate rematerialization move evaluated during greedy `plan` / `pick_extra_remat`.
struct RematCand {
    steps: Vec<Spill>,
    next: Desc,
    key: (usize, usize, i32, usize, usize, usize),
}

// TRLC-LINKS: REQ-TC-919
/// Encode Stage 1 (exit-guard pure subgraph sinking) as a deterministic `Spill` round item.
pub(crate) fn sink_spill() -> Spill {
    Spill {
        val: 0,
        direct: Vec::new(),
        remat: true,
        again: false,
        skip: true,
    }
}

// TRLC-LINKS: REQ-TC-919
/// Encode Stage 2 (post-guard load split or partial-cut remat of `val`, stopping at `stops`)
/// as a deterministic `Spill` round item.
pub(crate) fn partial_spill(val: usize, stops: Vec<usize>) -> Spill {
    Spill {
        val,
        direct: stops,
        remat: true,
        again: true,
        skip: false,
    }
}

// TRLC-LINKS: REQ-TC-919
/// Whether `s` encodes a Stage 1 exit-guard sink round (`s0`).
pub(crate) fn is_sink_spill(s: &Spill) -> bool {
    s.remat && s.skip && !s.again
}

// TRLC-LINKS: REQ-TC-919
/// Whether `s` encodes a Stage 2 exit-guard partial-cut remat / load split (`pVAL[:STOPS]`).
pub(crate) fn is_partial_spill(s: &Spill) -> bool {
    s.remat && s.again && !s.skip
}

// TRLC-LINKS: REQ-TC-919
/// Return the statement index of the unique `guard exit` when `d` exits on fire and no
/// non-scratch store or scatter precedes the guard (`None` otherwise).
pub(crate) fn exit_guard_index(d: &Desc) -> Option<usize> {
    if !d.exits_on_fire() || !d.exit_guard() {
        return None;
    }
    let g = d
        .stmts
        .iter()
        .position(|s| matches!(s, Stmt::Guard { exit: true, .. }))?;
    if d.stmts[g + 1..]
        .iter()
        .any(|s| matches!(s, Stmt::Guard { .. }))
    {
        return None;
    }
    let pre_store = d.stmts[..g].iter().any(|s| match s {
        Stmt::Store { obj, .. } | Stmt::Scatter { obj, .. } => !d.scratch(*obj),
        _ => false,
    });
    (!pre_store).then_some(g)
}

// TRLC-LINKS: REQ-TC-919
/// Whether `d` is eligible for swing exit-guard sinking and partial-cut rematerialization.
pub(crate) fn is_eligible_exit(d: &Desc) -> bool {
    exit_guard_index(d).is_some()
}

// TRLC-LINKS: REQ-TC-919
/// Stage 1 rewrite (`s0`): sink pure non-guard-ancestor `Stmt::Op`s and dead-before-guard
/// unmodified `Table`/`Record` loads to immediately after `guard exit` in relative order.
pub(crate) fn apply_sink(d: &Desc) -> Desc {
    let Some(g) = exit_guard_index(d) else {
        return d.clone();
    };
    let must = compute_must_before(d, g);
    if (0..g).all(|j| must[j]) {
        return d.clone();
    }
    let mut stmts = Vec::with_capacity(d.stmts.len());
    push_flagged_stmts(&d.stmts[..=g], (&must, true), &mut stmts);
    push_flagged_stmts(&d.stmts[..g], (&must, false), &mut stmts);
    stmts.extend(d.stmts[g + 1..].iter().cloned());
    Desc { stmts, ..d.clone() }
}

// TRLC-LINKS: REQ-TC-919
/// Append statements from `slice` whose corresponding entry in `flags` equals `want`.
fn push_flagged_stmts(slice: &[Stmt], (flags, want): (&[bool], bool), out: &mut Vec<Stmt>) {
    for (j, s) in slice.iter().enumerate() {
        if flags[j] == want {
            out.push(s.clone());
        }
    }
}

// TRLC-LINKS: REQ-TC-919
/// Mark statements in `0..=g` that must stay before (or at) `guard exit` `g`.
fn compute_must_before(d: &Desc, g: usize) -> Vec<bool> {
    let mut must = vec![false; g + 1];
    must[g] = true;
    let mut def_of = vec![None; d.vals.len()];
    for (j, s) in d.stmts[..g].iter().enumerate() {
        if !sinkable_stmt(d, j, s) {
            must[j] = true;
        }
        for v in stmt_defs(s) {
            def_of[v] = Some(j);
        }
    }
    propagate_must_before(d, (g, &def_of), &mut must);
    must
}

// TRLC-LINKS: REQ-TC-919
/// Whether pre-guard statement `s` at index `j` is pure and movable after `guard exit` if no
/// guard ancestor reads its defined values.
fn sinkable_stmt(d: &Desc, j: usize, s: &Stmt) -> bool {
    let loop_carried = stmt_defs(s)
        .into_iter()
        .any(|v| d.stmts[..j].iter().any(|t| spill::reads(t, v)));
    if loop_carried {
        return false;
    }
    match s {
        Stmt::Op { dsts, .. } => !dsts.iter().any(|&w| d.is_pinned(w)),
        Stmt::Load { obj, .. } => reloadable_exit_obj(d, *obj),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-919
/// Backward data-dependence closure over `0..=g` for `must_before`.
fn propagate_must_before(d: &Desc, (g, def_of): (usize, &[Option<usize>]), must: &mut [bool]) {
    while propagate_must_pass(d, (g, def_of), must) {}
}

// TRLC-LINKS: REQ-TC-919
/// Run one reverse pass marking pre-guard producers of every statement already in `must`.
fn propagate_must_pass(
    d: &Desc,
    (g, def_of): (usize, &[Option<usize>]),
    must: &mut [bool],
) -> bool {
    let mut changed = false;
    for j in (0..=g).rev() {
        if must[j] {
            changed |= mark_stmt_deps(d, (j, g, def_of), must);
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-919
/// Mark pre-guard producers of values used by statement `j` into `must`; return if any changed.
fn mark_stmt_deps(
    d: &Desc,
    (j, g, def_of): (usize, usize, &[Option<usize>]),
    must: &mut [bool],
) -> bool {
    let mut changed = false;
    for v in check::stmt_uses(&d.stmts[j]) {
        let Some(p) = def_of.get(v).copied().flatten() else {
            continue;
        };
        if p < g && !must[p] {
            must[p] = true;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-919
/// Whether `obj` is an unmodified `Table` or `Record` object safe to load right after `guard exit`
/// (before any post-guard store to `obj`, excluding scratch and guard-budget objects).
fn reloadable_exit_obj(d: &Desc, obj: usize) -> bool {
    if d.scratch(obj) || d.budget() == Some(obj) {
        return false;
    }
    matches!(
        d.regions[d.objs[obj].region].kind,
        RegionKind::Table | RegionKind::Record
    )
}

// TRLC-LINKS: REQ-TC-919
/// Values defined by statement `s`.
fn stmt_defs(s: &Stmt) -> Vec<usize> {
    match s {
        Stmt::Load { dst, .. } | Stmt::Gather { dst, .. } => vec![*dst],
        Stmt::Op { dsts, .. } => dsts.clone(),
        _ => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-919
/// Non-pinned values defined before `guard exit` `g` and read by at least one statement after `g`.
pub(crate) fn crossing_values(d: &Desc) -> Vec<usize> {
    let Some(g) = exit_guard_index(d) else {
        return Vec::new();
    };
    let pre = pre_guard_non_pinned(d, g);
    collect_post_crossers(d, g, &pre)
}

// TRLC-LINKS: REQ-TC-919
/// Boolean map of non-pinned values defined before exit guard `g`.
fn pre_guard_non_pinned(d: &Desc, g: usize) -> Vec<bool> {
    let mut pre = vec![false; d.vals.len()];
    for s in &d.stmts[..g] {
        mark_non_pinned_defs(d, s, &mut pre);
    }
    pre
}

// TRLC-LINKS: REQ-TC-919
/// Mark every non-pinned value defined by `s` in `pre`.
fn mark_non_pinned_defs(d: &Desc, s: &Stmt, pre: &mut [bool]) {
    for v in stmt_defs(s) {
        if !d.is_pinned(v) {
            pre[v] = true;
        }
    }
}

// TRLC-LINKS: REQ-TC-919
/// Sorted distinct values in `pre` that are read by at least one statement after `g`.
fn collect_post_crossers(d: &Desc, g: usize, pre: &[bool]) -> Vec<usize> {
    let mut cross = BTreeSet::new();
    for s in &d.stmts[g + 1..] {
        cross.extend(
            check::stmt_uses(s)
                .into_iter()
                .filter(|&v| pre.get(v).copied().unwrap_or(false)),
        );
    }
    cross.into_iter().collect()
}

// TRLC-LINKS: REQ-TC-919
/// Stage 2 rewrite (`pVAL[:STOPS]`): apply every partial-cut remat / load-split entry of `plan`
/// sequentially, preserving value indices and pruning dead pre-guard ops/loads.
pub(crate) fn apply_partial(d: &Desc, plan: &[Spill]) -> Desc {
    let mut cur = d.clone();
    for s in plan.iter().filter(|s| is_partial_spill(s)) {
        cur = apply_partial_one(&cur, s);
    }
    cur
}

// TRLC-LINKS: REQ-TC-919
/// Apply one Stage 2 entry (`val`, `extra_stops`) to `d`; returns `d.clone()` if ineligible.
fn apply_partial_one(d: &Desc, s: &Spill) -> Desc {
    let Some(g) = exit_guard_index(d) else {
        return d.clone();
    };
    let Some(reads) = post_guard_renamable_reads(d, g, s.val) else {
        return d.clone();
    };
    let Some(def) = pre_guard_def(d, g, s.val) else {
        return d.clone();
    };
    match d.stmts[def] {
        Stmt::Load { obj, bcast, .. } if reloadable_exit_obj(d, obj) => {
            apply_load_split(d, (g, s.val, obj, bcast), &reads)
        }
        Stmt::Op { .. } => apply_cone_remat(d, (g, def, s), &reads).unwrap_or_else(|| d.clone()),
        _ => d.clone(),
    }
}

// TRLC-LINKS: REQ-TC-919
/// Statement index in `0..g` defining value `v` (`None` if pinned or defined at/after `g`).
fn pre_guard_def(d: &Desc, g: usize, v: usize) -> Option<usize> {
    if d.is_pinned(v) {
        return None;
    }
    (0..g).find(|&j| stmt_defs(&d.stmts[j]).contains(&v))
}

// TRLC-LINKS: REQ-TC-919
/// All post-guard statements (`g + 1..`) reading `v`, provided there is at least one and every
/// post-guard use is renamable.
fn post_guard_renamable_reads(d: &Desc, g: usize, v: usize) -> Option<Vec<usize>> {
    let reads: Vec<usize> = (g + 1..d.stmts.len())
        .filter(|&j| spill::reads(&d.stmts[j], v))
        .collect();
    let ok = !reads.is_empty() && reads.iter().all(|&j| spill::renamable(d, &d.stmts[j], v));
    ok.then_some(reads)
}

// TRLC-LINKS: REQ-TC-919
/// First post-guard statement index writing `obj` (or scattering into its region), or `stmts.len()`.
fn first_post_guard_write(d: &Desc, g: usize, obj: usize) -> usize {
    let reg = d.objs[obj].region;
    (g + 1..d.stmts.len())
        .find(|&j| match d.stmts[j] {
            Stmt::Store { obj: o, .. } => o == obj,
            Stmt::Scatter { obj: o, .. } => d.objs[o].region == reg,
            _ => false,
        })
        .unwrap_or(d.stmts.len())
}

// TRLC-LINKS: REQ-TC-919
/// Existing post-guard `Stmt::Load` of `(obj, bcast)` before `first_post_guard_write` (and before
/// `before_idx`), if any, so multiple post-guard cones reuse a single load.
fn find_post_guard_load(
    d: &Desc,
    (g, obj, bcast, before_idx): (usize, usize, bool, usize),
) -> Option<usize> {
    let end = first_post_guard_write(d, g, obj).min(before_idx);
    (g + 1..end).find_map(|j| match d.stmts[j] {
        Stmt::Load {
            dst,
            obj: o,
            bcast: b,
        } if o == obj && b == bcast => Some(dst),
        _ => None,
    })
}

// TRLC-LINKS: REQ-TC-919
/// Split a crossing pre-guard `Table`/`Record` load `val` by reusing or emitting a post-guard
/// `Stmt::Load` at `g + 1` (before every post-guard compute and store) and renaming post-guard uses.
fn apply_load_split(
    d: &Desc,
    (g, val, obj, bcast): (usize, usize, usize, bool),
    reads: &[usize],
) -> Desc {
    let mut out = d.clone();
    let (rep, new_load) = match find_post_guard_load(d, (g, obj, bcast, reads[0])) {
        Some(existing) => (existing, None),
        None => {
            let k = out.vals.len();
            out.vals.push(format!("{}~p{k}", d.vals[val]));
            let ld = Stmt::Load { dst: k, obj, bcast };
            (k, Some(ld))
        }
    };
    let mut stmts = Vec::with_capacity(d.stmts.len() + usize::from(new_load.is_some()));
    stmts.extend(d.stmts[..=g].iter().cloned());
    if let Some(ld) = new_load {
        stmts.push(ld);
    }
    for (j, st) in d.stmts.iter().enumerate().skip(g + 1) {
        let st = if reads.contains(&j) {
            spill::rename(st, val, rep)
        } else {
            st.clone()
        };
        stmts.push(st);
    }
    out.stmts = dead_free(&out, stmts);
    out
}

/// Collected partial-cut compute cone to clone after `guard exit`.
struct PartialCone {
    ops: Vec<usize>,
    /// Pre-guard reloadable load value -> `(obj, bcast, existing_post_guard_dst)`.
    reload_leaves: BTreeMap<usize, (usize, bool, Option<usize>)>,
}

// TRLC-LINKS: REQ-TC-919
/// Collect a bounded (`<= max_ops`) pure pre-guard compute cone for `val` defined at `def`,
/// stopping at pins/invariants, `stops`, and reloadable `Table`/`Record` loads.
fn collect_partial_cone(
    d: &Desc,
    (g, def, before_idx, max_ops): (usize, usize, usize, usize),
    stops: &BTreeSet<usize>,
) -> Option<PartialCone> {
    let mut ops = Vec::new();
    let mut reload_leaves = BTreeMap::new();
    let mut todo = Vec::new();
    if !push_cone_op(d, (def, max_ops), (&mut ops, &mut todo)) {
        return None;
    }
    while let Some((x, reader)) = todo.pop() {
        let ok = visit_cone_val(
            d,
            ((g, x, reader, before_idx, max_ops), stops),
            (&mut ops, &mut reload_leaves, &mut todo),
        );
        if !ok {
            return None;
        }
    }
    ops.sort_unstable();
    Some(PartialCone { ops, reload_leaves })
}

// TRLC-LINKS: REQ-TC-919
/// Add pure single-destination non-`Sel` compute op `j` into `ops` and queue its operands.
fn push_cone_op(
    d: &Desc,
    (j, max_ops): (usize, usize),
    (ops, todo): (&mut Vec<usize>, &mut Vec<(usize, usize)>),
) -> bool {
    if ops.contains(&j) {
        return true;
    }
    let Stmt::Op { opc, dsts, srcs } = &d.stmts[j] else {
        return false;
    };
    if matches!(opc, Opc::Sel { .. }) || dsts.len() != 1 || d.is_pinned(dsts[0]) {
        return false;
    }
    ops.push(j);
    if ops.len() > max_ops {
        return false;
    }
    todo.extend(srcs.iter().map(|&s| (s, j)));
    true
}

/// Mutable accumulators threaded through [`visit_cone_val`].
type ConeVisit<'a> = (
    &'a mut Vec<usize>,
    &'a mut BTreeMap<usize, (usize, bool, Option<usize>)>,
    &'a mut Vec<(usize, usize)>,
);

/// Cone traversal query `(g, x, reader, before_idx, max_ops)`.
type ConeValQuery = (usize, usize, usize, usize, usize);
/// Cone load query `(g, x, obj, bcast, before_idx)`.
type ConeLoadQuery = (usize, usize, usize, bool, usize);

// TRLC-LINKS: REQ-TC-919
/// Visit operand `x` of cone statement `reader`: stop at pins/invariants, reuse/emit post-guard
/// `Table`/`Record` loads, stop at `stops`, or expand pure pre-guard `Stmt::Op`.
fn visit_cone_val(
    d: &Desc,
    ((g, x, reader, before_idx, max_ops), stops): (ConeValQuery, &BTreeSet<usize>),
    (ops, reload_leaves, todo): ConeVisit<'_>,
) -> bool {
    if d.is_pinned(x) {
        return true;
    }
    let Some(p) = pre_guard_def(d, g, x) else {
        return d.stmts[g..].iter().all(|st| !stmt_defs(st).contains(&x));
    };
    if p >= reader {
        return false;
    }
    if let Stmt::Load { obj, bcast, .. } = d.stmts[p] {
        return visit_cone_load(d, ((g, x, obj, bcast, before_idx), stops), reload_leaves);
    }
    if stops.contains(&x) {
        return true;
    }
    push_cone_op(d, (p, max_ops), (ops, todo))
}

// TRLC-LINKS: REQ-TC-919
/// Handle a pre-guard `Stmt::Load` operand `x` inside a partial-cut cone: reuse an existing
/// post-guard load when present, else keep `x` if already in `stops`, else emit a fresh post-guard
/// load for reloadable `Table`/`Record` objects.
fn visit_cone_load(
    d: &Desc,
    ((g, x, obj, bcast, before_idx), stops): (ConeLoadQuery, &BTreeSet<usize>),
    reload_leaves: &mut BTreeMap<usize, (usize, bool, Option<usize>)>,
) -> bool {
    if reloadable_exit_obj(d, obj) {
        if let Some(ex) = find_post_guard_load(d, (g, obj, bcast, before_idx)) {
            reload_leaves.insert(x, (obj, bcast, Some(ex)));
            return true;
        }
        if stops.contains(&x) {
            return true;
        }
        reload_leaves.insert(x, (obj, bcast, None));
        return true;
    }
    stops.contains(&x)
}

// TRLC-LINKS: REQ-TC-919
/// Build the stop set `(crossing \ {val}) ∪ extra_stops` (validating that every extra stop is
/// available at `guard exit`).
fn build_stop_set(d: &Desc, g: usize, s: &Spill) -> Option<BTreeSet<usize>> {
    let mut stops: BTreeSet<usize> = crossing_values(d).into_iter().collect();
    stops.remove(&s.val);
    for &u in &s.direct {
        let avail = u < d.vals.len() && (d.is_pinned(u) || pre_guard_def(d, g, u).is_some());
        if !avail {
            return None;
        }
        stops.insert(u);
    }
    Some(stops)
}

// TRLC-LINKS: REQ-TC-919
/// Clone the partial-cut cone for `s.val` after `guard exit`, inserting fresh post-guard loads
/// at `g + 1` and cloned ops right before `reads[0]`.
fn apply_cone_remat(
    d: &Desc,
    (g, def, s): (usize, usize, &Spill),
    reads: &[usize],
) -> Option<Desc> {
    let stops = build_stop_set(d, g, s)?;
    let cone = collect_partial_cone(d, (g, def, reads[0], MAX_PARTIAL_CONE), &stops)?;
    let mut out = d.clone();
    let (mut map, new_loads) = materialize_cone_loads(d, &mut out, &cone.reload_leaves);
    let cloned_ops = materialize_cone_ops(d, &cone.ops, (&mut out, &mut map));
    let rep = *map.get(&s.val)?;
    let mut stmts = Vec::with_capacity(d.stmts.len() + new_loads.len() + cloned_ops.len());
    stmts.extend(d.stmts[..=g].iter().cloned());
    stmts.extend(new_loads);
    for (j, st) in d.stmts.iter().enumerate().skip(g + 1) {
        if j == reads[0] {
            stmts.extend(cloned_ops.iter().cloned());
        }
        let st = if reads.contains(&j) {
            spill::rename(st, s.val, rep)
        } else {
            st.clone()
        };
        stmts.push(st);
    }
    out.stmts = dead_free(&out, stmts);
    Some(out)
}

// TRLC-LINKS: REQ-TC-919
/// Create or reuse post-guard loads for `reload_leaves` (deduplicated by `(obj, bcast)`).
fn materialize_cone_loads(
    d: &Desc,
    out: &mut Desc,
    leaves: &BTreeMap<usize, (usize, bool, Option<usize>)>,
) -> (BTreeMap<usize, usize>, Vec<Stmt>) {
    let mut map = BTreeMap::new();
    let mut by_obj: BTreeMap<(usize, bool), usize> = BTreeMap::new();
    let mut new_loads = Vec::new();
    for (&x, &(obj, bcast, existing)) in leaves {
        let dst = if let Some(ex) = existing {
            ex
        } else if let Some(&made) = by_obj.get(&(obj, bcast)) {
            made
        } else {
            let k = out.vals.len();
            out.vals.push(format!("{}~p{k}", d.vals[x]));
            new_loads.push(Stmt::Load { dst: k, obj, bcast });
            by_obj.insert((obj, bcast), k);
            k
        };
        map.insert(x, dst);
    }
    (map, new_loads)
}

// TRLC-LINKS: REQ-TC-919
/// Clone compute statements `ops` in topological order with fresh `~pK` destination values.
fn materialize_cone_ops(
    d: &Desc,
    ops: &[usize],
    (out, map): (&mut Desc, &mut BTreeMap<usize, usize>),
) -> Vec<Stmt> {
    let mut cloned = Vec::with_capacity(ops.len());
    for &j in ops {
        let Stmt::Op { opc, dsts, srcs } = &d.stmts[j] else {
            continue;
        };
        let mapped_srcs: Vec<usize> = srcs
            .iter()
            .map(|x| map.get(x).copied().unwrap_or(*x))
            .collect();
        let w = dsts[0];
        let k = out.vals.len();
        out.vals.push(format!("{}~p{k}", d.vals[w]));
        map.insert(w, k);
        cloned.push(Stmt::Op {
            opc: *opc,
            dsts: vec![k],
            srcs: mapped_srcs,
        });
    }
    cloned
}

// TRLC-LINKS: REQ-TC-919
/// Remove dead non-pinned `Stmt::Op` and dead reloadable `Table`/`Record` `Stmt::Load` statements
/// to a fixed point so `check::check_used` always holds after post-guard renaming.
fn dead_free(d: &Desc, mut stmts: Vec<Stmt>) -> Vec<Stmt> {
    loop {
        let dead = stmts.iter().position(|s| is_dead_stmt(d, s, &stmts));
        match dead {
            Some(j) => {
                stmts.remove(j);
            }
            None => return stmts,
        }
    }
}

// TRLC-LINKS: REQ-TC-919
/// Whether statement `s` defines only unused non-pinned values and is safe to drop.
fn is_dead_stmt(d: &Desc, s: &Stmt, stmts: &[Stmt]) -> bool {
    let unused = |w: usize| !d.is_pinned(w) && !stmts.iter().any(|t| spill::reads(t, w));
    match s {
        Stmt::Op { dsts, .. } => !dsts.is_empty() && dsts.iter().all(|&w| unused(w)),
        Stmt::Load { dst, obj, .. } => reloadable_exit_obj(d, *obj) && unused(*dst),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-919
/// Check that rewritten description `d` passes `check::check` and stays within `ii` on all bounds.
fn bound_within(d: &Desc, (cx, ii, p): (&Ctx, i32, &Params)) -> Option<i32> {
    check::check(d).ok()?;
    let rcx = Ctx::rewritten(d, cx.orig, cx.m);
    let top = Bounds::of(&rcx, p.stages).top().ii;
    (top <= ii).then_some(top)
}

// TRLC-LINKS: REQ-TC-919, REQ-TC-1012
/// Deterministic exit-guard pre-schedule rewrite plan for `cx` at `ii` under `Params::swing`:
/// returns `[]` for non-exit kernels, else `[ [s0], [p...], [spill...] ]` (omitting empty rounds),
/// preferring zero-compute load splits and cheap (`<= 2` ops/drop) compute-budgeted remats, then
/// spilling earliest-defined deep-cone crossing values to `KSPILL` when bus headroom allows.
pub(crate) fn plan(cx: &Ctx, ii: i32, p: &Params) -> Vec<Vec<Spill>> {
    if !is_eligible_exit(cx.d) {
        return Vec::new();
    }
    let file_cap = (16 - cx.pinned.count_ones()) as usize;
    let target = file_cap.saturating_sub(CROSS_HEADROOM);
    let comfort = file_cap.saturating_sub(COMFORT_HEADROOM);
    let spill_goal = file_cap
        .saturating_sub(CROSS_SPILL_HEADROOM)
        .max(MIN_EXTRA_CROSS);
    let mut rounds = Vec::new();
    let mut cur = cx.d.clone();

    let sunk = apply_sink(&cur);
    if sunk.stmts != cur.stmts && bound_within(&sunk, (cx, ii, p)).is_some() {
        rounds.push(vec![sink_spill()]);
        cur = sunk;
    }
    if crossing_values(&cur).len() <= comfort {
        return rounds;
    }

    let stage2 = plan_stage2(&mut cur, (cx, ii, p), (target, comfort, spill_goal));
    if !stage2.is_empty() {
        rounds.push(stage2);
    }
    let stage3 = plan_crossing_spills(&cur, (cx, ii, p), spill_goal);
    if !stage3.is_empty() {
        rounds.push(stage3);
    }
    rounds
}

// TRLC-LINKS: REQ-TC-919, REQ-TC-1012
/// Build Stage 2 post-guard load splits and compute-budgeted partial-cut remats: applies zero-op
/// load splits first, then cheap (`<= 2` ops/drop) remats preserving compute headroom, and only
/// clones deep cones when ample compute headroom exists or bus budget cannot afford `KSPILL`.
fn plan_stage2(
    cur: &mut Desc,
    (cx, ii, p): (&Ctx, i32, &Params),
    (target, comfort, spill_goal): (usize, usize, usize),
) -> Vec<Spill> {
    let mut stage2 = Vec::new();
    if crossing_values(cur).len() > comfort {
        split_crossing_loads(cur, (cx, ii, p), &mut stage2);
    }
    if ii > REMAT_COMPUTE_MARGIN {
        let cheap_ii = ii - REMAT_COMPUTE_MARGIN;
        run_remat_loop(
            cur,
            (cx, cheap_ii, p),
            (spill_goal, Some(MAX_CHEAP_OPS_PER_DROP), &mut stage2),
        );
    }
    if crossing_values(cur).len() > target && !can_afford_crossing_spill(cur, (cx, ii, p)) {
        run_remat_loop(cur, (cx, ii, p), (target, None, &mut stage2));
    }
    if ii > DEEP_REMAT_MARGIN && crossing_values(cur).len() > comfort {
        let deep_ii = ii - DEEP_REMAT_MARGIN;
        run_remat_loop(cur, (cx, deep_ii, p), (comfort, Some(300), &mut stage2));
    }
    stage2
}

// TRLC-LINKS: REQ-TC-919, REQ-TC-1012
/// Greedily apply the best remat/cut-shift moves while crossing count exceeds `goal` and
/// cost-per-crossing `key.0` (`d_ops * 100 / drop`) stays within `max_cost_per_drop`.
fn run_remat_loop(
    cur: &mut Desc,
    tgt: (&Ctx, i32, &Params),
    (goal, max_cost_per_drop, out): (usize, Option<usize>, &mut Vec<Spill>),
) {
    while crossing_values(cur).len() > goal {
        let Some(cand) = best_remat_move(cur, tgt) else {
            break;
        };
        if max_cost_per_drop.is_some_and(|cap| cand.key.0 > cap) {
            break;
        }
        *cur = cand.next;
        out.extend(cand.steps);
    }
}

// TRLC-LINKS: REQ-TC-1012
/// Whether `cur` can spill at least one crossing computed value to `KSPILL` within `ii - margin`.
fn can_afford_crossing_spill(cur: &Desc, (cx, ii, p): (&Ctx, i32, &Params)) -> bool {
    next_crossing_spill(cur, (cx, ii - SPILL_BUS_MARGIN, p)).is_some()
}

// TRLC-LINKS: REQ-TC-1012
/// Stage 3: spill earliest-defined crossing computed values to `KSPILL` (0 compute ops, 2 bus
/// slots each) down to `goal` while keeping `Bounds::of <= ii - SPILL_BUS_MARGIN`. All entries
/// in the returned single round keep statement indices relative to `base` (the post-Stage-2 `Desc`).
fn plan_crossing_spills(base: &Desc, (cx, ii, p): (&Ctx, i32, &Params), goal: usize) -> Vec<Spill> {
    let mut spills = Vec::new();
    let max_ii = ii - SPILL_BUS_MARGIN;
    let Some(g) = (max_ii > 0).then(|| exit_guard_index(base)).flatten() else {
        return spills;
    };
    let mut cur_cross = crossing_values(base).len();
    for (_, v) in sorted_crossing_ops(base, g) {
        if cur_cross <= goal {
            break;
        }
        let Some(sp) = crossing_spill_for(base, g, v) else {
            continue;
        };
        spills.push(sp);
        let next = spill::apply(base, &spills);
        let nc = crossing_values(&next).len();
        if nc < cur_cross && bound_within(&next, (cx, max_ii, p)).is_some() {
            cur_cross = nc;
        } else {
            spills.pop();
        }
    }
    spills
}

// TRLC-LINKS: REQ-TC-1012
/// Crossing computed values `(def_stmt, val)` in `d`, sorted earliest-defined first so the
/// longest-lived pre-guard-to-post-guard values are spilled first.
fn sorted_crossing_ops(d: &Desc, g: usize) -> Vec<(usize, usize)> {
    let mut cands: Vec<(usize, usize)> = crossing_values(d)
        .into_iter()
        .filter_map(|v| {
            let def = pre_guard_def(d, g, v)?;
            matches!(d.stmts[def], Stmt::Op { .. }).then_some((def, v))
        })
        .collect();
    cands.sort_unstable();
    cands
}

// TRLC-LINKS: REQ-TC-1012
/// Pick one additional earliest-defined crossing computed value to spill to `KSPILL` during
/// `core::Fix` repair rounds when register pressure still overflows on an exit-guard kernel.
pub(crate) fn pick_crossing_spill((cx, ii, p): (&Ctx, i32, &Params), d: &Desc) -> Vec<Spill> {
    if !is_eligible_exit(d) || crossing_values(d).len() <= MIN_EXTRA_CROSS {
        return Vec::new();
    }
    next_crossing_spill(d, (cx, ii - 2, p))
        .map(|(sp, _)| vec![sp])
        .unwrap_or_default()
}

// TRLC-LINKS: REQ-TC-1012
/// Earliest-defined crossing computed value in `cur` whose pre-guard spill (`direct = pre_reads`)
/// strictly reduces crossing count and keeps `Bounds::of <= max_ii`.
fn next_crossing_spill(cur: &Desc, (cx, max_ii, p): (&Ctx, i32, &Params)) -> Option<(Spill, Desc)> {
    let g = exit_guard_index(cur)?;
    let base_cross = crossing_values(cur).len();
    for (_, v) in sorted_crossing_ops(cur, g) {
        let Some(sp) = crossing_spill_for(cur, g, v) else {
            continue;
        };
        let next = spill::apply(cur, std::slice::from_ref(&sp));
        if crossing_values(&next).len() < base_cross
            && bound_within(&next, (cx, max_ii, p)).is_some()
        {
            return Some((sp, next));
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-1012
/// Build a `KSPILL` entry for crossing value `v` keeping all pre-guard reads `0..=g` direct.
fn crossing_spill_for(d: &Desc, g: usize, v: usize) -> Option<Spill> {
    let has_post = (g + 1..d.stmts.len()).any(|j| spill::renamable(d, &d.stmts[j], v));
    if !has_post {
        return None;
    }
    let direct: Vec<usize> = (0..=g).filter(|&j| spill::reads(&d.stmts[j], v)).collect();
    Some(Spill {
        val: v,
        direct,
        remat: false,
        again: false,
        skip: false,
    })
}

// TRLC-LINKS: REQ-TC-919, REQ-TC-1012
/// Pick one additional cheap partial-cut remat / cut-shift round during `core::Fix::swing_full`
/// before falling back to scratch spills, stopping at `MIN_EXTRA_CROSS`.
pub(crate) fn pick_extra_remat((cx, ii, p): (&Ctx, i32, &Params), d: &Desc) -> Vec<Spill> {
    if !is_eligible_exit(d) || crossing_values(d).len() <= MIN_EXTRA_CROSS {
        return Vec::new();
    }
    let mut cur = d.clone();
    let mut picks = Vec::new();
    split_crossing_loads(&mut cur, (cx, ii, p), &mut picks);
    if !picks.is_empty() {
        return picks;
    }
    best_remat_move(&cur, (cx, ii, p))
        .filter(|c| c.key.0 <= MAX_CHEAP_OPS_PER_DROP)
        .map(|c| c.steps)
        .unwrap_or_default()
}

// TRLC-LINKS: REQ-TC-919
/// Stage 2.1: split crossing pre-guard unmodified `Table`/`Record` loads via post-guard loads
/// whenever doing so strictly reduces crossing count and keeps `Bounds::of <= ii`.
fn split_crossing_loads(cur: &mut Desc, (cx, ii, p): (&Ctx, i32, &Params), out: &mut Vec<Spill>) {
    let Some(g) = exit_guard_index(cur) else {
        return;
    };
    let load_cross: Vec<usize> = crossing_values(cur)
        .into_iter()
        .filter(|&v| {
            pre_guard_def(cur, g, v).is_some_and(|def| {
                matches!(cur.stmts[def], Stmt::Load { obj, .. } if reloadable_exit_obj(cur, obj))
            })
        })
        .collect();
    for v in load_cross {
        let sp = partial_spill(v, Vec::new());
        let next = apply_partial_one(cur, &sp);
        let dropped = crossing_values(&next).len() < crossing_values(cur).len();
        if dropped && bound_within(&next, (cx, ii, p)).is_some() {
            *cur = next;
            out.push(sp);
        }
    }
}

/// Baseline metrics `(base_cross, base_ops, base_loads, tie)` for scoring a remat candidate.
type CandBase = (usize, usize, usize, usize);

// TRLC-LINKS: REQ-TC-919
/// Evaluate all single-value partial-cut cones and shared-ancestor cut-shifts on `cur`, returning
/// the lowest-overhead move per crossing value eliminated that keeps `Bounds::of <= ii`.
fn best_remat_move(cur: &Desc, tgt: (&Ctx, i32, &Params)) -> Option<RematCand> {
    let g = exit_guard_index(cur)?;
    let cross = crossing_values(cur);
    let base_cross = cross.len();
    let base_ops = count_ops(cur);
    let base_loads = count_loads(cur);
    let mut best: Option<RematCand> = None;

    for &v in &cross {
        let steps = vec![partial_spill(v, Vec::new())];
        consider_cand(
            (cur, tgt),
            ((base_cross, base_ops, base_loads, v), steps),
            &mut best,
        );
    }
    for (u, steps) in shared_ancestor_shifts(cur, g, &cross) {
        consider_cand(
            (cur, tgt),
            ((base_cross, base_ops, base_loads, u), steps),
            &mut best,
        );
    }
    best
}

// TRLC-LINKS: REQ-TC-919
/// Test candidate `steps` on `cur`, updating `best` when it strictly reduces crossing count,
/// stays within `ii`, and improves the cost-per-crossing-eliminated key.
fn consider_cand(
    (cur, tgt): (&Desc, (&Ctx, i32, &Params)),
    ((base_cross, base_ops, base_loads, tie), steps): (CandBase, Vec<Spill>),
    best: &mut Option<RematCand>,
) {
    let next = apply_partial(cur, &steps);
    let new_cross = crossing_values(&next).len();
    if new_cross >= base_cross {
        return;
    }
    let Some(bound) = bound_within(&next, tgt) else {
        return;
    };
    let drop = base_cross - new_cross;
    let d_ops = count_ops(&next).saturating_sub(base_ops);
    let d_loads = count_loads(&next).saturating_sub(base_loads);
    let key = (
        (d_ops * 100) / drop,
        (d_loads * 100) / drop,
        bound,
        d_ops,
        d_loads,
        tie,
    );
    if best.as_ref().is_none_or(|b| key < b.key) {
        *best = Some(RematCand { steps, next, key });
    }
}

// TRLC-LINKS: REQ-TC-919
/// Discover candidate shared-ancestor cut-shifts: non-crossing pre-guard values `u` that feed
/// `>= 2` crossing computed values through small cones (`<= MAX_CUT_SHIFT_CONE` ops each).
fn shared_ancestor_shifts(cur: &Desc, g: usize, cross: &[usize]) -> Vec<(usize, Vec<Spill>)> {
    let cross_set: BTreeSet<usize> = cross.iter().copied().collect();
    let feeders = collect_ancestor_feeders(cur, (g, cross), &cross_set);
    let mut shifts = Vec::new();
    for (u, children) in feeders {
        if children.len() < 2 {
            continue;
        }
        let steps = build_shift_steps(cur, (g, u, &children), &cross_set);
        if steps.len() >= 2 {
            shifts.push((u, steps));
        }
    }
    shifts
}

// TRLC-LINKS: REQ-TC-919
/// Map each small non-crossing pre-guard ancestor `u` to the crossing computed values it feeds.
fn collect_ancestor_feeders(
    cur: &Desc,
    (g, cross): (usize, &[usize]),
    cross_set: &BTreeSet<usize>,
) -> BTreeMap<usize, Vec<usize>> {
    let mut feeders: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for &v in cross {
        let Some(def) = pre_guard_def(cur, g, v) else {
            continue;
        };
        if !matches!(cur.stmts[def], Stmt::Op { .. }) {
            continue;
        }
        for u in small_ancestors(cur, (g, def), cross_set) {
            feeders.entry(u).or_default().push(v);
        }
    }
    feeders
}

// TRLC-LINKS: REQ-TC-919
/// Non-crossing pre-guard computed/non-reloadable values within `MAX_CUT_SHIFT_CONE` ops above `def`.
fn small_ancestors(
    d: &Desc,
    (g, def): (usize, usize),
    cross_set: &BTreeSet<usize>,
) -> BTreeSet<usize> {
    let mut found = BTreeSet::new();
    let mut stack = vec![(def, 0usize)];
    let mut visited = BTreeSet::new();
    while let Some((j, depth)) = stack.pop() {
        if depth >= MAX_CUT_SHIFT_CONE || !visited.insert(j) {
            continue;
        }
        let Some(srcs) = pure_cone_srcs(d, j) else {
            continue;
        };
        expand_ancestor_srcs(
            d,
            ((g, j, depth), srcs),
            (cross_set, &mut found, &mut stack),
        );
    }
    found
}

// TRLC-LINKS: REQ-TC-919
/// Source operands of statement `j` if it is a pure single-destination non-`Sel` compute op.
fn pure_cone_srcs(d: &Desc, j: usize) -> Option<&[usize]> {
    let Stmt::Op { opc, dsts, srcs } = &d.stmts[j] else {
        return None;
    };
    let ok = !matches!(opc, Opc::Sel { .. }) && dsts.len() == 1 && !d.is_pinned(dsts[0]);
    ok.then_some(srcs.as_slice())
}

/// Mutable accumulators for [`expand_ancestor_srcs`].
type AncestorAcc<'a> = (
    &'a BTreeSet<usize>,
    &'a mut BTreeSet<usize>,
    &'a mut Vec<(usize, usize)>,
);

// TRLC-LINKS: REQ-TC-919
/// Record eligible pre-guard non-crossing operands of op `j` and push pure op producers onto `stack`.
fn expand_ancestor_srcs(
    d: &Desc,
    ((g, j, depth), srcs): ((usize, usize, usize), &[usize]),
    (cross_set, found, stack): AncestorAcc<'_>,
) {
    for &x in srcs {
        let Some(p) = pre_guard_def(d, g, x) else {
            continue;
        };
        if p >= j || cross_set.contains(&x) {
            continue;
        }
        if matches!(d.stmts[p], Stmt::Load { obj, .. } if reloadable_exit_obj(d, obj)) {
            continue;
        }
        found.insert(x);
        if matches!(d.stmts[p], Stmt::Op { .. }) {
            stack.push((p, depth + 1));
        }
    }
}

// TRLC-LINKS: REQ-TC-919
/// Filter `children` to those with a valid `<= MAX_CUT_SHIFT_CONE` cone stopping at
/// `(cross_set \ {c}) ∪ {u}` and encode them as `[p(c0):u, p(c1):u, ...]`.
fn build_shift_steps(
    d: &Desc,
    (g, u, children): (usize, usize, &[usize]),
    cross_set: &BTreeSet<usize>,
) -> Vec<Spill> {
    let mut steps = Vec::new();
    for &c in children {
        if !child_fits_cut_shift(d, (g, c, u), cross_set) {
            continue;
        }
        let extra = if steps.is_empty() {
            vec![u]
        } else {
            Vec::new()
        };
        steps.push(partial_spill(c, extra));
    }
    steps
}

// TRLC-LINKS: REQ-TC-919
/// Whether crossing child `c` has a valid `<= MAX_CUT_SHIFT_CONE` cone stopping at `(cross_set \ {c}) ∪ {u}`.
fn child_fits_cut_shift(
    d: &Desc,
    (g, c, u): (usize, usize, usize),
    cross_set: &BTreeSet<usize>,
) -> bool {
    let (Some(def), Some(reads)) = (pre_guard_def(d, g, c), post_guard_renamable_reads(d, g, c))
    else {
        return false;
    };
    let mut stops = cross_set.clone();
    stops.remove(&c);
    stops.insert(u);
    collect_partial_cone(d, (g, def, reads[0], MAX_CUT_SHIFT_CONE), &stops).is_some()
}

// TRLC-LINKS: REQ-TC-919
/// Count `Stmt::Op` statements in `d`.
fn count_ops(d: &Desc) -> usize {
    d.stmts
        .iter()
        .filter(|s| matches!(s, Stmt::Op { .. }))
        .count()
}

// TRLC-LINKS: REQ-TC-919
/// Count `Stmt::Load` statements in `d`.
fn count_loads(d: &Desc) -> usize {
    d.stmts
        .iter()
        .filter(|s| matches!(s, Stmt::Load { .. }))
        .count()
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Unprofitable boundary pruning for straight-line SIMD regions: trims small root cones
//! (such as a 1-pole filter or output gain multiply tacked onto a Hermite interpolator) whose
//! exclusive `SimdOn` inputs and `FromS` read-backs cost at least as much as the paired ops
//! save, simultaneously improving net cycle profit and reducing peak live register pressure
//! inside the region.

use super::{lane0_ops, operand_pairs, transpose, used_outside, Pairing, Role, Run};
use crate::mir::Reg;
use std::collections::{BTreeMap, BTreeSet};

/// Largest root cone (in atomic units) considered for trimming in one step.
const MAX_CONE: usize = 4;

type Unit = Vec<(usize, usize)>;

struct PruneCtx<'a> {
    run: &'a Run<'a>,
    at: usize,
    claimed: &'a BTreeSet<usize>,
}

struct ConeCtx<'a> {
    run: &'a Run<'a>,
    units: &'a [Unit],
    unit_of: BTreeMap<usize, usize>,
    live_out: BTreeSet<Reg>,
}

// TRLC-LINKS: REQ-TC-598
/// Iteratively trims unprofitable suffix cones from region `c`, stopping when no trim
/// improves `(saved - cost)` or breaks a tie with fewer inputs.
pub(super) fn prune_roots(
    run: &Run,
    mut c: Pairing,
    (at, claimed): (usize, &BTreeSet<usize>),
) -> Pairing {
    let ctx = PruneCtx { run, at, claimed };
    while let Some(next) = best_trim(&ctx, &c) {
        c = next;
    }
    c
}

// TRLC-LINKS: REQ-TC-598
fn best_trim(ctx: &PruneCtx, c: &Pairing) -> Option<Pairing> {
    let base = score(ctx, c);
    let units = super::split::atomic_units(ctx.run, c);
    if units.len() <= 1 {
        return None;
    }
    let cone_ctx = ConeCtx {
        run: ctx.run,
        units: &units,
        unit_of: map_units(&units),
        live_out: used_outside(ctx.run, c, ctx.at),
    };
    let mut best: Option<((i64, usize), Pairing)> = None;
    for root in 0..units.len() {
        if !has_succ_in(&cone_ctx, root) {
            try_root_cones(ctx, (&cone_ctx, c, root, base), &mut best);
        }
    }
    best.map(|(_, p)| p)
}

// TRLC-LINKS: REQ-TC-598
fn try_root_cones(
    ctx: &PruneCtx,
    (cctx, c, root, base): (&ConeCtx, &Pairing, usize, (i64, usize)),
    best: &mut Option<((i64, usize), Pairing)>,
) {
    let mut cone = BTreeSet::from([root]);
    for _ in 0..MAX_CONE {
        if cone.len() >= cctx.units.len() {
            break;
        }
        let cand = without_units(ctx.run, c, (cctx.units, &cone));
        let sc = score(ctx, &cand);
        if beats(sc, base) && best.as_ref().is_none_or(|(b, _)| beats(sc, *b)) {
            *best = Some((sc, cand));
        }
        let Some(pred) = exclusive_pred(cctx, &cone) else {
            break;
        };
        cone.insert(pred);
    }
}

// TRLC-LINKS: REQ-TC-598
fn beats(a: (i64, usize), b: (i64, usize)) -> bool {
    a.0 > b.0 || (a.0 == b.0 && a.1 < b.1)
}

// TRLC-LINKS: REQ-TC-598
fn map_units(units: &[Vec<(usize, usize)>]) -> BTreeMap<usize, usize> {
    let mut out = BTreeMap::new();
    for (i, u) in units.iter().enumerate() {
        u.iter().flat_map(|&(x, y)| [x, y]).for_each(|k| {
            out.insert(k, i);
        });
    }
    out
}

// TRLC-LINKS: REQ-TC-598
/// Whether any op in unit `uid` has a successor in another unit of the region.
fn has_succ_in(cctx: &ConeCtx, uid: usize) -> bool {
    cctx.units[uid].iter().flat_map(|&(x, y)| [x, y]).any(|k| {
        cctx.run.succ[k]
            .iter()
            .any(|s| cctx.unit_of.get(s).is_some_and(|&v| v != uid))
    })
}

// TRLC-LINKS: REQ-TC-598
/// Finds a predecessor unit not yet in `cone` whose ops only feed `cone` and are not live
/// outside the region.
fn exclusive_pred(cctx: &ConeCtx, cone: &BTreeSet<usize>) -> Option<usize> {
    let cands = pred_units(cctx, cone);
    cands
        .into_iter()
        .find(|&pu| is_exclusive_unit(cctx, cone, pu))
}

// TRLC-LINKS: REQ-TC-598
fn pred_units(cctx: &ConeCtx, cone: &BTreeSet<usize>) -> BTreeSet<usize> {
    cone.iter()
        .flat_map(|&u| cctx.units[u].iter().flat_map(|&(x, y)| [x, y]))
        .flat_map(|k| cctx.run.pred[k].iter())
        .filter_map(|p| cctx.unit_of.get(p).copied())
        .filter(|pu| !cone.contains(pu))
        .collect()
}

// TRLC-LINKS: REQ-TC-598
fn is_exclusive_unit(cctx: &ConeCtx, cone: &BTreeSet<usize>, pu: usize) -> bool {
    let ops = cctx.units[pu].iter().flat_map(|&(x, y)| [x, y]);
    let only_cone = ops.clone().all(|k| {
        cctx.run.succ[k]
            .iter()
            .all(|s| cctx.unit_of.get(s).is_none_or(|su| cone.contains(su)))
    });
    let not_live = ops
        .filter_map(|k| super::first_def(&cctx.run.ops[k]))
        .all(|r| !cctx.live_out.contains(&r));
    only_cone && not_live
}

// TRLC-LINKS: REQ-TC-598
/// Rebuilds `parent` without the atomic units in `drop_set`, recomputing its inputs.
fn without_units(
    run: &Run,
    parent: &Pairing,
    (units, drop_set): (&[Unit], &BTreeSet<usize>),
) -> Pairing {
    let mut sub = Pairing::default();
    let kept = units
        .iter()
        .enumerate()
        .filter(|(i, _)| !drop_set.contains(i))
        .flat_map(|(_, u)| u.iter().copied());
    for (x, y) in kept {
        sub.role.insert(x, Role::Lane0(y));
        sub.role.insert(y, Role::Lane1(x));
        sub.swapped.extend(parent.swapped.get(&x));
    }
    fill_sub_inputs(run, parent, &mut sub);
    sub
}

// TRLC-LINKS: REQ-TC-598
fn fill_sub_inputs(run: &Run, parent: &Pairing, sub: &mut Pairing) {
    let elsewhere = |r: &Reg| run.def.get(r).is_some_and(|d| !sub.role.contains_key(d));
    let pairs: Vec<(usize, usize)> = lane0_ops(sub).collect();
    for xy in pairs {
        let ins = operand_pairs(run, sub, xy)
            .into_iter()
            .filter(|(a, b)| parent.inputs.contains(&(*a, *b)) || elsewhere(a) || elsewhere(b));
        sub.inputs.extend(ins);
    }
}

// TRLC-LINKS: REQ-TC-598
/// Estimated `(saved - cost, non_transposed_inputs)` of region `c`.
fn score(ctx: &PruneCtx, c: &Pairing) -> (i64, usize) {
    let quads = transpose::find(ctx.run, c, ctx.claimed);
    let qpairs: BTreeSet<(Reg, Reg)> = quads.iter().flat_map(|q| [q.pair0, q.pair1]).collect();
    let bd = super::bdcst::find(ctx.run, c, (ctx.claimed, &qpairs));
    let mut skip = qpairs;
    skip.extend(bd.pairs());
    let mut full = c.clone();
    full.absorbed = quads.iter().flat_map(|q| q.ops).collect();
    full.absorbed.extend(bd.absorbed());
    let live = used_outside(ctx.run, &full, ctx.at);
    let (copies, extra_fresh) = input_copy_counts(c, &skip);
    let from_s = count_from_s(ctx.run, c, (&quads, &live));
    let lows = count_gather_lows(ctx.run, c) + bd.setup_cost();
    let cost = super::region_cost(ctx.run, c, (copies, extra_fresh, lows, from_s, quads.len()));
    let saved = super::saving(ctx.run, c) + quads.len();
    (saved as i64 - cost as i64, copies)
}

// TRLC-LINKS: REQ-TC-598
fn input_copy_counts(c: &Pairing, qpairs: &BTreeSet<(Reg, Reg)>) -> (usize, usize) {
    let mut partners: BTreeMap<Reg, usize> = BTreeMap::new();
    let mut copies = 0usize;
    for ab in c.inputs.iter().filter(|ab| !qpairs.contains(ab)) {
        copies += 1;
        *partners.entry(ab.0).or_insert(0) += 1;
    }
    let extra = partners.values().filter(|&&n| n > 1).sum();
    (copies, extra)
}

// TRLC-LINKS: REQ-TC-598
fn count_from_s(
    run: &Run,
    c: &Pairing,
    (quads, live): (&[transpose::Quad], &BTreeSet<Reg>),
) -> usize {
    let mut regs: BTreeSet<Reg> = quads
        .iter()
        .flat_map(|q| [q.pair0.1, q.pair1.1])
        .filter(|b| live.contains(b))
        .collect();
    let lane1 = lane0_ops(c)
        .filter(|(_, y)| !super::gather::is_dag_move(run.mf, &run.ops[*y]))
        .filter_map(|(_, y)| super::first_def(&run.ops[y]))
        .filter(|r| live.contains(r));
    regs.extend(lane1);
    regs.len()
}

// TRLC-LINKS: REQ-TC-598
fn count_gather_lows(run: &Run, c: &Pairing) -> usize {
    lane0_ops(c)
        .filter_map(|(x, _)| super::gather::base(run, x))
        .collect::<BTreeSet<Reg>>()
        .len()
}

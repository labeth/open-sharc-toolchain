// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Isomorphic independent lane-chain discovery for [`super`].
//!
//! Seeds candidate lane pairs from `lanes`-fact store pairs (`docs/faust.md`), general
//! same-type store and stored-value pairs, binary reduction operands, and terminator
//! arguments; grows maximal isomorphic independent sub-DAGs backward through SSA operands
//! (handling commutative ops and bound compare-select units); and selects a maximal
//! conflict-free set of lockstep pairs.

use super::deps::{BlockDag, FuncMem};
use crate::ir::*;
use crate::opt::Root;
use std::collections::{BTreeMap, BTreeSet};

/// Minimum non-address matched pairs required for a candidate chain to be worth interleaving.
const MIN_CHAIN_PAIRS: usize = 8;
/// Maximum seeds evaluated per block (keeps compile time bounded on huge blocks).
const MAX_SEEDS: usize = 256;
/// Maximum recursive nodes visited when growing one candidate chain.
const MAX_GROW_VISITS: usize = 512;

/// One candidate matched chain of lockstep pairs `(a, b)` with `a < b`.
#[derive(Clone)]
pub(super) struct Chain {
    pub(super) pairs: Vec<(usize, usize)>,
    pub(super) lane_fact: bool,
    pub(super) compute_pairs: usize,
    pub(super) distinct_inputs: usize,
    pub(super) shared_inputs: usize,
}

/// Structural signature of a matchable instruction.
#[derive(Clone, PartialEq, Eq)]
struct OpKey {
    op: Opcode,
    ty: Option<Type>,
    val_ty: Option<Type>,
    flags: Flags,
    imm: Imm,
    has_cmp: bool,
}

/// Lane-group tag for a memory access: `(group_index, relative_word, lane_index)`.
type LaneTag = (usize, u32, usize);

/// Context for matching inside one basic block.
struct MatchCx<'a> {
    f: &'a Function,
    insts: &'a [Inst],
    dag: &'a BlockDag,
    lane_tags: BTreeMap<usize, LaneTag>,
    /// A float add matches a float subtract (the lane planner joins them through an exact
    /// adapter, [`super::laneplan::Adapter`]).
    adapted: bool,
}

/// Seed accumulator deduplicating candidate `(lo, hi)` pairs with pre-score `(lane_fact, est)`.
struct SeedBuf {
    seen: BTreeSet<(usize, usize)>,
    out: Vec<((bool, usize), usize, usize)>,
}

// TRLC-LINKS: REQ-TC-630
/// Finds ranked candidate lane chains in block `bi`.
pub(super) fn find_chains(
    (f, bi): (&Function, usize),
    dag: &BlockDag,
    mem: &FuncMem,
) -> Vec<Chain> {
    find_chains_with((f, bi), dag, (mem, false))
}

// TRLC-LINKS: REQ-TC-770
/// [`find_chains`] with a float add matching a float subtract (for the lane planner).
pub(super) fn find_chains_adapted(
    (f, bi): (&Function, usize),
    dag: &BlockDag,
    mem: &FuncMem,
) -> Vec<Chain> {
    find_chains_with((f, bi), dag, (mem, true))
}

// TRLC-LINKS: REQ-TC-630
fn find_chains_with(
    (f, bi): (&Function, usize),
    dag: &BlockDag,
    (mem, adapted): (&FuncMem, bool),
) -> Vec<Chain> {
    let insts = &f.blocks[bi].insts;
    let lane_tags = tag_lane_accesses(f, insts, mem);
    let cx = MatchCx {
        f,
        insts,
        dag,
        lane_tags,
        adapted,
    };
    let seeds = collect_seeds(&cx, bi);
    let mut chains: Vec<Chain> = seeds
        .into_iter()
        .filter_map(|(a, b, lf)| grow_chain(&cx, (a, b), lf))
        .filter(|c| c.lane_fact || c.compute_pairs >= 2 * c.distinct_inputs + 4)
        .collect();
    chains.sort_by_key(|c| {
        std::cmp::Reverse((c.lane_fact, c.compute_pairs, c.shared_inputs, c.pairs.len()))
    });
    dedup_chains(chains)
}

// TRLC-LINKS: REQ-TC-630
/// Tags non-volatile loads and stores whose `(root, offset)` lies in a `f.attrs.lanes` group.
fn tag_lane_accesses(f: &Function, insts: &[Inst], mem: &FuncMem) -> BTreeMap<usize, LaneTag> {
    if f.attrs.lanes.is_empty() || crate::facts::fact_off("lanes") {
        return BTreeMap::new();
    }
    let mut out = BTreeMap::new();
    for (k, inst) in insts.iter().enumerate() {
        if inst.flags.vol || !matches!(inst.op, Opcode::Load | Opcode::Store) {
            continue;
        }
        let key = mem.facts.key_of(inst.args[0]);
        if let Some(tag) = match_lane_fact(f, &key) {
            out.insert(k, tag);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-630
fn match_lane_fact(f: &Function, (root, off): &(Root, i64)) -> Option<LaneTag> {
    let off = u32::try_from(*off).ok()?;
    for (g, l) in f.attrs.lanes.iter().enumerate() {
        if !root_matches_obj(f, root, &l.obj) {
            continue;
        }
        if let Some((rel, lane)) = match_lane_group(l, off) {
            return Some((g, rel, lane));
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-630
fn match_lane_group(l: &Lanes, off: u32) -> Option<(u32, usize)> {
    for (lane, &base) in l.offs.iter().enumerate() {
        let stride = l.stride(lane);
        let in_lane = off >= base && (off - base).is_multiple_of(stride);
        if in_lane && (off - base) / stride < l.width {
            return Some(((off - base) / stride, lane));
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-630
fn root_matches_obj(f: &Function, root: &Root, obj: &ObjRef) -> bool {
    match (root, obj) {
        (Root::Val(v), ObjRef::Param(k)) => f.params().get(*k as usize) == Some(v),
        (Root::Sym(s), ObjRef::Global(g)) => s == g,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-630
fn collect_seeds(cx: &MatchCx, bi: usize) -> Vec<(usize, usize, bool)> {
    let mut buf = SeedBuf {
        seen: BTreeSet::new(),
        out: Vec::new(),
    };
    add_store_seeds(cx, &mut buf);
    add_reduction_seeds(cx, &mut buf);
    add_term_seeds(cx, bi, &mut buf);
    buf.out.sort_by_key(|c| std::cmp::Reverse(c.0));
    buf.out
        .into_iter()
        .take(MAX_SEEDS)
        .map(|((lf, _), a, b)| (a, b, lf))
        .collect()
}

// TRLC-LINKS: REQ-TC-630
fn push_seed(cx: &MatchCx, (a, b, lane_fact): (usize, usize, bool), buf: &mut SeedBuf) {
    let (lo, hi) = (a.min(b), a.max(b));
    if lo == hi || !cx.dag.independent(lo, hi) || !same_op_key(cx, lo, hi) {
        return;
    }
    if !buf.seen.insert((lo, hi)) {
        return;
    }
    let mut budget = 24usize;
    let est = quick_iso(cx, (lo, hi), &mut budget);
    if est >= MIN_CHAIN_PAIRS {
        buf.out.push(((lane_fact, est), lo, hi));
    }
}

// TRLC-LINKS: REQ-TC-630
/// Fast bounded isomorphism depth estimate used to pre-filter and rank seeds before truncation.
fn quick_iso(cx: &MatchCx, (a, b): (usize, usize), budget: &mut usize) -> usize {
    if *budget == 0 || a == b || !can_pair(cx, a.min(b), a.max(b)) {
        return 0;
    }
    *budget -= 1;
    let (ia, ib) = (&cx.insts[a], &cx.insts[b]);
    if ia.args.len() != ib.args.len() {
        return 1;
    }
    let best = quick_best_children(cx, (ia, ib), budget);
    usize::from(ia.op != Opcode::PtrAdd) + best
}

// TRLC-LINKS: REQ-TC-630
fn quick_best_children(cx: &MatchCx, (ia, ib): (&Inst, &Inst), budget: &mut usize) -> usize {
    let mut best = quick_children(cx, (&ia.args, &ib.args), budget);
    if ia.args.len() == 2 && is_commutative(ia.op) && *budget > 0 {
        let mut sb = *budget;
        let sw = quick_children(cx, (&ia.args, &[ib.args[1], ib.args[0]]), &mut sb);
        if sw > best {
            *budget = sb;
            best = sw;
        }
    }
    best
}

// TRLC-LINKS: REQ-TC-630
fn quick_children(cx: &MatchCx, (a, b): (&[Value], &[Value]), budget: &mut usize) -> usize {
    a.iter()
        .zip(b)
        .filter_map(|(u, v)| {
            (u != v).then(|| Some((*cx.dag.def_pos.get(u)?, *cx.dag.def_pos.get(v)?)))?
        })
        .map(|pair| quick_iso(cx, pair, budget))
        .sum()
}

// TRLC-LINKS: REQ-TC-630
fn add_store_seeds(cx: &MatchCx, buf: &mut SeedBuf) {
    let stores: Vec<usize> = cx
        .insts
        .iter()
        .enumerate()
        .filter(|(_, i)| i.op == Opcode::Store && !i.flags.vol)
        .map(|(k, _)| k)
        .collect();
    add_lane_store_seeds(cx, &stores, buf);
    add_general_store_seeds(cx, &stores, buf);
}

// TRLC-LINKS: REQ-TC-630
fn add_lane_store_seeds(cx: &MatchCx, stores: &[usize], buf: &mut SeedBuf) {
    for (i, &s0) in stores.iter().enumerate() {
        if let Some(&tag0) = cx.lane_tags.get(&s0) {
            pair_lane_stores(cx, (s0, tag0, &stores[i + 1..]), buf);
        }
    }
}

// TRLC-LINKS: REQ-TC-630
fn pair_lane_stores(cx: &MatchCx, (s0, t0, rest): (usize, LaneTag, &[usize]), buf: &mut SeedBuf) {
    for &s1 in rest {
        let same_lane_group = cx
            .lane_tags
            .get(&s1)
            .is_some_and(|&t1| t0.0 == t1.0 && t0.1 == t1.1 && t0.2 != t1.2);
        if same_lane_group {
            push_seed(cx, (s0, s1, true), buf);
        }
    }
}

// TRLC-LINKS: REQ-TC-630
fn add_general_store_seeds(cx: &MatchCx, stores: &[usize], buf: &mut SeedBuf) {
    for (i, &s0) in stores.iter().enumerate() {
        pair_general_stores(cx, (s0, &stores[i + 1..]), buf);
    }
}

// TRLC-LINKS: REQ-TC-630
fn pair_general_stores(cx: &MatchCx, (s0, rest): (usize, &[usize]), buf: &mut SeedBuf) {
    let t0 = cx.f.ty(cx.insts[s0].args[1]);
    let d0 = cx.dag.def_pos.get(&cx.insts[s0].args[1]).copied();
    for &s1 in rest {
        if cx.f.ty(cx.insts[s1].args[1]) != t0 {
            continue;
        }
        push_seed(cx, (s0, s1, false), buf);
        if let (Some(a), Some(b)) = (d0, cx.dag.def_pos.get(&cx.insts[s1].args[1]).copied()) {
            push_seed(cx, (a, b, false), buf);
        }
    }
}

// TRLC-LINKS: REQ-TC-630
fn add_reduction_seeds(cx: &MatchCx, buf: &mut SeedBuf) {
    for inst in cx.insts {
        if let Some((u, v)) = reduction_pair(inst) {
            let (xs, ys) = (peel_mul(cx, u), peel_mul(cx, v));
            push_cross_seeds(cx, (&xs, &ys), buf);
        }
    }
}

// TRLC-LINKS: REQ-TC-630
fn push_cross_seeds(cx: &MatchCx, (xs, ys): (&[usize], &[usize]), buf: &mut SeedBuf) {
    for &a in xs {
        for &b in ys {
            push_seed(cx, (a, b, false), buf);
        }
    }
}

// TRLC-LINKS: REQ-TC-630
fn reduction_pair(inst: &Inst) -> Option<(Value, Value)> {
    match inst.op {
        Opcode::Add
        | Opcode::Sub
        | Opcode::Mul
        | Opcode::And
        | Opcode::Or
        | Opcode::Xor
        | Opcode::Min
        | Opcode::Max => Some((inst.args[0], inst.args[1])),
        Opcode::Select => Some((inst.args[1], inst.args[2])),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-630
fn peel_mul(cx: &MatchCx, v: Value) -> Vec<usize> {
    let Some(&d) = cx.dag.def_pos.get(&v) else {
        return Vec::new();
    };
    let mut out = vec![d];
    if cx.insts[d].op == Opcode::Mul {
        out.extend(
            cx.insts[d]
                .args
                .iter()
                .filter_map(|a| cx.dag.def_pos.get(a).copied()),
        );
    }
    out
}

// TRLC-LINKS: REQ-TC-630
fn add_term_seeds(cx: &MatchCx, bi: usize, buf: &mut SeedBuf) {
    let args: Vec<Value> = cx.f.blocks[bi]
        .term
        .targets()
        .into_iter()
        .flat_map(|t| t.args.iter().copied())
        .collect();
    for (i, &v0) in args.iter().enumerate() {
        if let Some(&d0) = cx.dag.def_pos.get(&v0) {
            pair_term_args(cx, (v0, d0, &args[i + 1..]), buf);
        }
    }
}

// TRLC-LINKS: REQ-TC-630
fn pair_term_args(cx: &MatchCx, (v0, d0, rest): (Value, usize, &[Value]), buf: &mut SeedBuf) {
    let t0 = cx.f.ty(v0);
    for &v1 in rest {
        if cx.f.ty(v1) != t0 {
            continue;
        }
        if let Some(&d1) = cx.dag.def_pos.get(&v1) {
            push_seed(cx, (d0, d1, false), buf);
        }
    }
}

// TRLC-LINKS: REQ-TC-630
fn op_key(cx: &MatchCx, k: usize) -> Option<OpKey> {
    let i = &cx.insts[k];
    if i.flags.vol
        || matches!(
            i.op,
            Opcode::Const
                | Opcode::Addr
                | Opcode::Stack
                | Opcode::Call
                | Opcode::CallInd
                | Opcode::Intrin
        )
        || cx.dag.sel_of_cmp[k].is_some()
    {
        return None;
    }
    let val_ty = match i.op {
        Opcode::Store => Some(cx.f.ty(i.args[1])),
        Opcode::Load => Some(cx.f.ty(i.args[0])),
        _ => None,
    };
    Some(OpKey {
        op: key_op(cx, i),
        ty: i.ty,
        val_ty,
        flags: i.flags,
        imm: i.imm.clone(),
        has_cmp: cx.dag.cmp_of_sel[k].is_some(),
    })
}

// TRLC-LINKS: REQ-TC-770
/// The operation a key compares: with adapters, a float subtract matches an add.
fn key_op(cx: &MatchCx, i: &Inst) -> Opcode {
    let adapt = cx.adapted && i.op == Opcode::Sub && i.ty == Some(Type::F32);
    if adapt {
        Opcode::Add
    } else {
        i.op
    }
}

// TRLC-LINKS: REQ-TC-630
fn same_op_key(cx: &MatchCx, a: usize, b: usize) -> bool {
    let (Some(ka), Some(kb)) = (op_key(cx, a), op_key(cx, b)) else {
        return false;
    };
    if ka != kb {
        return false;
    }
    match (cx.dag.cmp_of_sel[a], cx.dag.cmp_of_sel[b]) {
        (Some(ca), Some(cb)) => same_cmp(cx, ca, cb),
        (None, None) => true,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-630
fn same_cmp(cx: &MatchCx, ca: usize, cb: usize) -> bool {
    let (ia, ib) = (&cx.insts[ca], &cx.insts[cb]);
    if ia.op != Opcode::Cmp || ib.op != Opcode::Cmp {
        return false;
    }
    if ia.imm != ib.imm || ia.flags != ib.flags {
        return false;
    }
    cx.f.ty(ia.args[0]) == cx.f.ty(ib.args[0]) && cx.dag.independent(ca, cb)
}

// TRLC-LINKS: REQ-TC-630
fn is_commutative(op: Opcode) -> bool {
    matches!(
        op,
        Opcode::Add
            | Opcode::Mul
            | Opcode::And
            | Opcode::Or
            | Opcode::Xor
            | Opcode::Min
            | Opcode::Max
    )
}

/// Working state while growing one candidate chain.
struct GrowState {
    partner: BTreeMap<usize, usize>,
    shared: usize,
    visits: usize,
}

// TRLC-LINKS: REQ-TC-630
fn grow_chain(cx: &MatchCx, (ra, rb): (usize, usize), lane_fact: bool) -> Option<Chain> {
    let mut st = GrowState {
        partner: BTreeMap::new(),
        shared: 0,
        visits: 0,
    };
    grow_rec(cx, &mut st, (ra, rb));
    let pairs: Vec<(usize, usize)> = st
        .partner
        .iter()
        .filter(|(&a, &b)| a < b)
        .map(|(&a, &b)| (a, b))
        .collect();
    let compute_pairs = pairs
        .iter()
        .filter(|&&(a, _)| {
            !matches!(
                cx.insts[a].op,
                Opcode::PtrAdd | Opcode::Load | Opcode::Store
            )
        })
        .count();
    let min_req = if lane_fact { 4 } else { MIN_CHAIN_PAIRS };
    if compute_pairs < min_req {
        return None;
    }
    let distinct_inputs = count_distinct_inputs(cx, &st.partner, &pairs);
    Some(Chain {
        pairs,
        lane_fact,
        compute_pairs,
        distinct_inputs,
        shared_inputs: st.shared,
    })
}

// TRLC-LINKS: REQ-TC-630
/// Counts distinct non-equal external value pairs `(u, v)` feeding compute ops of a chain.
fn count_distinct_inputs(
    cx: &MatchCx,
    partner: &BTreeMap<usize, usize>,
    pairs: &[(usize, usize)],
) -> usize {
    let mut ext: BTreeSet<(Value, Value)> = BTreeSet::new();
    for &(a, b) in pairs {
        collect_pair_ext_inputs((cx, partner), (&cx.insts[a], &cx.insts[b]), &mut ext);
    }
    ext.len()
}

// TRLC-LINKS: REQ-TC-630
fn collect_pair_ext_inputs(
    (cx, partner): (&MatchCx, &BTreeMap<usize, usize>),
    (ia, ib): (&Inst, &Inst),
    ext: &mut BTreeSet<(Value, Value)>,
) {
    if matches!(ia.op, Opcode::PtrAdd | Opcode::Load | Opcode::Store) {
        return;
    }
    for (&u, &v) in ia.args.iter().zip(&ib.args) {
        if u != v && !are_partner_vals(cx, partner, (u, v)) {
            ext.insert((u.min(v), u.max(v)));
        }
    }
}

// TRLC-LINKS: REQ-TC-630
fn are_partner_vals(
    cx: &MatchCx,
    partner: &BTreeMap<usize, usize>,
    (u, v): (Value, Value),
) -> bool {
    match (cx.dag.def_pos.get(&u), cx.dag.def_pos.get(&v)) {
        (Some(&du), Some(&dv)) => partner.get(&du) == Some(&dv),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-630
fn grow_rec(cx: &MatchCx, st: &mut GrowState, (a, b): (usize, usize)) {
    if st.visits >= MAX_GROW_VISITS || a == b {
        return;
    }
    let (lo, hi) = (a.min(b), a.max(b));
    if st.partner.contains_key(&lo) || st.partner.contains_key(&hi) {
        return;
    }
    if !can_pair(cx, lo, hi) {
        return;
    }
    st.visits += 1;
    st.partner.insert(lo, hi);
    st.partner.insert(hi, lo);
    recurse_operands(cx, st, (lo, hi));
}

// TRLC-LINKS: REQ-TC-630
fn can_pair(cx: &MatchCx, a: usize, b: usize) -> bool {
    if !cx.dag.independent(a, b) || !same_op_key(cx, a, b) {
        return false;
    }
    if let (Some(ca), Some(cb)) = (cx.dag.cmp_of_sel[a], cx.dag.cmp_of_sel[b]) {
        if !cx.dag.independent(ca, b) || !cx.dag.independent(a, cb) {
            return false;
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-630
fn recurse_operands(cx: &MatchCx, st: &mut GrowState, (a, b): (usize, usize)) {
    if let (Some(ca), Some(cb)) = (cx.dag.cmp_of_sel[a], cx.dag.cmp_of_sel[b]) {
        recurse_pair_args(cx, st, (&cx.insts[ca], &cx.insts[cb]));
    }
    let (ia, ib) = (&cx.insts[a], &cx.insts[b]);
    if ia.op == Opcode::Select && cx.dag.cmp_of_sel[a].is_some() {
        recurse_val_pair(cx, st, (ia.args[1], ib.args[1]));
        recurse_val_pair(cx, st, (ia.args[2], ib.args[2]));
        return;
    }
    recurse_pair_args(cx, st, (ia, ib));
}

// TRLC-LINKS: REQ-TC-630
fn recurse_pair_args(cx: &MatchCx, st: &mut GrowState, (ia, ib): (&Inst, &Inst)) {
    if ia.args.len() != ib.args.len() {
        return;
    }
    if ia.args.len() == 2 && is_commutative(ia.op) {
        let s_straight =
            pair_score(cx, ia.args[0], ib.args[0]) + pair_score(cx, ia.args[1], ib.args[1]);
        let s_swapped =
            pair_score(cx, ia.args[0], ib.args[1]) + pair_score(cx, ia.args[1], ib.args[0]);
        if s_swapped > s_straight {
            recurse_val_pair(cx, st, (ia.args[0], ib.args[1]));
            recurse_val_pair(cx, st, (ia.args[1], ib.args[0]));
            return;
        }
    }
    for (&u, &v) in ia.args.iter().zip(&ib.args) {
        recurse_val_pair(cx, st, (u, v));
    }
}

// TRLC-LINKS: REQ-TC-630
fn pair_score(cx: &MatchCx, u: Value, v: Value) -> usize {
    if u == v {
        return 3;
    }
    let (Some(&du), Some(&dv)) = (cx.dag.def_pos.get(&u), cx.dag.def_pos.get(&v)) else {
        return 0;
    };
    if du == dv {
        return 3;
    }
    if can_pair(cx, du.min(dv), du.max(dv)) {
        2
    } else {
        0
    }
}

// TRLC-LINKS: REQ-TC-630
fn recurse_val_pair(cx: &MatchCx, st: &mut GrowState, (u, v): (Value, Value)) {
    if u == v {
        st.shared += 1;
        return;
    }
    let (Some(&du), Some(&dv)) = (cx.dag.def_pos.get(&u), cx.dag.def_pos.get(&v)) else {
        return;
    };
    grow_rec(cx, st, (du, dv));
}

// TRLC-LINKS: REQ-TC-630
/// Removes exact-duplicate chains while keeping overlapping alternatives intact so
/// [`super::sched`] can fall back to local sub-chains if a wider chain fails pressure checks.
fn dedup_chains(chains: Vec<Chain>) -> Vec<Chain> {
    let mut seen: BTreeSet<Vec<(usize, usize)>> = BTreeSet::new();
    chains
        .into_iter()
        .filter(|ch| seen.insert(ch.pairs.clone()))
        .collect()
}

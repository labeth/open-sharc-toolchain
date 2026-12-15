// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Lowering a description to the scheduling graph: one op per statement, data edges with
//! the model's latencies, and memory edges derived from program order per word (this and the
//! next iteration), docs/design/ksyn.md 3.3.

use crate::desc::{Desc, Opc, RegionKind, Stmt};
use crate::model::Model;
use sharc_isa::machine::Hazard;

/// What an op does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Load {
        obj: usize,
        bcast: bool,
        /// A broadcast through a scratch DAG register (its word loaded there, then
        /// transferred to the data register, which in SIMD writes both PEs): the region's
        /// bus has its broadcast index register given to another region (REQ-TC-842).
        via: bool,
    },
    Store {
        obj: usize,
        swap: bool,
        junk_y: bool,
        keep_x: bool,
        /// One lane's word only (0: x, 1: y), through a scratch DAG register.
        lane: Option<u8>,
    },
    Compute(Opc),
    Guard,
    /// A load (`store`: a store) of word `K + i` of a still stream region or a ring (`span`
    /// words from `K`, the ring's from its base).
    Gather {
        obj: usize,
        span: u32,
        store: bool,
    },
}

/// The functional unit an op occupies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unit {
    Mul,
    Alu,
    /// A register transfer (lane exchange).
    Move,
    Mem,
    Call,
    /// A select: its compare in the ALU field of one instruction, then the conditional copy
    /// as an instruction of its own.
    Sel,
    /// A gather: its index moved to a modify register, then the load alone in its instruction.
    Gather,
    /// A broadcast through a scratch DAG register: the load alone in its instruction, then
    /// the register transfer.
    Via,
}

/// One op of the iteration (index = statement index).
#[derive(Clone, Debug)]
pub struct Op {
    pub kind: Kind,
    pub srcs: Vec<usize>,
    pub dsts: Vec<usize>,
}

/// `to` may start `lat` instructions after `from` of `dist` iterations earlier:
/// `t(to) + dist * II >= t(from) + lat`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edge {
    pub from: usize,
    pub to: usize,
    pub lat: i32,
    pub dist: u32,
    /// A register value (else a memory or barrier order).
    pub data: bool,
}

impl Edge {
    // TRLC-LINKS: REQ-TC-781
    /// A memory or barrier order: `to` at least one instruction after `from` of `dist`
    /// iterations before.
    pub fn order(from: usize, to: usize, dist: u32) -> Edge {
        Edge {
            from,
            to,
            lat: 1,
            dist,
            data: false,
        }
    }
}

/// The scheduling graph of a description.
#[derive(Clone, Debug)]
pub struct Graph {
    pub ops: Vec<Op>,
    pub edges: Vec<Edge>,
    /// Producing op of each value (`None` for pins).
    pub prod: Vec<Option<usize>>,
    /// (op, operand position) of every use of each value.
    pub uses: Vec<Vec<(usize, usize)>>,
}

// TRLC-LINKS: REQ-TC-781
/// The unit of an op kind.
pub fn unit(k: &Kind) -> Unit {
    match k {
        Kind::Load { via: true, .. } => Unit::Via,
        Kind::Load { .. } | Kind::Store { .. } => Unit::Mem,
        Kind::Guard => Unit::Call,
        Kind::Compute(opc) => compute_unit(opc),
        Kind::Gather { .. } => Unit::Gather,
    }
}

// TRLC-LINKS: REQ-TC-781
/// The unit of a compute op.
fn compute_unit(opc: &Opc) -> Unit {
    match opc {
        Opc::FMul | Opc::IMul => Unit::Mul,
        Opc::Swap | Opc::Copy => Unit::Move,
        Opc::Sel { .. } => Unit::Sel,
        _ => Unit::Alu,
    }
}

// TRLC-LINKS: REQ-TC-781
/// Whether an op is a fixed-point compute (an integer operand: the 2146x stalls it right
/// after a float multiply, PGR 4-118).
pub fn fixed_operand(k: &Kind) -> bool {
    matches!(
        k,
        Kind::Compute(
            Opc::FloatBy
                | Opc::IAdd
                | Opc::ISub
                | Opc::IAnd
                | Opc::IMul
                | Opc::IMin
                | Opc::IMax
                | Opc::Sel { float: false, .. }
        )
    )
}

// TRLC-LINKS: REQ-TC-819, REQ-TC-850
/// The op of a gather (sources: the index) or a scatter (the index, the value).
fn indexed_op(s: &Stmt) -> Op {
    match *s {
        Stmt::Gather {
            dst,
            obj,
            idx,
            span,
        } => op(
            Kind::Gather {
                obj,
                span,
                store: false,
            },
            vec![idx],
            vec![dst],
        ),
        Stmt::Scatter {
            src,
            obj,
            idx,
            span,
        } => op(
            Kind::Gather {
                obj,
                span,
                store: true,
            },
            vec![idx, src],
            vec![],
        ),
        _ => unreachable!("not a gather or scatter"),
    }
}

// TRLC-LINKS: REQ-TC-781
/// An op of kind `kind` reading `srcs` and defining `dsts`.
fn op(kind: Kind, srcs: Vec<usize>, dsts: Vec<usize>) -> Op {
    Op { kind, srcs, dsts }
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-819
fn op_of(s: &Stmt) -> Op {
    match s {
        &Stmt::Load { dst, obj, bcast } => op(
            Kind::Load {
                obj,
                bcast,
                via: false,
            },
            vec![],
            vec![dst],
        ),
        Stmt::Gather { .. } | Stmt::Scatter { .. } => indexed_op(s),
        &Stmt::Store {
            src,
            obj,
            swap,
            junk_y,
            keep_x,
            lane,
        } => {
            let kind = Kind::Store {
                obj,
                swap,
                junk_y,
                keep_x,
                lane,
            };
            op(kind, vec![src], vec![])
        }
        Stmt::Op { opc, dsts, srcs } => op(Kind::Compute(*opc), srcs.clone(), dsts.clone()),
        Stmt::Guard { on, keep, .. } => {
            let srcs = std::iter::once(*on).chain(keep.iter().copied()).collect();
            op(Kind::Guard, srcs, vec![])
        }
    }
}

// TRLC-LINKS: REQ-TC-781
/// Lower a checked description.
pub fn lower(d: &Desc, m: &Model) -> Graph {
    let mut ops: Vec<Op> = d.stmts.iter().map(op_of).collect();
    broadcast_via(d, &mut ops);
    let mut prod = vec![None; d.vals.len()];
    let mut uses = vec![Vec::new(); d.vals.len()];
    for (k, o) in ops.iter().enumerate() {
        o.dsts.iter().for_each(|v| prod[*v] = Some(k));
        for (p, v) in o.srcs.iter().enumerate() {
            uses[*v].push((k, p));
        }
    }
    let mut g = Graph {
        ops,
        edges: Vec::new(),
        prod,
        uses,
    };
    data_edges(&mut g, m);
    memory_edges(&mut g, d);
    guard_edges(d, &mut g);
    g
}

// TRLC-LINKS: REQ-TC-842, REQ-TC-932
/// Broadcast loads of regions the description fixes on one bus share that bus's one
/// broadcast index register (I1 on DM, I9 on PM): the region with the most broadcast loads
/// keeps it (the first on a tie), the others' broadcast loads go through a scratch DAG
/// register ([`Kind::Load`] `via`). A region on either bus that is no table takes one bus
/// for all its accesses, which the schedule chooses: it is a contender on both buses, so a
/// fixed region whose bus it may take keeps the register only with more broadcast loads.
fn broadcast_via(d: &Desc, ops: &mut [Op]) {
    use crate::desc::Bus;
    let region = |k: &Kind| match *k {
        Kind::Load {
            obj, bcast: true, ..
        } => Some(d.objs[obj].region),
        _ => None,
    };
    let mut n = vec![0usize; d.regions.len()];
    ops.iter()
        .filter_map(|o| region(&o.kind))
        .for_each(|r| n[r] += 1);
    let either = |r: usize| d.regions[r].bus == Bus::Any && d.regions[r].kind != RegionKind::Table;
    let keeps: Vec<usize> = [Bus::Dm, Bus::Pm]
        .into_iter()
        .filter_map(|bus| {
            (0..n.len())
                .filter(|&r| n[r] > 0 && (d.regions[r].bus == bus || either(r)))
                .max_by_key(|&r| (n[r], usize::MAX - r))
        })
        .collect();
    let fixed = |r: usize| matches!(d.regions[r].bus, Bus::Dm | Bus::Pm);
    let moved = |r: usize| fixed(r) && !keeps.contains(&r);
    for o in ops
        .iter_mut()
        .filter(|o| region(&o.kind).is_some_and(moved))
    {
        if let Kind::Load { via, .. } = &mut o.kind {
            *via = true;
        }
    }
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-783
/// Instructions from a producer of `p` kind to a consumer of `c` kind.
pub fn data_lat(m: &Model, p: &Kind, c: &Kind) -> i32 {
    let fresh = matches!(unit(p), Unit::Mul | Unit::Alu | Unit::Sel);
    let lat = match unit(c) {
        Unit::Call if fresh => m
            .clear_dist(Hazard::CondBranchAfterCompute)
            .max(m.result_lat()),
        _ if fresh => m.result_lat(),
        _ => m.load_lat(),
    };
    lat + gather_lead(m, c)
}

// TRLC-LINKS: REQ-TC-819
/// Instructions between a gather's index transfer and its load (0 for other ops): the
/// modify register is clear to address with.
pub fn gather_lead(m: &Model, k: &Kind) -> i32 {
    match k {
        Kind::Gather { .. } => m.clear_dist(Hazard::DagLoadToAddr),
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-781
fn data_edges(g: &mut Graph, m: &Model) {
    let edges: Vec<Edge> = g
        .ops
        .iter()
        .enumerate()
        .flat_map(|(k, o)| o.srcs.iter().enumerate().map(move |(n, v)| (k, o, (n, *v))))
        .filter_map(|(k, o, (n, v))| {
            let p = g.prod[v]?;
            Some(Edge {
                from: p,
                to: k,
                lat: data_lat(m, &g.ops[p].kind, &o.kind) + read_early(&o.kind, n),
                dist: 0,
                data: true,
            })
        })
        .collect();
    g.edges.extend(edges);
}

// TRLC-LINKS: REQ-TC-788
/// Instructions before its op's time an op reads operand `n`: a select's compare operands
/// one (the compare is the instruction before the conditional copy), a lane store's value
/// one (its transfer to the scratch DAG register is the instruction before the store).
pub fn read_early(k: &Kind, n: usize) -> i32 {
    let sel = matches!(k, Kind::Compute(Opc::Sel { .. })) && n < 2;
    i32::from(sel || matches!(k, Kind::Store { lane: Some(_), .. }))
}

/// Word addressing of an access for dependence purposes: (region, words touched as offsets
/// relative to the iteration, per-iteration shift, ring length).
struct Words {
    region: usize,
    words: Vec<i64>,
    shift: i64,
    ring: Option<i64>,
}

// TRLC-LINKS: REQ-TC-781
/// The words an access touches. Objects of tables and records are disjoint word pairs; the
/// engine's layout keeps them apart, so they get distinct synthetic offsets.
fn words(d: &Desc, k: &Kind) -> Option<Words> {
    let (obj, mut n) = access_words(d, k)?;
    let o = &d.objs[obj];
    let mut base = o.at.map_or(4 * obj as i64, i64::from);
    let (shift, ring) = match d.regions[o.region].kind {
        RegionKind::Ring { len, .. } if matches!(k, Kind::Gather { .. }) => {
            // from the ring's base, not its moving place: any word of the ring
            (base, n) = (0, i64::from(len));
            (0, Some(i64::from(len)))
        }
        RegionKind::Stream { step, .. } => (i64::from(step), None),
        RegionKind::Ring { len, step } => (i64::from(step), Some(i64::from(len))),
        _ => (0, None),
    };
    Some(Words {
        region: o.region,
        words: (base..base + n).collect(),
        shift,
        ring,
    })
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-819
/// The object of an access and the words it touches from the object's (a pair in two
/// lanes unless broadcast; a gather's span).
fn access_words(d: &Desc, k: &Kind) -> Option<(usize, i64)> {
    let pair = if d.lanes == 1 { 1 } else { 2 };
    match k {
        Kind::Load {
            obj, bcast: true, ..
        } => Some((*obj, 1)),
        Kind::Load { obj, .. } | Kind::Store { obj, .. } => Some((*obj, pair)),
        Kind::Gather { obj, span, .. } => Some((*obj, i64::from(*span))),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-781
/// Whether access `b`, `dist` iterations after access `a`, touches a word `a` touches.
fn overlap(a: &Words, b: &Words, dist: i64) -> bool {
    if a.region != b.region {
        return false;
    }
    let norm = |w: i64| a.ring.map_or(w, |l| w.rem_euclid(l));
    a.words.iter().any(|x| {
        b.words
            .iter()
            .any(|y| norm(*x) == norm(*y + dist * b.shift))
    })
}

// TRLC-LINKS: REQ-TC-781
fn memory_edges(g: &mut Graph, d: &Desc) {
    let acc: Vec<(usize, Words, bool)> = g
        .ops
        .iter()
        .enumerate()
        .filter_map(|(k, o)| Some((k, words(d, &o.kind)?, writes(&o.kind))))
        .collect();
    for (i, (a, wa, sa)) in acc.iter().enumerate() {
        let stores = acc[i + 1..].iter().filter(|(_, _, sb)| *sa || *sb);
        for (b, wb, _) in stores {
            g.edges.extend(pair_edges((*a, wa), (*b, wb)));
        }
    }
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-850
/// Whether an access writes memory (a store or a scatter).
pub fn writes(k: &Kind) -> bool {
    matches!(k, Kind::Store { .. } | Kind::Gather { store: true, .. })
}

// TRLC-LINKS: REQ-TC-781
/// The order edges between access `a` and the later access `b` (program order): `b` after
/// `a` in the same iteration, `a` after `b` of one or two iterations before.
fn pair_edges<'w>(
    (a, wa): (usize, &'w Words),
    (b, wb): (usize, &'w Words),
) -> impl Iterator<Item = Edge> + 'w {
    (0..=2u32).filter_map(move |dist| {
        let ((from, wf), (to, wt)) = if dist == 0 {
            ((a, wa), (b, wb))
        } else {
            ((b, wb), (a, wa))
        };
        overlap(wf, wt, i64::from(dist)).then(|| Edge::order(from, to, dist))
    })
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-820
/// The guard call is a memory barrier: every access before it (program order) comes
/// first, every access after it and every access of the next iteration comes later, and
/// every store of the iteration before comes first (distance 1). An exit guard precedes
/// every store of its iteration in program order (`check`), so none of them is done when
/// it fires.
fn guard_edges(d: &Desc, g: &mut Graph) {
    let Some(gk) = g.ops.iter().position(|o| o.kind == Kind::Guard) else {
        return;
    };
    if let Some(r) = d.residual() {
        let edges = residual_edges(d, g, (gk, &r));
        g.edges.extend(edges);
        return;
    }
    let writes = match &d.stmts[gk] {
        Stmt::Guard { writes, .. } => writes.clone(),
        _ => None,
    };
    let edges: Vec<Edge> = g
        .ops
        .iter()
        .enumerate()
        .flat_map(|(k, o)| barrier(d, (k, &o.kind), (gk, writes.as_deref())))
        .collect();
    g.edges.extend(edges);
}

// TRLC-LINKS: REQ-TC-858, REQ-TC-939
/// The order edges of residual guard call `gk` (routine `r`, docs/design/ksyn.md 3.7): every
/// access of the routine's objects comes first (distance 0, `check` puts them before it in
/// program order); an access of an iteration one or two on waits for the call only when it
/// touches a word the call's iteration accessed through those objects (their words alias
/// other objects of a stream or ring across iterations) and the routine may write that word
/// or the access stores to it. No other access is ordered against the call.
fn residual_edges(d: &Desc, g: &Graph, (gk, r): (usize, &crate::desc::Residual)) -> Vec<Edge> {
    let acc: Vec<(usize, usize, Words, bool)> = g
        .ops
        .iter()
        .enumerate()
        .filter_map(|(k, o)| {
            let (obj, _) = access_words(d, &o.kind)?;
            Some((k, obj, words(d, &o.kind)?, writes(&o.kind)))
        })
        .filter(|a| !d.scratch(a.1))
        .collect();
    let foot: Vec<&(usize, usize, Words, bool)> = acc.iter().filter(|a| r.touches(a.1)).collect();
    let mut e: Vec<Edge> = foot.iter().map(|a| Edge::order(a.0, gk, 0)).collect();
    e.extend(late_flags(
        g,
        gk,
        &foot.iter().map(|a| a.0).collect::<Vec<_>>(),
    ));
    for (k, _, wk, store) in &acc {
        let dists = (1..=2u32).filter(|&dist| {
            foot.iter().any(|(_, o, wa, _)| {
                (*store || r.writes.contains(o)) && overlap(wa, wk, i64::from(dist))
            })
        });
        e.extend(dists.map(|dist| Edge::order(gk, *k, dist)));
    }
    if d.track() != crate::desc::Track::None {
        // Leaving the loop on fire requires every store of iteration n before the guard
        // and no store of iteration n + 1 before it (REQ-TC-939).
        e.extend(tracked_store_edges(gk, &acc));
    }
    e
}

// TRLC-LINKS: REQ-TC-939
/// Order edges bracketing every store of `acc` around tracked guard `gk` (distance 0
/// before, distance 1 after).
fn tracked_store_edges(gk: usize, acc: &[(usize, usize, Words, bool)]) -> Vec<Edge> {
    acc.iter()
        .filter(|a| a.3)
        .flat_map(|&(k, _, _, _)| [Edge::order(k, gk, 0), Edge::order(gk, k, 1)])
        .collect()
}

// TRLC-LINKS: REQ-TC-858
/// The flag op of residual call `gk`, when the call is its only reader, follows the
/// accesses `after` (distance 0): the ALU stays quiet from it to the call, so computed early
/// it would hold every later ALU op of the iteration back.
fn late_flags(g: &Graph, gk: usize, after: &[usize]) -> Vec<Edge> {
    let on = g.ops[gk].srcs[0];
    let Some(p) = g.prod[on] else {
        return Vec::new();
    };
    let only_call = g.uses[on].iter().all(|&(k, _)| k == gk);
    let flags_only = g.ops[p].dsts.len() == 1;
    if !(only_call && flags_only) {
        return Vec::new();
    }
    after.iter().map(|&k| Edge::order(k, p, 0)).collect()
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-820, REQ-TC-939
/// The order edges between access `k` and the guard `gk` (the routine stores to `writes`,
/// `None`: anything): the guard after the accesses before it, the accesses after it later;
/// the next iteration's accesses before it wait for the call when the routine may store to
/// their object; the stores after it of the iteration before come first.
fn barrier(
    d: &Desc,
    (k, kind): (usize, &Kind),
    (gk, writes): (usize, Option<&[usize]>),
) -> Vec<Edge> {
    let (obj, store) = match *kind {
        Kind::Load { obj, .. } => (obj, false),
        Kind::Store { obj, .. } => (obj, true),
        _ => return Vec::new(),
    };
    if d.scratch(obj) {
        // no routine reads or writes scratch words (check_scratch)
        return Vec::new();
    }
    let later = writes.is_none_or(|w| w.contains(&obj)) || (store && d.exits_on_fire());
    if k < gk {
        let mut e = vec![Edge::order(k, gk, 0)];
        e.extend(later.then(|| Edge::order(gk, k, 1)));
        return e;
    }
    let mut e = vec![Edge::order(gk, k, 0)];
    // the routine sees every store of the iteration before
    e.extend(store.then(|| Edge::order(k, gk, 1)));
    e
}

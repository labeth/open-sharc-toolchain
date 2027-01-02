// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Register, flag and memory dependence graph construction for hardware loop bodies and
//! straight-line runs (docs/architecture.md, PGR 3-34).

use super::alias::{addr_keys, norm, Assume, Indep};
use super::emit::PlanCx;
use super::{
    flag_read, flags, flags_written, pxweb, reads_flags, ring, stall_lat, FLAG_ALL, MAX_STAGES,
};
use crate::bundle;
use crate::mir::{Addr, MFunc, Reg, MI};
use sharc_isa::machine::Dep;
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(super) enum Key {
    R(Reg),
    /// One group of ASTAT condition flags (`FLAG_ALU`, `FLAG_MUL`, `FLAG_SHF`).
    Flags(u8),
    /// One value in a half of PX (half, web) of a pipelined body ([`super::pxweb`]).
    Px(u8, u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Res {
    /// Needs a whole instruction.
    Excl,
    /// May share an instruction (subject to [`bundle::shape_ok`]).
    Part,
}

pub(super) struct Op {
    pub(super) mi: MI,
    pub(super) defs: Vec<Key>,
    pub(super) uses: Vec<Key>,
    /// Some(is_store) for memory accesses.
    pub(super) mem: Option<bool>,
    pub(super) res: Res,
    /// `DM(o, b)` access whose base `b` is stepped only by the `MODIFY(b, c)` at this
    /// operation index: (index, c). The two may be scheduled in either order; the offset
    /// is adjusted at emission (`rebased`).
    pub(super) rebase: Option<(usize, i32)>,
}

/// A dependence: `to` of iteration j + `dist` may start no earlier than `lat` instructions
/// after `from` of iteration j.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct Edge {
    pub(super) from: usize,
    pub(super) to: usize,
    pub(super) lat: i32,
    pub(super) dist: i32,
}

// TRLC-LINKS: REQ-TC-146
/// Base register of a `DM(o, b)` load or store.
pub(super) fn base_of(mi: &MI) -> Option<Reg> {
    match mi {
        MI::Ld(_, _, Addr::Off(b, _)) | MI::St(_, _, Addr::Off(b, _)) => Some(*b),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1522
/// The dependence keys of register `r`: itself, or for the combined PX its two halves (a
/// transfer of PX reads or writes both, PGR 2-10), so that whole and halves depend on each
/// other.
fn reg_keys(r: Reg) -> Vec<Key> {
    use crate::mir::Sys;
    match r {
        Reg::Sys(Sys::Px) => vec![Key::R(Reg::Sys(Sys::Px1)), Key::R(Reg::Sys(Sys::Px2))],
        r => vec![Key::R(r)],
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-423
/// The scheduling view of `mi`: its register keys, and with `flags` (the loop reads flags;
/// the groups whose write is dead, [`flags::dead_writes`]) its live flag writes and its flag
/// read.
fn new_op(mf: &MFunc, mi: &MI, flags: Option<&[u8]>) -> Op {
    let (d, u) = mi.defs_uses();
    let mut defs: Vec<Key> = d.into_iter().flat_map(reg_keys).collect();
    let mut uses: Vec<Key> = u.into_iter().flat_map(reg_keys).collect();
    if let Some(dead) = flags {
        let live = flags_written(mi).iter().filter(|g| !dead.contains(g));
        defs.extend(live.map(|g| Key::Flags(*g)));
        uses.extend(flag_read(mi).map(Key::Flags));
    }
    let mem = match mi {
        MI::Ld(..) | MI::LdC(..) => Some(false),
        MI::St(..) | MI::StC(..) => Some(true),
        _ => None,
    };
    let part = bundle::packable_comp(mi) || bundle::move_kind(mf, mi).is_some();
    Op {
        mi: mi.clone(),
        defs,
        uses,
        mem,
        res: if part { Res::Part } else { Res::Excl },
        rebase: None,
    }
}

// TRLC-LINKS: REQ-TC-146, REQ-TC-540
/// The latency of the register dependence of `ops[to]` on `ops[from]`, if any: a true
/// dependence waits out the stall (at least 1), an output one 1, an anti one 0. A rebased
/// access and its base's MODIFY have none on the base (the offset absorbs the order). Asks
/// the operations' register lists in place (no copies: [`build`] asks it for every pair).
pub(super) fn reg_lat(mf: &MFunc, ops: &[Op], (from, to): (usize, usize)) -> Option<i32> {
    let (x, y) = (&ops[from], &ops[to]);
    let skip: Option<Key> = match (x.rebase, y.rebase) {
        (Some((m, _)), _) if m == to => base_of(&x.mi).map(Key::R),
        (_, Some((m, _))) if m == from => base_of(&y.mi).map(Key::R),
        _ => None,
    };
    let kept = |k: &&Key| Some(**k) != skip;
    let m = crate::target::machine();
    let mut xd = x.defs.iter().filter(kept);
    let lat = if xd.clone().any(|r| y.uses.contains(r)) {
        Some(stall_lat(mf, &x.mi, &y.mi).max(m.latency(Dep::True)))
    } else {
        xd.any(|r| y.defs.contains(r))
            .then(|| m.latency(Dep::Output))
    };
    let anti = x.uses.iter().filter(kept).any(|r| y.defs.contains(r));
    match (lat, anti) {
        (Some(l), _) => Some(l.max(0)),
        (None, true) => Some(m.latency(Dep::Anti)),
        (None, false) => None,
    }
}

// TRLC-LINKS: REQ-TC-146, REQ-TC-540
/// The operation pairs (a, b), a <= b, in order, where one of the two defines a register the
/// other refers to (each operation with a definition paired with itself too): the only pairs
/// [`reg_lat`] can find a dependence in.
fn reg_pairs(ops: &[Op]) -> Vec<(usize, usize)> {
    let mut by_key: BTreeMap<Key, (Vec<usize>, Vec<usize>)> = BTreeMap::new();
    for (k, op) in ops.iter().enumerate() {
        op.defs
            .iter()
            .for_each(|r| by_key.entry(*r).or_default().0.push(k));
        op.defs
            .iter()
            .chain(&op.uses)
            .for_each(|r| by_key.entry(*r).or_default().1.push(k));
    }
    let mut pairs: Vec<(usize, usize)> = by_key
        .values()
        .flat_map(|(defs, refs)| {
            defs.iter()
                .flat_map(move |d| refs.iter().map(move |r| (*d.min(r), *d.max(r))))
        })
        .collect();
    pairs.sort_unstable();
    pairs.dedup();
    pairs
}

// TRLC-LINKS: REQ-TC-146, REQ-TC-423
/// The scheduling view of the operations of `body` ([`new_op`]; their flag keys when an
/// operation reads flags) with the rebased accesses ([`rebase_users`]), the dead flag writes
/// and whether flags are read: the operations [`build`] relates.
pub(super) fn ops_of(mf: &MFunc, body: &[MI]) -> (Vec<Op>, flags::Dead, bool) {
    let flags = body.iter().any(reads_flags);
    let dead = flags::dead_writes(body);
    let mut ops: Vec<Op> = body
        .iter()
        .zip(&dead)
        .map(|(mi, dead)| new_op(mf, mi, flags.then_some(dead.as_slice())))
        .collect();
    for (m, op) in body.iter().enumerate() {
        let MI::Modify(b, b2, c) = op else { continue };
        if b != b2 || !b.is_virtual() || mf.is_circ(*b) {
            continue;
        }
        for k in rebase_users(body, m, *b).unwrap_or_default() {
            ops[k].rebase = Some((m, *c));
        }
    }
    (ops, dead, flags)
}

// TRLC-LINKS: REQ-TC-146
/// Whether `mi` uses `b` solely as the base register of `DM(o, b)` without writing `b`.
fn is_base_only_access(mi: &MI, b: Reg, defs: &[Reg]) -> bool {
    match mi {
        MI::Ld(r, _, Addr::Off(x, _)) | MI::St(r, _, Addr::Off(x, _)) => {
            *x == b && *r != b && !defs.contains(&b)
        }
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-146
/// The accesses `DM(o, b)` of `body` when base `b` is stepped only by the MODIFY at `m` and
/// otherwise only used as such a base (`None`: some other reference).
fn rebase_users(body: &[MI], m: usize, b: Reg) -> Option<Vec<usize>> {
    let mut users = Vec::new();
    for (k, mi) in body.iter().enumerate() {
        if k == m {
            continue;
        }
        let (d, u) = mi.defs_uses();
        if !d.contains(&b) && !u.contains(&b) {
            continue;
        }
        if !is_base_only_access(mi, b, &d) {
            return None;
        }
        users.push(k);
    }
    Some(users)
}

// TRLC-LINKS: REQ-TC-146, REQ-TC-540
/// Pushes a register dependence edge `(from -> to, dist)` when [`reg_lat`] finds one.
fn push_reg_edge(
    mf: &MFunc,
    (ops, edges): (&[Op], &mut Vec<Edge>),
    (from, to, dist): (usize, usize, i32),
) {
    if let Some(lat) = reg_lat(mf, ops, (from, to)) {
        edges.push(Edge {
            from,
            to,
            lat,
            dist,
        });
    }
}

// TRLC-LINKS: REQ-TC-146, REQ-TC-540
/// Adds intra- and inter-iteration register dependence edges for `ops`.
fn add_reg_edges(mf: &MFunc, (ops, straight): (&[Op], bool), edges: &mut Vec<Edge>) {
    for (a, b) in reg_pairs(ops) {
        if a != b {
            push_reg_edge(mf, (ops, edges), (a, b, 0));
        }
        if straight {
            continue;
        }
        let (from, to) = if a == b { (a, a) } else { (b, a) };
        push_reg_edge(mf, (ops, edges), (from, to, 1));
    }
}

/// Address and alias context for memory dependence edge construction in [`build`].
struct MemDeps<'a> {
    body: &'a [MI],
    keys: Vec<Option<(Reg, i64, i64)>>,
    rings: ring::Rings,
    assume: &'a Assume,
    width: i64,
    straight: bool,
}

impl<'a> MemDeps<'a> {
    // TRLC-LINKS: REQ-TC-146
    /// Whether access `x` of iteration `j` may alias access `y` of iteration `j + d`.
    fn conflict(&self, (x, y): (usize, usize), d: i64) -> bool {
        match (self.keys[x], self.keys[y]) {
            (Some((bx, ox, sx)), Some((by, oy, _))) if bx == by => {
                (ox - oy - d * sx).abs() < self.width
            }
            (Some((bx, ..)), Some((by, ..))) => self.diff_base_conflict((bx, by), d),
            (kx, ky) => self.ring_conflict((x, kx), (y, ky)),
        }
    }

    // TRLC-LINKS: REQ-TC-146
    /// Whether two keyed accesses with distinct bases may conflict at distance `d`.
    fn diff_base_conflict(&self, (bx, by): (Reg, Reg), d: i64) -> bool {
        match self.assume.get(&norm(bx, by)) {
            Some(Indep::Window) => d == 0,
            Some(Indep::Full) => false,
            None => true,
        }
    }

    // TRLC-LINKS: REQ-TC-234
    /// Whether a pair where at least one side lacks a linear key may conflict (false only when
    /// a ring and another base are proven fully apart).
    fn ring_conflict(
        &self,
        (x, kx): (usize, Option<(Reg, i64, i64)>),
        (y, ky): (usize, Option<(Reg, i64, i64)>),
    ) -> bool {
        let bx = kx
            .map(|k| k.0)
            .or_else(|| ring::base(&self.body[x], &self.rings));
        let by = ky
            .map(|k| k.0)
            .or_else(|| ring::base(&self.body[y], &self.rings));
        let apart =
            |(a, b): (Reg, Reg)| a != b && self.assume.get(&norm(a, b)) == Some(&Indep::Full);
        !bx.zip(by).is_some_and(apart)
    }

    // TRLC-LINKS: REQ-TC-146
    /// Pushes the smallest-distance memory conflict edge `(from -> to)` starting at `first`.
    fn push_edge(&self, edges: &mut Vec<Edge>, (from, to, first): (usize, usize, i64)) {
        let last = if self.straight {
            0
        } else {
            MAX_STAGES as i64 + 1
        };
        if let Some(d) = (first..=last.max(first)).find(|d| self.conflict((from, to), *d)) {
            edges.push(Edge {
                from,
                to,
                lat: crate::target::machine().latency(Dep::Memory),
                dist: d as i32,
            });
        }
    }

    // TRLC-LINKS: REQ-TC-146
    /// Adds memory dependence edges for every store-involving pair of accesses in `ops`.
    fn add_edges(&self, ops: &[Op], edges: &mut Vec<Edge>) {
        let n = ops.len();
        let has_store =
            |a: usize, b: usize| matches!((ops[a].mem, ops[b].mem), (Some(x), Some(y)) if x || y);
        let mem_pairs = (0..n).flat_map(|a| (a..n).map(move |b| (a, b)));
        for (a, b) in mem_pairs.filter(|&(a, b)| has_store(a, b)) {
            if a != b {
                self.push_edge(edges, (a, b, 0));
            }
            if self.straight {
                continue;
            }
            let (from, to) = if a == b { (a, a) } else { (b, a) };
            self.push_edge(edges, (from, to, 1));
        }
    }
}

// TRLC-LINKS: REQ-TC-146, REQ-TC-423, REQ-TC-623
/// `width`: words each access moves (2 in a SIMD region, where a data access also moves the
/// word at address + 1 for PEy, PGR table 6-4). Returns `(ops, edges, flag_res)`. For
/// modulo scheduling (`!cx.straight`), dead flag writers use modulo span reservation
/// (`FlagRes`) instead of rigid inter-iteration `gap_edges`, unlocking multi-stage
/// pipelining across conditional computes.
pub(super) fn build(
    mf: &MFunc,
    body: &[MI],
    (assume, cx): (&Assume, &PlanCx),
) -> (Vec<Op>, Vec<Edge>, flags::FlagRes) {
    let (mut ops, dead, has_flags) = ops_of(mf, body);
    let mut edges = if has_flags && cx.straight {
        flags::gap_edges(body, &dead)
    } else {
        Vec::new()
    };
    let mut fres = if has_flags && !cx.straight {
        flags::flag_res(body, &dead)
    } else {
        flags::FlagRes::default()
    };
    if cx.px_webs {
        reserve_px(mf, body, (&mut ops, &mut fres));
    }
    add_reg_edges(mf, (&ops, cx.straight), &mut edges);
    let mem = MemDeps {
        body,
        keys: addr_keys(mf, body, &cx.ms),
        rings: ring::rings(mf, (cx.span.0, body), &cx.ms),
        assume,
        width: super::alias::mem_width(body, cx),
        straight: cx.straight,
    };
    mem.add_edges(&ops, &mut edges);
    (ops, edges, fres)
}

// TRLC-LINKS: REQ-TC-1562
/// PX as a resource of the loop body `body` ([`pxweb`]): the keys of PX1 and PX2 in `ops`
/// become those of the webs, so that only a web's own writer and readers depend on each
/// other, and `fres` gains the webs' reservations. Nothing changes for a body without webs.
fn reserve_px(mf: &MFunc, body: &[MI], (ops, fres): (&mut [Op], &mut flags::FlagRes)) {
    let Some(webs) = pxweb::webs(mf, body) else {
        return;
    };
    let px = |k: &Key| matches!(k, Key::R(r) if bundle::is_px(*r));
    for (op, (d, u)) in ops.iter_mut().zip(webs.keys) {
        op.defs.retain(|k| !px(k));
        op.uses.retain(|k| !px(k));
        op.defs.extend(d);
        op.uses.extend(u);
    }
    fres.spans.extend(webs.spans);
    fres.dead.resize(body.len(), Vec::new());
    for (dead, w) in fres.dead.iter_mut().zip(webs.writes) {
        dead.extend(w);
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-095
/// Dependences of straight-line `ops` in program order (iteration distance 0 of [`build`]):
/// (from, to, latency). A rebased access and its base's MODIFY keep their order (their
/// offsets are only adjusted when a loop schedule is emitted). The flags may be live after
/// the run (a conditional branch right after it tests the compare that ends it), so the last
/// writer of each flag group stays the last one. `simd`: `ops` run in a SIMD region, where an
/// access also moves the next word.
pub(crate) fn straight_deps(mf: &MFunc, (ops, simd): (&[MI], bool)) -> Vec<(usize, usize, i32)> {
    let cx = PlanCx {
        width: if simd { 2 } else { 1 },
        ..PlanCx::scalar()
    };
    let (built, edges, _) = build(mf, ops, (&Assume::new(), &cx));
    let mut v: Vec<_> = edges
        .iter()
        .filter(|e| e.dist == 0)
        .map(|e| (e.from, e.to, e.lat))
        .collect();
    let pairs = built.iter().enumerate();
    v.extend(pairs.filter_map(|(k, o)| o.rebase.map(|(m, _)| (m.min(k), m.max(k), 1))));
    v.extend(live_out_flag_deps(ops));
    v
}

// TRLC-LINKS: REQ-TC-1564
/// The operations, dependences and reservations of the straight-line run `run`, for
/// [`super::pxrun`]: the dependences of [`straight_deps`], with `webs` without an order
/// between the moves of different 40-bit values (PX as a resource, [`pxweb`]).
pub(super) fn run_graph(
    mf: &MFunc,
    run: &[MI],
    webs: bool,
) -> (Vec<Op>, Vec<Edge>, flags::FlagRes) {
    let cx = PlanCx {
        px_webs: webs,
        ..PlanCx::scalar()
    };
    let (ops, edges, fres) = build(mf, run, (&Assume::new(), &cx));
    let mut edges: Vec<Edge> = edges.into_iter().filter(|e| e.dist == 0).collect();
    let edge = |(from, to, lat)| Edge {
        from,
        to,
        lat,
        dist: 0,
    };
    let rebased = ops.iter().enumerate();
    let order = rebased.filter_map(|(k, o)| o.rebase.map(|(m, _)| (m.min(k), m.max(k), 1)));
    edges.extend(order.map(edge));
    edges.extend(live_out_flag_deps(run).into_iter().map(edge));
    (ops, edges, fres)
}

// TRLC-LINKS: REQ-TC-052
/// (writer, last writer, 0) for every earlier writer of each flag group the last writer of
/// that group in `ops` writes: nothing that changes the flags moves after it.
pub(super) fn live_out_flag_deps(ops: &[MI]) -> Vec<(usize, usize, i32)> {
    let mut v = Vec::new();
    for g in FLAG_ALL {
        let writers: Vec<usize> = (0..ops.len())
            .filter(|&k| flags_written(&ops[k]).contains(&g))
            .collect();
        if let Some((&last, rest)) = writers.split_last() {
            v.extend(rest.iter().map(|&k| (k, last, 0)));
        }
    }
    v
}

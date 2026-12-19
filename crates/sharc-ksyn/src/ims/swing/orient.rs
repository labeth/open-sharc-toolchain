// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Dynamic multifunction pairing and balanced commutative orientation under `KSYN_SWING`
//! (REQ-TC-912): checks global MF role consistency across packed pairs, computes an optimal
//! shared-value `Mul`/`Alu` partition (`optMF`), and deterministically balances packed
//! commutative operands across `R0-3`/`R4-7` and `R8-11`/`R12-15` for `Rows::orient`.

use std::collections::BTreeSet;

use super::color_fix::{self, ColorStatus};
use super::eval::{self, EvalReport};
use crate::colorsat::Core;
use crate::ims::{early, Ims};
use crate::ir::Unit;
use crate::model::ROLES;
use crate::mrt::Mrt;
use crate::prep::{commutes, Ctx};
use crate::rows::{Params, Rows};
use sharc_isa::machine::Hazard;

/// Maximum shared `Mul`/`Alu` values enumerated exhaustively for `optMF`.
const EXACT_SHARED_MAX: usize = 16;
/// Local polarity-flip polishing passes over free bipartite components.
const POLISH_PASSES: usize = 4;
/// Deterministic passes of SAT-core-guided free-component flips (REQ-TC-918).
const SAT_FLIP_PASSES: usize = 2;

/// Mutable state passed through bipartite flood-fill coloring.
type FloodState<'a> = ((&'a mut [Option<u8>], &'a mut [bool]), &'a mut Vec<usize>);

/// Mutable MF-op partition buffers `(muls, alus)` and operand usage flags `(used_m, used_a)`.
type MfCollect<'a> = (
    (&'a mut Vec<usize>, &'a mut Vec<usize>),
    (&'a mut [bool], &'a mut [bool]),
);

/// Bipartite opposite-role graph `(fixed_group, half_of, adjacency)` over coalesced units.
type BipartiteGraph = (Vec<Option<usize>>, Vec<Option<usize>>, Vec<Vec<usize>>);
/// Mutable slices into a [`BipartiteGraph`].
type BipartiteMut<'a> = (
    &'a mut [Option<usize>],
    &'a mut [Option<usize>],
    &'a mut [Vec<usize>],
);
/// Read-only slices into a [`BipartiteGraph`].
type BipartiteRef<'a> = (&'a [Option<usize>], &'a [Option<usize>], &'a [Vec<usize>]);

/// A free bipartite component of value units within one half (`0`: Mul, `1`: Alu).
struct Comp {
    half: usize,
    side: [Vec<usize>; 2],
}

/// Complete balanced orientation state reusable for SAT-guided free-component flips (REQ-TC-918).
struct OrientState {
    ops: Vec<usize>,
    units: Vec<usize>,
    unit_rows: Vec<Vec<usize>>,
    free: Vec<Comp>,
    assign: Vec<Option<usize>>,
    grp: [Vec<usize>; 4],
    pol: Vec<usize>,
    caps: [usize; 4],
}

/// Result of testing one free-component polarity flip against exact list colouring (REQ-TC-918).
#[derive(Clone, Copy, PartialEq, Eq)]
enum FlipOutcome {
    Solved,
    Improved,
    Reject,
}

// TRLC-LINKS: REQ-TC-912
/// Canonical register-unit index per value, unifying each `Select` result with its else
/// operand just as `crate::color` coalesces them.
fn val_units(cx: &Ctx) -> Vec<usize> {
    let mut parent: Vec<usize> = (0..cx.g.prod.len()).collect();
    for o in (0..cx.g.ops.len()).filter(|&o| cx.unit(o) == Unit::Sel) {
        union_select(cx, o, &mut parent);
    }
    (0..parent.len())
        .map(|v| find_root(&mut parent, v))
        .collect()
}

// TRLC-LINKS: REQ-TC-912
/// Union the destination and else-operand of `Select` op `o` in `parent`.
fn union_select(cx: &Ctx, o: usize, parent: &mut [usize]) {
    let (Some(&dst), Some(&els)) = (cx.g.ops[o].dsts.first(), cx.g.ops[o].srcs.get(3)) else {
        return;
    };
    let (rd, re) = (find_root(parent, dst), find_root(parent, els));
    parent[rd] = re;
}

// TRLC-LINKS: REQ-TC-912
/// Path-compressing root lookup for union-find table `parent`.
fn find_root(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

// TRLC-LINKS: REQ-TC-912
/// Initial register mask per unit: `!cx.pinned`, narrowed to `1 << reg` for pinned values.
fn base_masks(cx: &Ctx, units: &[usize]) -> Vec<u16> {
    let mut mask = vec![!cx.pinned; units.len()];
    let mut pinned = vec![false; units.len()];
    for pin in &cx.d.pins {
        let Some(&u) = units.get(pin.val) else {
            continue;
        };
        let bit = 1u16 << pin.reg;
        mask[u] = if pinned[u] { mask[u] & bit } else { bit };
        pinned[u] = true;
    }
    mask
}

// TRLC-LINKS: REQ-TC-912
/// Precompute cached `(val_units, base_mask, apart_unit)` tables for `Rows::new` under swing.
pub(crate) fn init_tables(cx: &Ctx, p: &Params) -> (Vec<usize>, Vec<u16>, Vec<bool>) {
    let units = val_units(cx);
    let mask = base_masks(cx, &units);
    let apart = apart_units(&units, &p.apart);
    (units, mask, apart)
}

// TRLC-LINKS: REQ-TC-912
/// Per-unit boolean mask marking every `Select`-coalesced unit containing a value in `apart`.
fn apart_units(units: &[usize], apart: &BTreeSet<usize>) -> Vec<bool> {
    let mut flags = vec![false; units.len()];
    for &v in apart {
        if let Some(&u) = units.get(v) {
            flags[u] = true;
        }
    }
    flags
}

/// Compact forward-star undirected graph (avoids per-vertex heap allocations in hot checks).
#[derive(Default)]
struct FlatGraph {
    head: Vec<usize>,
    to: Vec<usize>,
    next: Vec<usize>,
}

impl FlatGraph {
    // TRLC-LINKS: REQ-TC-912
    /// Empty the graph, over `nv` vertices (its buffers kept).
    fn reset(&mut self, nv: usize) {
        self.head.clear();
        self.head.resize(nv, usize::MAX);
        self.to.clear();
        self.next.clear();
    }

    // TRLC-LINKS: REQ-TC-912
    /// Insert undirected edge `(u, v)`.
    fn add_edge(&mut self, u: usize, v: usize) {
        let e0 = self.to.len();
        self.to.push(v);
        self.next.push(self.head[u]);
        self.head[u] = e0;
        let e1 = self.to.len();
        self.to.push(u);
        self.next.push(self.head[v]);
        self.head[v] = e1;
    }
}

// TRLC-LINKS: REQ-TC-912
/// All ops currently in packed `(mul, alu)` instructions of `mrt`, plus optional `extra`.
fn packed_ops(mrt: &Mrt, extra: Option<(usize, usize)>) -> Vec<usize> {
    let mut ops = Vec::with_capacity(mrt.ii as usize);
    for s in mrt.rows() {
        if let (Some(m), Some(a)) = (s.mul, s.alu) {
            ops.push(m);
            ops.push(a);
        }
    }
    if let Some((m, a)) = extra {
        ops.push(m);
        ops.push(a);
    }
    ops
}

// TRLC-LINKS: REQ-TC-912
/// Whether packed op `o` has two commutative multifunction operands.
fn is_comm_pair(cx: &Ctx, o: usize) -> bool {
    let two = cx.roles[o].as_ref().is_some_and(|r| r.len() == 2);
    two && commutes(&cx.g.ops[o].kind)
}

// TRLC-LINKS: REQ-TC-912
/// Apply fixed (non-commutative or unary) role masks and coarse half-masks for commutative
/// ops; returns `None` on an empty register mask, else the commutative ops to resolve.
fn apply_fixed(
    cx: &Ctx,
    ops: &[usize],
    (units, mask): (&[usize], &mut [u16]),
    comm: &mut Vec<usize>,
) -> Option<()> {
    for &o in ops {
        let roles = cx.roles[o].as_ref()?;
        if is_comm_pair(cx, o) {
            let half = cx.m.group(roles[0]) | cx.m.group(roles[1]);
            narrow_half(cx, (o, half), (units, mask))?;
            comm.push(o);
        } else {
            narrow_op(cx, o, (units, mask))?;
        }
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-912
/// Intersect both operands of op `o` with the 8-register `half` mask; `None` if either empties.
fn narrow_half(
    cx: &Ctx,
    (o, half): (usize, u16),
    (units, mask): (&[usize], &mut [u16]),
) -> Option<()> {
    for &v in &cx.g.ops[o].srcs {
        let u = units[v];
        mask[u] &= half;
        if mask[u] == 0 {
            return None;
        }
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-912
/// Intersect operands of non-commutative/unary op `o` with its fixed roles; `None` if empty.
fn narrow_op(cx: &Ctx, o: usize, (units, mask): (&[usize], &mut [u16])) -> Option<()> {
    let roles = cx.roles[o].as_ref()?;
    let srcs = &cx.g.ops[o].srcs;
    for (k, role) in roles.iter().enumerate() {
        let u = units[srcs[k]];
        mask[u] &= cx.m.group(*role);
        if mask[u] == 0 {
            return None;
        }
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-912
/// Record a commutative-op unit's pre-color (if narrowed to one group) and add it to `touched`.
fn seed_unit_color(
    u: usize,
    (m, g0, g1): (u16, u16, u16),
    (color, touched): (&mut [Option<u8>], &mut Vec<usize>),
) -> Option<()> {
    let (c0, c1) = (m & g0 != 0, m & g1 != 0);
    if !c0 && !c1 {
        return None;
    }
    if color[u].is_none() {
        color[u] = match (c0, c1) {
            (true, false) => Some(0),
            (false, true) => Some(1),
            _ => None,
        };
    }
    touched.push(u);
    Some(())
}

// TRLC-LINKS: REQ-TC-912
/// Build the flat opposite-role graph and pre-colors for commutative packed ops `comm`.
fn fill_comm_graph(
    cx: &Ctx,
    comm: &[usize],
    (units, mask): (&[usize], &[u16]),
    (fg, color, touched): (&mut FlatGraph, &mut [Option<u8>], &mut Vec<usize>),
) -> Option<()> {
    for &o in comm {
        let srcs = &cx.g.ops[o].srcs;
        let (u0, u1) = (units[srcs[0]], units[srcs[1]]);
        if u0 == u1 {
            return None;
        }
        fg.add_edge(u0, u1);
        let roles = cx.roles[o].as_ref()?;
        let (g0, g1) = (cx.m.group(roles[0]), cx.m.group(roles[1]));
        seed_unit_color(u0, (mask[u0], g0, g1), (color, touched))?;
        seed_unit_color(u1, (mask[u1], g0, g1), (color, touched))?;
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-912
/// Flood-fill 2-coloring from `start` (already colored); returns `false` on any conflict.
fn flood_color(fg: &FlatGraph, ((color, vis), stack): FloodState<'_>, start: usize) -> bool {
    stack.clear();
    stack.push(start);
    vis[start] = true;
    while let Some(u) = stack.pop() {
        let want = 1 - color[u].unwrap_or(0);
        if !flood_neighbors(fg, (u, want), ((color, vis), stack)) {
            return false;
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-912
/// Traverse all incident edges of `u` in `fg`, enforcing opposite color `want`.
fn flood_neighbors(
    fg: &FlatGraph,
    (u, want): (usize, u8),
    ((color, vis), stack): FloodState<'_>,
) -> bool {
    let mut e = fg.head[u];
    while e != usize::MAX {
        if !visit_neighbor((fg.to[e], want), (color, vis), stack) {
            return false;
        }
        e = fg.next[e];
    }
    true
}

// TRLC-LINKS: REQ-TC-912
/// Check or assign color `want` on neighbor `w` and schedule expansion if unvisited.
fn visit_neighbor(
    (w, want): (usize, u8),
    (color, vis): (&mut [Option<u8>], &mut [bool]),
    stack: &mut Vec<usize>,
) -> bool {
    match color[w] {
        None => color[w] = Some(want),
        Some(c) if c != want => return false,
        Some(_) => {}
    }
    if !vis[w] {
        vis[w] = true;
        stack.push(w);
    }
    true
}

// TRLC-LINKS: REQ-TC-912
/// Flood-fill every unvisited vertex in `touched` (`seed_free = false`: pre-colored vertices
/// only; `true`: remaining free vertices seeded with color `0`).
fn flood_pass(
    (fg, touched): (&FlatGraph, &[usize]),
    ((color, vis), stack): FloodState<'_>,
    seed_free: bool,
) -> bool {
    for &u in touched {
        if vis[u] || (!seed_free && color[u].is_none()) {
            continue;
        }
        color[u] = color[u].or(Some(0));
        if !flood_color(fg, ((color, vis), stack), u) {
            return false;
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-912
/// Check whether one MF half's set of packed `ops` is globally role-consistent under `r`.
pub(super) fn half_ops_consistent(r: &Rows, ops: &[usize]) -> bool {
    crate::effort::tick(ops.len() as u64);
    let mut b = HALF_SCRATCH.with(|s| s.take());
    b.mask.clear();
    b.mask.extend_from_slice(&r.base_mask);
    b.comm.clear();
    let ok = apply_fixed(r.cx, ops, (&r.val_units, &mut b.mask), &mut b.comm).is_some()
        && comm_two_colorable_in(r.cx, &mut b, &r.val_units);
    HALF_SCRATCH.with(|s| s.set(b));
    ok
}

// TRLC-LINKS: REQ-TC-912
/// Exact O(V + E) 2-coloring check for one half's commutative ops `b.comm` respecting the
/// pre-colours of `b.mask`, in the buffers of `b`.
fn comm_two_colorable_in(cx: &Ctx, b: &mut HalfScratch, units: &[usize]) -> bool {
    let nv = units.len();
    b.graph.reset(nv);
    b.color.clear();
    b.color.resize(nv, None);
    b.touched.clear();
    let built = fill_comm_graph(
        cx,
        &b.comm,
        (units, &b.mask),
        (&mut b.graph, &mut b.color, &mut b.touched),
    );
    if built.is_none() {
        return false;
    }
    b.vis.clear();
    b.vis.resize(nv, false);
    let (fg, touched) = (&b.graph, &b.touched[..]);
    let (color, vis, stack) = (&mut b.color, &mut b.vis, &mut b.stack);
    flood_pass((fg, touched), ((color, vis), stack), false)
        && flood_pass((fg, touched), ((color, vis), stack), true)
}

// TRLC-LINKS: REQ-TC-912
/// Check consistency of one MF half (`0`: Mul, `1`: Alu) with `extra` added to `r.mrt`.
fn half_consistent(r: &Rows, half: usize, extra: usize) -> bool {
    let pick = |m: usize, a: usize| if half == 0 { m } else { a };
    HALF_OPS.with(|ops| {
        let mut ops = ops.take();
        ops.clear();
        for s in r.mrt.rows() {
            if let (Some(m), Some(a)) = (s.mul, s.alu) {
                ops.push(pick(m, a));
            }
        }
        ops.push(extra);
        let ok = half_ops_consistent(r, &ops);
        HALF_OPS.with(|o| o.replace(ops));
        ok
    })
}

thread_local! {
    /// [`half_consistent`]'s list of a half's packed ops, kept between calls (no allocation in
    /// the placement's hottest check).
    static HALF_OPS: std::cell::Cell<Vec<usize>> = const { std::cell::Cell::new(Vec::new()) };
    /// [`half_ops_consistent`]'s buffers, kept between calls.
    static HALF_SCRATCH: std::cell::Cell<HalfScratch> = std::cell::Cell::new(HalfScratch::default());
}

/// The buffers of one [`half_ops_consistent`] check: the units' register masks, the
/// commutative ops, the opposite-role graph, the colours and the visited units.
#[derive(Default)]
struct HalfScratch {
    mask: Vec<u16>,
    comm: Vec<usize>,
    graph: FlatGraph,
    color: Vec<Option<u8>>,
    touched: Vec<usize>,
    vis: Vec<bool>,
    stack: Vec<usize>,
}

// TRLC-LINKS: REQ-TC-912
/// Whether `m` and `a` both have MF roles, with pairwise distinct operands none in `apart`.
fn distinct_and_allowed(r: &Rows, (m, a): (usize, usize)) -> bool {
    if r.cx.roles[m].is_none() || r.cx.roles[a].is_none() {
        return false;
    }
    let mut vals = [0usize; 4];
    for (n, &v) in r.cx.g.ops[m]
        .srcs
        .iter()
        .chain(&r.cx.g.ops[a].srcs)
        .enumerate()
    {
        if r.apart_unit[r.val_units[v]] || vals[..n].contains(&v) {
            return false;
        }
        vals[n] = v;
    }
    true
}

// TRLC-LINKS: REQ-TC-912
/// Whether ops `a` and `b` share any `Select`-coalesced value unit among their operands.
pub(super) fn ops_share_unit(r: &Rows, a: usize, b: usize) -> bool {
    let (sa, sb) = (&r.cx.g.ops[a].srcs, &r.cx.g.ops[b].srcs);
    sa.iter()
        .any(|&va| sb.iter().any(|&vb| r.val_units[va] == r.val_units[vb]))
}

// TRLC-LINKS: REQ-TC-912, REQ-TC-973
/// Whether commutative binary op `o` alone fits `base_mask` with distinct units.
fn comm_fits_tables(
    cx: &Ctx,
    (o, roles): (usize, &[crate::model::Role]),
    (units, base_mask): (&[usize], &[u16]),
) -> bool {
    let srcs = &cx.g.ops[o].srcs;
    let (u0, u1) = (units[srcs[0]], units[srcs[1]]);
    if u0 == u1 {
        return false;
    }
    let (m0, m1) = (base_mask[u0], base_mask[u1]);
    let (g0, g1) = (cx.m.group(roles[0]), cx.m.group(roles[1]));
    let ok0 = (m0 & g0 != 0) && (m1 & g1 != 0);
    let ok1 = (m0 & g1 != 0) && (m1 & g0 != 0);
    ok0 || ok1
}

// TRLC-LINKS: REQ-TC-912, REQ-TC-973
/// Whether op `o` alone fits `(units, base_mask)` with distinct operand units (respecting pins).
pub(super) fn op_fits_base_tables(
    cx: &Ctx,
    o: usize,
    (units, base_mask): (&[usize], &[u16]),
) -> bool {
    let Some(roles) = cx.roles[o].as_ref() else {
        return false;
    };
    if is_comm_pair(cx, o) {
        return comm_fits_tables(cx, (o, roles), (units, base_mask));
    }
    let srcs = &cx.g.ops[o].srcs;
    if srcs.len() == 2 && units[srcs[0]] == units[srcs[1]] {
        return false;
    }
    roles
        .iter()
        .enumerate()
        .all(|(k, role)| base_mask[units[srcs[k]]] & cx.m.group(*role) != 0)
}

// TRLC-LINKS: REQ-TC-912
/// Whether op `o` alone fits `r.base_mask` (respecting pins and `Select`-coalesced units).
fn op_fits_base(r: &Rows, o: usize) -> bool {
    op_fits_base_tables(r.cx, o, (&r.val_units, &r.base_mask))
}

// TRLC-LINKS: REQ-TC-912
/// Whether `(m, a)` respects `r.opt_pref` when a hard `optMF` partition is active.
fn opt_pref_ok(r: &Rows, (m, a): (usize, usize)) -> bool {
    r.opt_pref.is_empty() || (fits_pref(r.cx, m, &r.opt_pref) && fits_pref(r.cx, a, &r.opt_pref))
}

// TRLC-LINKS: REQ-TC-912
/// Self-consistency of candidate pair `(m, a)` alone: hard `optMF` partition (when active),
/// roles, distinct/un-apart operands, `base_mask`, and no cross-half unit between `m` and `a`.
pub(super) fn pair_self_ok(r: &Rows, (m, a): (usize, usize)) -> bool {
    if !opt_pref_ok(r, (m, a)) || !distinct_and_allowed(r, (m, a)) {
        return false;
    }
    op_fits_base(r, m) && op_fits_base(r, a) && !ops_share_unit(r, m, a)
}

// TRLC-LINKS: REQ-TC-912
/// Scan packed pairs in `r.mrt` with zero heap allocations: `None` on any cross-half unit
/// conflict with `(m, a)`, else `Some((m_shared_in_mul, a_shared_in_alu))`.
fn scan_mrt_sharing(r: &Rows, (m, a): (usize, usize)) -> Option<(bool, bool)> {
    let (mut m_sh, mut a_sh) = (false, false);
    for s in r.mrt.rows() {
        let (Some(pm), Some(pa)) = (s.mul, s.alu) else {
            continue;
        };
        if ops_share_unit(r, m, pa) || ops_share_unit(r, a, pm) {
            return None;
        }
        m_sh |= ops_share_unit(r, m, pm);
        a_sh |= ops_share_unit(r, a, pa);
    }
    Some((m_sh, a_sh))
}

// TRLC-LINKS: REQ-TC-912
/// Dynamic packed-pair check under `KSYN_SWING`: fast zero-allocation check against `base_mask`
/// and `r.mrt`, running flat O(V + E) 2-coloring only on halves with shared operand units.
pub(crate) fn pair_ok_dynamic(r: &Rows, (m, a): (usize, usize)) -> bool {
    if !pair_self_ok(r, (m, a)) {
        return false;
    }
    let Some((m_sh, a_sh)) = scan_mrt_sharing(r, (m, a)) else {
        return false;
    };
    if m_sh && !half_consistent(r, 0, m) {
        return false;
    }
    !a_sh || half_consistent(r, 1, a)
}

/// The packed-pair checks ([`pair_ok_dynamic`]) of one generation of a table
/// ([`crate::mrt::Mrt::generation`]): per pair, the answer and the effort it took.
#[derive(Clone, Debug)]
pub(crate) struct PairMemo {
    generation: u64,
    kept: std::collections::HashMap<(usize, usize), (bool, u64), PairHashing>,
}

impl Default for PairMemo {
    // TRLC-LINKS: REQ-TC-1277
    /// No checks kept (of no generation).
    fn default() -> Self {
        PairMemo {
            generation: u64::MAX,
            kept: Default::default(),
        }
    }
}

/// The hashing of [`PairMemo`]'s pairs: a multiply-rotate of the two op numbers (no keys
/// from outside, so no need for a keyed hash).
type PairHashing = std::hash::BuildHasherDefault<PairHash>;

/// [`PairHashing`]'s hasher.
#[derive(Default)]
pub(crate) struct PairHash(u64);

impl std::hash::Hasher for PairHash {
    // TRLC-LINKS: REQ-TC-1277
    fn finish(&self) -> u64 {
        self.0
    }
    // TRLC-LINKS: REQ-TC-1277
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&b| self.write_u64(u64::from(b)));
    }
    // TRLC-LINKS: REQ-TC-1277
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
    // TRLC-LINKS: REQ-TC-1277
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
}

// TRLC-LINKS: REQ-TC-912, REQ-TC-1277
/// [`pair_ok_dynamic`], kept for the table's generation: a pair checked again before the
/// table changes gets the same answer and counts the same effort (REQ-TC-1062), without the
/// check.
pub(crate) fn pair_ok_kept(r: &Rows, (m, a): (usize, usize)) -> bool {
    let generation = r.mrt.generation();
    {
        let mut memo = r.pair_memo.borrow_mut();
        if memo.generation != generation {
            memo.generation = generation;
            memo.kept.clear();
        } else if let Some(&(ok, effort)) = memo.kept.get(&(m, a)) {
            crate::effort::tick(effort);
            return ok;
        }
    }
    let begin = crate::effort::now();
    let ok = pair_ok_dynamic(r, (m, a));
    let effort = crate::effort::now().wrapping_sub(begin);
    r.pair_memo.borrow_mut().kept.insert((m, a), (ok, effort));
    ok
}

// TRLC-LINKS: REQ-TC-912
/// Whether op `o` admits an orientation consistent with coarse/fine register mask table `pref`.
pub(crate) fn fits_pref(cx: &Ctx, o: usize, pref: &[u16]) -> bool {
    let Some(roles) = cx.roles[o].as_ref() else {
        return false;
    };
    let srcs = &cx.g.ops[o].srcs;
    let fits = |sw: bool| {
        roles.iter().enumerate().all(|(k, role)| {
            let v = srcs[if sw && roles.len() == 2 { 1 - k } else { k }];
            pref[v] == 0 || pref[v] & cx.m.group(*role) != 0
        })
    };
    fits(false) || (is_comm_pair(cx, o) && fits(true))
}

// TRLC-LINKS: REQ-TC-912
/// Optimal shared-value `Mul`/`Alu` half partition (`optMF`): assigns each value read by
/// both MF multiplies and MF ALU ops to `R0-7` or `R8-15` to maximize `min(pack_M, pack_A)`
/// (simultaneously maximizing slack on both halves) and break ties by total `pack_M + pack_A`.
pub(crate) fn opt_mul_alu_pref(cx: &Ctx, apart: &BTreeSet<usize>) -> Vec<u16> {
    let (muls, alus, used_m, used_a) = mf_op_sets(cx, apart);
    let shared: Vec<usize> = (0..cx.g.prod.len())
        .filter(|&v| used_m[v] && used_a[v])
        .collect();
    let chosen = pick_shared_mask(cx, (&muls, &alus), (&shared, usize::MAX));
    build_half_pref(cx, (&used_m, &used_a), (&shared, chosen))
}

// TRLC-LINKS: REQ-TC-912
/// II-aware slack partition: keeps at least `need` packed pairs feasible while maximizing
/// total packable ops (`pm + pa`), reducing unpackable ALU ops at IIs above the `optMF` floor.
pub(crate) fn slack_mul_alu_pref(cx: &Ctx, ii: i32, apart: &BTreeSet<usize>) -> Vec<u16> {
    let (muls, alus, used_m, used_a) = mf_op_sets(cx, apart);
    let target = needed_pairs(cx, ii, (muls.len(), alus.len()));
    let shared: Vec<usize> = (0..cx.g.prod.len())
        .filter(|&v| used_m[v] && used_a[v])
        .collect();
    let chosen = pick_shared_mask(cx, (&muls, &alus), (&shared, target));
    build_half_pref(cx, (&used_m, &used_a), (&shared, chosen))
}

// TRLC-LINKS: REQ-TC-912, REQ-TC-1011
/// Signed packing pair slack (`max_packable_pairs - raw_needed_pairs`) under optimal `optMF`
/// (negative when `ii` cannot pack without splitting shared `(Mul, Alu)` values).
pub(crate) fn true_pack_slack(cx: &Ctx, ii: i32, apart: &BTreeSet<usize>) -> i32 {
    let pref = opt_mul_alu_pref(cx, apart);
    let (pm, pa) = count_pref_ops(cx, &pref);
    pm.min(pa) as i32 - raw_needed_pairs(cx, ii) as i32
}

// TRLC-LINKS: REQ-TC-912, REQ-TC-1011
/// Count `(packable_muls, packable_alus)` fitting `pref`.
fn count_pref_ops(cx: &Ctx, pref: &[u16]) -> (usize, usize) {
    let (mut pm, mut pa) = (0usize, 0usize);
    for o in 0..cx.g.ops.len() {
        if !fits_pref(cx, o, pref) {
            continue;
        }
        pm += usize::from(cx.unit(o) == Unit::Mul);
        pa += usize::from(cx.unit(o) == Unit::Alu);
    }
    (pm, pa)
}

// TRLC-LINKS: REQ-TC-912, REQ-TC-1011
/// Unclamped packed `(Mul, Alu)` pairs needed to fit all compute/select/guard/tf rows into `ii`.
pub(crate) fn raw_needed_pairs(cx: &Ctx, ii: i32) -> usize {
    let mut rows = 0usize;
    let call_extra = usize::from(cx.m.clear_dist(Hazard::CondBranchAfterCompute) > 1);
    for o in 0..cx.g.ops.len() {
        rows += match cx.unit(o) {
            Unit::Mul | Unit::Alu => 1,
            Unit::Sel => 2,
            Unit::Call => 1 + call_extra,
            _ if cx.tf_lane(o) => 1,
            _ => 0,
        };
    }
    rows.saturating_sub(ii.max(0) as usize)
}

// TRLC-LINKS: REQ-TC-912
/// Compute packing pair slack (`max_packable_pairs - needed_pairs`) at `ii` under `pref`.
pub(super) fn pack_slack(cx: &Ctx, ii: i32, pref: &[u16]) -> i32 {
    let (pm, pa) = count_pref_ops(cx, pref);
    let need = needed_pairs(cx, ii, (pm, pa));
    pm.min(pa) as i32 - need as i32
}

// TRLC-LINKS: REQ-TC-912
/// Minimum packed `(Mul, Alu)` pairs needed to fit all compute/select/guard rows into `ii`.
pub(super) fn needed_pairs(cx: &Ctx, ii: i32, (n_mul, n_alu): (usize, usize)) -> usize {
    let mut rows = 0usize;
    let call_extra = usize::from(cx.m.clear_dist(Hazard::CondBranchAfterCompute) > 1);
    for o in 0..cx.g.ops.len() {
        rows += match cx.unit(o) {
            Unit::Mul | Unit::Alu => 1,
            Unit::Sel => 2,
            Unit::Call => 1 + call_extra,
            _ => 0,
        };
    }
    rows.saturating_sub(ii.max(0) as usize)
        .min(n_mul.min(n_alu))
}

// TRLC-LINKS: REQ-TC-912
/// Collect packable MF multiply ops, MF ALU ops (excluding `apart` units), and usage flags.
fn mf_op_sets(cx: &Ctx, apart: &BTreeSet<usize>) -> (Vec<usize>, Vec<usize>, Vec<bool>, Vec<bool>) {
    let g = &cx.g;
    let units = val_units(cx);
    let blocked = apart_units(&units, apart);
    let (mut muls, mut alus) = (Vec::new(), Vec::new());
    let (mut used_m, mut used_a) = (vec![false; g.prod.len()], vec![false; g.prod.len()]);
    for o in 0..g.ops.len() {
        if cx.roles[o].is_none() || g.ops[o].srcs.iter().any(|&v| blocked[units[v]]) {
            continue;
        }
        record_mf_op(cx, o, ((&mut muls, &mut alus), (&mut used_m, &mut used_a)));
    }
    (muls, alus, used_m, used_a)
}

// TRLC-LINKS: REQ-TC-912
/// Classify one packable MF op `o` into Mul or Alu sets and mark its operand usage flags.
fn record_mf_op(cx: &Ctx, o: usize, ((muls, alus), (used_m, used_a)): MfCollect<'_>) {
    match cx.unit(o) {
        Unit::Mul => {
            muls.push(o);
            cx.g.ops[o].srcs.iter().for_each(|&v| used_m[v] = true);
        }
        Unit::Alu => {
            alus.push(o);
            cx.g.ops[o].srcs.iter().for_each(|&v| used_a[v] = true);
        }
        _ => {}
    }
}

// TRLC-LINKS: REQ-TC-912, REQ-TC-1011
/// Choose which shared values go to ALU (`bit = 1`) vs Mul (`bit = 0`) meeting `cap` pairs and
/// maximizing total packable ops `pm + pa`. Decomposes `shared` into op-connected components and
/// combines exact per-component Pareto tables via DP so kernels with `> 16` shared values stay
/// exact whenever each component has `<= 16` values.
fn pick_shared_mask(
    cx: &Ctx,
    (muls, alus): (&[usize], &[usize]),
    (shared, cap): (&[usize], usize),
) -> Vec<bool> {
    if shared.is_empty() {
        return Vec::new();
    }
    if shared.len() <= EXACT_SHARED_MAX {
        return exact_shared_mask(cx, (muls, alus), (shared, cap));
    }
    let comps = shared_components(cx, (muls, alus), shared);
    dp_combine_components(cx, (muls, alus), (&comps, shared, cap))
}

/// One Pareto-optimal choice for a shared-value connected component: `(lost_m, lost_a, to_alu)`.
type CompOption = (usize, usize, Vec<bool>);
/// Per-component DP backpointers `prev[ci][lost_m] = (prev_lost_m, option_index)`.
type DpBack = [Vec<Option<(usize, usize)>>];

// TRLC-LINKS: REQ-TC-1011
/// Partition indices `0..shared.len()` into connected components linked by common MF readers.
fn shared_components(
    cx: &Ctx,
    (muls, alus): (&[usize], &[usize]),
    shared: &[usize],
) -> Vec<Vec<usize>> {
    let mut parent: Vec<usize> = (0..shared.len()).collect();
    for &o in muls.iter().chain(alus) {
        let hits: Vec<usize> = shared
            .iter()
            .enumerate()
            .filter(|&(_, v)| cx.g.ops[o].srcs.contains(v))
            .map(|(i, _)| i)
            .collect();
        for w in hits.windows(2) {
            let (ra, rb) = (find_root(&mut parent, w[0]), find_root(&mut parent, w[1]));
            parent[rb] = ra;
        }
    }
    let mut groups: std::collections::BTreeMap<usize, Vec<usize>> = Default::default();
    for i in 0..shared.len() {
        groups.entry(find_root(&mut parent, i)).or_default().push(i);
    }
    groups.into_values().collect()
}

// TRLC-LINKS: REQ-TC-1011
/// Combine per-component Pareto `(lost_m, lost_a)` options by 1D DP to maximize
/// `(min(pm, pa).min(cap), pm + pa, min(pm, pa))` across all components.
fn dp_combine_components(
    cx: &Ctx,
    (muls, alus): (&[usize], &[usize]),
    (comps, shared, cap): (&[Vec<usize>], &[usize], usize),
) -> Vec<bool> {
    let opts: Vec<Vec<CompOption>> = comps
        .iter()
        .map(|c| comp_pareto_options(cx, (muls, alus), (shared, c)))
        .collect();
    let max_m = muls.len();
    let mut dp = vec![usize::MAX; max_m + 1];
    dp[0] = 0;
    let mut prev: Vec<Vec<Option<(usize, usize)>>> = Vec::with_capacity(opts.len());
    for c_opts in &opts {
        let (next, step) = dp_step_component(&dp, c_opts, max_m);
        dp = next;
        prev.push(step);
    }
    let best_lm = pick_best_dp_lm(&dp, (muls.len(), alus.len(), cap));
    reconstruct_dp_mask((shared.len(), comps, &opts), (&prev, best_lm))
}

// TRLC-LINKS: REQ-TC-1011
/// Advance 1D DP `dp[lost_m] = min_lost_a` across one component's Pareto options.
fn dp_step_component(
    dp: &[usize],
    c_opts: &[CompOption],
    max_m: usize,
) -> (Vec<usize>, Vec<Option<(usize, usize)>>) {
    let mut next = vec![usize::MAX; max_m + 1];
    let mut step = vec![None; max_m + 1];
    for (lm0, &la0) in dp.iter().enumerate().filter(|&(_, &la)| la != usize::MAX) {
        relax_comp_options((&mut next, &mut step), (lm0, la0), c_opts);
    }
    (next, step)
}

/// One DP row under construction: `next[lost_m] = min_lost_a` with backpointers `step`.
type DpStepRow<'r> = (&'r mut [usize], &'r mut [Option<(usize, usize)>]);

// TRLC-LINKS: REQ-TC-1011
/// Relax `next[lost_m]` (with backpointers `step`) from reachable state `(lm0, la0)` through
/// each of `c_opts`, in order; `next.len()` is `max_m + 1`.
fn relax_comp_options(
    (next, step): DpStepRow<'_>,
    (lm0, la0): (usize, usize),
    c_opts: &[CompOption],
) {
    for (oi, &(dlm, dla, _)) in c_opts.iter().enumerate() {
        let lm1 = lm0 + dlm;
        let la1 = la0 + dla;
        if lm1 < next.len() && la1 < next[lm1] {
            next[lm1] = la1;
            step[lm1] = Some((lm0, oi));
        }
    }
}

// TRLC-LINKS: REQ-TC-1011
/// Select optimal total `lost_m` from final DP table maximizing `(min(pm, pa).min(cap), pm + pa, min(pm, pa))`.
fn pick_best_dp_lm(dp: &[usize], (nm, na, cap): (usize, usize, usize)) -> usize {
    let mut best = ((0usize, 0usize, 0usize), 0usize);
    for (lm, &la) in dp.iter().enumerate() {
        if la == usize::MAX || la > na {
            continue;
        }
        let (pm, pa) = (nm - lm, na - la);
        let key = (pm.min(pa).min(cap), pm + pa, pm.min(pa));
        if key > best.0 {
            best = (key, lm);
        }
    }
    best.1
}

// TRLC-LINKS: REQ-TC-1011
/// Reconstruct full `shared.len()` assignment from DP backpointers ending at `best_lm`.
fn reconstruct_dp_mask(
    (n_shared, comps, opts): (usize, &[Vec<usize>], &[Vec<CompOption>]),
    (prev, mut cur_lm): (&DpBack, usize),
) -> Vec<bool> {
    let mut out = vec![false; n_shared];
    for ci in (0..comps.len()).rev() {
        let Some((prev_lm, oi)) = prev[ci][cur_lm] else {
            break;
        };
        for (&si, &bit) in comps[ci].iter().zip(&opts[ci][oi].2) {
            out[si] = bit;
        }
        cur_lm = prev_lm;
    }
    out
}

// TRLC-LINKS: REQ-TC-1011
/// Compute Pareto-optimal `(lost_m, lost_a, to_alu)` options for one connected component `comp`.
fn comp_pareto_options(
    cx: &Ctx,
    (muls, alus): (&[usize], &[usize]),
    (shared, comp): (&[usize], &[usize]),
) -> Vec<CompOption> {
    let vals: Vec<usize> = comp.iter().map(|&i| shared[i]).collect();
    let cm: Vec<usize> = muls
        .iter()
        .copied()
        .filter(|&o| vals.iter().any(|v| cx.g.ops[o].srcs.contains(v)))
        .collect();
    let ca: Vec<usize> = alus
        .iter()
        .copied()
        .filter(|&o| vals.iter().any(|v| cx.g.ops[o].srcs.contains(v)))
        .collect();
    if vals.len() > EXACT_SHARED_MAX {
        return vec![greedy_comp_option(cx, (&cm, &ca), &vals)];
    }
    exact_comp_pareto(cx, (&cm, &ca), &vals)
}

// TRLC-LINKS: REQ-TC-1011
/// Exact Pareto table `(lost_m -> min lost_a, mask)` for a component with `<= 16` values.
fn exact_comp_pareto(cx: &Ctx, (cm, ca): (&[usize], &[usize]), vals: &[usize]) -> Vec<CompOption> {
    let mb: Vec<u32> = cm.iter().map(|&o| shared_bits(cx, o, vals)).collect();
    let ab: Vec<u32> = ca.iter().map(|&o| shared_bits(cx, o, vals)).collect();
    let mut best_la: Vec<Option<(usize, u32)>> = vec![None; cm.len() + 1];
    for mask in 0..(1u32 << vals.len()) {
        let lm = mb.iter().filter(|&&b| b & mask != 0).count();
        let la = ab.iter().filter(|&&b| b & !mask != 0).count();
        if best_la[lm].is_none_or(|(old, _)| la < old) {
            best_la[lm] = Some((la, mask));
        }
    }
    best_la
        .into_iter()
        .enumerate()
        .filter_map(|(lm, entry)| {
            let (la, mask) = entry?;
            let bits = (0..vals.len()).map(|i| (mask >> i) & 1 != 0).collect();
            Some((lm, la, bits))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-1011
/// Greedy fallback single option when one connected component alone exceeds `EXACT_SHARED_MAX`.
fn greedy_comp_option(cx: &Ctx, (cm, ca): (&[usize], &[usize]), vals: &[usize]) -> CompOption {
    let bits = greedy_shared_mask(cx, (cm, ca), vals);
    let lm = cm
        .iter()
        .filter(|&&o| {
            vals.iter()
                .zip(&bits)
                .any(|(v, &b)| b && cx.g.ops[o].srcs.contains(v))
        })
        .count();
    let la = ca
        .iter()
        .filter(|&&o| {
            vals.iter()
                .zip(&bits)
                .any(|(v, &b)| !b && cx.g.ops[o].srcs.contains(v))
        })
        .count();
    (lm, la, bits)
}

// TRLC-LINKS: REQ-TC-912
/// Exhaustive `2^k` optimal partition when `shared.len() <= 16`.
fn exact_shared_mask(
    cx: &Ctx,
    (muls, alus): (&[usize], &[usize]),
    (shared, cap): (&[usize], usize),
) -> Vec<bool> {
    let bits =
        |ops: &[usize]| -> Vec<u32> { ops.iter().map(|&o| shared_bits(cx, o, shared)).collect() };
    let (mb, ab) = (bits(muls), bits(alus));
    let mut best = ((0usize, 0usize, 0usize), 0u32);
    for mask in 0..(1u32 << shared.len()) {
        let pm = mb.iter().filter(|&&b| b & mask == 0).count();
        let pa = ab.iter().filter(|&&b| b & !mask == 0).count();
        let key = (pm.min(pa).min(cap), pm + pa, pm.min(pa));
        if key > best.0 {
            best = (key, mask);
        }
    }
    (0..shared.len()).map(|i| (best.1 >> i) & 1 != 0).collect()
}

// TRLC-LINKS: REQ-TC-912
/// Bitmask of entries in `shared` read by op `o`.
fn shared_bits(cx: &Ctx, o: usize, shared: &[usize]) -> u32 {
    let mut b = 0u32;
    for (i, &v) in shared.iter().enumerate() {
        if cx.g.ops[o].srcs.contains(&v) {
            b |= 1 << i;
        }
    }
    b
}

// TRLC-LINKS: REQ-TC-912
/// Deterministic greedy partition fallback when more than 16 values are shared.
fn greedy_shared_mask(cx: &Ctx, (muls, alus): (&[usize], &[usize]), shared: &[usize]) -> Vec<bool> {
    let prefer_mul = alus.len() >= muls.len();
    shared
        .iter()
        .map(|&v| {
            let mc = muls
                .iter()
                .filter(|&&o| cx.g.ops[o].srcs.contains(&v))
                .count();
            let ac = alus
                .iter()
                .filter(|&&o| cx.g.ops[o].srcs.contains(&v))
                .count();
            if prefer_mul {
                ac > mc + 1
            } else {
                ac >= mc
            }
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-912
/// Populate coarse 8-register half masks from the chosen shared-value assignment.
fn build_half_pref(
    cx: &Ctx,
    (used_m, used_a): (&[bool], &[bool]),
    (shared, to_alu): (&[usize], Vec<bool>),
) -> Vec<u16> {
    let mul_m = cx.m.group(ROLES[0]) | cx.m.group(ROLES[1]);
    let alu_m = cx.m.group(ROLES[2]) | cx.m.group(ROLES[3]);
    let mut pref = init_unshared_pref((used_m, used_a), (mul_m, alu_m));
    for (&v, alu) in shared.iter().zip(to_alu) {
        pref[v] = if alu { alu_m } else { mul_m };
    }
    pref
}

// TRLC-LINKS: REQ-TC-912
/// Initial coarse half masks for values read exclusively by MF multiplies or MF ALU ops.
fn init_unshared_pref(
    (used_m, used_a): (&[bool], &[bool]),
    (mul_m, alu_m): (u16, u16),
) -> Vec<u16> {
    used_m
        .iter()
        .zip(used_a)
        .map(|(&m, &a)| match (m, a) {
            (true, false) => mul_m,
            (false, true) => alu_m,
            _ => 0,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-912
/// Compute and store deterministic balanced MF orientations in `s.rows` (for `Rows::orient`
/// consumed by `crate::color`). Uses `s.loads` when populated, else simulates `p.gap` splits.
pub(crate) fn refresh_hints(s: &mut Ims) {
    let hints = compute_balanced(s);
    s.rows.set_orient_hints(hints);
}

// TRLC-LINKS: REQ-TC-912
/// Balanced orientations for all packed ops in `s`.
fn compute_balanced(s: &Ims) -> Vec<Option<bool>> {
    let st = build_orient_state(s);
    derive_hints(s.rows.cx, &st.ops, (&st.units, &st.assign))
}

// TRLC-LINKS: REQ-TC-918
/// When `s` fits register bounds yet exact list colouring fails from role narrowing
/// (`!core.pure_wrap`), deterministically flip free commutative MF components touching
/// `core.narrowed` (without introducing group overflow) until colourable; restores baseline
/// balanced hints if no flip achieves colourability.
pub(crate) fn refine_hints_sat(s: &mut Ims) -> bool {
    let base_hints = s.rows.orient_hints();
    let rep = eval::evaluate(s);
    if !eval::fits_color_bounds(rep.score) {
        return false;
    }
    let ColorStatus::Unsat(core) = color_fix::check_report(&rep, s.rows.p.cap()) else {
        return false;
    };
    if core.pure_wrap || core.narrowed.is_empty() {
        return false;
    }
    if search_sat_flips(s, &rep, &core) {
        return true;
    }
    s.rows.set_orient_hints(base_hints);
    false
}

// TRLC-LINKS: REQ-TC-918
/// Run bounded polarity-flip passes over free components touching `init_core.narrowed`.
fn search_sat_flips(s: &mut Ims, init_rep: &EvalReport, init_core: &Core) -> bool {
    let mut st = build_orient_state(s);
    if st.free.is_empty() {
        return false;
    }
    let mut rank = sat_core_rank(init_core);
    let mut hot = narrowed_val_units(s, init_rep, init_core);
    for _ in 0..SAT_FLIP_PASSES {
        match sat_flip_pass(s, &mut st, (&mut rank, &mut hot)) {
            FlipOutcome::Solved => return true,
            FlipOutcome::Improved => {}
            FlipOutcome::Reject => break,
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-918
/// One sweep over free components intersecting `hot`; returns on first `Solved` or after pass.
fn sat_flip_pass(
    s: &mut Ims,
    st: &mut OrientState,
    (rank, hot): (&mut (bool, usize, usize), &mut BTreeSet<usize>),
) -> FlipOutcome {
    let mut improved = false;
    for i in 0..st.free.len() {
        if !comp_touches(&st.free[i], hot) {
            continue;
        }
        match try_sat_flip_comp(s, st, (i, rank, hot)) {
            FlipOutcome::Solved => return FlipOutcome::Solved,
            FlipOutcome::Improved => improved = true,
            FlipOutcome::Reject => {}
        }
    }
    if improved {
        FlipOutcome::Improved
    } else {
        FlipOutcome::Reject
    }
}

// TRLC-LINKS: REQ-TC-918
/// Tentatively flip free component `i`, checking group bounds and exact SAT colourability.
fn try_sat_flip_comp(
    s: &mut Ims,
    st: &mut OrientState,
    (i, rank, hot): (usize, &mut (bool, usize, usize), &mut BTreeSet<usize>),
) -> FlipOutcome {
    let prev = st.pol[i];
    let next = prev ^ 1;
    adjust_comp(&mut st.grp, (&st.free[i], &st.unit_rows), (prev, false));
    adjust_comp(&mut st.grp, (&st.free[i], &st.unit_rows), (next, true));
    if half_cost(&st.grp, &st.caps, st.free[i].half).0 == 0 {
        st.pol[i] = next;
        apply_state_hints(s, st);
        let got = eval_sat_flip(s, (rank, hot));
        if got != FlipOutcome::Reject {
            return got;
        }
        st.pol[i] = prev;
    }
    adjust_comp(&mut st.grp, (&st.free[i], &st.unit_rows), (next, false));
    adjust_comp(&mut st.grp, (&st.free[i], &st.unit_rows), (prev, true));
    FlipOutcome::Reject
}

// TRLC-LINKS: REQ-TC-918
/// Evaluate `s` after a tentative free-component flip and update `(rank, hot)` on progress.
fn eval_sat_flip(
    s: &Ims,
    (rank, hot): (&mut (bool, usize, usize), &mut BTreeSet<usize>),
) -> FlipOutcome {
    let rep = eval::evaluate(s);
    if !eval::fits_color_bounds(rep.score) {
        return FlipOutcome::Reject;
    }
    match color_fix::check_report(&rep, s.rows.p.cap()) {
        ColorStatus::Colorable => FlipOutcome::Solved,
        ColorStatus::Unsat(nc) if sat_core_rank(&nc) < *rank => {
            *rank = sat_core_rank(&nc);
            *hot = narrowed_val_units(s, &rep, &nc);
            FlipOutcome::Improved
        }
        ColorStatus::Unsat(_) | ColorStatus::Unknown => FlipOutcome::Reject,
    }
}

// TRLC-LINKS: REQ-TC-918
/// Apply current `st.pol` into `st.assign` and install derived hints into `s.rows`.
fn apply_state_hints(s: &mut Ims, st: &mut OrientState) {
    apply_free_assign(&st.free, &st.pol, &mut st.assign);
    let hints = derive_hints(s.rows.cx, &st.ops, (&st.units, &st.assign));
    s.rows.set_orient_hints(hints);
}

// TRLC-LINKS: REQ-TC-918
/// Compact UNSAT-core rank used during free-component orientation refinement.
fn sat_core_rank(core: &Core) -> (bool, usize, usize) {
    (core.pure_wrap, core.narrowed.len(), core.units.len())
}

// TRLC-LINKS: REQ-TC-918
/// Canonical `val_units` IDs for every unit listed in `core.narrowed`.
fn narrowed_val_units(s: &Ims, rep: &EvalReport, core: &Core) -> BTreeSet<usize> {
    core.narrowed
        .iter()
        .map(|&idx| s.rows.val_units[rep.units[idx].val])
        .collect()
}

// TRLC-LINKS: REQ-TC-918
/// Whether either side of free component `c` contains a unit in `hot`.
fn comp_touches(c: &Comp, hot: &BTreeSet<usize>) -> bool {
    c.side[0].iter().chain(&c.side[1]).any(|u| hot.contains(u))
}

// TRLC-LINKS: REQ-TC-912, REQ-TC-918
/// Build balanced free/locked MF group assignment state for all packed ops in `s`.
fn build_orient_state(s: &Ims) -> OrientState {
    let cx = s.rows.cx;
    let ii = s.rows.ii as usize;
    let units = val_units(cx);
    let unit_rows = live_unit_rows(s, &units);
    let ops = packed_ops(&s.rows.mrt, None);
    let (fixed_g, half_of, adj) = build_bipartite(cx, &ops, &units);
    let (mut assign, mut free) = split_components((&fixed_g, &half_of, &adj));
    free.sort_by_key(|c| std::cmp::Reverse(comp_weight(c, &unit_rows)));
    let caps = group_caps(cx);
    let mut grp = seed_group_load(&assign, &unit_rows, ii);
    let mut pol = greedy_assign(&free, &unit_rows, (&mut grp, &caps));
    polish_polarity((&free, &unit_rows), (&mut grp, &mut pol), &caps);
    apply_free_assign(&free, &pol, &mut assign);
    OrientState {
        ops,
        units,
        unit_rows,
        free,
        assign,
        grp,
        pol,
        caps,
    }
}

// TRLC-LINKS: REQ-TC-912
/// Per-unit cyclic live rows used to balance free commutative MF components.
fn live_unit_rows(s: &Ims, units: &[usize]) -> Vec<Vec<usize>> {
    let mut by_u: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); units.len()];
    if s.loads.is_empty() {
        collect_simulated_lives(s, units, &mut by_u);
    } else {
        collect_actual_lives(s, units, &mut by_u);
    }
    by_u.into_iter()
        .map(|set| set.into_iter().collect())
        .collect()
}

// TRLC-LINKS: REQ-TC-912
/// Accumulate live intervals for all placed non-load producers into `by_u`.
fn collect_nonload_lives(r: &Rows, units: &[usize], by_u: &mut [BTreeSet<usize>]) {
    for (v, &u) in units.iter().enumerate().take(r.cx.g.prod.len()) {
        let Some((_, w)) = prod_write_time(r, v).filter(|&(p, _)| !r.is_load(p)) else {
            continue;
        };
        if let Some(&e) = sorted_read_times(r, v).last() {
            record_span((r.ii, u), (w, e), by_u);
        }
    }
}

// TRLC-LINKS: REQ-TC-912
/// Accumulate live intervals before `split_loads` using exact `eval::simulate_loads`.
fn collect_simulated_lives(s: &Ims, units: &[usize], by_u: &mut [BTreeSet<usize>]) {
    let r = &s.rows;
    collect_nonload_lives(r, units, by_u);
    for (l, t, _, uses) in eval::simulate_loads(s) {
        let v = r.cx.g.ops[l].dsts[0];
        let e = uses.iter().map(|&u| s.read_time(u)).max().unwrap_or(t);
        record_span((r.ii, units[v]), (t, e), by_u);
    }
}

// TRLC-LINKS: REQ-TC-912
/// Producer op index and write time of value `v`, if its producer node is placed.
fn prod_write_time(r: &Rows, v: usize) -> Option<(usize, i32)> {
    let p = r.cx.g.prod[v]?;
    let (pn, po) = r.node_of(p);
    Some((p, r.t[pn]? + po))
}

// TRLC-LINKS: REQ-TC-912
/// Accumulate live intervals from actual `s.loads` plus non-load producers.
fn collect_actual_lives(s: &Ims, units: &[usize], by_u: &mut [BTreeSet<usize>]) {
    let r = &s.rows;
    collect_nonload_lives(r, units, by_u);
    for l in &s.loads {
        let v = r.cx.g.ops[l.op].dsts[0];
        let e = l.uses.iter().map(|&u| s.read_time(u)).max().unwrap_or(l.t);
        record_span((r.ii, units[v]), (l.t, e), by_u);
    }
}

// TRLC-LINKS: REQ-TC-912
/// Sorted read times of value `v` in `r`.
fn sorted_read_times(r: &Rows, v: usize) -> Vec<i32> {
    let mut times: Vec<i32> = r.cx.g.uses[v]
        .iter()
        .filter_map(|&(u, pos)| {
            let (un, uo) = r.node_of(u);
            r.t[un].map(|tu| tu + uo - early(r, u, pos))
        })
        .collect();
    times.sort_unstable();
    times
}

// TRLC-LINKS: REQ-TC-912
/// Add cyclic rows `(w + 1)..=min(e, w + ii)` for unit `u` to `by_u`.
fn record_span((ii, u): (i32, usize), (w, e): (i32, i32), by_u: &mut [BTreeSet<usize>]) {
    if e <= w {
        return;
    }
    for tau in w + 1..=e.min(w + ii) {
        let q = tau.rem_euclid(ii) as usize;
        by_u[u].insert(q);
    }
}

// TRLC-LINKS: REQ-TC-912
/// Group register capacities `[R0-3, R4-7, R8-11, R12-15]` minus pinned registers.
fn group_caps(cx: &Ctx) -> [usize; 4] {
    ROLES.map(|r| (cx.m.group(r) & !cx.pinned).count_ones() as usize)
}

// TRLC-LINKS: REQ-TC-912
/// Build the bipartite opposite-role graph over `Select`-coalesced value units of `ops`.
fn build_bipartite(cx: &Ctx, ops: &[usize], units: &[usize]) -> BipartiteGraph {
    let nv = units.len();
    let (mut fixed_g, mut half_of, mut adj) =
        (vec![None; nv], vec![None; nv], vec![Vec::new(); nv]);
    let gmasks = ROLES.map(|r| cx.m.group(r));
    for pin in &cx.d.pins {
        if let Some(gi) = gmasks.iter().position(|&m| (m >> pin.reg) & 1 != 0) {
            fixed_g[units[pin.val]] = Some(gi);
        }
    }
    for &o in ops {
        add_op_bipartite(
            cx,
            (o, units, &gmasks),
            (&mut fixed_g, &mut half_of, &mut adj),
        );
    }
    (fixed_g, half_of, adj)
}

// TRLC-LINKS: REQ-TC-912
/// Record one packed op `o` in the bipartite opposite-role graph.
fn add_op_bipartite(
    cx: &Ctx,
    (o, units, gmasks): (usize, &[usize], &[u16; 4]),
    (fixed_g, half_of, adj): BipartiteMut<'_>,
) {
    let Some(roles) = cx.roles[o].as_ref() else {
        return;
    };
    let h = usize::from(cx.unit(o) != Unit::Mul);
    if is_comm_pair(cx, o) {
        add_comm_bipartite(cx, (o, h, units), (half_of, adj));
        return;
    }
    add_fixed_bipartite(cx, (o, h, roles, units, gmasks), (fixed_g, half_of));
}

// TRLC-LINKS: REQ-TC-912
/// Record one commutative packed op's opposite-role edge in `half_of` and `adj`.
fn add_comm_bipartite(
    cx: &Ctx,
    (o, h, units): (usize, usize, &[usize]),
    (half_of, adj): (&mut [Option<usize>], &mut [Vec<usize>]),
) {
    let srcs = &cx.g.ops[o].srcs;
    let (u0, u1) = (units[srcs[0]], units[srcs[1]]);
    (half_of[u0], half_of[u1]) = (Some(h), Some(h));
    if u0 != u1 {
        adj[u0].push(u1);
        adj[u1].push(u0);
    }
}

// TRLC-LINKS: REQ-TC-912
/// Record fixed role-group bindings for a non-commutative or unary packed op `o`.
fn add_fixed_bipartite(
    cx: &Ctx,
    (o, h, roles, units, gmasks): (usize, usize, &[crate::model::Role], &[usize], &[u16; 4]),
    (fixed_g, half_of): (&mut [Option<usize>], &mut [Option<usize>]),
) {
    let srcs = &cx.g.ops[o].srcs;
    for (k, role) in roles.iter().enumerate() {
        let u = units[srcs[k]];
        half_of[u] = Some(h);
        if let Some(gi) = gmasks.iter().position(|&m| m == cx.m.group(*role)) {
            fixed_g[u] = Some(gi);
        }
    }
}

// TRLC-LINKS: REQ-TC-912
/// Partition the bipartite graph into locked units (assigned directly) and free components.
fn split_components((fixed_g, half_of, adj): BipartiteRef<'_>) -> (Vec<Option<usize>>, Vec<Comp>) {
    let nv = half_of.len();
    let (mut vis, mut assign, mut free) = (vec![false; nv], vec![None; nv], Vec::new());
    for v in 0..nv {
        let Some(h) = half_of[v].filter(|_| !vis[v]) else {
            continue;
        };
        let (side, locked) = trace_component((v, h), (fixed_g, adj), &mut vis);
        if let Some(p0) = locked {
            assign_locked_side((h, p0), &side, &mut assign);
        } else {
            free.push(Comp { half: h, side });
        }
    }
    (assign, free)
}

// TRLC-LINKS: REQ-TC-912
/// Assign fixed polarity `p0` of a locked component in half `h` into `assign`.
fn assign_locked_side(
    (h, p0): (usize, usize),
    side: &[Vec<usize>; 2],
    assign: &mut [Option<usize>],
) {
    let (g0, g1) = if p0 == 0 {
        (2 * h, 2 * h + 1)
    } else {
        (2 * h + 1, 2 * h)
    };
    side[0].iter().for_each(|&u| assign[u] = Some(g0));
    side[1].iter().for_each(|&u| assign[u] = Some(g1));
}

// TRLC-LINKS: REQ-TC-912
/// DFS-2-color one connected component starting at `start` in `half`; returns its two sides
/// and `Some(p0)` if any fixed node locks side 0 to polarity `p0`.
fn trace_component(
    (start, half): (usize, usize),
    (fixed_g, adj): (&[Option<usize>], &[Vec<usize>]),
    vis: &mut [bool],
) -> ([Vec<usize>; 2], Option<usize>) {
    let (g0, mut side, mut locked) = (2 * half, [Vec::new(), Vec::new()], None);
    let mut stack = vec![(start, 0usize)];
    vis[start] = true;
    while let Some((u, p)) = stack.pop() {
        side[p].push(u);
        if let Some(fg) = fixed_g[u] {
            locked = Some(usize::from(fg != g0) ^ p);
        }
        push_unvisited(&adj[u], 1 - p, (vis, &mut stack));
    }
    (side, locked)
}

// TRLC-LINKS: REQ-TC-912
/// Push unvisited neighbors in `nbs` onto DFS `stack` with polarity `next_p`.
fn push_unvisited(
    nbs: &[usize],
    next_p: usize,
    (vis, stack): (&mut [bool], &mut Vec<(usize, usize)>),
) {
    for &w in nbs {
        if !vis[w] {
            vis[w] = true;
            stack.push((w, next_p));
        }
    }
}

// TRLC-LINKS: REQ-TC-912
/// Total live-row weight of component `c` (heaviest components assigned first).
fn comp_weight(c: &Comp, unit_rows: &[Vec<usize>]) -> usize {
    c.side[0]
        .iter()
        .chain(&c.side[1])
        .map(|&u| unit_rows[u].len())
        .sum()
}

// TRLC-LINKS: REQ-TC-912
/// Initial per-row group loads from locked components.
fn seed_group_load(
    assign: &[Option<usize>],
    unit_rows: &[Vec<usize>],
    ii: usize,
) -> [Vec<usize>; 4] {
    let mut grp: [Vec<usize>; 4] = std::array::from_fn(|_| vec![0usize; ii]);
    for (u, g) in assign.iter().enumerate() {
        if let Some(gi) = *g {
            unit_rows[u].iter().for_each(|&q| grp[gi][q] += 1);
        }
    }
    grp
}

// TRLC-LINKS: REQ-TC-912
/// Half-pair cost `(over_cap_rows, max_peak, sum_squares)` for half `h`.
fn half_cost(grp: &[Vec<usize>; 4], caps: &[usize; 4], h: usize) -> (usize, usize, usize) {
    let (g0, g1) = (2 * h, 2 * h + 1);
    let ov = grp[g0].iter().filter(|&&x| x > caps[g0]).count()
        + grp[g1].iter().filter(|&&x| x > caps[g1]).count();
    let pk = grp[g0].iter().chain(&grp[g1]).copied().max().unwrap_or(0);
    let sq: usize = grp[g0].iter().chain(&grp[g1]).map(|&x| x * x).sum();
    (ov, pk, sq)
}

// TRLC-LINKS: REQ-TC-912
/// Add (`add = true`) or remove (`add = false`) component `c` under polarity `pol` from `grp`.
fn adjust_comp(
    grp: &mut [Vec<usize>; 4],
    (c, unit_rows): (&Comp, &[Vec<usize>]),
    (pol, add): (usize, bool),
) {
    let (g0, g1) = if pol == 0 {
        (2 * c.half, 2 * c.half + 1)
    } else {
        (2 * c.half + 1, 2 * c.half)
    };
    adjust_side(&mut grp[g0], (&c.side[0], unit_rows), add);
    adjust_side(&mut grp[g1], (&c.side[1], unit_rows), add);
}

// TRLC-LINKS: REQ-TC-912
/// Add or subtract live rows of `side` units on one role group's row counter `row_cnt`.
fn adjust_side(row_cnt: &mut [usize], (side, unit_rows): (&[usize], &[Vec<usize>]), add: bool) {
    for &u in side {
        bump_rows(row_cnt, &unit_rows[u], add);
    }
}

// TRLC-LINKS: REQ-TC-912
/// Increment (`add = true`) or decrement (`add = false`) row counters for one unit's `rows`.
fn bump_rows(row_cnt: &mut [usize], rows: &[usize], add: bool) {
    for &q in rows {
        row_cnt[q] = if add { row_cnt[q] + 1 } else { row_cnt[q] - 1 };
    }
}

// TRLC-LINKS: REQ-TC-912
/// Greedily pick each free component's polarity to minimize half cost.
fn greedy_assign(
    free: &[Comp],
    unit_rows: &[Vec<usize>],
    (grp, caps): (&mut [Vec<usize>; 4], &[usize; 4]),
) -> Vec<usize> {
    let mut pol = vec![0usize; free.len()];
    for (i, c) in free.iter().enumerate() {
        adjust_comp(grp, (c, unit_rows), (0, true));
        let c0 = half_cost(grp, caps, c.half);
        adjust_comp(grp, (c, unit_rows), (0, false));
        adjust_comp(grp, (c, unit_rows), (1, true));
        let c1 = half_cost(grp, caps, c.half);
        if c0 <= c1 {
            adjust_comp(grp, (c, unit_rows), (1, false));
            adjust_comp(grp, (c, unit_rows), (0, true));
            pol[i] = 0;
        } else {
            pol[i] = 1;
        }
    }
    pol
}

// TRLC-LINKS: REQ-TC-912
/// Deterministic local polish flipping any free component whose opposite polarity reduces cost.
fn polish_polarity(
    (free, unit_rows): (&[Comp], &[Vec<usize>]),
    (grp, pol): (&mut [Vec<usize>; 4], &mut [usize]),
    caps: &[usize; 4],
) {
    for _ in 0..POLISH_PASSES {
        if !polish_one_pass((free, unit_rows), (grp, pol), caps) {
            break;
        }
    }
}

// TRLC-LINKS: REQ-TC-912
/// One polarity-flip sweep over all free components; returns `true` if any flip improved cost.
fn polish_one_pass(
    (free, unit_rows): (&[Comp], &[Vec<usize>]),
    (grp, pol): (&mut [Vec<usize>; 4], &mut [usize]),
    caps: &[usize; 4],
) -> bool {
    let mut improved = false;
    for (i, c) in free.iter().enumerate() {
        if try_flip_comp((c, unit_rows), (grp, &mut pol[i]), caps) {
            improved = true;
        }
    }
    improved
}

// TRLC-LINKS: REQ-TC-912
/// Flip component `c`'s polarity if doing so strictly lowers its half cost; else restore.
fn try_flip_comp(
    (c, unit_rows): (&Comp, &[Vec<usize>]),
    (grp, cur_pol): (&mut [Vec<usize>; 4], &mut usize),
    caps: &[usize; 4],
) -> bool {
    let cur = half_cost(grp, caps, c.half);
    let next = *cur_pol ^ 1;
    adjust_comp(grp, (c, unit_rows), (*cur_pol, false));
    adjust_comp(grp, (c, unit_rows), (next, true));
    if half_cost(grp, caps, c.half) < cur {
        *cur_pol = next;
        return true;
    }
    adjust_comp(grp, (c, unit_rows), (next, false));
    adjust_comp(grp, (c, unit_rows), (*cur_pol, true));
    false
}

// TRLC-LINKS: REQ-TC-912
/// Write free component polarity choices into the per-unit group table `assign`.
fn apply_free_assign(free: &[Comp], pol: &[usize], assign: &mut [Option<usize>]) {
    for (c, &p) in free.iter().zip(pol) {
        let (g0, g1) = if p == 0 {
            (2 * c.half, 2 * c.half + 1)
        } else {
            (2 * c.half + 1, 2 * c.half)
        };
        c.side[0].iter().for_each(|&u| assign[u] = Some(g0));
        c.side[1].iter().for_each(|&u| assign[u] = Some(g1));
    }
}

// TRLC-LINKS: REQ-TC-912
/// Derive per-op `orient_hint` (`Some(swap)`) for every packed op from group assignment `assign`.
fn derive_hints(
    cx: &Ctx,
    ops: &[usize],
    (units, assign): (&[usize], &[Option<usize>]),
) -> Vec<Option<bool>> {
    let gmasks = ROLES.map(|r| cx.m.group(r));
    let mut hints = vec![None; cx.g.ops.len()];
    for &o in ops {
        let Some(roles) = cx.roles[o].as_ref() else {
            continue;
        };
        if !is_comm_pair(cx, o) {
            hints[o] = Some(false);
            continue;
        }
        let u0 = units[cx.g.ops[o].srcs[0]];
        let want0 = gmasks.iter().position(|&m| m == cx.m.group(roles[0]));
        hints[o] = Some(assign[u0] != want0);
    }
    hints
}

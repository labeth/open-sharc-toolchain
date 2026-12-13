// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! 2x2 SIMD load transpose inside a straight-line region: when two pair inputs `(a0, b0)` and
//! `(a1, b1)` come from consecutive loads through two pointers,
//! `a0 = DM(o0, p0)`, `a1 = DM(o0 + 1, p0)` and `b0 = DM(o1, p1)`, `b1 = DM(o1 + 1, p1)`
//! (for example two mirrored delay-line taps of a Hermite or linear interpolator), all four
//! loads move into the region and become two SIMD loads plus one lane exchange (PGR 9-22):
//!
//! ```text
//!     r0 = DM(o0, p0)    // PEx = p0[o0],     PEy = p0[o0 + 1]
//!     r1 = DM(o1, p1)    // PEx = p1[o1],     PEy = p1[o1 + 1]
//!     R(r1) <-> S(r0)    // r0 = (a0, b0),    r1 = (a1, b1)
//! ```
//!
//! This replaces 4 SISD loads and 2 `SimdOn` copies (6 instructions) with 3 instructions and
//! lowers entry register pressure by two data registers.

use super::{Access, Pairing, Run};
use crate::mir::{Addr, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// One 2x2 load transpose absorbed into a region.
#[derive(Clone, Copy, Debug)]
pub(super) struct Quad {
    /// Pair `(a0, b0)` loaded at `(p0, o0)` and `(p1, o1)`.
    pub(super) pair0: (Reg, Reg),
    /// Pair `(a1, b1)` loaded at `(p0, o0 + 1)` and `(p1, o1 + 1)`.
    pub(super) pair1: (Reg, Reg),
    /// Run indices `[lx0, lx1, ly0, ly1]` absorbed into the region.
    pub(super) ops: [usize; 4],
    pub(super) p0: Reg,
    pub(super) o0: i32,
    pub(super) p1: Reg,
    pub(super) o1: i32,
    pub(super) pm: bool,
}

impl Quad {
    // TRLC-LINKS: REQ-TC-596
    /// Emits the two SIMD loads and lane swap placing `(a0, b0)` in `r0` and `(a1, b1)` in `r1`.
    pub(super) fn code(&self, r0: Reg, r1: Reg) -> [MI; 3] {
        [
            MI::Ld(r0, self.pm, Addr::Off(self.p0, self.o0)),
            MI::Ld(r1, self.pm, Addr::Off(self.p1, self.o1)),
            MI::Swap(r1, r0),
        ]
    }
}

/// Information about a candidate load input `(a, b)`.
#[derive(Clone, Copy)]
struct LoadIn {
    a: Reg,
    b: Reg,
    lx: usize,
    ly: usize,
    ax: Access,
    ay: Access,
}

struct FindCtx<'a> {
    run: &'a Run<'a>,
    c: &'a Pairing,
    anc: BTreeSet<usize>,
    first_store: Option<usize>,
}

// TRLC-LINKS: REQ-TC-596, REQ-TC-631
/// Finds disjoint 2x2 load transposes among `c.inputs` whose four loads are unclaimed in
/// `claimed` and can legally move to the entry of region `c`. Candidates are sorted by
/// pointer pair and offset so four consecutive taps `[0, 1, 2, 3]` always form two quads
/// `(0, 1)` and `(2, 3)` instead of stranding `0` and `3` around `(1, 2)`.
pub(super) fn find(run: &Run, c: &Pairing, claimed: &BTreeSet<usize>) -> Vec<Quad> {
    let mut cands = load_inputs(run, c, claimed);
    if cands.len() < 2 {
        return Vec::new();
    }
    cands.sort_by_key(|x| (x.ax.pm, x.ax.ptr, x.ay.ptr, x.ax.off, x.ay.off));
    let ctx = FindCtx {
        run,
        c,
        anc: ancestors(run, c),
        first_store: first_region_store(run, c),
    };
    collect_quads(&ctx, &cands)
}

// TRLC-LINKS: REQ-TC-596
fn first_region_store(run: &Run, c: &Pairing) -> Option<usize> {
    c.role
        .keys()
        .copied()
        .find(|&k| run.mem[k].is_some_and(|a| a.store))
}

/// Maximum distinct base pointers across absorbed quads in one region (more than two
/// live pointers across `SimdOn` overflows DAG2 scratch registers into DAG1 and starves
/// `window` index windows).
const MAX_QUAD_PTRS: usize = 2;

// TRLC-LINKS: REQ-TC-596
fn collect_quads(ctx: &FindCtx, cands: &[LoadIn]) -> Vec<Quad> {
    let mut used = BTreeSet::new();
    let mut ptrs = BTreeSet::new();
    let mut out = Vec::new();
    for (i, x) in cands.iter().enumerate() {
        let Some(y) = find_partner(ctx, (x, &cands[i + 1..]), &used) else {
            continue;
        };
        let quad = make_quad(x, y);
        if !quad_fits_ptrs(&ptrs, &quad) {
            continue;
        }
        ptrs.extend([quad.p0, quad.p1]);
        used.extend(quad.ops);
        out.push(quad);
    }
    out
}

// TRLC-LINKS: REQ-TC-596
fn quad_fits_ptrs(ptrs: &BTreeSet<Reg>, quad: &Quad) -> bool {
    let added = usize::from(!ptrs.contains(&quad.p0))
        + usize::from(quad.p1 != quad.p0 && !ptrs.contains(&quad.p1));
    ptrs.len() + added <= MAX_QUAD_PTRS
}

// TRLC-LINKS: REQ-TC-596, REQ-TC-631
/// Returns for each quad the `ops` index before which it can safely be emitted: right before
/// its first consumer, and never past any store or definition of its base pointers `p0`/`p1`.
pub(super) fn emit_steps(
    (run, c): (&Run, &Pairing),
    (quads, ops): (&[Quad], &[(usize, usize)]),
) -> Vec<usize> {
    let first_store = ops
        .iter()
        .position(|&(x, y)| {
            run.mem[x].is_some_and(|a| a.store) || run.mem[y].is_some_and(|a| a.store)
        })
        .unwrap_or(ops.len());
    quads
        .iter()
        .map(|q| quad_emit_step((run, c), q, (ops, first_store)))
        .collect()
}

// TRLC-LINKS: REQ-TC-596, REQ-TC-631
fn quad_emit_step(
    (run, c): (&Run, &Pairing),
    q: &Quad,
    (ops, first_store): (&[(usize, usize)], usize),
) -> usize {
    for (step, &(x, y)) in ops.iter().enumerate().take(first_store) {
        let defs_ptr = |k: usize| {
            let (d, _) = run.ops[k].defs_uses();
            d.contains(&q.p0) || d.contains(&q.p1)
        };
        if defs_ptr(x) || defs_ptr(y) {
            return step;
        }
        if super::operand_pairs(run, c, (x, y))
            .iter()
            .any(|ab| *ab == q.pair0 || *ab == q.pair1)
        {
            return step;
        }
    }
    first_store
}

// TRLC-LINKS: REQ-TC-596
fn find_partner<'a>(
    ctx: &FindCtx,
    (x, rest): (&LoadIn, &'a [LoadIn]),
    used: &BTreeSet<usize>,
) -> Option<&'a LoadIn> {
    if used.contains(&x.lx) || used.contains(&x.ly) {
        return None;
    }
    rest.iter().find(|y| pair_valid(ctx, (x, y), used))
}

// TRLC-LINKS: REQ-TC-596
fn pair_valid(ctx: &FindCtx, (x, y): (&LoadIn, &LoadIn), used: &BTreeSet<usize>) -> bool {
    let free = !used.contains(&y.lx) && !used.contains(&y.ly);
    free && matches_quad(x, y) && quad_legal(ctx, [x.lx, y.lx, x.ly, y.ly])
}

// TRLC-LINKS: REQ-TC-596
fn make_quad(x: &LoadIn, y: &LoadIn) -> Quad {
    let (lo, hi) = if x.ax.off < y.ax.off { (x, y) } else { (y, x) };
    Quad {
        pair0: (lo.a, lo.b),
        pair1: (hi.a, hi.b),
        ops: [lo.lx, hi.lx, lo.ly, hi.ly],
        p0: lo.ax.ptr,
        o0: lo.ax.off,
        p1: lo.ay.ptr,
        o1: lo.ay.off,
        pm: lo.ax.pm,
    }
}

// TRLC-LINKS: REQ-TC-596
/// Pair inputs `(a, b)` of `c` defined by unclaimed single-def loads in `run` whose lane-0
/// register appears in only one input pair.
fn load_inputs(run: &Run, c: &Pairing, claimed: &BTreeSet<usize>) -> Vec<LoadIn> {
    let mut count_a: BTreeMap<Reg, usize> = BTreeMap::new();
    for (a, _) in &c.inputs {
        *count_a.entry(*a).or_insert(0) += 1;
    }
    c.inputs
        .iter()
        .filter_map(|&ab| load_input_of(run, (ab, &count_a), claimed))
        .collect()
}

// TRLC-LINKS: REQ-TC-596
fn load_input_of(
    run: &Run,
    ((a, b), count_a): ((Reg, Reg), &BTreeMap<Reg, usize>),
    claimed: &BTreeSet<usize>,
) -> Option<LoadIn> {
    if a == b || count_a[&a] != 1 {
        return None;
    }
    let (lx, ly) = unclaimed_defs(run, (a, b), claimed)?;
    let (ax, ay) = (run.mem[lx]?, run.mem[ly]?);
    let ok = !ax.store && !ay.store && ax.pm == ay.pm;
    ok.then_some(LoadIn {
        a,
        b,
        lx,
        ly,
        ax,
        ay,
    })
}

// TRLC-LINKS: REQ-TC-596
fn unclaimed_defs(
    run: &Run,
    (a, b): (Reg, Reg),
    claimed: &BTreeSet<usize>,
) -> Option<(usize, usize)> {
    let (lx, ly) = (run.def.get(&a).copied()?, run.def.get(&b).copied()?);
    let ok = lx != ly && !claimed.contains(&lx) && !claimed.contains(&ly);
    ok.then_some((lx, ly))
}

// TRLC-LINKS: REQ-TC-596
/// Two load inputs form adjacent words `(o0, o0 + 1)` on `p0` and `(o1, o1 + 1)` on `p1`.
fn matches_quad(x: &LoadIn, y: &LoadIn) -> bool {
    let same_ptrs = (x.ax.pm, x.ax.ptr, x.ay.ptr) == (y.ax.pm, y.ax.ptr, y.ay.ptr);
    let d = (y.ax.off - x.ax.off, y.ay.off - x.ay.off);
    same_ptrs && distinct_ops(x, y) && matches!(d, (1, 1) | (-1, -1))
}

// TRLC-LINKS: REQ-TC-596
fn distinct_ops(x: &LoadIn, y: &LoadIn) -> bool {
    [y.lx, y.ly].into_iter().all(|o| o != x.lx && o != x.ly)
}

// TRLC-LINKS: REQ-TC-596
/// Operations of `run` that can reach any operation of `c` via dependence edges.
fn ancestors(run: &Run, c: &Pairing) -> BTreeSet<usize> {
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    let mut work: Vec<usize> = c.role.keys().copied().collect();
    while let Some(k) = work.pop() {
        let fresh = run.pred[k]
            .iter()
            .copied()
            .filter(|p| !c.role.contains_key(p) && seen.insert(*p));
        work.extend(fresh);
    }
    seen
}

// TRLC-LINKS: REQ-TC-596
/// Absorbing `ops` at the start of region `c` keeps convexity (no successor outside `c` feeds
/// `c`) and keeps every load before any store in `c` (so `slp_tv` sees identical memory).
fn quad_legal(ctx: &FindCtx, ops: [usize; 4]) -> bool {
    if ctx.first_store.is_some_and(|s| ops.iter().any(|&l| l > s)) {
        return false;
    }
    ops.iter().all(|&l| {
        ctx.run.succ[l]
            .iter()
            .all(|s| ctx.c.role.contains_key(s) || ops.contains(s) || !ctx.anc.contains(s))
    })
}

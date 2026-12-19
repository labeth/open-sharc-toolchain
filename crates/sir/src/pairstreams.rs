// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-MEMOPT
//! Two independent recurrences of one loop nest side by side in the two processing elements
//! (`-fpair-streams`, pass `interchange_cascades`, off by default): a stereo cascade written
//! with both channels in one sample-major nest, each channel with its own state and
//! coefficients,
//!
//! ```text
//!   for (i = i0; i < n; i++) {
//!       l = xl[i]; r = xr[i];
//!       for (s = 0; s < S; s++) { l = f(l, st[s], c[s]); r = f(r, stR[s], cR[s]); }
//!       yl[i] = l; yr[i] = r;
//!   }
//! ```
//!
//! runs section-major over a private interleaved buffer `z` of [`TILE`] samples, the left
//! channel in the even words and the right channel in the odd words:
//!
//! ```text
//!   for (o = 0; o < n - i0; o += m) {           m = min(n - i0 - o, TILE)
//!       for (j = 0; j < m; j++) { z[2j] = xl[i0 + o + j]; z[2j + 1] = xr[i0 + o + j]; }
//!       for (s = 0; s < S; s++)
//!           for (j = 0; j < m; j++) { z[2j] = f(z[2j], st[s], c[s]); z[2j + 1] = f(z[2j + 1], stR[s], cR[s]); }
//!       for (j = 0; j < m; j++) { yl[i0 + o + j] = z[2j]; yr[i0 + o + j] = z[2j + 1]; }
//!   }
//! ```
//!
//! Each section's sample loop then holds two copies of one computation whose accesses to
//! `z` are at word `2j` and `2j + 1`, and whose state and coefficients are invariant words
//! ([`crate::opt::promote_loop_memory`] keeps them in registers under the facts the run-time
//! test proves): the backend's lane pairing (sharc-cc `slp`) runs the left channel in PEx and
//! the right channel in PEy, one SIMD load and store of `z` per sample pair.
//!
//! The streams are the ones [`crate::streams`] finds (connected components of the nest's
//! dependence graph); the nest is taken when it has exactly two, each copy of the split is
//! a cascade the interchange matches ([`crate::interchange`]), and the two section bodies are
//! the same computation: the same operations on the same internal operands, in the same
//! order, over the same samples and the same number of sections (the words each reads may
//! differ: coefficients and state of its own). That is the shape the lane pairer needs; the
//! transformation itself would be right for any two streams.
//!
//! Legality: the nest is split as [`crate::streams`] splits it, under its run-time test that
//! no store of one stream touches a word the other reads or writes (the original nest is
//! the fallback). In the split's fast path the two copies are replaced by the paired nest
//! under a second test, the interchange's for each copy: at least one sample, `1 <= S <
//! 2^20`, each stream's section words, input, output and reloaded words pairwise disjoint
//! where one is stored, the input equal to or disjoint from the output (the two copies,
//! one after the other, are its fallback). Then every word is accessed by one stream and
//! within it in the order of the interchange; each value is computed by the same operations
//! from the same operands as in the source, so the result is bit-exact.
//!
//! Design and measurements: docs/perf.md, "Independent streams side by side in the two
//! processing elements".
//!
//! Pass order: the joint nest must reach the interchange whole. With `-fpair-streams`,
//! [`crate::streams::split_streams`] leaves a nest this pass takes alone, and complete
//! unrolling keeps its section loop ([`crate::interchange::section_loops`]). The pass runs
//! first in `interchange_cascades`, before the per-nest interchange (and, on SHARC+, the
//! wavefront pairing of sections, [`crate::wavefront`]).

use crate::interchange::{
    self, mapped, pair_tests, pre_copies, store, Bound, Cx, Facts, Gen, Group, Nest, Next, Plan,
    Span,
};
use crate::ir::*;
use crate::streams::Trial;
use crate::wavefront::{self, push_blk, tgt, SecModel};
use std::collections::{BTreeMap, BTreeSet};

/// Samples per pass over the sections (the interleaved buffer holds `2 * TILE` words).
/// A section's word addresses by (group, offset).
type AddrMap = BTreeMap<(usize, i64), Value>;

const TILE: i64 = 64;
/// Most nests one function pairs.
const MAX_NESTS: usize = 4;

// TRLC-LINKS: REQ-TC-1248
/// `SIR_PAIR_STREAMS_DEBUG=1`: why a nest was not paired.
fn fail<T>(why: &str) -> Option<T> {
    if std::env::var_os("SIR_PAIR_STREAMS_DEBUG").is_some() {
        eprintln!("pair_streams: no ({})", why);
    }
    None
}

// TRLC-LINKS: REQ-TC-1240
/// Whether the pass runs on `f`: `-fpair-streams`, loop versioning (its run-time test) and
/// SIMD (the lane pairer) on.
pub(crate) fn enabled(f: &Function) -> bool {
    f.attrs.pair_streams && f.attrs.version() && f.attrs.simd()
}

/// One stream of the split nest: the copy's matched nest, its plan and its section model.
struct Lane {
    n: Nest,
    p: Plan,
    sec: SecModel,
}

/// A nest the pass takes: the split function and its two lanes.
struct Pairing {
    f: Function,
    lanes: [Lane; 2],
}

// TRLC-LINKS: REQ-TC-1241
/// The blocks of a matched nest: outer header, pre block, section header, body, post.
fn nest_blocks(n: &Nest) -> BTreeSet<usize> {
    [n.ho, n.pre, n.hk]
        .into_iter()
        .chain(n.body.iter().chain(&n.post).copied())
        .collect()
}

// TRLC-LINKS: REQ-TC-1241
/// The nest of the copy `set` of the split function `f` that the interchange matches.
fn copy_nest(f: &Function, set: &BTreeSet<usize>) -> Option<Nest> {
    let (preds, idom) = interchange::graph(f);
    let n = set
        .iter()
        .find_map(|&h| interchange::find(f, (&preds, &idom), h));
    n.or_else(|| fail("a copy is not a cascade the interchange matches"))
}

// TRLC-LINKS: REQ-TC-1241
/// The lane of the matched nest `n` of the split function `f`: its plan and section body.
fn lane(f: &Function, n: Nest) -> Option<Lane> {
    let cx = Cx::new(f, nest_blocks(&n));
    let Some(p) = interchange::plan(&cx, &n) else {
        return fail("a copy's section accesses");
    };
    let x_param = p.kb.params[n.xp];
    let x_ty = f.ty(x_param);
    if !matches!(x_ty, Type::F32 | Type::I32 | Type::U32) {
        return fail("carried type");
    }
    let Some(sec) = wavefront::sample_major_sec(&cx, (&n, &p), (x_param, x_ty)) else {
        return fail("a copy's section body");
    };
    Some(Lane { n, p, sec })
}

// TRLC-LINKS: REQ-TC-1241
/// The integer constant `v` is, if any.
fn konst(f: &Function, v: Value) -> Option<i64> {
    f.blocks
        .iter()
        .flat_map(|b| &b.insts)
        .find(|x| x.result == Some(v))
        .and_then(|x| match (x.op, &x.imm) {
            (Opcode::Const, Imm::Int(c)) => Some(*c),
            _ => None,
        })
}

// TRLC-LINKS: REQ-TC-1241
/// The same section bound: one value, or equal constants.
fn same_bound(f: &Function, (a, b): (Bound, Bound)) -> bool {
    match (a, b) {
        (Bound::Val(x), Bound::Val(y)) => {
            x == y || konst(f, x).is_some_and(|c| konst(f, y) == Some(c))
        }
        (Bound::Load(x, s), Bound::Load(y, t)) => x == y && s == t,
        _ => false,
    }
}

/// What an operand of a section body is: the carried value, an earlier body result (by
/// position), or a value from outside the body.
#[derive(PartialEq, Eq)]
enum Opd {
    X,
    Def(usize),
    Outside,
}

// TRLC-LINKS: REQ-TC-1241
/// The kind of operand `v` of `sec`'s body.
fn opd(sec: &SecModel, def: &BTreeMap<Value, usize>, v: Value) -> Opd {
    if v == sec.x_param {
        Opd::X
    } else if let Some(k) = def.get(&v) {
        Opd::Def(*k)
    } else {
        Opd::Outside
    }
}

// TRLC-LINKS: REQ-TC-1241
/// Whether two section bodies are the same computation: the same operations, types and
/// immediates (constants may differ) on operands of the same kinds, the same accesses, the
/// same output.
fn same_body(a: &SecModel, b: &SecModel) -> bool {
    let defs = |s: &SecModel| -> BTreeMap<Value, usize> {
        s.body
            .iter()
            .enumerate()
            .filter_map(|(k, x)| Some((x.result?, k)))
            .collect()
    };
    let (da, db) = (defs(a), defs(b));
    let slots = |s: &SecModel| -> Vec<usize> {
        s.load_slot
            .keys()
            .chain(s.store_slot.keys())
            .copied()
            .collect()
    };
    if a.body.len() != b.body.len() || a.x_ty != b.x_ty || slots(a) != slots(b) {
        return false;
    }
    let same_inst = |(k, (x, y)): (usize, (&Inst, &Inst))| {
        let mem = a.load_slot.contains_key(&k) || a.store_slot.contains_key(&k);
        let skip = usize::from(mem);
        let same_args = x.args[skip..]
            .iter()
            .zip(&y.args[skip..])
            .all(|(p, q)| opd(a, &da, *p) == opd(b, &db, *q));
        same_op(x, y) && same_args
    };
    a.body.iter().zip(&b.body).enumerate().all(same_inst)
        && opd(a, &da, a.out_val) == opd(b, &db, b.out_val)
}

// TRLC-LINKS: REQ-TC-1241
/// The same operation, type, flags and operand count; constants may differ.
fn same_op(x: &Inst, y: &Inst) -> bool {
    let imm = x.imm == y.imm || x.op == Opcode::Const;
    (x.op, x.ty, x.flags, x.args.len()) == (y.op, y.ty, y.flags, y.args.len()) && imm
}

// TRLC-LINKS: REQ-TC-1241
/// The two copies run the same samples and the same sections.
fn same_loops(f: &Function, [a, b]: &[Nest; 2]) -> Option<()> {
    let samples = a.i0 == b.i0 && a.n == b.n;
    let sections = a.k0 == b.k0 && same_bound(f, (a.bound, b.bound));
    (samples && sections)
        .then_some(())
        .or_else(|| fail("different samples or sections"))
}

// TRLC-LINKS: REQ-TC-1241
/// The nest headed by `h` split on a copy of `f` into two streams whose copies are cascades
/// the interchange matches, over the same samples and sections: the nests the pass may take
/// (what complete unrolling, before the address arithmetic leaves the loops, can check).
fn candidate(f: &Function, h: usize) -> Option<(Trial, [Nest; 2])> {
    let t = crate::streams::split_trial(f, h)?;
    let [ca, cb] = t.copies.as_slice() else {
        return fail("not two streams");
    };
    let nests = [copy_nest(&t.f, ca)?, copy_nest(&t.f, cb)?];
    same_loops(&t.f, &nests)?;
    Some((t, nests))
}

// TRLC-LINKS: REQ-TC-1241
/// The pairing of the nest headed by `h`, on a copy of `f`, if the pass takes it: a
/// candidate whose two section bodies are the same computation.
fn pairing(f: &Function, h: usize) -> Option<Pairing> {
    let (t, [na, nb]) = candidate(f, h)?;
    let lanes = [lane(&t.f, na)?, lane(&t.f, nb)?];
    if !same_body(&lanes[0].sec, &lanes[1].sec) {
        return fail("different section bodies");
    }
    Some(Pairing { f: t.f, lanes })
}

// TRLC-LINKS: REQ-TC-1241, REQ-TC-1247
/// Whether the pass may take the nest headed by `h` ([`candidate`]).
pub(crate) fn pairable(f: &Function, h: usize) -> bool {
    candidate(f, h).is_some()
}

// TRLC-LINKS: REQ-TC-1247
/// The inner loop headers of the nests the pass may take: complete unrolling keeps them.
pub(crate) fn section_loops(f: &Function) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    for h in 1..f.blocks.len() {
        if crate::loopcopy::nest_at(f, h).is_none() {
            continue;
        }
        if let Some((t, _)) = candidate(f, h) {
            out.extend(t.inner);
        }
    }
    out
}

/// The run-time test in front of the paired nest.
struct Guard {
    /// Appended to the entry block: N = n - i0 and the test N < 1.
    entry: Vec<Inst>,
    few: Value,
    chks: Vec<(Vec<Inst>, Value, Next, Next)>,
    /// The pre blocks' invariant values: original to the guard's copy.
    vmap: BTreeMap<Value, Value>,
    /// N and the section count T.
    nn: Value,
    tt: Value,
    /// The first input and output word of each lane.
    in0: [Value; 2],
    out0: [Value; 2],
}

// TRLC-LINKS: REQ-TC-1242
/// The test of one lane's words (the interchange's): its section groups, input, output and
/// reloaded words pairwise disjoint where one is stored, the input equal to the output or
/// disjoint from it. Returns the first input and output word and the pairs.
fn lane_pairs(
    g: &mut Gen,
    l: &Lane,
    (vmap, i0, n1, t1): (&BTreeMap<Value, Value>, Value, Value, Value),
) -> (Value, Value, Vec<(Span, Span, bool)>) {
    let spans: Vec<(Value, Span)> = l
        .sec
        .groups
        .iter()
        .map(|gr| (gr.base, interchange::group_span(g, gr, (vmap, t1))))
        .collect();
    let (in0, in_sp) = wavefront::stream_span(g, l.n.inp, (i0, n1, false));
    let (out0, out_sp) = wavefront::stream_span(g, l.n.out, (i0, n1, true));
    let wspans: Vec<(Value, Span)> =
        l.p.words
            .iter()
            .map(|&(b, lo, hi)| {
                let (lc, hc) = (g.int(lo), g.int(hi));
                (b, (g.ptradd(b, lc), g.ptradd(b, hc), false))
            })
            .collect();
    let inp = (l.n.inp.base.unwrap(), in_sp);
    let out = (l.n.out.base.unwrap(), out_sp);
    let pairs = wavefront::collect_pairs(g.f, (&spans, &wspans), (inp, out));
    (in0, out0, pairs)
}

// TRLC-LINKS: REQ-TC-1242
/// Builds the run-time test: `1 <= N < 2^20`, the pre blocks' invariant values, `1 <= T <
/// 2^20`, then each lane's pairs.
fn build_guard(g: &mut Gen, cx: [&Cx; 2], lanes: &[Lane; 2]) -> Guard {
    let a = &lanes[0].n;
    let nn = g.op((Type::I32, Opcode::Sub, Imm::None), vec![a.n, a.i0]);
    let (one, lim) = (g.int(1), g.int(1 << 20));
    let few = g.cmp(Cond::Lt, nn, one);
    let entry = g.take();
    let mut chks = Vec::new();
    let small = g.cmp(Cond::Lt, nn, lim);
    chks.push((g.take(), small, Next::Chk(1), Next::Slow));
    let mut vmap = BTreeMap::new();
    for (c, l) in cx.iter().zip(lanes) {
        for x in pre_copies(c, &l.n) {
            wavefront::copy_mapped(g, &x, &mut vmap);
        }
    }
    let kk = match a.bound {
        Bound::Val(v) => mapped(v, &vmap),
        Bound::Load(p, t) => g.op((t, Opcode::Load, Imm::None), vec![mapped(p, &vmap)]),
    };
    let k0v = g.int(a.k0);
    let tt = g.op((Type::I32, Opcode::Sub, Imm::None), vec![kk, k0v]);
    let none = g.cmp(Cond::Lt, tt, one);
    chks.push((g.take(), none, Next::Slow, Next::Chk(2)));
    let tsmall = g.cmp(Cond::Lt, tt, lim);
    let t1 = g.op((Type::I32, Opcode::Sub, Imm::None), vec![tt, one]);
    let n1 = g.op((Type::I32, Opcode::Sub, Imm::None), vec![nn, one]);
    let (ia, oa, mut pairs) = lane_pairs(g, &lanes[0], (&vmap, a.i0, n1, t1));
    let (ib, ob, pb) = lane_pairs(g, &lanes[1], (&vmap, a.i0, n1, t1));
    pairs.extend(pb);
    // Test switch: the run-time test of the lanes left out.
    if crate::opt::inject::on("pair_streams_no_alias_test") {
        pairs.clear();
    }
    chks.push((g.take(), tsmall, Next::Chk(3), Next::Slow));
    pair_tests(g, &pairs, &mut chks);
    Guard {
        entry,
        few,
        chks,
        vmap,
        nn,
        tt,
        in0: [ia, ib],
        out0: [oa, ob],
    }
}

/// The blocks of the paired nest, by role.
struct Blocks {
    c0: usize,
    np: usize,
    tile_h: usize,
    tile_b: usize,
    cin_h: usize,
    cin_b: usize,
    cin_x: usize,
    sec_h: usize,
    sec_1: usize,
    sec_b: usize,
    smp_h: usize,
    smp_b: usize,
    sec_l: usize,
    jam_p: usize,
    jam_h: usize,
    jam_b: usize,
    jam_x: usize,
    cout_p: usize,
    cout_h: usize,
    cout_b: usize,
    tile_l: usize,
    exit: usize,
    slow: usize,
}

impl Blocks {
    // TRLC-LINKS: REQ-TC-1243
    /// The numbers of the nest's blocks, placed after the `n_chks` test blocks from `c0`;
    /// without the skewed pair (`skew` false) its four blocks are left out ([`NO_JAM`]).
    fn at(c0: usize, n_chks: usize, skew: bool) -> Blocks {
        let np = c0 + n_chks;
        let (jam, k) = if skew { (np + 12, 4) } else { (NO_JAM, 0) };
        Blocks {
            c0,
            np,
            tile_h: np + 1,
            tile_b: np + 2,
            cin_h: np + 3,
            cin_b: np + 4,
            cin_x: np + 5,
            sec_h: np + 6,
            sec_1: np + 7,
            sec_b: np + 8,
            smp_h: np + 9,
            smp_b: np + 10,
            sec_l: np + 11,
            jam_p: jam,
            jam_h: jam + 1,
            jam_b: jam + 2,
            jam_x: jam + 3,
            cout_p: np + 12 + k,
            cout_h: np + 13 + k,
            cout_b: np + 14 + k,
            tile_l: np + 15 + k,
            exit: np + 16 + k,
            slow: np + 17 + k,
        }
    }

    // TRLC-LINKS: REQ-TC-1246
    /// Whether the nest has the skewed pair's blocks.
    fn skewed(&self) -> bool {
        self.jam_p != NO_JAM
    }
}

/// The number [`Blocks::at`] gives the skewed pair's first block when it is left out.
const NO_JAM: usize = usize::MAX - 3;

/// Values of the nest that several of its blocks use.
struct Vals {
    one: Value,
    two: Value,
    off: Value,
    m: Value,
    buf: Value,
    /// Group pointers of each lane in the section loop.
    gp: [Vec<Value>; 2],
    /// The interleaved buffer pointer of the sample loop.
    bp: Value,
    /// The skewed loop's group pointers of the second section, read and write pointers.
    gp1: [Vec<Value>; 2],
    rp: Value,
    wp: Value,
    /// The skewed loop's section word addresses of sections `t` and `t + 1`.
    addr: [Vec<AddrMap>; 2],
}

// TRLC-LINKS: REQ-TC-1243
/// The private interleaved buffer: `2 * TILE` words on the stack.
fn alloc_buf(f: &mut Function) -> Value {
    let r = f.new_value(Type::Ptr(Space::Dm));
    f.blocks[0].insts.insert(
        0,
        Inst {
            result: Some(r),
            ty: Some(Type::Ptr(Space::Dm)),
            op: Opcode::Stack,
            flags: Flags::default(),
            imm: Imm::Int(2 * TILE),
            args: vec![],
        },
    );
    r
}

// TRLC-LINKS: REQ-TC-1243
/// The tile loop's header and body: `off < N`, then `m = min(N - off, TILE)` and the copy-in
/// loop's start. Returns `off`, `m` and the constants 1 and 2 (defined in the first block).
fn tile_blocks(g: &mut Gen, (gd, b, buf): (&Guard, &Blocks, Value)) -> [Value; 4] {
    let (zero, one, two) = (g.int(0), g.int(1), g.int(2));
    let np_i = g.take();
    push_blk(g.f, (vec![], np_i), Term::Br(tgt(b.tile_h, vec![zero])));
    let off = g.f.new_value(Type::I32);
    let c = g.cmp(Cond::Lt, off, gd.nn);
    let th = g.take();
    push_blk(
        g.f,
        (vec![off], th),
        Term::CondBr(c, tgt(b.tile_b, vec![]), tgt(b.exit, vec![])),
    );
    let rem = g.op((Type::I32, Opcode::Sub, Imm::None), vec![gd.nn, off]);
    let tile = g.int(TILE);
    let gt = g.cmp(Cond::Gt, rem, tile);
    let m = g.op((Type::I32, Opcode::Select, Imm::None), vec![gt, tile, rem]);
    let pa = g.ptradd(gd.in0[0], off);
    let pb = g.ptradd(gd.in0[1], off);
    let tb = g.take();
    push_blk(
        g.f,
        (vec![], tb),
        Term::Br(tgt(b.cin_h, vec![zero, pa, pb, buf])),
    );
    [off, m, one, two]
}

// TRLC-LINKS: REQ-TC-1243
/// The copy-in loop: sample j of lane 0 to word 2j, of lane 1 to word 2j + 1.
fn copy_in(
    g: &mut Gen,
    (lanes, gd, b): (&[Lane; 2], &Guard, &Blocks),
    [m, buf, one, two]: [Value; 4],
) {
    let ci = g.f.new_value(Type::I32);
    let pa = g.f.new_value(g.f.ty(gd.in0[0]));
    let pb = g.f.new_value(g.f.ty(gd.in0[1]));
    let bp = g.f.new_value(g.f.ty(buf));
    let c = g.cmp(Cond::Lt, ci, m);
    let ch = g.take();
    push_blk(
        g.f,
        (vec![ci, pa, pb, bp], ch),
        Term::CondBr(c, tgt(b.cin_b, vec![]), tgt(b.cin_x, vec![])),
    );
    let va = g.op((lanes[0].sec.x_ty, Opcode::Load, Imm::None), vec![pa]);
    let vb = g.op((lanes[1].sec.x_ty, Opcode::Load, Imm::None), vec![pb]);
    store(&mut g.out, bp, va);
    let bp1 = g.ptradd(bp, one);
    store(&mut g.out, bp1, vb);
    let ci2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![ci, one]);
    let (pa2, pb2, bp2) = (g.ptradd(pa, one), g.ptradd(pb, one), g.ptradd(bp, two));
    let cb = g.take();
    push_blk(
        g.f,
        (vec![], cb),
        Term::Br(tgt(b.cin_h, vec![ci2, pa2, pb2, bp2])),
    );
}

// TRLC-LINKS: REQ-TC-1243
/// The section loop's header `t < T` with the group pointers of both lanes as parameters,
/// entered from the end of the copy-in loop.
fn section_head(
    g: &mut Gen,
    (lanes, gd, b): (&[Lane; 2], &Guard, &Blocks),
) -> (Value, [Vec<Value>; 2]) {
    let zero = g.int(0);
    let mut init = vec![zero];
    for l in lanes {
        init.extend(l.sec.groups.iter().map(|gr| mapped(gr.base, &gd.vmap)));
    }
    let cx = g.take();
    push_blk(g.f, (vec![], cx), Term::Br(tgt(b.sec_h, init)));
    let t = g.f.new_value(Type::I32);
    let gp = |g: &mut Gen, gs: &[Group]| -> Vec<Value> {
        gs.iter().map(|gr| g.f.new_value(g.f.ty(gr.base))).collect()
    };
    let gp = [gp(g, &lanes[0].sec.groups), gp(g, &lanes[1].sec.groups)];
    // Two sections left: the skewed pair, where [`skew`] says so.
    let term = if !b.skewed() {
        Term::Br(tgt(b.sec_1, vec![]))
    } else {
        let one = g.int(1);
        let t1 = g.op((Type::I32, Opcode::Add, Imm::None), vec![t, one]);
        let c2 = g.cmp(Cond::Lt, t1, gd.tt);
        Term::CondBr(c2, tgt(b.jam_p, vec![]), tgt(b.sec_1, vec![]))
    };
    let sh = g.take();
    let mut params = vec![t];
    params.extend(gp.iter().flatten());
    push_blk(g.f, (params, sh), term);
    let c = g.cmp(Cond::Lt, t, gd.tt);
    let s1 = g.take();
    push_blk(
        g.f,
        (vec![], s1),
        Term::CondBr(c, tgt(b.sec_b, vec![]), tgt(b.cout_p, vec![])),
    );
    (t, gp)
}

// TRLC-LINKS: REQ-TC-1243, REQ-TC-1244
/// The section's sample loop: words 2j and 2j + 1 of the buffer through each lane's section
/// body (lane 0 first), back to the same words; then the section loop's latch.
fn sample_loop(
    g: &mut Gen,
    (lanes, gd, b): (&[Lane; 2], &Guard, &Blocks),
    (t, v): (Value, &mut Vals),
) {
    let addrs = lane_addrs(g, lanes, &v.gp);
    let zero = g.int(0);
    let sb = g.take();
    push_blk(g.f, (vec![], sb), Term::Br(tgt(b.smp_h, vec![zero, v.buf])));
    let j = g.f.new_value(Type::I32);
    let bp = g.f.new_value(g.f.ty(v.buf));
    v.bp = bp;
    let c = g.cmp(Cond::Lt, j, v.m);
    let sh = g.take();
    push_blk(
        g.f,
        (vec![j, bp], sh),
        Term::CondBr(c, tgt(b.smp_b, vec![]), tgt(b.sec_l, vec![])),
    );
    let bp1 = g.ptradd(bp, v.one);
    let xa = g.op((lanes[0].sec.x_ty, Opcode::Load, Imm::None), vec![bp]);
    let xb = g.op((lanes[1].sec.x_ty, Opcode::Load, Imm::None), vec![bp1]);
    let (ya, _) = wavefront::emit_sec_body(g, (&lanes[0].sec, &gd.vmap, &addrs[0]), (xa, &[]));
    let (yb, _) = wavefront::emit_sec_body(g, (&lanes[1].sec, &gd.vmap, &addrs[1]), (xb, &[]));
    store(&mut g.out, bp, ya);
    store(&mut g.out, bp1, yb);
    let j2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![j, v.one]);
    let bp2 = g.ptradd(bp, v.two);
    let smp = g.take();
    push_blk(g.f, (vec![], smp), Term::Br(tgt(b.smp_h, vec![j2, bp2])));
    let t2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![t, v.one]);
    let mut next = vec![t2];
    for (l, gp) in lanes.iter().zip(&v.gp) {
        next.extend(wavefront::step_gp(g, (&l.sec.groups, gp), 1));
    }
    let sl = g.take();
    push_blk(g.f, (vec![], sl), Term::Br(tgt(b.sec_h, next)));
}

// TRLC-LINKS: REQ-TC-1246
/// Whether two sections are jammed one sample apart: on SHARC+, whose two-cycle compute
/// latency makes one section's chain the bound of its sample loop (on the 2146x the chain
/// is not, and the jam's twenty invariants do not fit the registers; docs/perf.md). Test
/// switch `pair_streams_no_skew`: never.
fn skew() -> bool {
    crate::dpplus::model() == crate::dpplus::DoubleModel::SharcPlus
        && !crate::opt::inject::on("pair_streams_no_skew")
}

// TRLC-LINKS: REQ-TC-1246, REQ-TC-1244
/// Section `t` of both lanes on the buffer's words `(2j, 2j + 1)`: their outputs.
fn sec_pair(
    g: &mut Gen,
    (lanes, gd): (&[Lane; 2], &Guard),
    (addrs, x): (&[AddrMap], [Value; 2]),
) -> [Value; 2] {
    let (ya, _) = wavefront::emit_sec_body(g, (&lanes[0].sec, &gd.vmap, &addrs[0]), (x[0], &[]));
    let (yb, _) = wavefront::emit_sec_body(g, (&lanes[1].sec, &gd.vmap, &addrs[1]), (x[1], &[]));
    [ya, yb]
}

// TRLC-LINKS: REQ-TC-1246
/// Loads words `p` and `p + 1` (lane 0 and lane 1).
fn load_pair(g: &mut Gen, lanes: &[Lane; 2], (p, one): (Value, Value)) -> [Value; 2] {
    let p1 = g.ptradd(p, one);
    let a = g.op((lanes[0].sec.x_ty, Opcode::Load, Imm::None), vec![p]);
    let b = g.op((lanes[1].sec.x_ty, Opcode::Load, Imm::None), vec![p1]);
    [a, b]
}

// TRLC-LINKS: REQ-TC-1246
/// Stores `y` to words `p` and `p + 1`.
fn store_pair(g: &mut Gen, (p, one): (Value, Value), y: [Value; 2]) {
    let p1 = g.ptradd(p, one);
    store(&mut g.out, p, y[0]);
    store(&mut g.out, p1, y[1]);
}

// TRLC-LINKS: REQ-TC-1246, REQ-TC-1244
/// Two sections `t` and `t + 1` jammed into one sample loop, one sample apart: an iteration
/// runs section `t` on sample `j` and section `t + 1` on sample `j - 1`, whose input is
/// section `t`'s output of the iteration before (carried in registers, in its own lane). The
/// prologue runs section `t` on sample 0, the epilogue section `t + 1` on sample `m - 1`.
/// Every section still sees its samples in order and each value its operands of the
/// source; only the interleaving of two sections' independent work changes.
fn skewed_loop(
    g: &mut Gen,
    (lanes, gd, b): (&[Lane; 2], &Guard, &Blocks),
    (t, v): (Value, &mut Vals),
) {
    if !b.skewed() {
        return;
    }
    let gp1: Vec<Vec<Value>> = lanes
        .iter()
        .zip(&v.gp)
        .map(|(l, gp)| wavefront::step_gp(g, (&l.sec.groups, gp), 1))
        .collect();
    v.gp1 = [gp1[0].clone(), gp1[1].clone()];
    v.addr = [lane_addrs(g, lanes, &v.gp), lane_addrs(g, lanes, &gp1)];
    let x0 = load_pair(g, lanes, (v.buf, v.one));
    let c0 = sec_pair(g, (lanes, gd), (&v.addr[0], x0));
    let rp0 = g.ptradd(v.buf, v.two);
    let jp = g.take();
    let init = vec![v.one, rp0, v.buf, c0[0], c0[1]];
    push_blk(g.f, (vec![], jp), Term::Br(tgt(b.jam_h, init)));
    let c = jam_body(g, (lanes, gd, b), v);
    let o = sec_pair(g, (lanes, gd), (&v.addr[1], c));
    store_pair(g, (v.wp, v.one), o);
    jam_latch(g, (lanes, b), (t, v));
}

// TRLC-LINKS: REQ-TC-1246
/// The jammed loop's header and body (sets the buffer pointers `v.rp`, `v.wp`); returns the
/// carried outputs of section `t`, the inputs of section `t + 1` after the loop.
fn jam_body(
    g: &mut Gen,
    (lanes, gd, b): (&[Lane; 2], &Guard, &Blocks),
    v: &mut Vals,
) -> [Value; 2] {
    let j = g.f.new_value(Type::I32);
    let rp = g.f.new_value(g.f.ty(v.buf));
    let wp = g.f.new_value(g.f.ty(v.buf));
    let ca = g.f.new_value(lanes[0].sec.x_ty);
    let cb = g.f.new_value(lanes[1].sec.x_ty);
    let c = g.cmp(Cond::Lt, j, v.m);
    let jh = g.take();
    push_blk(
        g.f,
        (vec![j, rp, wp, ca, cb], jh),
        Term::CondBr(c, tgt(b.jam_b, vec![]), tgt(b.jam_x, vec![])),
    );
    let x = load_pair(g, lanes, (rp, v.one));
    let n = sec_pair(g, (lanes, gd), (&v.addr[0], x));
    let o = sec_pair(g, (lanes, gd), (&v.addr[1], [ca, cb]));
    store_pair(g, (wp, v.one), o);
    let j2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![j, v.one]);
    let (rp2, wp2) = (g.ptradd(rp, v.two), g.ptradd(wp, v.two));
    let jb = g.take();
    push_blk(
        g.f,
        (vec![], jb),
        Term::Br(tgt(b.jam_h, vec![j2, rp2, wp2, n[0], n[1]])),
    );
    v.rp = rp;
    v.wp = wp;
    [ca, cb]
}

// TRLC-LINKS: REQ-TC-1246
/// The section loop's latch two sections on, after the jammed loop's exit.
fn jam_latch(g: &mut Gen, (lanes, b): (&[Lane; 2], &Blocks), (t, v): (Value, &Vals)) {
    let t2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![t, v.two]);
    let mut next = vec![t2];
    for (l, gp) in lanes.iter().zip(&v.gp) {
        next.extend(wavefront::step_gp(g, (&l.sec.groups, gp), 2));
    }
    let jx = g.take();
    push_blk(g.f, (vec![], jx), Term::Br(tgt(b.sec_h, next)));
}

// TRLC-LINKS: REQ-TC-1243
/// Each lane's section word addresses from its group pointers `gps`.
fn lane_addrs(g: &mut Gen, lanes: &[Lane; 2], gps: &[Vec<Value>]) -> Vec<AddrMap> {
    lanes
        .iter()
        .zip(gps)
        .map(|(l, gp)| wavefront::sec_addrs(g, &l.sec, gp))
        .collect()
}

// TRLC-LINKS: REQ-TC-1243
/// The copy-out loop (word 2j to lane 0's output, 2j + 1 to lane 1's), the tile loop's
/// latch, the exit stub to the nest's exit and the fallback stub to the two copies.
fn copy_out(g: &mut Gen, (lanes, gd, b): (&[Lane; 2], &Guard, &Blocks), v: &Vals) {
    let zero = g.int(0);
    let qa = g.ptradd(gd.out0[0], v.off);
    let qb = g.ptradd(gd.out0[1], v.off);
    let cp = g.take();
    push_blk(
        g.f,
        (vec![], cp),
        Term::Br(tgt(b.cout_h, vec![zero, v.buf, qa, qb])),
    );
    let co = g.f.new_value(Type::I32);
    let bp = g.f.new_value(g.f.ty(v.buf));
    let pa = g.f.new_value(g.f.ty(gd.out0[0]));
    let pb = g.f.new_value(g.f.ty(gd.out0[1]));
    let c = g.cmp(Cond::Lt, co, v.m);
    let ch = g.take();
    push_blk(
        g.f,
        (vec![co, bp, pa, pb], ch),
        Term::CondBr(c, tgt(b.cout_b, vec![]), tgt(b.tile_l, vec![])),
    );
    let bp1 = g.ptradd(bp, v.one);
    let ya = g.op((lanes[0].sec.x_ty, Opcode::Load, Imm::None), vec![bp]);
    let yb = g.op((lanes[1].sec.x_ty, Opcode::Load, Imm::None), vec![bp1]);
    store(&mut g.out, pa, ya);
    store(&mut g.out, pb, yb);
    let co2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![co, v.one]);
    let (bp2, pa2, pb2) = (
        g.ptradd(bp, v.two),
        g.ptradd(pa, v.one),
        g.ptradd(pb, v.one),
    );
    let cb = g.take();
    push_blk(
        g.f,
        (vec![], cb),
        Term::Br(tgt(b.cout_h, vec![co2, bp2, pa2, pb2])),
    );
    let (a, z) = (&lanes[0].n, &lanes[1].n);
    tile_latch(g, (b, v), (tgt(z.exit, vec![]), tgt(a.ho, vec![a.i0])));
}

// TRLC-LINKS: REQ-TC-1243
/// The tile loop's latch, the exit stub to the nest's exit and the fallback stub.
fn tile_latch(g: &mut Gen, (b, v): (&Blocks, &Vals), (exit, slow): (Target, Target)) {
    let off2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![v.off, v.m]);
    let tl = g.take();
    push_blk(g.f, (vec![], tl), Term::Br(tgt(b.tile_h, vec![off2])));
    push_blk(g.f, (vec![], vec![]), Term::Br(exit));
    push_blk(g.f, (vec![], vec![]), Term::Br(slow));
}

// TRLC-LINKS: REQ-TC-1242
/// The guard's entry test and test blocks, from the first copy's entry block.
fn place_guard(g: &mut Gen, (entry, gd, b): (usize, &mut Guard, &Blocks)) {
    let c0 = b.c0;
    g.f.blocks[entry]
        .insts
        .extend(std::mem::take(&mut gd.entry));
    g.f.blocks[entry].term = Term::CondBr(gd.few, tgt(b.slow, vec![]), tgt(c0, vec![]));
    g.f.blocks[entry].prob = None;
    let blk = |nx: Next| match nx {
        Next::Chk(k) => c0 + k,
        Next::Fast => b.np,
        Next::Slow => b.slow,
    };
    for (insts, cond, t, x) in std::mem::take(&mut gd.chks) {
        push_blk(
            g.f,
            (vec![], insts),
            Term::CondBr(cond, tgt(blk(t), vec![]), tgt(blk(x), vec![])),
        );
    }
}

// TRLC-LINKS: REQ-TC-1245
/// What the test proved, for promotion in the sample loop `smp_h`: every group pointer of
/// both lanes is disjoint from the buffer and, where either is stored, from every other
/// group pointer (within a lane by this test, across the lanes by the split's).
fn record_facts(facts: &mut Facts, (lanes, b, v): (&[Lane; 2], &Blocks, &Vals)) {
    facts
        .headers
        .extend([b.tile_h, b.cin_h, b.sec_h, b.smp_h, b.cout_h]);
    let groups = |gp: &[Vec<Value>; 2]| -> Vec<(Value, bool)> {
        lanes
            .iter()
            .zip(gp)
            .flat_map(|(l, gp)| gp.iter().zip(&l.sec.groups).map(|(p, gr)| (*p, gr.store)))
            .collect()
    };
    let one = groups(&v.gp);
    let mut two = one.clone();
    two.extend(groups(&v.gp1));
    let mut loops = vec![(b.smp_h, one, vec![v.bp])];
    if b.skewed() {
        facts.headers.push(b.jam_h);
        loops.push((b.jam_h, two, vec![v.rp, v.wp]));
    }
    for (h, all, bufs) in loops {
        assume_disjoint(facts, h, (&all, &bufs));
    }
}

// TRLC-LINKS: REQ-TC-1245
/// In the loop `h`: every group pointer apart from the buffer pointers `bufs`, and from
/// every other group pointer where either is stored.
fn assume_disjoint(facts: &mut Facts, h: usize, (all, bufs): (&[(Value, bool)], &[Value])) {
    for (x, &(p, sx)) in all.iter().enumerate() {
        facts.assume.extend(bufs.iter().map(|q| (h, p, *q)));
        let stored = all[x + 1..].iter().filter(|(_, sy)| sx || *sy);
        facts
            .assume
            .extend(stored.flat_map(|&(q, _)| [(h, p, q), (h, q, p)]));
    }
}

// TRLC-LINKS: REQ-TC-1243, REQ-TC-1244
/// Replaces the split's two copies by the guarded paired nest: entered from the first copy's
/// entry, leaving to the second copy's exit, the two copies its fallback.
fn emit(f: &mut Function, lanes: &[Lane; 2], facts: &mut Facts) {
    let fc = f.clone();
    let cx = [
        Cx::new(&fc, nest_blocks(&lanes[0].n)),
        Cx::new(&fc, nest_blocks(&lanes[1].n)),
    ];
    let buf = alloc_buf(f);
    let mut g = Gen { f, out: Vec::new() };
    let mut gd = build_guard(&mut g, [&cx[0], &cx[1]], lanes);
    let b = Blocks::at(g.f.blocks.len(), gd.chks.len(), skew());
    let a = &lanes[0].n;
    place_guard(&mut g, (a.e, &mut gd, &b));
    let [off, m, one, two] = tile_blocks(&mut g, (&gd, &b, buf));
    copy_in(&mut g, (lanes, &gd, &b), [m, buf, one, two]);
    let (t, gp) = section_head(&mut g, (lanes, &gd, &b));
    let mut v = Vals {
        one,
        two,
        off,
        m,
        buf,
        gp,
        bp: buf,
        gp1: [Vec::new(), Vec::new()],
        rp: buf,
        wp: buf,
        addr: [Vec::new(), Vec::new()],
    };
    sample_loop(&mut g, (lanes, &gd, &b), (t, &mut v));
    skewed_loop(&mut g, (lanes, &gd, &b), (t, &mut v));
    copy_out(&mut g, (lanes, &gd, &b), &v);
    debug_assert_eq!(g.f.blocks.len(), b.slow + 1);
    record_facts(facts, (lanes, &b, &v));
    let tests: Vec<usize> = std::iter::once(a.e).chain(b.c0..b.np).collect();
    crate::guard::mark(g.f, (&tests, b.slow), crate::guard::GuardKind::Disjoint);
}

// TRLC-LINKS: REQ-TC-1241, REQ-TC-1243
/// Pairs every nest the pass takes (at most [`MAX_NESTS`]); returns the outer headers of the
/// copies it left as fallbacks, which the interchange leaves alone.
pub(crate) fn pair_streams(f: &mut Function, facts: &mut Facts) -> BTreeSet<usize> {
    let mut left = BTreeSet::new();
    let mut tried = BTreeSet::new();
    for _ in 0..MAX_NESTS {
        let found = (1..f.blocks.len())
            .filter(|h| !tried.contains(h))
            .find_map(|h| pairing(f, h).map(|p| (h, p)));
        let Some((h, p)) = found else {
            break;
        };
        tried.insert(h);
        *f = p.f;
        left.extend(p.lanes.iter().map(|l| l.n.ho));
        emit(f, &p.lanes, facts);
    }
    left
}

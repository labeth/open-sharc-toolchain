// ENGMODEL-OWNER-UNIT: FU-TC-SIR-MEMOPT
//! Section-major interchange of filter cascades: a sample loop around a section loop that
//! carries one value through the sections,
//!
//! ```text
//!   for (i = i0; i < n; i++) { x = in[i]; for (k = k0; k < K; k++) x = f_k(x, state_k); out[i] = x; }
//! ```
//!
//! becomes a section loop around a sample loop, with `out` as the buffer between sections:
//!
//! ```text
//!   src = in;
//!   for (k = k0; k < K; k++) { for (i = i0; i < n; i++) out[i] = f_k(src[i], state_k); src = out; }
//! ```
//!
//! Each section's state (TDF-II `z1`, `z2`) and coefficients are then loop-invariant words of
//! the inner loop, which [`crate::opt::promote_loop_memory`] keeps in registers: the inner
//! loop is one section's arithmetic per sample (a biquad: five multiplies, the multiplier
//! bound), instead of every section's loads and stores per sample. Every value is computed
//! by the same operations from the same operands as before, so the result is bit-exact.
//!
//! Legality, checked statically where possible and otherwise by a run-time test in front of
//! the interchanged nest (the original nest stays as the fallback):
//!
//! * shape: straight-line blocks; the section loop's trip count `T = K - k0` and every value
//!   except the carried `x` are the same for every sample (they depend neither on `i` nor on
//!   `x`); its memory accesses are at affine addresses `base + a * t + c` of the section
//!   number `t` (pointer induction variables `c += 5`, or `c[k].b0` indexing); every
//!   address of one symbol (`addr @st` however many copies of it the body uses) is one
//!   base, so a state word's load and store are one group: the same word read and written
//!   in its own section is the section's recurrence, not an overlap between sections;
//! * the words section `t` stores are touched by no other section (per base the accessed
//!   offsets fit in one step `a`); then every word's accesses keep their order;
//! * run time: `n - i0 >= 1` and `1 <= T < 2^20`; the spans of the bases that the sections
//!   touch, `out[i0..n]`, the words the original reloads for every sample (the section
//!   count, coefficient and state pointers of a struct) and `in[i0..n]` are pairwise
//!   disjoint where one of them is stored, except that `in` may equal `out` (in-place
//!   processing).
//!
//! The run-time test proves exactly what promotion needs, so the pass returns those facts
//! ([`Facts::assume`]) instead of letting `version_loops` test them again per section.
//!
//! Pass order: after `licm`, before `version_loops` and `promote_loop_memory`. Complete
//! unrolling (`unroll_small_loops`) runs earlier and must not unroll the section loop of a
//! nest this pass matches ([`section_loops`]): the section loop has to keep its trip count
//! to be interchanged (docs/perf.md, "Section-major cascades").

use crate::ir::*;
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// What one run of the pass proved, for the passes after it.
#[derive(Default, Debug)]
pub struct Facts {
    /// Headers of the new loops (section loop and sample loop): already guarded, so
    /// `version_loops` leaves them alone.
    pub headers: Vec<usize>,
    /// (sample-loop header, a section's words, pointer of another access in that loop): proved
    /// disjoint by the run-time test.
    pub assume: Vec<(usize, Words, Value)>,
}

/// The words `[base + lo, base + hi]` that a group of accesses has in one section.
#[derive(Clone, Copy, Debug)]
pub struct Words {
    pub base: Value,
    pub lo: i64,
    pub hi: i64,
}

impl Group {
    // TRLC-LINKS: REQ-TC-211, REQ-TC-570
    /// The group's words of the section where its pointer is `base`.
    pub(crate) fn words(&self, base: Value) -> Words {
        let (lo, hi) = (self.lo, self.hi);
        Words { base, lo, hi }
    }
}

// TRLC-LINKS: REQ-TC-211
/// `SIR_INTERCHANGE_DEBUG=1`: why a candidate nest was not interchanged.
pub(crate) fn fail<T>(why: &str) -> Option<T> {
    if std::env::var_os("SIR_INTERCHANGE_DEBUG").is_some() {
        eprintln!("interchange: no ({})", why);
    }
    None
}

/// An affine value `base + t * coef + off`: `t` is the section number (from 0) or the
/// sample index `i`; `base` a loop-invariant pointer (None for integers).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Lin {
    pub(crate) base: Option<Value>,
    pub(crate) t: i64,
    pub(crate) off: i64,
}

impl Lin {
    // TRLC-LINKS: REQ-TC-211
    pub(crate) fn int(off: i64) -> Lin {
        Lin {
            base: None,
            t: 0,
            off,
        }
    }
    // TRLC-LINKS: REQ-TC-211
    pub(crate) fn add(self, o: Lin, sign: i64) -> Option<Lin> {
        let base = match (self.base, o.base) {
            (b, None) => b,
            (None, Some(b)) if sign == 1 => Some(b),
            _ => return None,
        };
        Some(Lin {
            base,
            t: self.t.checked_add(o.t.checked_mul(sign)?)?,
            off: self.off.checked_add(o.off.checked_mul(sign)?)?,
        })
    }
    // TRLC-LINKS: REQ-TC-211
    pub(crate) fn small(&self) -> bool {
        self.t.abs() <= 1 << 10 && self.off.abs() <= 1 << 20
    }
}

/// A matched nest.
pub(crate) struct Nest {
    /// Outer (sample) header, its entry block and the init of `i`.
    pub(crate) ho: usize,
    pub(crate) e: usize,
    pub(crate) i: Value,
    pub(crate) i0: Value,
    pub(crate) n: Value,
    pub(crate) exit: usize,
    pub(crate) pre: usize,
    /// Section-loop header and its body chain (the last block branches back).
    pub(crate) hk: usize,
    pub(crate) body: Vec<usize>,
    /// Post-section chain back to `ho`.
    pub(crate) post: Vec<usize>,
    /// Index of the carried value among `hk`'s parameters, and of the counter.
    pub(crate) xp: usize,
    pub(crate) kp: usize,
    pub(crate) k0: i64,
    /// The bound: an invariant value, or the address of the invariant word it is reloaded
    /// from in `hk`.
    pub(crate) bound: Bound,
    /// `in` and `out` streams: `base + i + off`.
    pub(crate) inp: Lin,
    pub(crate) out: Lin,
    /// Loads in the pre-section block that are the same for every sample, in order.
    pub(crate) pre_inv: Vec<usize>,
}

#[derive(Clone, Copy)]
pub(crate) enum Bound {
    Val(Value),
    Load(Value, Type),
}

pub(crate) struct Cx<'a> {
    pub(crate) f: &'a Function,
    pub(crate) def: BTreeMap<Value, (usize, usize)>,
    pub(crate) consts: BTreeMap<Value, i64>,
    pub(crate) nest: BTreeSet<usize>,
}

impl Cx<'_> {
    // TRLC-LINKS: REQ-TC-211
    pub(crate) fn inst(&self, v: Value) -> Option<&Inst> {
        self.def.get(&v).map(|(b, k)| &self.f.blocks[*b].insts[*k])
    }
    // TRLC-LINKS: REQ-TC-211
    pub(crate) fn defined_in(&self, v: Value, blocks: &[usize]) -> bool {
        if let Some((b, _)) = self.def.get(&v) {
            return blocks.contains(b);
        }
        blocks.iter().any(|b| self.f.blocks[*b].params.contains(&v))
    }
    // TRLC-LINKS: REQ-TC-211
    pub(crate) fn outside(&self, v: Value) -> bool {
        !self.defined_in(v, &self.nest.iter().copied().collect::<Vec<_>>())
    }
}

/// The address of every section access, by its group key (block, offset).
type AccessAddrs = BTreeMap<(usize, i64), Value>;

// TRLC-LINKS: REQ-TC-211
pub(crate) fn pure(i: &Inst) -> bool {
    !i.op.has_side_effects()
        && !matches!(
            i.op,
            Opcode::Load
                | Opcode::Stack
                | Opcode::CircNew
                | Opcode::CircAdd
                | Opcode::CircPtr
                | Opcode::Call
                | Opcode::CallInd
                | Opcode::Intrin
        )
}

// TRLC-LINKS: REQ-TC-211
/// The straight chain of parameterless single-predecessor blocks from `start` that ends in
/// a branch to `to` (the last block's branch may carry arguments).
pub(crate) fn chain(
    (f, preds): (&Function, &[Vec<Block>]),
    start: usize,
    to: usize,
) -> Option<Vec<usize>> {
    let mut v = Vec::new();
    let mut b = start;
    loop {
        if v.contains(&b) || b == to || v.len() > 32 {
            return fail("chain");
        }
        let t = chain_link((f, preds), b)?;
        v.push(b);
        if t.block.0 as usize == to {
            return Some(v);
        }
        if !t.args.is_empty() {
            return fail("chain arguments");
        }
        b = t.block.0 as usize;
    }
}

// TRLC-LINKS: REQ-TC-211
/// The branch of chain block `b` (parameterless, one predecessor, a plain branch).
fn chain_link<'f>((f, preds): (&'f Function, &[Vec<Block>]), b: usize) -> Option<&'f Target> {
    let blk = &f.blocks[b];
    if !blk.params.is_empty() || preds[b].len() != 1 {
        return fail("chain block");
    }
    let Term::Br(t) = &blk.term else {
        return fail("chain branch");
    };
    Some(t)
}

/// The outer (sample) loop at `ho`: one entry `br ho(i0)`, one latch, header `c = cmp.lt
/// i, n; cbr c, pre(), exit()`.
struct Outer {
    e: usize,
    latch: usize,
    i: Value,
    i0: Value,
    n: Value,
    pre: usize,
    exit: usize,
}

/// The predecessors and the immediate dominators of a function's blocks, computed once for
/// a scan of all its blocks ([`graph`]).
pub(crate) type Graph<'g> = (&'g [Vec<Block>], &'g [Option<Block>]);

// TRLC-LINKS: REQ-TC-052
/// The predecessors and immediate dominators of `f`'s blocks (a [`Graph`]'s contents).
pub(crate) fn graph(f: &Function) -> (Vec<Vec<Block>>, Vec<Option<Block>>) {
    (f.preds(), idoms(f))
}

// TRLC-LINKS: REQ-TC-211
/// The latch and the entry block of `ho` (two predecessors, one dominated by `ho`) and the
/// entry's plain branch.
fn outer_edges<'f>(
    f: &'f Function,
    (preds, idom): Graph,
    ho: usize,
) -> Option<(usize, usize, &'f Target)> {
    if preds[ho].len() != 2 {
        return None;
    }
    let is_latch = |p: &Block| dominates(idom, Block(ho as u32), *p);
    let (lat, ent): (Vec<Block>, Vec<Block>) = preds[ho].iter().partition(|p| is_latch(p));
    let ([latch], [e]) = (lat.as_slice(), ent.as_slice()) else {
        return None;
    };
    let e = e.0 as usize;
    let Term::Br(et) = &f.blocks[e].term else {
        return None;
    };
    Some((latch.0 as usize, e, et))
}

// TRLC-LINKS: REQ-TC-211
/// The header's single `c = cmp.lt` feeding `cbr c, tp, tx`: the compare and both targets.
fn header_lt(hb: &BlockData) -> Option<(&Inst, &Target, &Target)> {
    let ([ci], Term::CondBr(c, tp, tx)) = (hb.insts.as_slice(), &hb.term) else {
        return None;
    };
    let lt = ci.op == Opcode::Cmp && ci.imm == Imm::Cond(Cond::Lt);
    (ci.result == Some(*c) && lt).then_some((ci, tp, tx))
}

// TRLC-LINKS: REQ-TC-211
/// The pre block and the exit of the sample test (targets without arguments, neither the
/// header, the exit without parameters).
fn outer_targets(f: &Function, ho: usize, (tp, tx): (&Target, &Target)) -> Option<(usize, usize)> {
    if !tp.args.is_empty() || !tx.args.is_empty() {
        return None;
    }
    let (pre, exit) = (tp.block.0 as usize, tx.block.0 as usize);
    if pre == ho || exit == ho || !f.blocks[exit].params.is_empty() {
        return fail("outer exit");
    }
    Some((pre, exit))
}

// TRLC-LINKS: REQ-TC-211
fn outer_loop(f: &Function, g: Graph, ho: usize) -> Option<Outer> {
    let (latch, e, et) = outer_edges(f, g, ho)?;
    let hb = &f.blocks[ho];
    if hb.params.len() != 1 || f.ty(hb.params[0]) != Type::I32 || et.block.0 as usize != ho {
        return None;
    }
    let i = hb.params[0];
    let (ci, tp, tx) = header_lt(hb)?;
    if ci.args[0] != i {
        return None;
    }
    let (pre, exit) = outer_targets(f, ho, (tp, tx))?;
    Some(Outer {
        e,
        latch,
        i,
        i0: et.args[0],
        n: ci.args[1],
        pre,
        exit,
    })
}

/// The blocks of the nest: the section header `hk` (entered from `pre` and its latch), its
/// body chain, and the post chain back to `ho`.
struct Shape {
    hk: usize,
    body: Vec<usize>,
    post: Vec<usize>,
}

// TRLC-LINKS: REQ-TC-211
/// The block the pre block (parameterless, one predecessor) branches to.
fn pre_target((f, preds): (&Function, &[Vec<Block>]), pre: usize) -> Option<usize> {
    let pb = &f.blocks[pre];
    if !pb.params.is_empty() || preds[pre].len() != 1 {
        return fail("pre block");
    }
    let Term::Br(kt) = &pb.term else {
        return fail("pre branch");
    };
    Some(kt.block.0 as usize)
}

// TRLC-LINKS: REQ-TC-211
/// The section header after the pre block and its in-loop and exit targets.
fn section_edges<'f>(
    (f, preds): (&'f Function, &[Vec<Block>]),
    ho: usize,
    o: &Outer,
) -> Option<(usize, &'f Target, &'f Target)> {
    let hk = pre_target((f, preds), o.pre)?;
    if hk == ho || hk == o.pre || preds[hk].len() != 2 {
        return fail("section header");
    }
    let Term::CondBr(_, kin, kout) = &f.blocks[hk].term else {
        return fail("section test");
    };
    if !kin.args.is_empty() || !kout.args.is_empty() {
        return fail("section test arguments");
    }
    Some((hk, kin, kout))
}

// TRLC-LINKS: REQ-TC-211
fn nest_shape((f, preds): (&Function, &[Vec<Block>]), ho: usize, o: &Outer) -> Option<Shape> {
    let (hk, kin, kout) = section_edges((f, preds), ho, o)?;
    let body = chain((f, preds), kin.block.0 as usize, hk)?;
    let post0 = kout.block.0 as usize;
    if preds[post0].len() != 1 {
        return fail("post block");
    }
    let post = chain((f, preds), post0, ho)?;
    let blocks: BTreeSet<usize> = [ho, o.pre, hk]
        .into_iter()
        .chain(body.iter().copied())
        .chain(post.iter().copied())
        .collect();
    if blocks.len() != 3 + body.len() + post.len() {
        return fail("blocks shared");
    }
    let from = |b: usize| preds[hk].iter().any(|p| p.0 as usize == b);
    if o.latch != *post.last().unwrap() || !from(o.pre) || !from(*body.last().unwrap()) {
        return fail("latches");
    }
    Some(Shape { hk, body, post })
}

impl<'a> Cx<'a> {
    // TRLC-LINKS: REQ-TC-211
    pub(crate) fn new(f: &'a Function, nest: BTreeSet<usize>) -> Cx<'a> {
        let mut def = BTreeMap::new();
        let mut consts = BTreeMap::new();
        let insts = f.blocks.iter().enumerate().flat_map(|(bi, b)| {
            b.insts
                .iter()
                .enumerate()
                .filter_map(move |(k, inst)| Some((bi, k, inst, inst.result?)))
        });
        for (bi, k, inst, r) in insts {
            def.insert(r, (bi, k));
            if let (Opcode::Const, Imm::Int(v)) = (inst.op, &inst.imm) {
                consts.insert(r, *v);
            }
        }
        Cx {
            f,
            def,
            consts,
            nest,
        }
    }

    // TRLC-LINKS: REQ-TC-211
    /// A value defined in the nest is used after it.
    fn escapes(&self) -> bool {
        let f = self.f;
        let nested: BTreeSet<Value> = self
            .nest
            .iter()
            .flat_map(|b| {
                let blk = &f.blocks[*b];
                blk.params
                    .iter()
                    .copied()
                    .chain(blk.insts.iter().filter_map(|x| x.result))
            })
            .collect();
        f.blocks.iter().enumerate().any(|(bi, b)| {
            !self.nest.contains(&bi)
                && b.insts
                    .iter()
                    .flat_map(|x| x.args.iter().copied())
                    .chain(b.term.uses())
                    .any(|v| nested.contains(&v))
        })
    }

    // TRLC-LINKS: REQ-TC-211
    /// `v` is `add w, 1`.
    fn plus_one(&self, v: Value, w: Value) -> bool {
        self.inst(v).is_some_and(|a| {
            a.op == Opcode::Add && a.args[0] == w && self.consts.get(&a.args[1]) == Some(&1)
        })
    }
}

/// The pre block's values: the same for every sample (`inv`) or depending on `i` (`var`),
/// and the positions of its invariant loads.
struct Pre {
    inv: BTreeSet<Value>,
    var: BTreeSet<Value>,
    loads: Vec<usize>,
}

// TRLC-LINKS: REQ-TC-211
fn classify_pre(pb: &BlockData, i: Value) -> Option<Pre> {
    let mut p = Pre {
        inv: BTreeSet::new(),
        var: [i].into_iter().collect(),
        loads: Vec::new(),
    };
    for (k, x) in pb.insts.iter().enumerate() {
        if x.flags.vol || (x.op != Opcode::Load && !pure(x)) {
            return fail("pre instruction");
        }
        let r = x.result.unwrap();
        if x.args.iter().any(|a| p.var.contains(a)) {
            p.var.insert(r);
            continue;
        }
        p.inv.insert(r);
        if x.op == Opcode::Load {
            p.loads.push(k);
        }
    }
    Some(p)
}

impl Pre {
    // TRLC-LINKS: REQ-TC-211
    fn ok_inv(&self, cx: &Cx, v: Value) -> bool {
        self.inv.contains(&v) || cx.outside(v)
    }
}

// TRLC-LINKS: REQ-TC-211
/// The carried value: the one init argument of the section loop that depends on the sample,
/// a load of the input stream `base + i + off`. Returns its parameter index and the stream.
fn carried(
    (cx, pre): (&Cx, &Pre),
    (init, kb): (&[Value], &BlockData),
    i: Value,
) -> Option<(usize, Lin)> {
    let xs: Vec<usize> = (0..init.len())
        .filter(|k| pre.var.contains(&init[*k]))
        .collect();
    let [xp] = xs.as_slice() else {
        return fail("carried value");
    };
    if !init
        .iter()
        .all(|a| pre.var.contains(a) || pre.ok_inv(cx, *a))
    {
        return fail("init arguments");
    }
    let xt = cx.f.ty(kb.params[*xp]);
    if xt.words() != 1 || matches!(xt, Type::Ptr(_) | Type::Acc | Type::Circ(_)) {
        return fail("carried type");
    }
    let Some(ld) = cx
        .inst(init[*xp])
        .filter(|l| l.op == Opcode::Load && !l.flags.vol)
    else {
        return fail("carried value not a load");
    };
    if ld.ty != Some(xt) {
        return fail("input type");
    }
    Some((*xp, lin_i(cx, ld.args[0], (i, &pre.var))?))
}

// TRLC-LINKS: REQ-TC-211
/// The section test `k < K`, K invariant or reloaded in the header from an invariant word:
/// the bound and the counter's parameter index.
fn section_test(cx: &Cx, pre: &Pre, kb: &BlockData) -> Option<(Bound, usize)> {
    let Term::CondBr(kc, ..) = &kb.term else {
        return None;
    };
    let (bound, c) = match kb.insts.as_slice() {
        [c] if pre.ok_inv(cx, c.args[1]) => (Bound::Val(c.args[1]), c),
        [l, c] if reload((cx, pre), l, c) => (Bound::Load(l.args[0], Type::I32), c),
        _ => return fail("section header instructions"),
    };
    if c.op != Opcode::Cmp || c.imm != Imm::Cond(Cond::Lt) || c.result != Some(*kc) {
        return fail("section test");
    }
    let Some(kp) = kb.params.iter().position(|p| *p == c.args[0]) else {
        return fail("section counter");
    };
    Some((bound, kp))
}

// TRLC-LINKS: REQ-TC-211
/// `l` loads the i32 word that the test `c` compares with, from an invariant address.
fn reload((cx, pre): (&Cx, &Pre), l: &Inst, c: &Inst) -> bool {
    let load = l.op == Opcode::Load && !l.flags.vol && l.ty == Some(Type::I32);
    load && pre.ok_inv(cx, l.args[0]) && l.result == Some(c.args[1])
}

// TRLC-LINKS: REQ-TC-211
/// The counter: an i32 parameter other than x, starting at a constant, stepping by 1. From a
/// start near the end of int the guard's `K - k0` could wrap to a small number of rounds.
fn counter(cx: &Cx, kb: &BlockData, (init, latch, kp): (&[Value], &[Value], usize)) -> Option<i64> {
    if cx.f.ty(kb.params[kp]) != Type::I32 {
        return fail("counter");
    }
    let k0 = *cx.consts.get(&init[kp]).or_else(|| fail("counter start"))?;
    if k0 > 1 << 30 {
        return fail("counter start near the end of int");
    }
    if !cx.plus_one(latch[kp], kb.params[kp]) {
        return fail("counter step");
    }
    Some(k0)
}

// TRLC-LINKS: REQ-TC-211
/// The body is straight-line code over the section's parameters and invariants, with no
/// effects other than non-volatile loads and stores.
fn body_ok((cx, pre): (&Cx, &Pre), kb: &BlockData, body: &[usize]) -> bool {
    let mut seen: BTreeSet<Value> = kb.params.iter().copied().collect();
    for x in body.iter().flat_map(|b| cx.f.blocks[*b].insts.iter()) {
        let mem = matches!(x.op, Opcode::Load | Opcode::Store);
        if x.flags.vol || !(mem || pure(x)) {
            return fail::<()>("body instruction").is_some();
        }
        if !x
            .args
            .iter()
            .all(|a| seen.contains(a) || pre.ok_inv(cx, *a))
        {
            return fail::<()>("body operand").is_some();
        }
        seen.extend(x.result);
    }
    true
}

// TRLC-LINKS: REQ-TC-211
/// The post chain: pure code, one store of x to `out + i`, and `i + 1` back to the header.
/// Returns the output stream.
fn post_store((cx, pre): (&Cx, &Pre), post: &[usize], (x, i): (Value, Value)) -> Option<Lin> {
    let mut out = Vec::new();
    for s in post.iter().flat_map(|b| cx.f.blocks[*b].insts.iter()) {
        match s.op {
            Opcode::Store if !s.flags.vol && s.args[1] == x => {
                out.push(lin_i(cx, s.args[0], (i, &pre.var))?)
            }
            _ if pure(s) => {}
            _ => return fail("post instruction"),
        }
    }
    let Term::Br(bt) = &cx.f.blocks[*post.last().unwrap()].term else {
        return None;
    };
    let ([out], true) = (out.as_slice(), cx.plus_one(bt.args[0], i)) else {
        return fail("post chain");
    };
    Some(*out)
}

/// The section loop of a nest: the carried value's parameter and input stream, the bound,
/// the counter's parameter and its start.
struct Section {
    xp: usize,
    inp: Lin,
    bound: Bound,
    kp: usize,
    k0: i64,
}

// TRLC-LINKS: REQ-TC-211
/// The section loop of the nest `(o, sh)`, its body straight-line.
fn section(cx: &Cx, pre: &Pre, (o, sh): (&Outer, &Shape)) -> Option<Section> {
    let f = cx.f;
    let kb = &f.blocks[sh.hk];
    let Term::Br(kt) = &f.blocks[o.pre].term else {
        return None;
    };
    let (xp, inp) = carried((cx, pre), (&kt.args, kb), o.i)?;
    let (bound, kp) = section_test(cx, pre, kb)?;
    let Term::Br(lt) = &f.blocks[*sh.body.last().unwrap()].term else {
        return None;
    };
    if kp == xp {
        return fail("counter");
    }
    let k0 = counter(cx, kb, (&kt.args, &lt.args, kp))?;
    if !body_ok((cx, pre), kb, &sh.body) {
        return None;
    }
    Some(Section {
        xp,
        inp,
        bound,
        kp,
        k0,
    })
}

// TRLC-LINKS: REQ-TC-211
/// A stream `base + i + off`: one word per sample from a known base.
fn unit_stream(l: &Lin) -> bool {
    l.t == 1 && l.base.is_some()
}

// TRLC-LINKS: REQ-TC-211
/// The nest with outer header `ho`, if the pass matches one; `g`: [`graph`] of `f`.
pub(crate) fn find(f: &Function, g: Graph, ho: usize) -> Option<Nest> {
    let o = outer_loop(f, g, ho)?;
    let sh = nest_shape((f, g.0), ho, &o)?;
    let nest = [ho, o.pre, sh.hk]
        .into_iter()
        .chain(sh.body.iter().copied())
        .chain(sh.post.iter().copied())
        .collect();
    let cx = Cx::new(f, nest);
    if !cx.outside(o.n) || !cx.outside(o.i0) {
        return fail("outer bound");
    }
    if cx.escapes() {
        return fail("value used after the nest");
    }
    let pre = classify_pre(&f.blocks[o.pre], o.i)?;
    let Section {
        xp,
        inp,
        bound,
        kp,
        k0,
    } = section(&cx, &pre, (&o, &sh))?;
    let out = post_store((&cx, &pre), &sh.post, (f.blocks[sh.hk].params[xp], o.i))?;
    if !unit_stream(&inp) || !unit_stream(&out) {
        return fail("streams");
    }
    Some(Nest {
        ho,
        e: o.e,
        i: o.i,
        i0: o.i0,
        n: o.n,
        exit: o.exit,
        pre: o.pre,
        hk: sh.hk,
        body: sh.body,
        post: sh.post,
        xp,
        kp,
        k0,
        bound,
        inp,
        out,
        pre_inv: pre.loads,
    })
}

// TRLC-LINKS: REQ-TC-211
/// `v` as `base + i + off` over the sample index `i` (`var`: values depending on `i`; the
/// base must be the same for every sample).
fn lin_i(cx: &Cx, v: Value, (i, var): (Value, &BTreeSet<Value>)) -> Option<Lin> {
    lin(cx, (v, 0), &mut |w| {
        if w == i {
            Some(Lin {
                base: None,
                t: 1,
                off: 0,
            })
        } else if !var.contains(&w) && cx.outside(w) && matches!(cx.f.ty(w), Type::Ptr(_)) {
            Some(Lin {
                base: Some(w),
                t: 0,
                off: 0,
            })
        } else {
            None
        }
    })
}

// TRLC-LINKS: REQ-TC-211
/// Affine evaluation through `add`, `sub`, `mul` by a constant, `shl` by a constant and
/// `ptradd`; `leaf` gives the leaves (constants are handled here).
fn lin(
    cx: &Cx,
    (v, depth): (Value, u32),
    leaf: &mut dyn FnMut(Value) -> Option<Lin>,
) -> Option<Lin> {
    if depth > 16 {
        return None;
    }
    if let Some(c) = cx.consts.get(&v) {
        return Some(Lin::int(*c));
    }
    let Some(x) = cx.inst(v) else {
        return leaf(v);
    };
    // Sum (1), difference (-1) or product (0); anything else is a leaf.
    let i32 = cx.f.ty(v) == Type::I32;
    let sign = match x.op {
        Opcode::PtrAdd | Opcode::Add => 1,
        Opcode::Sub if i32 => -1,
        Opcode::Mul | Opcode::Shl if i32 => 0,
        _ => return leaf(v),
    };
    let a = lin(cx, (x.args[0], depth + 1), leaf)?;
    let b = lin(cx, (x.args[1], depth + 1), leaf)?;
    let r = if sign == 0 {
        scaled(x.op, a, b)?
    } else {
        a.add(b, sign)?
    };
    r.small().then_some(r)
}

// TRLC-LINKS: REQ-TC-211
/// `a * b` or `a << b` where one side is a constant (a shift by 0..=10).
fn scaled(op: Opcode, a: Lin, b: Lin) -> Option<Lin> {
    let (p, c) = match (a.base, a.t, b.base, b.t) {
        (None, 0, None, _) if op == Opcode::Mul => (b, a.off),
        (None, _, None, 0) if op == Opcode::Mul => (a, b.off),
        (None, _, None, 0) if (0..=10).contains(&b.off) => (a, 1i64 << b.off),
        _ => return None,
    };
    Some(Lin {
        base: None,
        t: p.t.checked_mul(c)?,
        off: p.off.checked_mul(c)?,
    })
}

/// The accesses of a section through one base pointer: step per section, word offsets
/// `lo..=hi`, any store.
#[derive(Clone)]
pub(crate) struct Group {
    pub(crate) base: Value,
    pub(crate) step: i64,
    pub(crate) lo: i64,
    pub(crate) hi: i64,
    pub(crate) store: bool,
}

/// One memory access of a section: affine address, words, store.
pub(crate) struct Acc {
    pub(crate) lin: Lin,
    pub(crate) words: i64,
    pub(crate) store: bool,
}

/// A span of words `[lo, hi]` checked at run time: (low address, high address, stored).
pub(crate) type Span = (Value, Value, bool);

/// Builds instructions in the guard.
pub(crate) struct Gen<'a> {
    pub(crate) f: &'a mut Function,
    pub(crate) out: Vec<Inst>,
}

impl Gen<'_> {
    // TRLC-LINKS: REQ-TC-240
    pub(crate) fn op(&mut self, (ty, op, imm): (Type, Opcode, Imm), args: Vec<Value>) -> Value {
        let r = self.f.new_value(ty);
        self.out.push(Inst {
            result: Some(r),
            ty: Some(ty),
            op,
            flags: Flags::default(),
            imm,
            args,
        });
        r
    }
    // TRLC-LINKS: REQ-TC-240
    pub(crate) fn int(&mut self, n: i64) -> Value {
        self.op((Type::I32, Opcode::Const, Imm::Int(n)), vec![])
    }
    // TRLC-LINKS: REQ-TC-240
    pub(crate) fn cmp(&mut self, c: Cond, a: Value, b: Value) -> Value {
        self.op((Type::I1, Opcode::Cmp, Imm::Cond(c)), vec![a, b])
    }
    // TRLC-LINKS: REQ-TC-240
    pub(crate) fn ptradd(&mut self, p: Value, n: Value) -> Value {
        let t = self.f.ty(p);
        self.op((t, Opcode::PtrAdd, Imm::None), vec![p, n])
    }
    // TRLC-LINKS: REQ-TC-240
    pub(crate) fn take(&mut self) -> Vec<Inst> {
        std::mem::take(&mut self.out)
    }
}

// TRLC-LINKS: REQ-TC-211
/// Section loops of nests the pass would match (their headers): complete unrolling leaves
/// them alone.
pub fn section_loops(f: &Function) -> BTreeSet<usize> {
    let (preds, idom) = graph(f);
    (1..f.blocks.len())
        .filter_map(|h| find(f, (&preds, &idom), h).map(|n| n.hk))
        .collect()
}

// TRLC-LINKS: REQ-TC-211
/// Interchanges every matching nest (at most 4 per function); see the module comment.
pub fn interchange(f: &mut Function) -> Facts {
    let mut facts = Facts::default();
    let mut tried: BTreeSet<usize> = BTreeSet::new();
    for _ in 0..4 {
        // The graph of the function as it is now (a transform changes it).
        let (preds, idom) = graph(f);
        let g = (preds.as_slice(), idom.as_slice());
        let Some(n) = (1..f.blocks.len())
            .filter(|h| !tried.contains(h))
            .find_map(|h| find(f, g, h))
        else {
            break;
        };
        tried.insert(n.ho);
        let _ = transform(f, &n, &mut facts);
    }
    if crate::wavefront::enabled(f) {
        crate::wavefront::interchange_section_major(f, &mut facts);
    }
    facts
}

/// What the section's accesses and the latch allow, found before anything is changed.
pub(crate) struct Plan {
    pub(crate) kb: BlockData,
    pub(crate) init: Vec<Value>,
    pub(crate) latch: Vec<Value>,
    pub(crate) accs: Vec<(usize, usize, Acc)>,
    pub(crate) groups: Vec<Group>,
    /// Words the original reloads per sample: (base, lowest offset, highest offset).
    pub(crate) words: Vec<(Value, i64, i64)>,
    /// The pure body instructions that compute the next section's parameters, in order.
    pub(crate) chain: Vec<Inst>,
}

// TRLC-LINKS: REQ-TC-211
/// Section parameters that are affine in the section number t: the counter (k0 + t) and
/// pointer induction variables `p + s` with a constant s.
fn section_ivs(
    cx: &Cx,
    n: &Nest,
    (kb, init, latch): (&BlockData, &[Value], &[Value]),
) -> BTreeMap<Value, Lin> {
    let mut ivs = BTreeMap::new();
    ivs.insert(
        kb.params[n.kp],
        Lin {
            base: None,
            t: 1,
            off: n.k0,
        },
    );
    for (j, p) in kb.params.iter().enumerate() {
        if j == n.xp || j == n.kp || !matches!(cx.f.ty(*p), Type::Ptr(_)) {
            continue;
        }
        let step = cx
            .inst(latch[j])
            .filter(|a| a.op == Opcode::PtrAdd && a.args[0] == *p)
            .and_then(|a| cx.consts.get(&a.args[1]));
        if let Some(s) = step {
            ivs.insert(
                *p,
                Lin {
                    base: Some(init[j]),
                    t: *s,
                    off: 0,
                },
            );
        }
    }
    ivs
}

// TRLC-LINKS: REQ-TC-211, REQ-TC-1160
/// The body's loads and stores with their addresses as `base + step * t + offset`; the
/// addresses of one symbol share one base.
fn section_accesses(
    cx: &Cx,
    n: &Nest,
    ivs: &BTreeMap<Value, Lin>,
) -> Option<Vec<(usize, usize, Acc)>> {
    let f = cx.f;
    let pre_vals: BTreeSet<Value> = f.blocks[n.pre]
        .insts
        .iter()
        .filter_map(|x| x.result)
        .collect();
    let inv_ptr = |w: Value| {
        let inv = matches!(f.ty(w), Type::Ptr(_)) && (pre_vals.contains(&w) || cx.outside(w));
        inv.then_some(Lin {
            base: Some(w),
            t: 0,
            off: 0,
        })
    };
    // One base per symbol: every `addr @sym+off` of the accesses is `rep + (off - rep_off)`
    // for the first one met, so the words of one array are one group whichever copy of its
    // address an access uses (else a load group and a store group of the same words would
    // need a run-time test that can never pass).
    let mut reps: BTreeMap<String, (Value, i64)> = BTreeMap::new();
    // Test switch `interchange_group_per_value`: one group per address value, as before
    // REQ-TC-1160 (with its run-time test left out, the state is not carried).
    let split = crate::opt::inject::on("interchange_group_per_value");
    let mut canon = |l: Lin| {
        let Some(Inst {
            op: Opcode::Addr,
            imm: Imm::Sym(s, off),
            ..
        }) = l.base.and_then(|b| cx.inst(b)).filter(|_| !split)
        else {
            return l;
        };
        let (rep, rep_off) = *reps.entry(s.clone()).or_insert((l.base.unwrap(), *off));
        Lin {
            base: Some(rep),
            t: l.t,
            off: l.off + off - rep_off,
        }
    };
    let mut accs = Vec::new();
    for (b, j, x) in body_copy(f, n) {
        let Some((addr, words, store)) = access_of(f, &x) else {
            continue;
        };
        let mut leaf = |w: Value| ivs.get(&w).copied().or_else(|| inv_ptr(w)).map(&mut canon);
        let lin = lin(cx, (addr, 0), &mut leaf).or_else(|| fail("section address"))?;
        if lin.base.is_none() {
            return fail("absolute address");
        }
        accs.push((b, j, Acc { lin, words, store }));
    }
    Some(accs)
}

// TRLC-LINKS: REQ-TC-211
/// A load's or store's address, words and whether it stores.
fn access_of(f: &Function, x: &Inst) -> Option<(Value, i64, bool)> {
    match x.op {
        Opcode::Load => Some((x.args[0], x.ty.unwrap().words() as i64, false)),
        Opcode::Store => Some((x.args[0], f.ty(x.args[1]).words() as i64, true)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-211
/// A group whose words of different sections may meet: a downward step, or a stored group
/// whose words do not fit in one step.
pub(crate) fn overlaps(g: &Group) -> bool {
    if g.step < 0 {
        return true;
    }
    g.store && (g.step == 0 || g.hi - g.lo + 1 > g.step)
}

// TRLC-LINKS: REQ-TC-211
/// The accesses per base: one step; a stored base's words lie within one step.
pub(crate) fn section_groups(accs: &[(usize, usize, Acc)]) -> Option<Vec<Group>> {
    let mut groups: Vec<Group> = Vec::new();
    for (_, _, a) in accs {
        let b = a.lin.base.unwrap();
        let (lo, hi) = (a.lin.off, a.lin.off + a.words - 1);
        match groups.iter_mut().find(|g| g.base == b) {
            Some(g) if g.step != a.lin.t => return fail("steps differ"),
            Some(g) => {
                g.lo = g.lo.min(lo);
                g.hi = g.hi.max(hi);
                g.store |= a.store;
            }
            None => groups.push(Group {
                base: b,
                step: a.lin.t,
                lo,
                hi,
                store: a.store,
            }),
        }
    }
    if groups.iter().any(overlaps) {
        return fail("section words overlap");
    }
    Some(groups)
}

// TRLC-LINKS: REQ-TC-211
/// Words the original reads for every sample (the bound and the pre block's invariant loads)
/// as `base + off` with a base defined before the nest, merged per base.
fn reloaded_words(cx: &Cx, n: &Nest) -> Option<Vec<(Value, i64, i64)>> {
    let f = cx.f;
    let mut words: Vec<(Value, i64, i64)> = Vec::new();
    for (a, why) in reloaded_addrs(f, n)? {
        let mut leaf = |w: Value| {
            (matches!(f.ty(w), Type::Ptr(_)) && cx.outside(w)).then_some(Lin {
                base: Some(w),
                t: 0,
                off: 0,
            })
        };
        let Some(Lin {
            base: Some(b),
            t: 0,
            off,
        }) = lin(cx, (a, 0), &mut leaf)
        else {
            return fail(why);
        };
        merge_word(&mut words, b, off);
    }
    Some(words)
}

// TRLC-LINKS: REQ-TC-211
/// The addresses the original reloads for every sample, with what each is for.
fn reloaded_addrs(f: &Function, n: &Nest) -> Option<Vec<(Value, &'static str)>> {
    let mut addrs = Vec::new();
    if let Bound::Load(a, _) = n.bound {
        addrs.push((a, "bound address"));
    }
    for j in &n.pre_inv {
        let x = &f.blocks[n.pre].insts[*j];
        if x.ty.unwrap().words() != 1 {
            return fail("invariant load address");
        }
        addrs.push((x.args[0], "invariant load address"));
    }
    Some(addrs)
}

// TRLC-LINKS: REQ-TC-211
/// Word `off` of base `b` added to the per-base ranges `words`.
fn merge_word(words: &mut Vec<(Value, i64, i64)>, b: Value, off: i64) {
    match words.iter_mut().find(|x| x.0 == b) {
        Some(x) => {
            x.1 = x.1.min(off);
            x.2 = x.2.max(off);
        }
        None => words.push((b, off, off)),
    }
}

// TRLC-LINKS: REQ-TC-211
/// The pre block's instructions that the guard copies: the same for every sample.
pub(crate) fn pre_copies(cx: &Cx, n: &Nest) -> Vec<Inst> {
    let mut known: BTreeSet<Value> = BTreeSet::new();
    let mut out = Vec::new();
    for x in &cx.f.blocks[n.pre].insts {
        let invariant = x.args.iter().all(|a| known.contains(a) || cx.outside(*a))
            && (pure(x) || x.op == Opcode::Load);
        if invariant && !x.args.contains(&n.i) {
            known.insert(x.result.unwrap());
            out.push(x.clone());
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-211
/// The pure body instructions that give the next section's parameters (except x), in
/// program order; `None` if one depends on x or is not pure.
fn latch_chain(cx: &Cx, n: &Nest, (kb, latch): (&BlockData, &[Value])) -> Option<Vec<Inst>> {
    // Section parameters and the pre block's copied values are there already.
    let mut known: BTreeSet<Value> = pre_copies(cx, n).iter().filter_map(|x| x.result).collect();
    known.extend(kb.params.iter().copied());
    let xparam = kb.params[n.xp];
    let mut stack: Vec<Value> = (0..kb.params.len())
        .filter(|j| *j != n.xp)
        .map(|j| latch[j])
        .collect();
    let mut order: Vec<(usize, usize)> = Vec::new();
    while let Some(v) = stack.pop() {
        if v == xparam {
            return fail("latch depends on the carried value");
        }
        let done = cx.def.get(&v).is_some_and(|d| order.contains(d));
        if known.contains(&v) || cx.outside(v) || done {
            continue;
        }
        let Some(&(b, j)) = cx.def.get(&v).filter(|(b, _)| n.body.contains(b)) else {
            return fail("latch value");
        };
        let x = &cx.f.blocks[b].insts[j];
        if !pure(x) {
            return fail("latch value not pure");
        }
        order.push((b, j));
        stack.extend(x.args.iter().copied());
    }
    let pos = |(b, j): (usize, usize)| (n.body.iter().position(|x| *x == b).unwrap(), j);
    order.sort_by_key(|x| pos(*x));
    Some(
        order
            .iter()
            .map(|(b, j)| cx.f.blocks[*b].insts[*j].clone())
            .collect(),
    )
}

// TRLC-LINKS: REQ-TC-211
pub(crate) fn plan(cx: &Cx, n: &Nest) -> Option<Plan> {
    let f = cx.f;
    let kb = f.blocks[n.hk].clone();
    let Term::Br(init) = &f.blocks[n.pre].term else {
        return None;
    };
    let Term::Br(latch) = &f.blocks[*n.body.last().unwrap()].term else {
        return None;
    };
    let ivs = section_ivs(cx, n, (&kb, &init.args, &latch.args));
    let accs = section_accesses(cx, n, &ivs)?;
    let groups = section_groups(&accs)?;
    let words = reloaded_words(cx, n)?;
    let chain = latch_chain(cx, n, (&kb, &latch.args))?;
    Some(Plan {
        kb,
        init: init.args.clone(),
        latch: latch.args.clone(),
        accs,
        groups,
        words,
        chain,
    })
}

#[derive(Clone, Copy)]
pub(crate) enum Next {
    Chk(usize),
    Fast,
    Slow,
}

/// The run-time test in front of the interchanged nest.
struct Guard {
    /// Appended to the entry block: N = n - i0 and the test N < 1.
    entry: Vec<Inst>,
    few: Value,
    /// Test blocks: (instructions, condition, target if true, target if false).
    chks: Vec<(Vec<Inst>, Value, Next, Next)>,
    /// The pre block's invariant values: original to the guard's copy.
    vmap: BTreeMap<Value, Value>,
    /// The section bound K.
    kk: Value,
}

// TRLC-LINKS: REQ-TC-211
pub(crate) fn mapped(v: Value, map: &BTreeMap<Value, Value>) -> Value {
    *map.get(&v).unwrap_or(&v)
}

// TRLC-LINKS: REQ-TC-211
/// Builds the guard: at least one sample, fewer than 2^20; the pre block's invariant values
/// and the bound; 1 <= T < 2^20; the spans pairwise disjoint where one is stored, the input
/// equal to or disjoint from the output.
fn build_guard(g: &mut Gen, cx: &Cx, (n, p): (&Nest, &Plan)) -> Guard {
    let nn = g.op((Type::I32, Opcode::Sub, Imm::None), vec![n.n, n.i0]);
    let one = g.int(1);
    let lim = g.int(1 << 20);
    let few = g.cmp(Cond::Lt, nn, one);
    let entry = g.take();
    let mut chks = Vec::new();
    let small = g.cmp(Cond::Lt, nn, lim);
    chks.push((g.take(), small, Next::Chk(1), Next::Slow));
    let mut vmap = BTreeMap::new();
    for x in pre_copies(cx, n) {
        let mut y = x.clone();
        for a in &mut y.args {
            *a = mapped(*a, &vmap);
        }
        let r = x.result.unwrap();
        let nr = g.f.new_value(g.f.ty(r));
        y.result = Some(nr);
        vmap.insert(r, nr);
        g.out.push(y);
    }
    let kk = match n.bound {
        Bound::Val(v) => mapped(v, &vmap),
        Bound::Load(a, t) => g.op((t, Opcode::Load, Imm::None), vec![mapped(a, &vmap)]),
    };
    let k0v = g.int(n.k0);
    let tt = g.op((Type::I32, Opcode::Sub, Imm::None), vec![kk, k0v]);
    let none = g.cmp(Cond::Lt, tt, one);
    chks.push((g.take(), none, Next::Slow, Next::Chk(2)));
    let tsmall = g.cmp(Cond::Lt, tt, lim);
    let t1 = g.op((Type::I32, Opcode::Sub, Imm::None), vec![tt, one]);
    let pairs = span_pairs(g, (cx, n, p), (&vmap, t1));
    chks.push((g.take(), tsmall, Next::Chk(3), Next::Slow));
    pair_tests(g, &pairs, &mut chks);
    Guard {
        entry,
        few,
        chks,
        vmap,
        kk,
    }
}

// TRLC-LINKS: REQ-TC-211
/// The spans as guard values and the pairs that need a test: (span, span, may be equal).
fn span_pairs(
    g: &mut Gen,
    (cx, n, p): (&Cx, &Nest, &Plan),
    (vmap, t1): (&BTreeMap<Value, Value>, Value),
) -> Vec<(Span, Span, bool)> {
    let spans: Vec<(Value, Span)> = p
        .groups
        .iter()
        .map(|gr| (gr.base, group_span(g, gr, (vmap, t1))))
        .collect();
    let inp = (n.inp.base.unwrap(), stream(g, n, (n.inp, false)));
    let out = (n.out.base.unwrap(), stream(g, n, (n.out, true)));
    let wspans: Vec<(Value, Span)> = p
        .words
        .iter()
        .map(|&(b, lo, hi)| (b, word_span(g, b, (lo, hi))))
        .collect();
    let obj = crate::opt::object_of(cx.f);
    let mut pairs = Vec::new();
    let mut need = |a: (Value, Span), b: (Value, Span), eq_ok: bool| {
        if (a.1 .2 || b.1 .2) && !crate::opt::distinct_objects(&obj, a.0, b.0) {
            pairs.push((a.1, b.1, eq_ok));
        }
    };
    for (x, a) in spans.iter().enumerate() {
        for b in &spans[x + 1..] {
            need(*a, *b, false);
        }
        need(out, *a, false);
        need(inp, *a, false);
        for w in &wspans {
            need(*w, *a, false);
        }
    }
    for w in &wspans {
        need(out, *w, false);
    }
    need(inp, out, true);
    // Test switch: the run-time disjointness test left out.
    if crate::opt::inject::on("interchange_no_alias_test") {
        pairs.clear();
    }
    pairs
}

// TRLC-LINKS: REQ-TC-211
/// A group's span `[base + lo, base + step * (T - 1) + hi]`, `t1` = T - 1.
pub(crate) fn group_span(
    g: &mut Gen,
    gr: &Group,
    (vmap, t1): (&BTreeMap<Value, Value>, Value),
) -> Span {
    let b = mapped(gr.base, vmap);
    let lo_c = g.int(gr.lo);
    let lo = g.ptradd(b, lo_c);
    let st = g.int(gr.step);
    let ext = g.op((Type::I32, Opcode::Mul, Imm::None), vec![t1, st]);
    let hi_c = g.int(gr.hi);
    let ext2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![ext, hi_c]);
    let hi = g.ptradd(b, ext2);
    (lo, hi, gr.store)
}

// TRLC-LINKS: REQ-TC-211
/// The span `[b + lo, b + hi]` of reloaded words (never stored).
fn word_span(g: &mut Gen, b: Value, (lo, hi): (i64, i64)) -> Span {
    let c = g.int(lo);
    let l = g.ptradd(b, c);
    let c = g.int(hi);
    let h = g.ptradd(b, c);
    (l, h, false)
}

// TRLC-LINKS: REQ-TC-211
/// A stream's span `[base + off + i0, base + off + n - 1]`.
fn stream(g: &mut Gen, n: &Nest, (l, stored): (Lin, bool)) -> Span {
    let b = l.base.unwrap();
    let c = g.int(l.off);
    let s = g.op((Type::I32, Opcode::Add, Imm::None), vec![n.i0, c]);
    let lo = g.ptradd(b, s);
    let c1 = g.int(l.off - 1);
    let s1 = g.op((Type::I32, Opcode::Add, Imm::None), vec![n.n, c1]);
    let hi = g.ptradd(b, s1);
    (lo, hi, stored)
}

// TRLC-LINKS: REQ-TC-211
/// Two compares per pair (`a` wholly below `b`, or above), an equality test first where the
/// two may be equal; the last passing test goes to the interchanged nest.
pub(crate) fn pair_tests(
    g: &mut Gen,
    pairs: &[(Span, Span, bool)],
    chks: &mut Vec<(Vec<Inst>, Value, Next, Next)>,
) {
    for (q, pair) in pairs.iter().enumerate() {
        push_pair(g, chks, (pair, q + 1 == pairs.len()));
    }
    // Without pairs the last check block goes to the fast path.
    if let (true, Some(l)) = (pairs.is_empty(), chks.last_mut()) {
        l.2 = Next::Fast;
    }
}

// TRLC-LINKS: REQ-TC-211
/// The checks of one pair; a passing check goes to the next pair's first (or, for the
/// `last` pair, to the fast path).
fn push_pair(
    g: &mut Gen,
    chks: &mut Vec<(Vec<Inst>, Value, Next, Next)>,
    (&(a, b, eq_ok), last): (&(Span, Span, bool), bool),
) {
    let next_pair = Next::Chk(chks.len() + 2 + usize::from(eq_ok));
    let ok = if last { Next::Fast } else { next_pair };
    if eq_ok {
        let c = g.cmp(Cond::Eq, a.0, b.0);
        let here = chks.len();
        chks.push((g.take(), c, ok, Next::Chk(here + 1)));
    }
    let c = g.cmp(Cond::Lt, a.1, b.0);
    let here = chks.len();
    chks.push((g.take(), c, ok, Next::Chk(here + 1)));
    let c = g.cmp(Cond::Lt, b.1, a.0);
    chks.push((g.take(), c, ok, Next::Slow));
}

/// The interchanged nest's blocks (before placement) and the values the facts name.
struct NewNest {
    np: Vec<Inst>,
    kh_params: Vec<Value>,
    kh_init: Vec<Value>,
    kh: Vec<Inst>,
    kc: Value,
    ip: Vec<Inst>,
    iv: Value,
    ih: Vec<Inst>,
    ic: Value,
    ib: Vec<Inst>,
    iv2: Value,
    kl: Vec<Inst>,
    kh_next: Vec<Value>,
    gp: Vec<Value>,
    a_o: Value,
    a_s: Value,
}

/// The section loop's parameters: the copies `khp` of the section parameters except x, the
/// group pointers `gp` and `src`, with their initial values.
struct KhParams {
    khp: BTreeMap<Value, Value>,
    params: Vec<Value>,
    init: Vec<Value>,
    gp: Vec<Value>,
    src: Value,
}

// TRLC-LINKS: REQ-TC-211
/// New values for the section loop's parameters (in order: the parameters except x, the
/// group pointers, src) and their initial values through the guard's map.
fn kh_params(g: &mut Gen, (p, nonx): (&Plan, &[usize]), (gd, src0): (&Guard, Value)) -> KhParams {
    let kb = &p.kb;
    let mut khp: BTreeMap<Value, Value> = BTreeMap::new();
    let (mut params, mut init) = (Vec::new(), Vec::new());
    for j in nonx {
        let q = kb.params[*j];
        let v = g.f.new_value(g.f.ty(q));
        khp.insert(q, v);
        params.push(v);
        init.push(mapped(p.init[*j], &gd.vmap));
    }
    let mut gp: Vec<Value> = Vec::new();
    for gr in &p.groups {
        let v = g.f.new_value(g.f.ty(gr.base));
        gp.push(v);
        params.push(v);
        init.push(mapped(gr.base, &gd.vmap));
    }
    let src = g.f.new_value(g.f.ty(src0));
    params.push(src);
    init.push(src0);
    KhParams {
        khp,
        params,
        init,
        gp,
        src,
    }
}

/// The sample loop's blocks IP, IH, IB and the values the facts and the latch name.
struct SampleLoop {
    ip: Vec<Inst>,
    iv: Value,
    ih: Vec<Inst>,
    ic: Value,
    ib: Vec<Inst>,
    iv2: Value,
    a_o: Value,
    a_s: Value,
}

// TRLC-LINKS: REQ-TC-211
/// The sample loop over one section: IP computes the access addresses, IH tests i < n, IB
/// loads x from `src`, runs the section and stores to `outp`.
fn sample_loop(
    g: &mut Gen,
    (sec, base_map, gp): (&Sec, &BTreeMap<Value, Value>, &[Value]),
    (n, src, outp): (&Nest, Value, Value),
) -> SampleLoop {
    let addr_a = sec.addrs(g, gp);
    let ip = g.take();
    let iv = g.f.new_value(Type::I32);
    let a_s = g.ptradd(src, iv);
    let xv = g.op((g.f.ty(sec.xparam), Opcode::Load, Imm::None), vec![a_s]);
    let yv = sec.emit(g, (base_map, &addr_a), xv);
    let a_o = g.ptradd(outp, iv);
    store(&mut g.out, a_o, yv);
    let one_i = g.int(1);
    let iv2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![iv, one_i]);
    let ib = g.take();
    let ic = g.cmp(Cond::Lt, iv, n.n);
    let ih = g.take();
    SampleLoop {
        ip,
        iv,
        ih,
        ic,
        ib,
        iv2,
        a_o,
        a_s,
    }
}

// TRLC-LINKS: REQ-TC-211
/// The next section's input: the previous section's output (`outp`), or with the test
/// switch `interchange_src_stays_in` the input `src` again.
fn next_src(src: Value, outp: Value) -> Value {
    if crate::opt::inject::on("interchange_src_stays_in") {
        src
    } else {
        outp
    }
}

// TRLC-LINKS: REQ-TC-211
/// Section loop KH(params except x, group pointers, src) around the sample loop IH/IB; the
/// section latch KL steps every parameter one section and sets src = out.
fn build_nest(g: &mut Gen, (n, p): (&Nest, &Plan), gd: &Guard) -> NewNest {
    let kb = &p.kb;
    let nonx: Vec<usize> = (0..kb.params.len()).filter(|j| *j != n.xp).collect();
    let src0 = stream_base(g, n.inp);
    let outp = stream_base(g, n.out);
    let np = g.take();
    let k = kh_params(g, (p, &nonx), (gd, src0));
    let body_insts = body_copy(g.f, n);
    let acc_at = access_slots(p);
    let sec = Sec {
        body: &body_insts,
        acc_at: &acc_at,
        chain: &p.chain,
        nonx: &nonx,
        latch: &p.latch,
        xparam: kb.params[n.xp],
        params: &kb.params,
    };
    let kc = g.cmp(Cond::Lt, k.khp[&kb.params[n.kp]], gd.kk);
    let kh = g.take();
    let mut base_map = gd.vmap.clone();
    base_map.extend(k.khp.iter().map(|(a, b)| (*a, *b)));
    let sl = sample_loop(g, (&sec, &base_map, &k.gp), (n, k.src, outp));
    let (mut kh_next, _) = sec.step(g, &base_map);
    kh_next.extend(step_groups(g, (&p.groups, &k.gp), 1));
    kh_next.push(next_src(k.src, outp));
    let kl = g.take();
    NewNest {
        np,
        kh_params: k.params,
        kh_init: k.init,
        kh,
        kc,
        ip: sl.ip,
        iv: sl.iv,
        ih: sl.ih,
        ic: sl.ic,
        ib: sl.ib,
        iv2: sl.iv2,
        kl,
        kh_next,
        gp: k.gp,
        a_o: sl.a_o,
        a_s: sl.a_s,
    }
}

// TRLC-LINKS: REQ-TC-211
/// `base + off` of a stream `base + i + off`.
fn stream_base(g: &mut Gen, l: Lin) -> Value {
    let c = g.int(l.off);
    g.ptradd(l.base.unwrap(), c)
}

// TRLC-LINKS: REQ-TC-211
/// The body instructions to copy, with their block and position.
pub(crate) fn body_copy(f: &Function, n: &Nest) -> Vec<(usize, usize, Inst)> {
    n.body
        .iter()
        .flat_map(|b| {
            f.blocks[*b]
                .insts
                .iter()
                .enumerate()
                .map(move |(j, x)| (*b, j, x.clone()))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-211
/// Where each access goes: (group, offset).
pub(crate) fn access_slots(p: &Plan) -> BTreeMap<(usize, usize), (usize, i64)> {
    p.accs
        .iter()
        .map(|(b, j, a)| {
            let gi = p
                .groups
                .iter()
                .position(|g| Some(g.base) == a.lin.base)
                .unwrap();
            ((*b, *j), (gi, a.lin.off))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-211
/// Places the guard and the nest: the entry block tests N, the test blocks, NP, KH, IP, IH,
/// IB, KL, the exit stub and the fallback stub to the original nest. Records the new loops
/// and what the test proved.
fn place(f: &mut Function, (n, p, facts): (&Nest, &Plan, &mut Facts), (gd, nn): (Guard, NewNest)) {
    let c0 = f.blocks.len();
    let np = c0 + gd.chks.len();
    let (kh, ip, ih, ib, kl, xn, slow) = (np + 1, np + 2, np + 3, np + 4, np + 5, np + 6, np + 7);
    let tgt = |b: usize, args: Vec<Value>| Target {
        block: Block(b as u32),
        args,
    };
    let blk = |nx: Next| match nx {
        Next::Chk(k) => c0 + k,
        Next::Fast => np,
        Next::Slow => slow,
    };
    f.blocks[n.e].insts.extend(gd.entry);
    f.blocks[n.e].term = Term::CondBr(gd.few, tgt(slow, vec![]), tgt(c0, vec![]));
    f.blocks[n.e].prob = None;
    let mut push = |params: Vec<Value>, insts: Vec<Inst>, term: Term| {
        f.blocks.push(BlockData {
            params,
            insts,
            term,
            loop_count: None,
            prob: None,
            wcet_guard: None,
            private: Vec::new(),
        });
    };
    for (insts, c, t, x) in gd.chks {
        push(
            vec![],
            insts,
            Term::CondBr(c, tgt(blk(t), vec![]), tgt(blk(x), vec![])),
        );
    }
    push(vec![], nn.np, Term::Br(tgt(kh, nn.kh_init)));
    push(
        nn.kh_params,
        nn.kh,
        Term::CondBr(nn.kc, tgt(ip, vec![]), tgt(xn, vec![])),
    );
    push(vec![], nn.ip, Term::Br(tgt(ih, vec![n.i0])));
    push(
        vec![nn.iv],
        nn.ih,
        Term::CondBr(nn.ic, tgt(ib, vec![]), tgt(kl, vec![])),
    );
    push(vec![], nn.ib, Term::Br(tgt(ih, vec![nn.iv2])));
    push(vec![], nn.kl, Term::Br(tgt(kh, nn.kh_next)));
    push(vec![], vec![], Term::Br(tgt(n.exit, vec![])));
    push(vec![], vec![], Term::Br(tgt(n.ho, vec![n.i0])));
    let tests: Vec<usize> = std::iter::once(n.e).chain(c0..np).collect();
    crate::guard::mark(f, (&tests, slow), crate::guard::GuardKind::Disjoint);
    facts.headers.extend([kh, ih]);
    // Proved disjoint by the test (or by distinct objects): each group's words against the
    // other accesses of the sample loop.
    for x in 0..nn.gp.len() {
        facts
            .assume
            .extend(group_facts(p, (&nn.gp, nn.a_o, nn.a_s), (ih, x)));
    }
}

// TRLC-LINKS: REQ-TC-211
/// What the test proved for group `x` (pointers `gp`, output and input addresses `a_o`,
/// `a_s`) in the sample loop `ih`: disjoint from every other
/// group when either stores, from the output stream, and from the input stream if it stores.
fn group_facts(
    p: &Plan,
    (gp, a_o, a_s): (&[Value], Value, Value),
    (ih, x): (usize, usize),
) -> Vec<(usize, Words, Value)> {
    let gx = p.groups[x].words(gp[x]);
    let stores = |y: usize| p.groups[y].store;
    let mut v: Vec<(usize, Words, Value)> = (0..gp.len())
        .filter(|y| *y != x && (stores(x) || stores(*y)))
        .map(|y| (ih, gx, gp[y]))
        .collect();
    v.push((ih, gx, a_o));
    if stores(x) {
        v.push((ih, gx, a_s));
    }
    v
}

// TRLC-LINKS: REQ-TC-211
/// Checks the section accesses and builds the guarded interchanged nest; `None` (nothing
/// changed) if the accesses do not allow it.
fn transform(f: &mut Function, n: &Nest, facts: &mut Facts) -> Option<()> {
    let nest = [n.ho, n.pre, n.hk]
        .into_iter()
        .chain(n.body.iter().chain(&n.post).copied())
        .collect();
    let fc = f.clone();
    let cx = Cx::new(&fc, nest);
    let p = plan(&cx, n)?;
    if crate::wavefront::enabled(f) && crate::wavefront::from_sample_major(f, &cx, (n, &p, facts)) {
        return Some(());
    }
    let mut g = Gen { f, out: Vec::new() };
    let gd = build_guard(&mut g, &cx, (n, &p));
    let nn = build_nest(&mut g, (n, &p), &gd);
    place(f, (n, &p, facts), (gd, nn));
    Some(())
}

// TRLC-LINKS: REQ-TC-211
pub(crate) fn store(v: &mut Vec<Inst>, a: Value, x: Value) {
    v.push(Inst {
        result: None,
        ty: None,
        op: Opcode::Store,
        flags: Flags::default(),
        imm: Imm::None,
        args: vec![a, x],
    });
}

// TRLC-LINKS: REQ-TC-211
/// The group pointers `steps` sections on.
fn step_groups(g: &mut Gen, (groups, gp): (&[Group], &[Value]), steps: i64) -> Vec<Value> {
    groups
        .iter()
        .zip(gp)
        .map(|(gr, p)| {
            if gr.step == 0 {
                *p
            } else {
                let c = g.int(gr.step * steps);
                g.ptradd(*p, c)
            }
        })
        .collect()
}

/// One section of the matched nest, to copy: its body, where its accesses go (group,
/// offset), and the pure chain that gives the next section's parameters.
struct Sec<'a> {
    body: &'a [(usize, usize, Inst)],
    acc_at: &'a BTreeMap<(usize, usize), (usize, i64)>,
    chain: &'a [Inst],
    nonx: &'a [usize],
    latch: &'a [Value],
    xparam: Value,
    params: &'a [Value],
}

impl Sec<'_> {
    // TRLC-LINKS: REQ-TC-211
    /// The word addresses of a section whose group pointers are `gp`.
    fn addrs(&self, g: &mut Gen, gp: &[Value]) -> BTreeMap<(usize, i64), Value> {
        let mut out = BTreeMap::new();
        for (gi, off) in self.acc_at.values() {
            if out.contains_key(&(*gi, *off)) {
                continue;
            }
            let c = g.int(*off);
            let a = g.ptradd(gp[*gi], c);
            out.insert((*gi, *off), a);
        }
        out
    }

    // TRLC-LINKS: REQ-TC-211
    /// Copies the body with the section parameters (and invariants) mapped by `map`, the
    /// carried value `x`, accesses at `addr`; returns the section's output.
    fn emit(
        &self,
        g: &mut Gen,
        (map, addr): (&BTreeMap<Value, Value>, &AccessAddrs),
        x: Value,
    ) -> Value {
        let mut bm = map.clone();
        bm.insert(self.xparam, x);
        for (b, j, inst) in self.body {
            let mut y = inst.clone();
            for a in &mut y.args {
                *a = mapped(*a, &bm);
            }
            if let Some(key) = self.acc_at.get(&(*b, *j)) {
                y.args[0] = addr[key];
            }
            if let Some(r) = inst.result {
                let nr = g.f.new_value(g.f.ty(r));
                bm.insert(r, nr);
                y.result = Some(nr);
            }
            g.out.push(y);
        }
        let y = self.latch[self.params.iter().position(|p| *p == self.xparam).unwrap()];
        mapped(y, &bm)
    }

    // TRLC-LINKS: REQ-TC-211
    /// The next section's parameters (except x) from this one's (`map`): the latch chain
    /// copied. Returns them in parameter order and the map for the next section.
    fn step(
        &self,
        g: &mut Gen,
        map: &BTreeMap<Value, Value>,
    ) -> (Vec<Value>, BTreeMap<Value, Value>) {
        let mut lm = map.clone();
        for inst in self.chain {
            let mut y = inst.clone();
            for a in &mut y.args {
                *a = mapped(*a, &lm);
            }
            let r = inst.result.unwrap();
            let nr = g.f.new_value(g.f.ty(r));
            lm.insert(r, nr);
            y.result = Some(nr);
            g.out.push(y);
        }
        let next: Vec<Value> = self
            .nonx
            .iter()
            .map(|j| mapped(self.latch[*j], &lm))
            .collect();
        let mut nm = map.clone();
        for (j, nv) in self.nonx.iter().zip(&next) {
            nm.insert(self.params[*j], *nv);
        }
        (next, nm)
    }
}

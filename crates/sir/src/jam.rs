// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Unroll-and-jam by two (outer-loop vectorisation for the SHARC's two processing elements):
//! an outer loop around one inner loop runs two of its iterations per pass, the two inner
//! loops fused into one whose body does iteration `o`'s work and then iteration `o + 1`'s.
//!
//! Every value is computed by exactly the operations of the original iteration, in their
//! original order (each iteration's inner loop still runs its own body in order), so the
//! result is bit-exact for any operation, float sums included. The backend then runs the two
//! halves of the fused body in PEx and PEy (sharc-cc `slp`, SIMD mode, PGR 3-40..3-42):
//! two output channels of a layer, two samples of a filter.
//!
//! Shape (each part straight-line blocks):
//!
//! ```text
//!   H(params): cond -> Pre / exit      Pre -> IH(init)      IH(iparams): cond -> IB / Post
//!   IB ... -> IH(latch)                Post ... -> H(next)
//! ```
//!
//! becomes, with the original loop kept for the last odd iteration:
//!
//! ```text
//!   H: cond -> J / exit
//!   J: p1 = next(params); cond(p1) -> JP / Pre        (iteration o + 1 exists?)
//!   JP: Pre(params); Pre(p1) -> IHJ(init0, init1)
//!   IHJ(i0, i1): cond(i0) -> IBJ / PostJ
//!   IBJ: IB(i0); IB(i1) -> IHJ(latch0, latch1)
//!   PostJ: Post(params); Post(p1) -> H(next(p1))
//! ```
//!
//! Conditions: the outer step `next` and the outer condition are pure functions of the
//! header parameters (induction variables, no loads); the inner loop's trip count is the
//! same for both iterations (its condition depends only on values computed the same way in
//! both: no outer parameter, no load); no calls, volatile accesses or stack slots; stores
//! only in Post. The fused order moves Pre and the inner loop of iteration `o + 1` before
//! the stores of iteration `o`: each such load must provably miss each such store (different
//! global objects, or the same base at different constant offsets).

use crate::ir::*;
use crate::jamdep;
use crate::opt::{def_of, linear};
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// The loop nest found at one outer header.
struct Nest {
    h: usize,
    /// H's in-loop successor is the then-target.
    h_then: bool,
    pre: Vec<usize>,
    ih: usize,
    ih_then: bool,
    ib: Vec<usize>,
    post: Vec<usize>,
}

// TRLC-LINKS: REQ-TC-210
/// `SIR_JAM_DEBUG=1`: why a candidate was not jammed (source line of the check).
fn fail<T>(line: u32) -> Option<T> {
    if std::env::var_os("SIR_JAM_DEBUG").is_some() {
        eprintln!("jam: no ({})", line);
    }
    None
}

// TRLC-LINKS: REQ-TC-210
fn br_target(t: &Term) -> Option<&Target> {
    match t {
        Term::Br(x) => Some(x),
        _ => None,
    }
}

/// The control flow of a function under search: the function and its predecessor lists.
struct Cfg<'a> {
    f: &'a Function,
    preds: Vec<Vec<Block>>,
}

impl Cfg<'_> {
    // TRLC-LINKS: REQ-TC-210
    /// A parameterless block with a single predecessor.
    fn plain(&self, b: usize) -> bool {
        self.f.blocks[b].params.is_empty() && self.preds[b].len() == 1
    }
    // TRLC-LINKS: REQ-TC-210
    /// A chain of parameterless single-predecessor blocks from `start`, following plain
    /// branches without arguments, until a branch to `stop` (or one with arguments); returns
    /// the chain and its last block.
    fn chain(&self, start: usize, stop: usize) -> Option<Vec<usize>> {
        let mut v = Vec::new();
        let mut b = start;
        loop {
            if !self.chain_link(&v, b, stop) {
                return fail(line!());
            }
            v.push(b);
            let t = br_target(&self.f.blocks[b].term)?;
            if t.block.0 as usize == stop {
                return Some(v);
            }
            b = plain_next(t)?;
        }
    }
    // TRLC-LINKS: REQ-TC-210
    /// `b` can extend the chain `v` towards `stop`: new, not `stop`, at most 17 blocks, plain.
    fn chain_link(&self, v: &[usize], b: usize, stop: usize) -> bool {
        let fresh = !v.contains(&b) && b != stop;
        fresh && v.len() <= 16 && self.plain(b)
    }
    // TRLC-LINKS: REQ-TC-210
    /// The only latch of the loop at header `h` (a header with another predecessor).
    fn single_latch(&self, h: usize) -> Option<usize> {
        let idom = idoms(self.f);
        let latches: Vec<usize> = self.preds[h]
            .iter()
            .map(|p| p.0 as usize)
            .filter(|p| dominates(&idom, Block(h as u32), Block(*p as u32)))
            .collect();
        if latches.len() != 1 || self.preds[h].len() < 2 {
            return fail(line!());
        }
        Some(latches[0])
    }
    // TRLC-LINKS: REQ-TC-210
    /// The pre chain from `start` up to the inner header (a block with parameters or two
    /// predecessors): the chain and the inner header.
    fn pre_chain(&self, start: usize) -> Option<(Vec<usize>, usize)> {
        let mut pre = Vec::new();
        let mut b = start;
        loop {
            if !self.plain(b) || pre.len() > 16 {
                return None;
            }
            pre.push(b);
            let t = br_target(&self.f.blocks[b].term)?;
            let nb = t.block.0 as usize;
            if !self.f.blocks[nb].params.is_empty() || self.preds[nb].len() == 2 {
                return Some((pre, nb));
            }
            if !t.args.is_empty() {
                return None;
            }
            b = nb;
        }
    }
    // TRLC-LINKS: REQ-TC-210
    /// The nest whose outer loop at `o.h` enters its body through `inner`.
    fn nest_at(&self, o: Outer, inner: &Target) -> Option<Nest> {
        if !inner.args.is_empty() {
            return None;
        }
        let (pre, ih) = self.pre_chain(inner.block.0 as usize)?;
        if ih == o.h || self.preds[ih].len() != 2 {
            return None;
        }
        let Term::CondBr(_, it, ie) = &self.f.blocks[ih].term else {
            return None;
        };
        let o = Outer { pre, ih, ..o };
        [(true, it, ie), (false, ie, it)]
            .into_iter()
            .find_map(|(ih_then, ibt, pt)| self.inner_at(&o, ih_then, (ibt, pt)))
    }
    // TRLC-LINKS: REQ-TC-210
    /// The nest with the inner loop body entered through `ibt` and left through `pt`.
    fn inner_at(&self, o: &Outer, ih_then: bool, (ibt, pt): (&Target, &Target)) -> Option<Nest> {
        if !ibt.args.is_empty() || !pt.args.is_empty() {
            return None;
        }
        let ib = self.chain(ibt.block.0 as usize, o.ih)?;
        let post = self.chain(pt.block.0 as usize, o.h)?;
        if *post.last().unwrap() != o.latch {
            return None;
        }
        // The inner latch is the end of the IB chain; the other predecessor of IH is
        // the end of Pre.
        let ends: BTreeSet<usize> = [*ib.last().unwrap(), *o.pre.last().unwrap()].into();
        let ok_preds: BTreeSet<usize> = self.preds[o.ih].iter().map(|p| p.0 as usize).collect();
        if ok_preds != ends {
            return None;
        }
        Some(Nest {
            h: o.h,
            h_then: o.h_then,
            pre: o.pre.clone(),
            ih: o.ih,
            ih_then,
            ib,
            post,
        })
    }
}

/// The outer loop of a nest being found: header, its in-loop side, latch, pre chain and
/// inner header.
struct Outer {
    h: usize,
    h_then: bool,
    latch: usize,
    pre: Vec<usize>,
    ih: usize,
}

// TRLC-LINKS: REQ-TC-210
/// The target of a plain branch without arguments (none with arguments).
fn plain_next(t: &Target) -> Option<usize> {
    if !t.args.is_empty() {
        return fail(line!());
    }
    Some(t.block.0 as usize)
}

// TRLC-LINKS: REQ-TC-210
/// The loop nest with outer header `h`, if it has the shape this pass jams.
fn find(f: &Function, h: usize) -> Option<Nest> {
    let cfg = Cfg {
        f,
        preds: f.preds(),
    };
    let latch = cfg.single_latch(h)?;
    let Term::CondBr(_, t, e) = &f.blocks[h].term else {
        return fail(line!());
    };
    // The in-loop successor is the one that reaches the latch; try both.
    [(true, t), (false, e)]
        .into_iter()
        .find_map(|(h_then, inner)| {
            let o = Outer {
                h,
                h_then,
                latch,
                pre: Vec::new(),
                ih: 0,
            };
            cfg.nest_at(o, inner)
        })
}

// TRLC-LINKS: REQ-TC-210
fn args_of(f: &Function, b: usize) -> Vec<Value> {
    br_target(&f.blocks[b].term)
        .map(|t| t.args.clone())
        .unwrap_or_default()
}

// TRLC-LINKS: REQ-TC-240
/// The global a pointer certainly points into (through `addr`, `ptradd` and block
/// parameters whose every incoming value points into it).
pub(crate) fn root(f: &Function, v: Value, seen: &mut BTreeSet<Value>) -> Option<String> {
    if !seen.insert(v) {
        return Some(String::new()); // a cycle: neutral (decided by the other inputs)
    }
    if let Some(at) = def_of(f, v) {
        return inst_root(f, at, seen);
    }
    // A block parameter: every incoming value.
    let (b, k) = f
        .blocks
        .iter()
        .enumerate()
        .find_map(|(b, blk)| blk.params.iter().position(|p| *p == v).map(|k| (b, k)))?;
    if b == 0 {
        return fail(line!());
    }
    let mut r = String::new();
    for x in incoming(f, (b, k)) {
        r = merge_root(r, root(f, x, seen)?)?;
    }
    Some(r).filter(|s| !s.is_empty())
}

// TRLC-LINKS: REQ-TC-240
/// The root of the instruction result at `at` (block, index): `addr` gives its symbol,
/// `ptradd` its base's root.
fn inst_root(f: &Function, at: (usize, usize), seen: &mut BTreeSet<Value>) -> Option<String> {
    let i = &f.blocks[at.0].insts[at.1];
    match (i.op, &i.imm) {
        (Opcode::Addr, Imm::Sym(s, _)) => Some(s.clone()),
        (Opcode::PtrAdd, _) => root(f, i.args[0], seen),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-240
/// The values that branches pass to parameter `bk.1` of block `bk.0`, in block order.
fn incoming(f: &Function, bk: (usize, usize)) -> Vec<Value> {
    let (b, k) = bk;
    f.blocks
        .iter()
        .flat_map(|blk| blk.term.targets())
        .filter(|t| t.block.0 as usize == b)
        .map(|t| t.args[k])
        .collect()
}

// TRLC-LINKS: REQ-TC-240
/// The root so far (empty: none yet) with one more incoming root (empty: a cycle); none if
/// they differ.
fn merge_root(r: String, x: String) -> Option<String> {
    if r.is_empty() {
        return Some(x);
    }
    if x.is_empty() || r == x {
        return Some(r);
    }
    None
}

// TRLC-LINKS: REQ-TC-210
/// Values defined in the given blocks (parameters and instruction results).
fn defined_in(f: &Function, blocks: &[usize]) -> BTreeSet<Value> {
    let mut s = BTreeSet::new();
    for b in blocks {
        s.extend(f.blocks[*b].params.iter().copied());
        s.extend(f.blocks[*b].insts.iter().filter_map(|i| i.result));
    }
    s
}

// TRLC-LINKS: REQ-TC-210
/// The instructions (block, index) computing `vs` from values outside `inside`, all pure;
/// `stop` values count as inputs. `None` if a load, a side effect or another value of
/// `inside` (not computed by an instruction) is needed.
fn closure(
    f: &Function,
    vs: &[Value],
    (inside, stop): (&BTreeSet<Value>, &BTreeSet<Value>),
) -> Option<Vec<(usize, usize)>> {
    let mut need: Vec<(usize, usize)> = Vec::new();
    let mut work: Vec<Value> = vs.to_vec();
    let mut seen = BTreeSet::new();
    while let Some(v) = work.pop() {
        if !seen.insert(v) || stop.contains(&v) || !inside.contains(&v) {
            continue;
        }
        let (b, k) = def_of(f, v)?;
        let i = &f.blocks[b].insts[k];
        if !pure_inst(i) {
            return fail(line!());
        }
        need.push((b, k));
        work.extend(i.args.iter().copied());
    }
    // Program order.
    need.sort();
    Some(need)
}

// TRLC-LINKS: REQ-TC-210
/// No side effect, load, stack slot or volatile access.
fn pure_inst(i: &Inst) -> bool {
    let mem = matches!(i.op, Opcode::Load | Opcode::Stack) || i.flags.vol;
    !i.op.has_side_effects() && !mem
}

// TRLC-LINKS: REQ-TC-240
/// Clones instructions with fresh results, mapping arguments through `map` (extended).
pub(crate) fn clone_insts(
    f: &mut Function,
    src: &[(usize, usize)],
    map: &mut BTreeMap<Value, Value>,
) -> Vec<Inst> {
    let mut out = Vec::new();
    for (b, k) in src {
        let mut i = f.blocks[*b].insts[*k].clone();
        for a in &mut i.args {
            *a = *map.get(a).unwrap_or(a);
        }
        if let Some(r) = i.result {
            let n = f.new_value(f.ty(r));
            map.insert(r, n);
            i.result = Some(n);
        }
        out.push(i);
    }
    out
}

// TRLC-LINKS: REQ-TC-210
fn block_insts(f: &Function, blocks: &[usize]) -> Vec<(usize, usize)> {
    blocks
        .iter()
        .flat_map(|b| (0..f.blocks[*b].insts.len()).map(move |k| (*b, k)))
        .collect()
}

// TRLC-LINKS: REQ-TC-210
fn mapped(map: &BTreeMap<Value, Value>, v: &[Value]) -> Vec<Value> {
    v.iter().map(|a| *map.get(a).unwrap_or(a)).collect()
}

// TRLC-LINKS: REQ-TC-240, REQ-TC-241, REQ-TC-495, REQ-TC-561, REQ-TC-562
/// Jams the nest `n` (by four on SHARC+ when eligible, else by two) if every check passes
/// (the function is unchanged otherwise).
fn try_jam(f: &mut Function, n: &Nest) -> Option<()> {
    let plan = check_nest(f, n)?;
    let (k, guard) = choose_factor(f, n, &plan)?;
    Lanes { f, plan: &plan }.share_all()?;
    let (split, direct) = build(f, n, (&plan, &guard, k));
    if let Some(s) = split {
        if let Some(copy_cj) = crate::jamsplit::split(f, &s) {
            crate::jamloop::counted_outer(f, &copy_cj);
        }
    } else if guard.is_none() {
        crate::jamloop::counted_outer(f, &direct);
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-240, REQ-TC-561
/// Picks jam factor 4 (on SHARC+ for compact float reductions whose alias check is static
/// or hoistable) or 2, with its dependence guard.
fn choose_factor(f: &Function, n: &Nest, plan: &Plan) -> Option<(usize, Option<jamdep::Guard>)> {
    let parts = plan.parts(n);
    if let Some(g4) = try_four(f, n, (plan, &parts)) {
        return Some((4, g4));
    }
    let Some(guard) = jamdep::plan_k(f, &parts, 2) else {
        return fail(line!());
    };
    Some((2, guard))
}

// TRLC-LINKS: REQ-TC-561
/// Dependence guard for a 4-way jam when SHARC+ eligibility and hoistability hold.
fn try_four(
    f: &Function,
    n: &Nest,
    (plan, parts): (&Plan, &jamdep::Parts),
) -> Option<Option<jamdep::Guard>> {
    let eligible = crate::jamloop::want_four(
        f,
        (n.h, n.h_then, &n.ib),
        (&plan.iparams, &plan.ctl, &plan.shift),
    );
    if !eligible {
        return None;
    }
    let g4 = jamdep::plan_k(f, parts, 4)?;
    let hoistable = g4
        .as_ref()
        .is_none_or(|g| crate::jamhoist::can_hoist(f, g, parts));
    hoistable.then_some(g4)
}

/// What the checks of a nest found, for building the jammed copy.
struct Plan {
    hparams: Vec<Value>,
    iparams: Vec<Value>,
    /// The outer step: the header arguments from the end of Post, and their computation.
    next: Vec<Value>,
    next_c: Vec<(usize, usize)>,
    /// The outer condition and the header's computations.
    hc: Value,
    cond_c: Vec<(usize, usize)>,
    /// The inner condition, the inner parameters' initial and latch values, and the inner
    /// parameters that control the inner trip count.
    ic: Value,
    init: Vec<Value>,
    latch: Vec<Value>,
    ctl: BTreeSet<usize>,
    /// The inner header, then the inner body.
    in_loop: Vec<usize>,
    shift: jamdep::Shift,
}

impl Plan {
    // TRLC-LINKS: REQ-TC-210, REQ-TC-421
    /// The parts of the nest for the memory checks of crate::jamdep.
    fn parts<'a>(&'a self, n: &'a Nest) -> jamdep::Parts<'a> {
        jamdep::Parts {
            h: n.h,
            pre: &n.pre,
            in_loop: &self.in_loop,
            post: &n.post,
            iparams: &self.iparams,
            init: &self.init,
            latch: &self.latch,
            shift: &self.shift,
            cont: n.ih_then.then_some(self.ic),
            outer: n.h_then.then_some(self.hc),
        }
    }
}

// TRLC-LINKS: REQ-TC-210
/// The checks of the nest `n` that need no memory analysis: the body's operations, the
/// outer step and condition, and an inner trip count independent of the outer iteration.
fn check_nest(f: &Function, n: &Nest) -> Option<Plan> {
    let hparams = f.blocks[n.h].params.clone();
    let iparams = f.blocks[n.ih].params.clone();
    let body: Vec<usize> = [n.h]
        .iter()
        .chain(&n.pre)
        .chain([&n.ih])
        .chain(&n.ib)
        .chain(&n.post)
        .copied()
        .collect();
    let inside = defined_in(f, &body);
    let hset: BTreeSet<Value> = hparams.iter().copied().collect();
    body_ok(f, n, &body)?;
    // Outer step and condition: pure functions of the header parameters.
    let next = args_of(f, *n.post.last().unwrap());
    let next_c = closure(f, &next, (&inside, &hset))?;
    let (hc, cond_c) = header_cond(f, n.h)?;
    let Term::CondBr(ic, ..) = f.blocks[n.ih].term.clone() else {
        return fail(line!());
    };
    let init = args_of(f, *n.pre.last().unwrap());
    let latch = args_of(f, *n.ib.last().unwrap());
    let inner = Inner {
        f,
        inside: &inside,
        hset: &hset,
        iparams: &iparams,
        init_latch: (&init, &latch),
    };
    let ctl = inner.control(ic)?;
    Some(Plan {
        shift: jamdep::Shift::new(f, &hparams, &next),
        in_loop: [n.ih].iter().chain(&n.ib).copied().collect(),
        hparams,
        iparams,
        next,
        next_c,
        hc,
        cond_c,
        ic,
        init,
        latch,
        ctl,
    })
}

// TRLC-LINKS: REQ-TC-210, REQ-TC-241
/// No calls, volatile accesses, stack slots or wide accesses; stores only in Post.
fn body_ok(f: &Function, n: &Nest, body: &[usize]) -> Option<()> {
    for b in body {
        for i in &f.blocks[*b].insts {
            jam_inst_ok(f, n, (*b, i))?;
        }
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-210, REQ-TC-241
/// Instruction `bi.1` of block `bi.0` may be jammed.
fn jam_inst_ok(f: &Function, n: &Nest, bi: (usize, &Inst)) -> Option<()> {
    let (b, i) = bi;
    let call = matches!(
        i.op,
        Opcode::Call | Opcode::CallInd | Opcode::Intrin | Opcode::Stack
    );
    if call || i.flags.vol {
        return fail(line!());
    }
    let words = |v: Value| f.ty(v).words();
    let ok = match i.op {
        Opcode::Store => !n.pre.contains(&b) && b != n.h && words(i.args[1]) == 1,
        Opcode::Load => words(i.result.unwrap()) == 1,
        _ => true,
    };
    ok.then_some(())
}

// TRLC-LINKS: REQ-TC-210
/// The outer condition and the header's computations (repeated for o + 1), which must be
/// pure.
fn header_cond(f: &Function, h: usize) -> Option<(Value, Vec<(usize, usize)>)> {
    let Term::CondBr(hc, ..) = f.blocks[h].term.clone() else {
        return fail(line!());
    };
    if f.blocks[h]
        .insts
        .iter()
        .any(|i| i.op.has_side_effects() || matches!(i.op, Opcode::Load | Opcode::Stack))
    {
        return fail(line!());
    }
    Some((hc, block_insts(f, &[h])))
}

/// The inner loop's control: what the inner condition depends on.
struct Inner<'a> {
    f: &'a Function,
    inside: &'a BTreeSet<Value>,
    hset: &'a BTreeSet<Value>,
    iparams: &'a [Value],
    init_latch: (&'a [Value], &'a [Value]),
}

impl Inner<'_> {
    // TRLC-LINKS: REQ-TC-210
    /// Inner trip count independent of the outer iteration: the inner condition `ic`,
    /// through the inner parameters it reaches (their initial and latch values), needs no
    /// outer parameter and no load. Returns those inner parameters.
    fn control(&self, ic: Value) -> Option<BTreeSet<usize>> {
        let (init, latch) = self.init_latch;
        let mut ctl: BTreeSet<usize> = BTreeSet::new();
        let mut work = vec![ic];
        let mut seen = BTreeSet::new();
        while let Some(v) = work.pop() {
            if !seen.insert(v) {
                continue;
            }
            if self.hset.contains(&v) {
                return fail(line!());
            }
            if let Some(k) = self.iparams.iter().position(|p| *p == v) {
                let first = ctl.insert(k);
                work.extend(first.then(|| [init[k], latch[k]]).into_iter().flatten());
                continue;
            }
            work.extend(self.operands(v)?);
        }
        Some(ctl)
    }
    // TRLC-LINKS: REQ-TC-210
    /// The operands of the instruction in the loop that defines `v` (none for a value from
    /// outside); none if that is a load or has a side effect.
    fn operands(&self, v: Value) -> Option<Vec<Value>> {
        if !self.inside.contains(&v) {
            return Some(Vec::new());
        }
        let (b, k) = def_of(self.f, v)?;
        let i = &self.f.blocks[b].insts[k];
        if i.op.has_side_effects() || i.op == Opcode::Load {
            return fail(line!());
        }
        Some(i.args.clone())
    }
}

/// The lane forms of the inner loop's accesses.
struct Lanes<'a> {
    f: &'a Function,
    plan: &'a Plan,
}

impl Lanes<'_> {
    // TRLC-LINKS: REQ-TC-241
    /// Worth it only if the processing elements can share the fused loop: every inner-loop
    /// load of iteration o + 1 reads the same word as iteration o's (a broadcast) or the next
    /// one (the implicit PEy word), at the first iteration and hence at every one (both lanes
    /// step their pointers alike).
    fn share_all(&self) -> Option<()> {
        let f = self.f;
        let accesses: Vec<&Inst> = self
            .plan
            .in_loop
            .iter()
            .flat_map(|b| &f.blocks[*b].insts)
            .filter(|i| matches!(i.op, Opcode::Load | Opcode::Store))
            .collect();
        for i in &accesses {
            let l = linear(f, i.args[0], 8);
            let (a0, a1) = (self.ip_lin(l.clone(), false), self.ip_lin(l, true));
            if !lanes_share(i.op, (&a0, &a1)) {
                return fail(line!());
            }
        }
        if accesses.is_empty() {
            return fail(line!());
        }
        Some(())
    }
    // TRLC-LINKS: REQ-TC-241
    /// The linear form `l` with the inner parameters replaced by their initial values, in
    /// lane 0 or (`lane1`) shifted to iteration o + 1.
    fn ip_lin(&self, l: jamdep::Lin, lane1: bool) -> jamdep::Lin {
        let mut out: BTreeMap<Value, u32> = BTreeMap::new();
        let mut c = l.1;
        for (leaf, m) in l.0 {
            let sub = self.leaf_lin(leaf, lane1);
            add_scaled(&mut out, sub.0, m);
            c = c.wrapping_add(sub.1.wrapping_mul(m));
        }
        out.retain(|_, m| *m != 0);
        (out, c)
    }
    // TRLC-LINKS: REQ-TC-241
    /// One leaf of a linear form: an inner parameter's initial value or the leaf itself, in
    /// lane 0 or (`lane1`) shifted to iteration o + 1.
    fn leaf_lin(&self, leaf: Value, lane1: bool) -> jamdep::Lin {
        let p = self.plan;
        let x = match p.iparams.iter().position(|q| *q == leaf) {
            Some(k) => linear(self.f, p.init[k], 8),
            None => (BTreeMap::from([(leaf, 1u32)]), 0),
        };
        if lane1 {
            p.shift.apply(x)
        } else {
            x
        }
    }
}

// TRLC-LINKS: REQ-TC-241
/// Adds `m` times the terms `terms` to `out` (wrapping).
fn add_scaled(out: &mut BTreeMap<Value, u32>, terms: BTreeMap<Value, u32>, m: u32) {
    for (x, y) in terms {
        let e = out.entry(x).or_insert(0);
        *e = e.wrapping_add(y.wrapping_mul(m));
    }
}

/// The blocks of the jammed copy.
struct NewBlocks {
    j: usize,
    jp: usize,
    ihj: usize,
    ibj: usize,
    postj: usize,
}

/// The jammed copy being built: the nest, its plan, jam factor `k` (2 or 4), the new
/// blocks and the lane maps (`lanes[0]` the header's own values, `lanes[m]` iteration
/// `o + m`).
struct Jam<'a> {
    n: &'a Nest,
    p: &'a Plan,
    k: usize,
    nb: NewBlocks,
    lanes: Vec<jamdep::Map>,
    /// The hoisted test's choice in JP, if any: (fused entry, fallback, outer entry, test).
    hoist: Option<Hoist>,
}

/// What a hoisted test left in JP: the fused loop's entry block, the fallback block, the
/// outer loop's entry block (where the test is computed) and the test's value.
type Hoist = (usize, usize, usize, Value);

// TRLC-LINKS: REQ-TC-210, REQ-TC-495, REQ-TC-561, REQ-TC-562
/// Builds the `k`-way jammed copy of `n` and enters it from the outer header; returns the
/// hoisted-split descriptor (if any) and the direct [`crate::jamloop::CountedJam`].
fn build(
    f: &mut Function,
    n: &Nest,
    (p, guard, k): (&Plan, &Option<jamdep::Guard>, usize),
) -> (Option<crate::jamsplit::Split>, crate::jamloop::CountedJam) {
    let mut add = || f.add_block().0 as usize;
    let nb = NewBlocks {
        j: add(),
        jp: add(),
        ihj: add(),
        ibj: add(),
        postj: add(),
    };
    let mut jam = Jam {
        n,
        p,
        k,
        nb,
        lanes: vec![BTreeMap::new()],
        hoist: None,
    };
    jam.j(f);
    let ips = jam.jp(f, guard);
    jam.ihj(f, &ips);
    jam.ibj(f);
    jam.postj(f);
    // H's in-loop edge now goes to J.
    let to_j = to(jam.nb.j);
    if let Term::CondBr(_, t, e) = &mut f.blocks[n.h].term {
        *(if n.h_then { t } else { e }) = to_j;
    }
    build_descriptors(&jam)
}

// TRLC-LINKS: REQ-TC-495, REQ-TC-562
/// Builds the hoisted-split and direct counted-loop descriptors for `jam`.
fn build_descriptors(jam: &Jam) -> (Option<crate::jamsplit::Split>, crate::jamloop::CountedJam) {
    let n = jam.n;
    let post = *n.post.last().unwrap();
    let direct = crate::jamloop::CountedJam {
        h: n.h,
        j: jam.nb.j,
        jp: jam.nb.jp,
        postj: jam.nb.postj,
        pre: n.pre[0],
        post,
        k: jam.k,
    };
    let split = jam.hoist.map(|(fused, fb, at, ok)| crate::jamsplit::Split {
        h: n.h,
        h_then: n.h_then,
        j: jam.nb.j,
        pre: n.pre[0],
        post,
        jp: jam.nb.jp,
        postj: jam.nb.postj,
        k: jam.k,
        fused,
        fb,
        at,
        ok,
    });
    (split, direct)
}

// TRLC-LINKS: REQ-TC-210
/// A branch target without arguments.
fn to(b: usize) -> Target {
    Target {
        block: Block(b as u32),
        args: vec![],
    }
}

// TRLC-LINKS: REQ-TC-210
/// A branch on `c` to `blocks.0` when the in-loop side is the then-side (`then_in`), else to
/// `blocks.1`, or the other way round.
fn cond_br(c: Value, then_in: bool, blocks: (usize, usize)) -> Term {
    let (inside, outside) = (to(blocks.0), to(blocks.1));
    if then_in {
        Term::CondBr(c, inside, outside)
    } else {
        Term::CondBr(c, outside, inside)
    }
}

impl Jam<'_> {
    // TRLC-LINKS: REQ-TC-210, REQ-TC-561
    /// J: computes iterations `1..k` and their outer conditions; enters JP if all `k`
    /// iterations exist, else falls back to the original Pre.
    fn j(&mut self, f: &mut Function) {
        let p = self.p;
        let mut jins = Vec::new();
        let mut prev = p.hparams.clone();
        let mut conds = Vec::new();
        for _ in 1..self.k {
            let mut mn: BTreeMap<Value, Value> = p
                .hparams
                .iter()
                .copied()
                .zip(prev.iter().copied())
                .collect();
            jins.extend(clone_insts(f, &p.next_c, &mut mn));
            let cur = mapped(&mn, &p.next);
            let mut mc: BTreeMap<Value, Value> =
                p.hparams.iter().copied().zip(cur.iter().copied()).collect();
            jins.extend(clone_insts(f, &p.cond_c, &mut mc));
            conds.push(*mc.get(&p.hc).unwrap_or(&p.hc));
            self.lanes.push(mc);
            prev = cur;
        }
        let op = if self.n.h_then {
            Opcode::And
        } else {
            Opcode::Or
        };
        let ok = combine_conds((f, &mut jins), op, conds);
        let j = self.nb.j;
        f.blocks[j].insts = jins;
        f.blocks[j].prob = None;
        f.blocks[j].term = cond_br(ok, self.n.h_then, (self.nb.jp, self.n.pre[0]));
    }
    // TRLC-LINKS: REQ-TC-210, REQ-TC-495, REQ-TC-561
    /// JP: Pre for all `k` lanes, then into the fused inner loop (behind the run-time alias
    /// test if any); returns the fused inner header's parameters per lane.
    fn jp(&mut self, f: &mut Function, guard: &Option<jamdep::Guard>) -> Vec<Vec<Value>> {
        let (n, p) = (self.n, self.p);
        let pre_i = block_insts(f, &n.pre);
        let mut jpi = clone_insts(f, &pre_i, &mut self.lanes[0]);
        for lane in 1..self.k {
            let li = clone_insts(f, &pre_i, &mut self.lanes[lane]);
            jpi.extend(share_loads(&jpi, li, &mut self.lanes[lane]));
        }
        let ips = self.inner_params(f);
        let inits: Vec<Vec<Value>> = (0..self.k)
            .map(|l| mapped(&self.lanes[l], &p.init))
            .collect();
        let init_args = self.pack_inner(&inits);
        let jp = self.nb.jp;
        f.blocks[jp].insts = jpi;
        let to_ihj = Target {
            block: Block(self.nb.ihj as u32),
            args: init_args,
        };
        let maps = (&self.lanes[0], &self.lanes[1]);
        let (term, hoist) = guarded(
            (f, jp),
            (guard, &p.parts(n), self.k),
            (maps, to_ihj, n.pre[0]),
        );
        f.blocks[jp].term = term;
        self.hoist = hoist;
        ips
    }
    // TRLC-LINKS: REQ-TC-210, REQ-TC-561
    /// IHJ parameters per lane; inner control parameters are shared across all lanes.
    fn inner_params(&self, f: &mut Function) -> Vec<Vec<Value>> {
        let iparams = &self.p.iparams;
        let ip0: Vec<Value> = iparams.iter().map(|p| f.new_value(f.ty(*p))).collect();
        let mut all = vec![ip0.clone()];
        for _ in 1..self.k {
            let ip = iparams
                .iter()
                .enumerate()
                .map(|(idx, p)| {
                    if self.p.ctl.contains(&idx) {
                        ip0[idx]
                    } else {
                        f.new_value(f.ty(*p))
                    }
                })
                .collect();
            all.push(ip);
        }
        all
    }
    // TRLC-LINKS: REQ-TC-210, REQ-TC-561
    /// Packs per-lane inner values into IHJ's parameter order: for `k == 2`, lane 0 then
    /// lane 1's own; for `k == 4`, control parameters then lanes 3, 2, 1, 0's own so
    /// `merge_pointer_ivs` merges (3->2) and (1->0) into two independent DM streams.
    fn pack_inner(&self, per_lane: &[Vec<Value>]) -> Vec<Value> {
        if self.k == 2 {
            let mut out = per_lane[0].clone();
            out.extend(self.lane_own(&per_lane[1]));
            return out;
        }
        let mut out: Vec<Value> = per_lane[0]
            .iter()
            .enumerate()
            .filter(|(idx, _)| self.p.ctl.contains(idx))
            .map(|(_, v)| *v)
            .collect();
        for l in (0..self.k).rev() {
            out.extend(self.lane_own(&per_lane[l]));
        }
        out
    }
    // TRLC-LINKS: REQ-TC-210
    /// The values of `v` that a lane owns (not the inner control parameters).
    fn lane_own(&self, v: &[Value]) -> Vec<Value> {
        v.iter()
            .enumerate()
            .filter(|(k, _)| !self.p.ctl.contains(k))
            .map(|(_, x)| *x)
            .collect()
    }
    // TRLC-LINKS: REQ-TC-210, REQ-TC-561
    /// The instructions of `blocks` for every lane in order `0..k`.
    fn all_lanes(&mut self, f: &mut Function, blocks: &[usize]) -> Vec<Inst> {
        let src = block_insts(f, blocks);
        let mut out = Vec::new();
        for l in 0..self.k {
            out.extend(clone_insts(f, &src, &mut self.lanes[l]));
        }
        out
    }
    // TRLC-LINKS: REQ-TC-210, REQ-TC-561
    /// IHJ: the inner header's computations for all lanes, lane 0's condition.
    fn ihj(&mut self, f: &mut Function, ips: &[Vec<Value>]) {
        for (l, ip) in ips.iter().enumerate() {
            for (p, q) in self.p.iparams.iter().zip(ip) {
                self.lanes[l].insert(*p, *q);
            }
        }
        let ihj = self.nb.ihj;
        f.blocks[ihj].params = self.pack_inner(ips);
        let ihi = self.all_lanes(f, &[self.n.ih]);
        let ic = self.p.ic;
        let ic0 = *self.lanes[0].get(&ic).unwrap_or(&ic);
        f.blocks[ihj].insts = ihi;
        f.blocks[ihj].term = cond_br(ic0, self.n.ih_then, (self.nb.ibj, self.nb.postj));
    }
    // TRLC-LINKS: REQ-TC-210, REQ-TC-561
    /// IBJ: the inner body for all lanes, the pointer steps last, back to IHJ.
    fn ibj(&mut self, f: &mut Function) {
        let n = self.n;
        let ibi = self.all_lanes(f, &n.ib);
        let latches: Vec<Vec<Value>> = (0..self.k)
            .map(|l| mapped(&self.lanes[l], &self.p.latch))
            .collect();
        let la = self.pack_inner(&latches);
        let ibj = self.nb.ibj;
        f.blocks[ibj].insts = steps_last(ibi);
        f.blocks[ibj].term = Term::Br(Target {
            block: Block(self.nb.ihj as u32),
            args: la,
        });
        f.blocks[ibj].loop_count = f.blocks[self.n.ib[0]].loop_count;
    }
    // TRLC-LINKS: REQ-TC-210, REQ-TC-561
    /// PostJ: Post for all lanes, then the header with the last lane's next values.
    fn postj(&mut self, f: &mut Function) {
        let n = self.n;
        let pi = self.all_lanes(f, &n.post);
        let postj = self.nb.postj;
        f.blocks[postj].insts = pi;
        f.blocks[postj].term = Term::Br(Target {
            block: Block(self.n.h as u32),
            args: mapped(&self.lanes[self.k - 1], &self.p.next),
        });
    }
}

// TRLC-LINKS: REQ-TC-561
/// Reduces `conds` (non-empty) with `op` (`And` or `Or`), appending instructions to `out`.
fn combine_conds(
    (f, out): (&mut Function, &mut Vec<Inst>),
    op: Opcode,
    conds: Vec<Value>,
) -> Value {
    let mut it = conds.into_iter();
    let mut acc = it.next().expect("at least one lane condition");
    for c in it {
        let r = f.new_value(Type::I1);
        out.push(Inst {
            result: Some(r),
            ty: Some(Type::I1),
            op,
            flags: Flags::default(),
            imm: Imm::None,
            args: vec![acc, c],
        });
        acc = r;
    }
    acc
}

// TRLC-LINKS: REQ-TC-210
/// Steps whose results only feed the back edge go last, after both lanes' uses of the old
/// values (the backend then updates pointers in place).
fn steps_last(ibi: Vec<Inst>) -> Vec<Inst> {
    let used: BTreeSet<Value> = ibi.iter().flat_map(|i| i.args.iter().copied()).collect();
    let (steps, mut ibi): (Vec<Inst>, Vec<Inst>) = ibi.into_iter().partition(|i| {
        let unused = i.result.is_some_and(|r| !used.contains(&r));
        unused && pure_inst(i)
    });
    ibi.extend(steps);
    ibi
}

// TRLC-LINKS: REQ-TC-241
/// Lane 1's access (form `a1`) is lane 0's (`a0`) word, a broadcast load, or the next word,
/// the implicit PEy word of a SIMD access; a store only at the next word.
fn lanes_share(op: Opcode, (a0, a1): (&jamdep::Lin, &jamdep::Lin)) -> bool {
    let d = a1.1.wrapping_sub(a0.1);
    let reach = if op == Opcode::Store { d == 1 } else { d <= 1 };
    a0.0 == a1.0 && reach
}

// TRLC-LINKS: REQ-TC-240
/// Lane 1's Pre without the loads of words lane 0's Pre already loaded (nothing is stored in
/// between): their values are lane 0's, so both lanes start their streams at one pointer.
fn share_loads(lane0: &[Inst], lane1: Vec<Inst>, l1: &mut BTreeMap<Value, Value>) -> Vec<Inst> {
    let mut same: BTreeMap<Value, Value> = BTreeMap::new();
    let mut out = Vec::new();
    for mut i in lane1 {
        for a in &mut i.args {
            *a = *same.get(a).unwrap_or(a);
        }
        match (twin_load(lane0, &i), i.result) {
            (Some(r0), Some(r1)) => {
                same.insert(r1, r0);
            }
            _ => out.push(i),
        }
    }
    for v in l1.values_mut() {
        *v = *same.get(v).unwrap_or(v);
    }
    out
}

// TRLC-LINKS: REQ-TC-240
/// The result of a load of `lane0` that reads what `i` (a load) reads.
fn twin_load(lane0: &[Inst], i: &Inst) -> Option<Value> {
    if i.op != Opcode::Load || i.flags.vol {
        return None;
    }
    lane0
        .iter()
        .find(|x| x.op == Opcode::Load && x.args == i.args && x.ty == i.ty)
        .and_then(|x| x.result)
}

// TRLC-LINKS: REQ-TC-240, REQ-TC-421, REQ-TC-495, REQ-TC-561
/// The jammed pass's entry: straight into the fused loop, or, with a run-time alias test,
/// to the original single iteration (`pre`) when the test fails; and what a hoisted test
/// left ([`Hoist`]).
fn guarded(
    (f, jp): (&mut Function, usize),
    (guard, parts, k): (&Option<jamdep::Guard>, &jamdep::Parts, usize),
    (maps, fused, pre): ((&jamdep::Map, &jamdep::Map), Target, usize),
) -> (Term, Option<Hoist>) {
    let Some(g) = guard else {
        return (Term::Br(fused), None);
    };
    if let Some((term, h)) = hoisted((f, jp), (g, parts, k), (&fused, pre)) {
        return (term, Some(h));
    }
    let (insts, ok) = jamdep::emit((f, g), parts, maps);
    f.blocks[jp].insts.extend(insts);
    // The fused loop keeps one plain entry edge (merge_pointer_ivs reads its arguments).
    let entry = f.add_block().0 as usize;
    f.blocks[entry].term = Term::Br(fused);
    let to = |b: usize| Target {
        block: Block(b as u32),
        args: vec![],
    };
    (Term::CondBr(ok, to(entry), to(pre)), None)
}

// TRLC-LINKS: REQ-TC-421, REQ-TC-495, REQ-TC-561
/// The jammed pass's entry with the alias test hoisted to the outer loop's entry
/// ([`crate::jamhoist`]): every pass branches on its result, to the fused loop or, through a
/// new fallback block, to the original single iteration; `jp` and the fallback are marked
/// as a disjointness guard for timing analysis ([`crate::guard`]). `None` when the test
/// cannot be hoisted.
fn hoisted(
    (f, jp): (&mut Function, usize),
    (g, parts, k): (&jamdep::Guard, &jamdep::Parts, usize),
    (fused, pre): (&Target, usize),
) -> Option<(Term, Hoist)> {
    let hz = crate::jamhoist::hoist(f, (g, k), parts)?;
    f.blocks[hz.at].insts.extend(hz.insts);
    let entry = f.add_block().0 as usize;
    f.blocks[entry].term = Term::Br(fused.clone());
    let fb = f.add_block().0 as usize;
    f.blocks[fb].term = Term::Br(Target {
        block: Block(pre as u32),
        args: vec![],
    });
    crate::guard::mark(f, (&[jp], fb), crate::guard::GuardKind::Disjoint);
    let to = |b: usize| Target {
        block: Block(b as u32),
        args: vec![],
    };
    let term = Term::CondBr(hz.ok, to(entry), to(fb));
    Some((term, (entry, fb, hz.at, hz.ok)))
}

// TRLC-LINKS: REQ-TC-210, REQ-TC-515
/// Unroll-and-jams every eligible outer loop by two; true if any changed.
pub fn jam_outer_pairs(f: &mut Function) -> bool {
    // `SIR_JAM_ONLY=<function>`: debugging aid, jam only in that function.
    if std::env::var("SIR_JAM_ONLY").is_ok_and(|only| f.name != only) {
        return false;
    }
    let mut done: BTreeSet<usize> = BTreeSet::new();
    let mut any = false;
    while jam_one(f, &mut done) {
        any = true;
    }
    if any {
        // A fused inner loop does the accesses of two outer iterations: what one loop kept
        // to itself (`private`, loop versioning) no longer holds for it.
        for b in &mut f.blocks {
            b.private.clear();
        }
    }
    any
}

// TRLC-LINKS: REQ-TC-210
/// Jams the first eligible outer loop whose header is not in `done`; true if one was.
fn jam_one(f: &mut Function, done: &mut BTreeSet<usize>) -> bool {
    let n0 = f.blocks.len();
    for h in 1..n0 {
        if done.contains(&h) {
            continue;
        }
        let Some(n) = find(f, h) else { continue };
        done.insert(h);
        let before = f.blocks.len();
        if try_jam(f, &n).is_none() {
            continue;
        }
        debug_jam(f, &n);
        // The new blocks are not candidates themselves.
        done.extend(before..f.blocks.len());
        done.extend(n.pre.iter().chain(&n.ib).chain(&n.post).copied());
        done.insert(n.ih);
        return true;
    }
    false
}

// TRLC-LINKS: REQ-TC-210
/// `SIR_JAM_DEBUG=1`: the jammed nest and the root of each of its accesses.
fn debug_jam(f: &Function, n: &Nest) {
    if std::env::var_os("SIR_JAM_DEBUG").is_none() {
        return;
    }
    eprintln!("jam: {} header bb{} inner bb{}", f.name, n.h, n.ih);
    for b in n.pre.iter().chain([&n.ih]).chain(&n.ib).chain(&n.post) {
        let accesses = f.blocks[*b].insts.iter();
        for i in accesses.filter(|i| matches!(i.op, Opcode::Load | Opcode::Store)) {
            let r = root(f, i.args[0], &mut BTreeSet::new());
            eprintln!("jam:   bb{} {:?} root {:?}", b, i.op, r);
        }
    }
}

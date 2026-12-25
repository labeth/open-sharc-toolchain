// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Run-time alias-check versioning for two-slot latch coalescing (`crate::latch`, docs/faust.md).
//!
//! When a C loop accesses struct fields through a pointer parameter without `noalias` beside
//! constant-step induction pointers (`input0`, `output0`, ...), [`super::plan_loop`] cannot
//! prove the fields disjoint from those pointers. Where the loop is a counted loop and every
//! blocking access goes through such induction pointers, we emit a run-time range test
//! identical in form to `crate::opt::version_loops` (`n < 1` or `n >= 2^20` or any range
//! overlap falls back to the unmodified loop) and coalesce the recursions in the versioned
//! copy. `SIR_NO_LATCH_VER=1` turns this off.

use super::{accesses, apply_loop, plan_loop_with, ran_parts, Acc, Key, Pair};
use crate::ir::*;
use crate::loopcopy::{copy_loop, defined_in, entry_args, Loop};
use crate::opt::{AddrFacts, Assumed, Root};
use std::collections::{BTreeMap, BTreeSet};

/// Upper bound on trip count `n` in the fast path (prevents offset arithmetic overflow).
const MAX_TRIPS: i64 = 1 << 20;
/// Largest positive pointer step handled.
const MAX_STEP: i64 = 16;
/// Largest constant offset magnitude from an induction pointer.
const MAX_OFF: i64 = 4096;
/// Minimum coalesced recursions required to justify versioning a loop.
const MIN_PAIRS: usize = 2;

/// Counted-loop header metadata: entry counter value, loop-invariant bound, single latch.
struct Counted {
    k0: Value,
    bound: Value,
    latch: usize,
}

/// A step-positive induction pointer parameter and the constant offset range it accesses.
#[derive(Clone, Copy)]
struct IndPtr {
    ip: usize,
    step: i64,
    lo: i64,
    hi: i64,
}

/// The address span `[lo, hi]` of protected invariant words sharing a root.
struct Span {
    root: Root,
    lo: (i64, Value),
    hi: (i64, Value),
}

/// Validated versioning plan for one innermost loop.
struct VerPlan {
    counted: Counted,
    inds: Vec<IndPtr>,
    spans: Vec<Span>,
    /// The words inside `spans` that the loop accesses.
    words: BTreeSet<Key>,
}

/// Symbolic next target in the check chain.
#[derive(Clone, Copy)]
enum Next {
    Chk(usize),
    Fast,
    Slow,
}

/// One check block before it is appended to `f.blocks`.
struct CheckBlock {
    insts: Vec<Inst>,
    cond: Value,
    yes: Next,
    no: Next,
}

// TRLC-LINKS: REQ-TC-580
fn off_ver() -> bool {
    std::env::var_os("SIR_NO_LATCH_VER").is_some_and(|v| v == "1")
}

// TRLC-LINKS: REQ-TC-580
/// Versions `l` and coalesces its two-slot recursions in the fast copy, returning the fast
/// header block index if versioning succeeded.
pub(super) fn try_version_loop(f: &mut Function, l: &Loop) -> Option<usize> {
    if f.attrs.opt_size || !f.attrs.version() {
        return None;
    }
    if off_ver() || is_fallback(f, l) {
        return None;
    }
    let plan = find_plan(f, l)?;
    Some(apply_version(f, l, &plan))
}

// TRLC-LINKS: REQ-TC-580
/// Whether `l` is already the slow fallback copy of a versioned loop (its empty preheader
/// carries a fallback guard or is branched to alongside a path into a `private`-marked loop).
pub(crate) fn is_fallback(f: &Function, l: &Loop) -> bool {
    if f.blocks[l.pre].wcet_guard.is_some() {
        return true;
    }
    if !f.blocks[l.pre].insts.is_empty() {
        return false;
    }
    let preds = f.preds();
    preds[l.pre]
        .iter()
        .any(|p| sib_has_private(f, p.0 as usize, l.pre))
}

// TRLC-LINKS: REQ-TC-580
fn sib_has_private(f: &Function, pred: usize, pre: usize) -> bool {
    f.blocks[pred]
        .term
        .targets()
        .into_iter()
        .map(|t| t.block.0 as usize)
        .filter(|&b| b != pre)
        .any(|b| leads_to_private(f, b))
}

// TRLC-LINKS: REQ-TC-580
fn leads_to_private(f: &Function, b: usize) -> bool {
    if !f.blocks[b].private.is_empty() {
        return true;
    }
    match &f.blocks[b].term {
        Term::Br(t) => !f.blocks[t.block.0 as usize].private.is_empty(),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-580
/// Finds a valid versioning plan for `l`, or `None` if fewer than [`MIN_PAIRS`] recursions
/// would coalesce or the loop shape is unsupported.
fn find_plan(f: &Function, l: &Loop) -> Option<VerPlan> {
    let counted = counted_header(f, l)?;
    let facts = AddrFacts::new(f);
    let acc = accesses(f, l, &facts)?;
    let cands = ind_candidates(f, (l, &counted), &acc);
    let assume = candidate_assumptions(f, (l, &acc), &cands);
    let pairs = plan_loop_with(f, l, &assume);
    if pairs.len() < MIN_PAIRS {
        return None;
    }
    let inds = needed_inds(f, (l, &facts, &acc), (&pairs, &cands));
    let words = pair_root_words(f, (l, &acc), &pairs);
    let spans = root_spans(&words);
    let pre_args = entry_args(f, l);
    let ok = !inds.is_empty() && spans_ok(f, (&spans, &inds), &pre_args);
    ok.then_some(VerPlan {
        counted,
        inds,
        spans,
        words: words.into_keys().collect(),
    })
}

// TRLC-LINKS: REQ-TC-580
/// Instruction lookup map and integer constant map of `f`.
fn defs_and_consts(f: &Function) -> (BTreeMap<Value, &Inst>, BTreeMap<Value, i64>) {
    let insts = f.blocks.iter().flat_map(|b| &b.insts);
    let mut defs = BTreeMap::new();
    let mut consts = BTreeMap::new();
    for i in insts {
        let Some(r) = i.result else { continue };
        defs.insert(r, i);
        if let (Opcode::Const, Imm::Int(v)) = (i.op, &i.imm) {
            consts.insert(r, *v);
        }
    }
    (defs, consts)
}

// TRLC-LINKS: REQ-TC-580
/// Recognises a single-latch counted header `cmp.lt k, bound` with `k` stepping by `+1`.
fn counted_header(f: &Function, l: &Loop) -> Option<Counted> {
    if l.exit.0 != l.header || ran_parts(f, l).is_none() {
        return None;
    }
    let latch = single_latch(f, l)?;
    let Term::Br(latch_t) = &f.blocks[latch].term else {
        return None;
    };
    let (defs, consts) = defs_and_consts(f);
    let (k, bound) = header_lt_cmp(f, l, &defs)?;
    let kpos = f.blocks[l.header].params.iter().position(|p| *p == k)?;
    if !counted_types_ok(f, l, (k, bound)) || !unit_step((&defs, &consts), (k, latch_t.args[kpos]))
    {
        return None;
    }
    Some(Counted {
        k0: entry_args(f, l)[kpos],
        bound,
        latch,
    })
}

// TRLC-LINKS: REQ-TC-580
fn counted_types_ok(f: &Function, l: &Loop, (k, bound): (Value, Value)) -> bool {
    let defined = defined_in(f, &l.body);
    f.ty(k) == Type::I32 && f.ty(bound) == Type::I32 && !defined.contains(&bound)
}

// TRLC-LINKS: REQ-TC-580
fn unit_step(
    (defs, consts): (&BTreeMap<Value, &Inst>, &BTreeMap<Value, i64>),
    (k, next): (Value, Value),
) -> bool {
    defs.get(&next).is_some_and(|i| {
        i.op == Opcode::Add && i.args[0] == k && consts.get(&i.args[1]) == Some(&1)
    })
}

// TRLC-LINKS: REQ-TC-580
fn single_latch(f: &Function, l: &Loop) -> Option<usize> {
    let preds = f.preds();
    let latches: Vec<usize> = preds[l.header]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|p| l.body.contains(p))
        .collect();
    match latches[..] {
        [latch] => Some(latch),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-580
fn header_lt_cmp(f: &Function, l: &Loop, defs: &BTreeMap<Value, &Inst>) -> Option<(Value, Value)> {
    let Term::CondBr(c, t1, t2) = &f.blocks[l.header].term else {
        return None;
    };
    let shape = t1.args.is_empty() && t2.args.is_empty() && t2.block.0 as usize == l.exit.1;
    let cmp = defs.get(c)?;
    let is_lt = cmp.op == Opcode::Cmp && cmp.imm == Imm::Cond(Cond::Lt);
    (shape && is_lt).then(|| (cmp.args[0], cmp.args[1]))
}

// TRLC-LINKS: REQ-TC-580
/// Induction pointer parameters of `l` stepped by `1..=MAX_STEP` with bounded constant
/// access offsets.
fn ind_candidates(f: &Function, (l, counted): (&Loop, &Counted), acc: &[Acc]) -> Vec<IndPtr> {
    let (defs, consts) = defs_and_consts(f);
    let Term::Br(latch_t) = &f.blocks[counted.latch].term else {
        return Vec::new();
    };
    f.blocks[l.header]
        .params
        .iter()
        .enumerate()
        .filter_map(|(ip, &p)| ind_one(f, (&defs, &consts, acc), (ip, p, latch_t.args[ip])))
        .collect()
}

// TRLC-LINKS: REQ-TC-580
fn ind_one(
    f: &Function,
    (defs, consts, acc): (&BTreeMap<Value, &Inst>, &BTreeMap<Value, i64>, &[Acc]),
    (ip, param, latch_arg): (usize, Value, Value),
) -> Option<IndPtr> {
    if !matches!(f.ty(param), Type::Ptr(_)) {
        return None;
    }
    let step = ptr_step(defs, consts, (param, latch_arg))?;
    let (lo, hi) = access_bounds(acc, param)?;
    Some(IndPtr { ip, step, lo, hi })
}

// TRLC-LINKS: REQ-TC-580
/// Constant positive step if `latch_arg = ptradd param, step` with `1 <= step <= MAX_STEP`.
fn ptr_step(
    defs: &BTreeMap<Value, &Inst>,
    consts: &BTreeMap<Value, i64>,
    (param, latch_arg): (Value, Value),
) -> Option<i64> {
    let i = defs.get(&latch_arg)?;
    if i.op != Opcode::PtrAdd || i.args[0] != param {
        return None;
    }
    let s = *consts.get(&i.args[1])?;
    (1..=MAX_STEP).contains(&s).then_some(s)
}

// TRLC-LINKS: REQ-TC-580
/// `(min_off, max_off)` across all accesses keyed to `Root::Val(param)`, or `None` if none
/// or any offset lies outside `[-MAX_OFF, MAX_OFF]`. The bounds hold for the rounds: the header,
/// which runs once more, has no access ([`ran_parts`]).
fn access_bounds(acc: &[Acc], param: Value) -> Option<(i64, i64)> {
    let mut bounds: Option<(i64, i64)> = None;
    for a in acc.iter().filter(|a| a.key.0 == Root::Val(param)) {
        let end = a.key.1 + a.ty.words() as i64 - 1;
        if a.key.1 < -MAX_OFF || end > MAX_OFF {
            return None;
        }
        bounds = Some(match bounds {
            Some((lo, hi)) => (lo.min(a.key.1), hi.max(end)),
            None => (a.key.1, end),
        });
    }
    bounds
}

// TRLC-LINKS: REQ-TC-580
/// Tentative disjointness assumptions between every invariant 1-word access and every
/// candidate induction pointer.
fn candidate_assumptions(f: &Function, (l, acc): (&Loop, &[Acc]), cands: &[IndPtr]) -> Assumed {
    let defined = defined_in(f, &l.body);
    let words: BTreeSet<Key> = acc
        .iter()
        .filter(|a| !defined.contains(&a.addr) && a.ty.words() == 1)
        .map(|a| a.key.clone())
        .collect();
    let params = &f.blocks[l.header].params;
    words
        .iter()
        .flat_map(|w| {
            cands
                .iter()
                .map(move |c| (l.header, w.clone(), params[c.ip]))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-580
/// Filters `cands` down to the induction pointers that actually block at least one pair in
/// `pairs` without assumptions.
fn needed_inds(
    f: &Function,
    (l, facts, acc): (&Loop, &AddrFacts, &[Acc]),
    (pairs, cands): (&[Pair], &[IndPtr]),
) -> Vec<IndPtr> {
    let none = Assumed::new();
    let params = &f.blocks[l.header].params;
    cands
        .iter()
        .copied()
        .filter(|c| ind_blocks_any((facts, l.header, acc), (pairs, &none, params[c.ip])))
        .collect()
}

// TRLC-LINKS: REQ-TC-580
/// Whether any access through `param` fails unassumed disjointness against a word of `pairs`.
fn ind_blocks_any(
    (facts, h, acc): (&AddrFacts, usize, &[Acc]),
    (pairs, none, param): (&[Pair], &Assumed, Value),
) -> bool {
    acc.iter().filter(|x| x.key.0 == Root::Val(param)).any(|x| {
        pairs.iter().any(|p| {
            !facts.disjoint((none, h), (p.addr_a, p.ty), (x.addr, x.ty))
                || !facts.disjoint((none, h), (p.addr_b, p.ty), (x.addr, x.ty))
        })
    })
}

// TRLC-LINKS: REQ-TC-580
/// The invariant 1-word accesses of `acc` whose root a word of `pairs` has, with an address of
/// each: `hoist_old_copies` (`x[2] = x[1]`) and `private` marks need the same range check.
fn pair_root_words(
    f: &Function,
    (l, acc): (&Loop, &[Acc]),
    pairs: &[Pair],
) -> BTreeMap<Key, Value> {
    let defined = defined_in(f, &l.body);
    let roots: BTreeSet<Root> = pairs
        .iter()
        .flat_map(|p| [p.a.0.clone(), p.b.0.clone()])
        .collect();
    acc.iter()
        .filter(|a| !defined.contains(&a.addr) && a.ty.words() == 1 && roots.contains(&a.key.0))
        .map(|a| (a.key.clone(), a.addr))
        .collect()
}

// TRLC-LINKS: REQ-TC-580
/// Builds one `[lo, hi]` span per root of `words`.
fn root_spans(words: &BTreeMap<Key, Value>) -> Vec<Span> {
    let mut spans: Vec<Span> = Vec::new();
    for (key, addr) in words {
        add_to_spans(&mut spans, key, *addr);
    }
    spans
}

// TRLC-LINKS: REQ-TC-580
fn add_to_spans(spans: &mut Vec<Span>, (root, off): &(Root, i64), addr: Value) {
    if let Some(s) = spans.iter_mut().find(|s| s.root == *root) {
        if *off < s.lo.0 {
            s.lo = (*off, addr);
        }
        if *off > s.hi.0 {
            s.hi = (*off, addr);
        }
        return;
    }
    spans.push(Span {
        root: root.clone(),
        lo: (*off, addr),
        hi: (*off, addr),
    });
}

// TRLC-LINKS: REQ-TC-580
/// Checks that every span has non-negative bounded width and matches every induction
/// pointer's address space.
fn spans_ok(f: &Function, (spans, inds): (&[Span], &[IndPtr]), pre_args: &[Value]) -> bool {
    !spans.is_empty()
        && spans.iter().all(|s| {
            s.lo.0 <= s.hi.0
                && s.hi.0 - s.lo.0 <= MAX_TRIPS
                && inds.iter().all(|c| f.ty(s.lo.1) == f.ty(pre_args[c.ip]))
        })
}

// TRLC-LINKS: REQ-TC-580
fn mk(f: &mut Function, ty: Type, (op, imm, args): (Opcode, Imm, Vec<Value>)) -> (Value, Inst) {
    let r = f.new_value(ty);
    (
        r,
        Inst {
            result: Some(r),
            ty: Some(ty),
            op,
            flags: Flags::default(),
            imm,
            args,
        },
    )
}

// TRLC-LINKS: REQ-TC-580
/// Clones `l`, inserts the run-time disjointness check chain, coalesces the fast copy, and
/// returns the fast copy's header block index.
fn apply_version(f: &mut Function, l: &Loop, plan: &VerPlan) -> usize {
    let args = entry_args(f, l);
    let orig_params = f.blocks[l.header].params.clone();
    let mut l_orig = l.clone();
    let copy = copy_loop(f, &mut l_orig);
    let fast_h = copy.blocks[&l_orig.header];
    let (pre_insts, zero_trips, chks) = build_checks(f, plan, &args);
    let p_fast = wire_checks(
        f,
        (l_orig.pre, fast_h, l_orig.header),
        (pre_insts, zero_trips, chks, args),
    );
    let fast_loop = copy.as_loop(&l_orig, p_fast);
    let fast_assume = fast_assumptions(
        fast_h,
        (&plan.words, &plan.inds),
        (&orig_params, &copy.vals),
    );
    let fast_pairs = plan_loop_with(f, &fast_loop, &fast_assume);
    debug_assert!(!fast_pairs.is_empty());
    record_private_homes(f, fast_h, &fast_pairs);
    apply_loop(f, (&fast_loop, &fast_assume), &fast_pairs);
    fast_h
}

// TRLC-LINKS: REQ-TC-580
fn fast_assumptions(
    fast_h: usize,
    (words, inds): (&BTreeSet<Key>, &[IndPtr]),
    (orig_params, vals): (&[Value], &BTreeMap<Value, Value>),
) -> Assumed {
    words
        .iter()
        .flat_map(|w| {
            inds.iter()
                .map(move |c| (fast_h, w.clone(), vals[&orig_params[c.ip]]))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-580
/// Builds the preheader trip-count instructions and the chain of range-disjointness checks.
fn build_checks(
    f: &mut Function,
    plan: &VerPlan,
    args: &[Value],
) -> (Vec<Inst>, Value, Vec<CheckBlock>) {
    let (n, i_sub) = mk(
        f,
        Type::I32,
        (
            Opcode::Sub,
            Imm::None,
            vec![plan.counted.bound, plan.counted.k0],
        ),
    );
    let (one, i_one) = mk(f, Type::I32, (Opcode::Const, Imm::Int(1), vec![]));
    let (zero_trips, i_lt) = mk(
        f,
        Type::I1,
        (Opcode::Cmp, Imm::Cond(Cond::Lt), vec![n, one]),
    );
    let (lim, j_lim) = mk(f, Type::I32, (Opcode::Const, Imm::Int(MAX_TRIPS), vec![]));
    let (small, j_sm) = mk(
        f,
        Type::I1,
        (Opcode::Cmp, Imm::Cond(Cond::Lt), vec![n, lim]),
    );
    let (n1, j_n1) = mk(f, Type::I32, (Opcode::Sub, Imm::None, vec![n, one]));
    let mut chks = vec![CheckBlock {
        insts: vec![j_lim, j_sm, j_n1],
        cond: small,
        yes: Next::Chk(1),
        no: Next::Slow,
    }];
    let pairs: Vec<(&Span, &IndPtr)> = plan
        .spans
        .iter()
        .flat_map(|s| plan.inds.iter().map(move |c| (s, c)))
        .collect();
    for (q, (s, c)) in pairs.iter().enumerate() {
        let ok = if q + 1 == pairs.len() {
            Next::Fast
        } else {
            Next::Chk(chks.len() + 2)
        };
        push_pair_checks((f, &mut chks), (s, c, args[c.ip]), (n1, ok));
    }
    (vec![i_sub, i_one, i_lt], zero_trips, chks)
}

// TRLC-LINKS: REQ-TC-580
/// Appends the two compare blocks (`a_hi < p_lo` or `a_lo > p_hi`) for one span/pointer pair.
fn push_pair_checks(
    (f, chks): (&mut Function, &mut Vec<CheckBlock>),
    (s, c, p0): (&Span, &IndPtr, Value),
    (n1, ok): (Value, Next),
) {
    let pt = f.ty(p0);
    let (clo, j1) = mk(f, Type::I32, (Opcode::Const, Imm::Int(c.lo), vec![]));
    let (lo, j2) = mk(f, pt, (Opcode::PtrAdd, Imm::None, vec![p0, clo]));
    let (below, j3) = mk(
        f,
        Type::I1,
        (Opcode::Cmp, Imm::Cond(Cond::Lt), vec![s.hi.1, lo]),
    );
    let next_idx = chks.len() + 1;
    chks.push(CheckBlock {
        insts: vec![j1, j2, j3],
        cond: below,
        yes: ok,
        no: Next::Chk(next_idx),
    });
    let (cst, j4) = mk(f, Type::I32, (Opcode::Const, Imm::Int(c.step), vec![]));
    let (sp, j5) = mk(f, Type::I32, (Opcode::Mul, Imm::None, vec![n1, cst]));
    let (chi, j6) = mk(f, Type::I32, (Opcode::Const, Imm::Int(c.hi), vec![]));
    let (sp2, j7) = mk(f, Type::I32, (Opcode::Add, Imm::None, vec![sp, chi]));
    let (hi, j8) = mk(f, pt, (Opcode::PtrAdd, Imm::None, vec![p0, sp2]));
    let (above, j9) = mk(
        f,
        Type::I1,
        (Opcode::Cmp, Imm::Cond(Cond::Gt), vec![s.lo.1, hi]),
    );
    chks.push(CheckBlock {
        insts: vec![j4, j5, j6, j7, j8, j9],
        cond: above,
        yes: ok,
        no: Next::Slow,
    });
}

// TRLC-LINKS: REQ-TC-580
/// Appends the check chain and landing preheaders (`p_fast`, `p_slow`) and returns `p_fast`.
fn wire_checks(
    f: &mut Function,
    (pre, fast_h, slow_h): (usize, usize, usize),
    (pre_insts, zero_trips, chks, args): (Vec<Inst>, Value, Vec<CheckBlock>, Vec<Value>),
) -> usize {
    let c0 = f.blocks.len();
    let p_fast = c0 + chks.len();
    let p_slow = p_fast + 1;
    let resolve = |nx: Next| -> Target {
        let b = match nx {
            Next::Chk(k) => c0 + k,
            Next::Fast => p_fast,
            Next::Slow => p_slow,
        };
        Target {
            block: Block(b as u32),
            args: Vec::new(),
        }
    };
    f.blocks[pre].insts.extend(pre_insts);
    f.blocks[pre].term = Term::CondBr(zero_trips, resolve(Next::Slow), resolve(Next::Chk(0)));
    f.blocks[pre].prob = None;
    for cb in chks {
        f.blocks.push(plain_block(
            cb.insts,
            Term::CondBr(cb.cond, resolve(cb.yes), resolve(cb.no)),
        ));
    }
    for h in [fast_h, slow_h] {
        f.blocks.push(plain_block(
            Vec::new(),
            Term::Br(Target {
                block: Block(h as u32),
                args: args.clone(),
            }),
        ));
    }
    p_fast
}

// TRLC-LINKS: REQ-TC-580
fn plain_block(insts: Vec<Inst>, term: Term) -> BlockData {
    BlockData {
        params: Vec::new(),
        insts,
        term,
        loop_count: None,
        prob: None,
        wcet_guard: None,
        private: Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-580
/// Marks the coalesced home words rooted at function parameters as `private` on the fast
/// header (enables backend spill-to-home in the versioned loop).
fn record_private_homes(f: &mut Function, fast_h: usize, pairs: &[Pair]) {
    let fn_params = f.blocks[0].params.clone();
    let words: Vec<PrivateWord> = pairs
        .iter()
        .filter_map(|p| match p.b {
            (Root::Val(root), off) if fn_params.contains(&root) => Some(PrivateWord {
                root,
                off,
                loads: true,
            }),
            _ => None,
        })
        .collect();
    let privs = &mut f.blocks[fast_h].private;
    for w in words {
        if !privs.contains(&w) {
            privs.push(w);
        }
    }
}

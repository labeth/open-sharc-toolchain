// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Demotion under register pressure: the inverse of loop memory promotion
//! ([`crate::opt::promote_loop_memory`]) where the register file cannot hold what promotion
//! put in registers. A promoted word goes back to its own memory word (its "home") instead
//! of the register allocator inventing stack slots for it: the new value is stored right
//! after its definition and every use reloads the home.
//!
//! A *carried home* is a loop header parameter `p` whose entry argument is `load H` in the
//! preheader, with `H` loop-invariant and every access of the body provably disjoint from
//! `H` (re-checked here, not trusted from promotion). A *read-only home* is a value
//! `v = load H` of the preheader used in the body, where no store of the body may hit `H`.
//! While the most R-registers live at one point of an innermost loop's body exceed the
//! budget, the home with the fewest uses per instruction it is live across is demoted.
//! Off by default (ADR-TC-INDEX-SPANS); promotion itself: docs/perf.md, "Third optimisation
//! phase".

use crate::ir::*;
use crate::opt::{AddrFacts, Assumed, LoopMem};
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// R-registers the body may use for values before demotion starts (of 16; the rest for
/// the backend's temporaries, call arguments and multifunction operand groups).
pub const DEMOTE_BUDGET: usize = 14;

/// The budget: `SIR_DEMOTE_BUDGET` (a number; `on` for [`DEMOTE_BUDGET`]). Off by default:
/// measured 2026-12-04 on the six Faust programs, demotion turns stack spills into struct
/// accesses that the backend puts on the PM bus (the struct pointer in DAG2) at two cycles
/// each, a loss at every budget from 14 to 32 (trk +15 %, shimmer +6 % against promotion
/// alone); it waits for the backend to keep such a struct in DAG1.
// TRLC-LINKS: REQ-TC-145
fn budget() -> Option<usize> {
    match std::env::var("SIR_DEMOTE_BUDGET") {
        Ok(s) if s == "on" => Some(DEMOTE_BUDGET),
        Ok(s) => s.parse().ok(),
        Err(_) => None,
    }
}

// TRLC-LINKS: REQ-TC-145
fn trace() -> bool {
    std::env::var_os("SIR_DEMOTE_TRACE").is_some()
}

/// A home: the register value, its home address, and the header parameter index for a
/// carried home (`None`: read-only).
#[derive(Clone, Debug)]
struct Home {
    value: Value,
    addr: Value,
    param: Option<usize>,
}

// TRLC-LINKS: REQ-TC-145
/// Demotes promoted words of innermost loops while their register pressure exceeds the
/// budget (see the module documentation).
pub fn demote_for_pressure(f: &mut Function) {
    demote_assuming(f, &Assumed::new());
}

// TRLC-LINKS: REQ-TC-145
/// [`demote_for_pressure`] with the facts that versioning tests proved
/// ([`crate::opt`]'s `version_loops`): (header, root, induction pointer). Block numbers may
/// have changed since; a fact applies to the loop whose header has the pointer as a
/// parameter.
pub(crate) fn demote_assuming(f: &mut Function, assume: &Assumed) {
    if let Some(budget) = budget() {
        demote_with(f, budget, assume);
    }
}

// TRLC-LINKS: REQ-TC-145
/// [`demote_for_pressure`] with the given budget of R-registers.
pub fn demote_with_budget(f: &mut Function, budget: usize) {
    demote_with(f, budget, &Assumed::new());
}

// TRLC-LINKS: REQ-TC-145
fn demote_with(f: &mut Function, budget: usize, assume: &Assumed) {
    for h in 1..f.blocks.len() {
        // Each demotion removes one home: at most as many rounds as values.
        let rounds = f.values.len();
        let _ = (0..rounds)
            .take_while(|_| demote_one(f, (h, budget), assume))
            .count();
    }
}

// TRLC-LINKS: REQ-TC-145
/// One demotion in the innermost loop with header `h`, if its pressure exceeds `budget`.
fn demote_one(f: &mut Function, (h, budget): (usize, usize), assume: &Assumed) -> bool {
    let idom = idoms(f);
    let Some((lm, l)) = innermost_loop(f, &idom, h) else {
        return false;
    };
    let live = Pressure::of(f, &lm.body, budget);
    if live.over.is_empty() {
        return false;
    }
    let facts = AddrFacts::new(f);
    let params = &f.blocks[h].params;
    let assume: Assumed = assume
        .iter()
        .filter(|(_, _, p)| params.contains(p))
        .map(|(_, r, p)| (h, r.clone(), *p))
        .collect();
    let homes = homes(f, (&facts, &assume), (&lm, l, &idom));
    let Some((hm, plan)) = pick_victim(&live, &homes, budget) else {
        return false;
    };
    if trace() {
        eprintln!(
            "demote {} bb{h}: max live {} -> {}",
            f.name, live.max, hm.value
        );
    }
    let (hm, plan) = (hm.clone(), plan.clone());
    rewrite(f, (&lm, l), (&hm, plan.as_ref()));
    true
}

// TRLC-LINKS: REQ-TC-145
/// The loop with header `h` and its single latch, if it is innermost.
fn innermost_loop(f: &Function, idom: &[Option<Block>], h: usize) -> Option<(LoopMem, usize)> {
    let preds = f.preds();
    let lm = crate::opt::loop_mem(f, (idom, &preds), h)?;
    let inner = |b: &usize| *b != h && crate::opt::loop_mem(f, (idom, &preds), *b).is_some();
    let latches: Vec<usize> = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|p| lm.body.contains(p))
        .collect();
    let [l] = latches[..] else { return None };
    (!lm.body.iter().any(inner)).then_some((lm, l))
}

// TRLC-LINKS: REQ-TC-145
/// Of the homes the allocator would spill (at every point with more than `budget` values
/// live, the cheapest of them by spill weight), the cheapest; read-only first at equal
/// weight.
fn pick_victim<'h>(
    live: &Pressure,
    homes: &'h [(Home, Plan)],
    budget: usize,
) -> Option<&'h (Home, Plan)> {
    let weight = |v: &Value| live.weight(v);
    let mut spilled: BTreeSet<Value> = BTreeSet::new();
    for set in &live.over {
        let mut vs = set.clone();
        vs.sort_by(|a, b| weight(a).total_cmp(&weight(b)).then(a.cmp(b)));
        spilled.extend(vs.iter().take(set.len() - budget).copied());
    }
    homes
        .iter()
        .filter(|(hm, _)| spilled.contains(&hm.value))
        .min_by(|a, b| {
            let (wa, wb) = (weight(&a.0.value), weight(&b.0.value));
            wa.total_cmp(&wb)
                .then(a.0.param.is_some().cmp(&b.0.param.is_some()))
        })
}

/// How a carried home is demoted (`None` for a read-only home).
type Plan = Option<StorePlan>;

#[derive(Clone, Debug)]
struct StorePlan {
    /// The latch argument (the parameter itself: memory already holds it, no store).
    x: Value,
    /// Block of the store, right after `x`'s definition; `None`: at the end of the latch.
    after_def: Option<usize>,
    /// Exit write-back stores that become redundant: (block, index).
    drop: Vec<(usize, usize)>,
    /// Exit blocks that use the parameter: they reload the word first.
    reload: Vec<usize>,
}

/// R-register pressure of a loop body: the most values live at one point and, for every
/// value, the number of body points where it is live.
pub(crate) struct Pressure {
    pub(crate) max: usize,
    span: BTreeMap<Value, usize>,
    /// Uses and definitions in the body.
    refs: BTreeMap<Value, usize>,
    /// The live sets of the points with more values live than the budget.
    over: Vec<Vec<Value>>,
}

/// Whether a value of type `t` lives in an R register (one word, not a pointer).
// TRLC-LINKS: REQ-TC-145
fn r_class(t: Type) -> bool {
    matches!(
        t,
        Type::I32 | Type::U32 | Type::Q31 | Type::UQ32 | Type::F32 | Type::F40
    )
}

impl Pressure {
    // TRLC-LINKS: REQ-TC-145
    pub(crate) fn of(f: &Function, body: &BTreeSet<usize>, budget: usize) -> Pressure {
        // Constants are rematerialised by the backend and not counted.
        let consts: BTreeSet<Value> = f
            .blocks
            .iter()
            .flat_map(|b| b.insts.iter())
            .filter(|i| i.op == Opcode::Const)
            .filter_map(|i| i.result)
            .collect();
        let counted = |v: Value| r_class(f.ty(v)) && !consts.contains(&v);
        let live_out = live_out(f, &counted);
        let mut p = Pressure {
            max: 0,
            span: BTreeMap::new(),
            refs: BTreeMap::new(),
            over: Vec::new(),
        };
        for b in body {
            p.block(&f.blocks[*b], (live_out[*b].clone(), budget), &counted);
        }
        p
    }

    // TRLC-LINKS: REQ-TC-145
    /// The points of block `blk`, walked backwards from its live-out set.
    fn block(
        &mut self,
        blk: &BlockData,
        (mut live, budget): (BTreeSet<Value>, usize),
        counted: &dyn Fn(Value) -> bool,
    ) {
        self.refer(
            &mut live,
            blk.term.uses().into_iter().filter(|v| counted(*v)),
        );
        for i in blk.insts.iter().rev() {
            self.point(&live, budget);
            if let Some(r) = i.result {
                live.remove(&r);
                *self.refs.entry(r).or_default() += 1;
            }
            self.refer(&mut live, i.args.iter().copied().filter(|v| counted(*v)));
        }
        self.max = self.max.max(live.len());
    }

    // TRLC-LINKS: REQ-TC-145
    /// Values `vs` used here: live from here up, one more reference each.
    fn refer(&mut self, live: &mut BTreeSet<Value>, vs: impl Iterator<Item = Value>) {
        for v in vs {
            live.insert(v);
            *self.refs.entry(v).or_default() += 1;
        }
    }

    // TRLC-LINKS: REQ-TC-145
    /// One program point with `live` values live.
    fn point(&mut self, live: &BTreeSet<Value>, budget: usize) {
        self.max = self.max.max(live.len());
        if live.len() > budget {
            self.over.push(live.iter().copied().collect());
        }
        for v in live {
            *self.span.entry(*v).or_default() += 1;
        }
    }

    /// Spill weight of `v`: body references per point live.
    // TRLC-LINKS: REQ-TC-145
    fn weight(&self, v: &Value) -> f64 {
        let r = self.refs.get(v).copied().unwrap_or(0) as f64;
        r / self.span.get(v).copied().unwrap_or(1).max(1) as f64
    }
}

// TRLC-LINKS: REQ-TC-145
/// Live-out sets of every block for the values `counted` accepts (block parameters are
/// defined at their block's start; branch arguments are used at the end of the branch).
fn live_out(f: &Function, counted: &dyn Fn(Value) -> bool) -> Vec<BTreeSet<Value>> {
    let n = f.blocks.len();
    let (gen, kill): (Vec<_>, Vec<_>) = f.blocks.iter().map(|b| gen_kill(b, counted)).unzip();
    let mut out: Vec<BTreeSet<Value>> = vec![BTreeSet::new(); n];
    let mut inn: Vec<BTreeSet<Value>> = vec![BTreeSet::new(); n];
    let mut changed = true;
    while changed {
        changed = false;
        for bi in (0..n).rev() {
            let o = block_out(f, (bi, &inn), counted);
            let mut i: BTreeSet<Value> = gen[bi].clone();
            i.extend(o.iter().filter(|v| !kill[bi].contains(v)).copied());
            changed |= o != out[bi] || i != inn[bi];
            out[bi] = o;
            inn[bi] = i;
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-145
/// Values of block `b` used before any definition in it (`gen`, counted ones only) and the
/// values it defines, parameters included (`kill`).
fn gen_kill(b: &BlockData, counted: &dyn Fn(Value) -> bool) -> (BTreeSet<Value>, BTreeSet<Value>) {
    let mut gen = BTreeSet::new();
    let mut defs: BTreeSet<Value> = b.params.iter().copied().collect();
    for i in &b.insts {
        gen.extend(
            i.args
                .iter()
                .copied()
                .filter(|a| counted(*a) && !defs.contains(a)),
        );
        defs.extend(i.result);
    }
    let cond = match &b.term {
        Term::CondBr(c, ..) | Term::Switch(c, ..) | Term::Ret(Some(c)) => Some(*c),
        _ => None,
    };
    gen.extend(cond.filter(|u| counted(*u) && !defs.contains(u)));
    (gen, defs)
}

// TRLC-LINKS: REQ-TC-145
/// Live-out set of block `bi` from its successors' live-in sets `inn`: their live-in values
/// other than their parameters, and the counted branch arguments.
fn block_out(
    f: &Function,
    (bi, inn): (usize, &[BTreeSet<Value>]),
    counted: &dyn Fn(Value) -> bool,
) -> BTreeSet<Value> {
    let mut o = BTreeSet::new();
    for t in f.blocks[bi].term.targets() {
        let s = t.block.0 as usize;
        let ps = &f.blocks[s].params;
        o.extend(inn[s].iter().filter(|v| !ps.contains(v)).copied());
        o.extend(t.args.iter().copied().filter(|v| counted(*v)));
    }
    o
}

/// Uses of `v` in the instructions and terminators of `blocks`.
// TRLC-LINKS: REQ-TC-145
fn use_count(f: &Function, blocks: &BTreeSet<usize>, v: Value) -> usize {
    blocks
        .iter()
        .map(|b| {
            let blk = &f.blocks[*b];
            blk.insts
                .iter()
                .flat_map(|i| i.args.iter())
                .filter(|a| **a == v)
                .count()
                + blk.term.uses().iter().filter(|a| **a == v).count()
        })
        .sum()
}

// TRLC-LINKS: REQ-TC-145
/// The homes of loop `lm` (single latch `l`) with the store plan of each carried one.
fn homes(
    f: &Function,
    (facts, assume): (&AddrFacts, &Assumed),
    (lm, l, idom): (&LoopMem, usize, &[Option<Block>]),
) -> Vec<(Home, Plan)> {
    let cx = HomeCx {
        f,
        facts,
        assume,
        lm,
        l,
        idom,
        banned: control_and_circ_uses(f, lm, l),
    };
    let mut out = Vec::new();
    for k in 0..f.blocks[lm.e].insts.len() {
        let Some((v, a)) = cx.preheader_load(k) else {
            continue;
        };
        if use_count(f, &lm.body, v) > 0 && cx.misses_stores(a) {
            out.push((
                Home {
                    value: v,
                    addr: a,
                    param: None,
                },
                None,
            ));
        }
        out.extend(cx.carried(v, a));
    }
    out
}

/// What [`homes`] looks at: the function, the address facts and versioning facts, the loop,
/// its latch, the dominator tree and the values that must stay in registers.
struct HomeCx<'a> {
    f: &'a Function,
    facts: &'a AddrFacts,
    assume: &'a Assumed,
    lm: &'a LoopMem,
    l: usize,
    idom: &'a [Option<Block>],
    banned: BTreeSet<Value>,
}

impl HomeCx<'_> {
    // TRLC-LINKS: REQ-TC-145
    /// The preheader's instruction `k` as `v = load a` of a one-word R value at a
    /// loop-invariant address that nothing later in the preheader may write: `(v, a)`.
    fn preheader_load(&self, k: usize) -> Option<(Value, Value)> {
        let (f, lm) = (self.f, self.lm);
        let pre = &f.blocks[lm.e].insts;
        let ld = &pre[k];
        let (Opcode::Load, Some(v), false) = (ld.op, ld.result, ld.flags.vol) else {
            return None;
        };
        let (a, t) = (ld.args[0], f.ty(v));
        let usable = r_class(t) && t != Type::F40 && !lm.defined.contains(&a);
        let later_ok = pre[k + 1..].iter().all(|i| match i.op {
            Opcode::Store => self.disjoint(a, (i.args[0], f.ty(i.args[1]))),
            Opcode::Call => i.flags.nomem,
            o => !o.has_side_effects(),
        });
        (usable && later_ok && !self.banned.contains(&v)).then_some((v, a))
    }

    // TRLC-LINKS: REQ-TC-145
    /// The word at `a` and the access of type `tb` at `b` share no word.
    fn disjoint(&self, a: Value, (b, tb): (Value, Type)) -> bool {
        let t = self.f.ty(a);
        let t = if matches!(t, Type::Ptr(_)) {
            Type::I32
        } else {
            t
        };
        self.facts
            .disjoint((self.assume, self.lm.h), (a, t), (b, tb))
    }

    // TRLC-LINKS: REQ-TC-145
    /// No store of the body may hit the word at `a`.
    fn misses_stores(&self, a: Value) -> bool {
        self.lm
            .acc
            .iter()
            .all(|(b, tb, st)| !*st || self.disjoint(a, (*b, *tb)))
    }

    // TRLC-LINKS: REQ-TC-145
    /// The carried home of the preheader load `v = load a`: `v` is the entry argument of
    /// exactly one header parameter, no body access may touch the word, and it has a store
    /// plan.
    fn carried(&self, v: Value, a: Value) -> Option<(Home, Plan)> {
        let (f, lm) = (self.f, self.lm);
        let Term::Br(entry) = &f.blocks[lm.e].term else {
            return None;
        };
        let params: Vec<usize> = (0..entry.args.len())
            .filter(|j| entry.args[*j] == v)
            .collect();
        let [j] = params[..] else { return None };
        let p = f.blocks[lm.h].params[j];
        let clear = lm.acc.iter().all(|(b, tb, _)| self.disjoint(a, (*b, *tb)));
        if self.banned.contains(&p) || !clear {
            return None;
        }
        let hm = Home {
            value: p,
            addr: a,
            param: Some(j),
        };
        let plan = store_plan(f, (self.facts, lm, self.l, self.idom), &hm)?;
        Some((hm, Some(plan)))
    }
}

// TRLC-LINKS: REQ-TC-145
/// Values that must stay in registers: operands of the compares that control the loop
/// (header and latch branches; counted loops) and of circular-buffer operations.
fn control_and_circ_uses(f: &Function, lm: &LoopMem, l: usize) -> BTreeSet<Value> {
    let conds: BTreeSet<Value> = [lm.h, l]
        .iter()
        .filter_map(|b| match &f.blocks[*b].term {
            Term::CondBr(c, ..) => Some(*c),
            _ => None,
        })
        .collect();
    let pinned = |i: &&Inst| {
        matches!(i.op, Opcode::CircNew | Opcode::CircAdd | Opcode::CircPtr)
            || i.result.is_some_and(|r| conds.contains(&r))
    };
    lm.body
        .iter()
        .flat_map(|b| f.blocks[*b].insts.iter())
        .filter(pinned)
        .flat_map(|i| i.args.iter().copied())
        .collect()
}

/// Blocks of the body reachable from `from` without passing through the header.
// TRLC-LINKS: REQ-TC-145
fn reach_from(f: &Function, lm: &LoopMem, from: usize) -> BTreeSet<usize> {
    let mut seen = BTreeSet::new();
    let mut work = vec![from];
    while let Some(b) = work.pop() {
        let next: Vec<usize> = f.blocks[b]
            .term
            .targets()
            .iter()
            .map(|t| t.block.0 as usize)
            .filter(|s| *s != lm.h && lm.body.contains(s))
            .collect();
        work.extend(next.into_iter().filter(|s| seen.insert(*s)));
    }
    seen
}

/// Whether `v` is used in block `b` at instruction index `from` or later (or in its
/// terminator).
// TRLC-LINKS: REQ-TC-145
fn used_from(blk: &BlockData, from: usize, v: Value) -> bool {
    blk.insts[from..].iter().any(|i| i.args.contains(&v)) || blk.term.uses().contains(&v)
}

// TRLC-LINKS: REQ-TC-145
/// The store plan of carried home `hm`, or `None` when it cannot be demoted.
fn store_plan(
    f: &Function,
    (facts, lm, l, idom): (&AddrFacts, &LoopMem, usize, &[Option<Block>]),
    hm: &Home,
) -> Option<StorePlan> {
    let j = hm.param?;
    let x = f.blocks[l]
        .term
        .targets()
        .into_iter()
        .find(|t| t.block.0 as usize == lm.h)?
        .args[j];
    let mut cx = PlanCx {
        f,
        lm,
        idom,
        p: hm.value,
        x,
        sblk: l,
    };
    let after_def = cx.after_def(l);
    cx.sblk = after_def.unwrap_or(l);
    let key = facts.key_of(hm.addr);
    let mut drop = Vec::new();
    // Exit blocks entered with the word holding p.
    let mut holds_p: BTreeSet<usize> = BTreeSet::new();
    for e in &lm.exits {
        let state = cx.exit_state(*e);
        if state == Some(false) || x == hm.value && state.is_some() {
            holds_p.insert(*e);
        }
        drop.extend(cx.write_backs(*e, state, |a| facts.key_of(a) == key));
    }
    let reload = cx.outside_uses(&drop, &holds_p)?;
    Some(StorePlan {
        x,
        after_def,
        drop,
        reload,
    })
}

/// What [`store_plan`] looks at: the function, the loop, the dominator tree, the carried
/// parameter `p`, its latch argument `x` and the block of the store of `x`.
struct PlanCx<'a> {
    f: &'a Function,
    lm: &'a LoopMem,
    idom: &'a [Option<Block>],
    p: Value,
    x: Value,
    sblk: usize,
}

impl PlanCx<'_> {
    // TRLC-LINKS: REQ-TC-145
    /// The block of `x`'s definition when the store can go right after it: the block
    /// dominates the latch `l` and no use of `p` follows the definition in the iteration.
    fn after_def(&self, l: usize) -> Option<usize> {
        let (f, lm, p) = (self.f, self.lm, self.p);
        if self.x == p {
            return None;
        }
        let (b, k) = lm.body.iter().find_map(|b| {
            let k = f.blocks[*b]
                .insts
                .iter()
                .position(|i| i.result == Some(self.x))?;
            Some((*b, k))
        })?;
        let later_use = used_from(&f.blocks[b], k + 1, p)
            || reach_from(f, lm, b)
                .iter()
                .any(|r| used_from(&f.blocks[*r], 0, p));
        (dominates(self.idom, Block(b as u32), Block(l as u32)) && !later_use).then_some(b)
    }

    // TRLC-LINKS: REQ-TC-145
    /// Memory on the edge from body block `src`: holding `x` (after the store, `true`) or
    /// `p` (before it, `false`); `None` when it depends on the path.
    fn after_store(&self, src: usize) -> Option<bool> {
        let s = self.sblk;
        if self.x == self.p || dominates(self.idom, Block(s as u32), Block(src as u32)) {
            Some(true)
        } else if src != s && !reach_from(self.f, self.lm, s).contains(&src) {
            Some(false)
        } else {
            None
        }
    }

    // TRLC-LINKS: REQ-TC-145
    /// Memory on entry to exit block `e`, when all its edges agree.
    fn exit_state(&self, e: usize) -> Option<bool> {
        let enters = |b: &usize| {
            self.f.blocks[*b]
                .term
                .targets()
                .iter()
                .any(|t| t.block.0 as usize == e)
        };
        let states: BTreeSet<Option<bool>> = self
            .lm
            .body
            .iter()
            .filter(|b| enters(b))
            .map(|s| self.after_store(*s))
            .collect();
        match states.len() {
            1 => *states.iter().next().unwrap(),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-145
    /// The write-backs of the word (`is_home` of the address) at the start of exit block
    /// `e`, before any other effect, that store what memory holds already (`state`).
    fn write_backs(
        &self,
        e: usize,
        state: Option<bool>,
        is_home: impl Fn(Value) -> bool,
    ) -> Vec<(usize, usize)> {
        let held = state.map(|after| if after { self.x } else { self.p });
        let home_store = |i: &Inst| i.op == Opcode::Store && is_home(i.args[0]);
        let nomem_call = |i: &Inst| i.op == Opcode::Call && i.flags.nomem;
        let other_effect = |i: &Inst| i.op.has_side_effects() && !home_store(i) && !nomem_call(i);
        self.f.blocks[e]
            .insts
            .iter()
            .take_while(|i| !other_effect(i))
            .enumerate()
            .filter(|(_, i)| home_store(i))
            .filter(|(_, i)| held == Some(i.args[1]))
            .map(|(k, _)| (e, k))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-145
    /// Blocks outside the body that use `p` other than by a dropped write-back: they must be
    /// exit blocks entered with the word holding `p` (they reload it); `None` otherwise.
    fn outside_uses(
        &self,
        drop: &[(usize, usize)],
        holds_p: &BTreeSet<usize>,
    ) -> Option<Vec<usize>> {
        let p = self.p;
        let uses = |(bi, b): &(usize, &BlockData)| {
            let in_insts = b
                .insts
                .iter()
                .enumerate()
                .any(|(k, i)| i.args.contains(&p) && !drop.contains(&(*bi, k)));
            !self.lm.body.contains(bi) && (in_insts || b.term.uses().contains(&p))
        };
        let reload: Vec<usize> = self
            .f
            .blocks
            .iter()
            .enumerate()
            .filter(uses)
            .map(|(bi, _)| bi)
            .collect();
        reload.iter().all(|b| holds_p.contains(b)).then_some(reload)
    }
}

/// Every use of `v` in block `blk` reads `r` instead.
// TRLC-LINKS: REQ-TC-145, REQ-TC-208
pub(crate) fn subst_value(blk: &mut BlockData, v: Value, r: Value) {
    let swap = |x: &mut Value| {
        if *x == v {
            *x = r;
        }
    };
    blk.insts
        .iter_mut()
        .flat_map(|i| i.args.iter_mut())
        .for_each(swap);
    if let Term::CondBr(c, ..) | Term::Switch(c, ..) | Term::Ret(Some(c)) = &mut blk.term {
        swap(c);
    }
    blk.term
        .targets_mut()
        .into_iter()
        .flat_map(|t| t.args.iter_mut())
        .for_each(swap);
}

// TRLC-LINKS: REQ-TC-145
fn load_inst(f: &mut Function, addr: Value, t: Type) -> (Value, Inst) {
    let r = f.new_value(t);
    (
        r,
        Inst {
            result: Some(r),
            ty: Some(t),
            op: Opcode::Load,
            flags: Flags::default(),
            imm: Imm::None,
            args: vec![addr],
        },
    )
}

// TRLC-LINKS: REQ-TC-145
/// Demotes `hm` in loop `lm` with latch `l`.
fn rewrite(f: &mut Function, (lm, l): (&LoopMem, usize), (hm, plan): (&Home, Option<&StorePlan>)) {
    if let Some(sp) = plan {
        fix_exits(f, hm, sp);
    }
    // Every body use reads the home: one load per block, before the first use.
    for b in lm.body.iter().copied() {
        reload_uses(f, hm, b);
    }
    let Some(j) = hm.param else {
        return;
    };
    if let Some(sp) = plan.filter(|sp| sp.x != hm.value) {
        store_new_value(f, (hm.addr, sp), l);
    }
    // The header parameter goes.
    f.blocks[lm.h].params.remove(j);
    for b in [lm.e, l] {
        let into_header = f.blocks[b]
            .term
            .targets_mut()
            .into_iter()
            .filter(|t| t.block.0 as usize == lm.h);
        into_header.for_each(|t| {
            t.args.remove(j);
        });
    }
}

// TRLC-LINKS: REQ-TC-145
/// Drops the exit write-backs memory already holds and reloads the home in the exit blocks
/// that use the parameter.
fn fix_exits(f: &mut Function, hm: &Home, sp: &StorePlan) {
    let mut drop = sp.drop.clone();
    // Indices descending per block.
    drop.sort_by(|x, y| y.cmp(x));
    for (b, k) in drop {
        f.blocks[b].insts.remove(k);
    }
    let t = f.ty(hm.value);
    for b in &sp.reload {
        let (r, ld) = load_inst(f, hm.addr, t);
        let blk = &mut f.blocks[*b];
        subst_value(blk, hm.value, r);
        blk.insts.insert(0, ld);
    }
}

// TRLC-LINKS: REQ-TC-145
/// In block `b`, a load of the home before the first use of the home's value, and every
/// use reading it.
fn reload_uses(f: &mut Function, hm: &Home, b: usize) {
    let v = hm.value;
    let first = f.blocks[b].insts.iter().position(|i| i.args.contains(&v));
    let in_term = f.blocks[b].term.uses().contains(&v);
    let at = match (first, in_term) {
        (Some(k), _) => k,
        (None, true) => f.blocks[b].insts.len(),
        (None, false) => return,
    };
    let t = f.ty(v);
    let (r, ld) = load_inst(f, hm.addr, t);
    let blk = &mut f.blocks[b];
    subst_value(blk, v, r);
    blk.insts.insert(at, ld);
}

// TRLC-LINKS: REQ-TC-145
/// The store of the latch argument to the home at `a`: right after its definition, or at
/// the end of the latch `l`.
fn store_new_value(f: &mut Function, (a, sp): (Value, &StorePlan), l: usize) {
    let st = Inst {
        result: None,
        ty: None,
        op: Opcode::Store,
        flags: Flags::default(),
        imm: Imm::None,
        args: vec![a, sp.x],
    };
    let at = sp.after_def.and_then(|b| {
        let k = f.blocks[b]
            .insts
            .iter()
            .position(|i| i.result == Some(sp.x))?;
        Some((b, k + 1))
    });
    match at {
        Some((b, k)) => f.blocks[b].insts.insert(k, st),
        None => f.blocks[l].insts.push(st),
    }
}

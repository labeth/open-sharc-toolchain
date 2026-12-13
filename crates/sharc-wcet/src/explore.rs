// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Control flow and value analysis of one function invocation (phase A).
//!
//! The control-flow graph is discovered together with the abstract states: a node is an
//! instruction address in a sequencer context (pending delayed branch, active hardware loops),
//! so delay slots and loop ends get their exact successors (PGR 4-20..4-24 delayed branches,
//! 4-44..4-78 loops). Calls are analysed in the caller's state (virtual inlining, memoised by
//! entry state) and continue with the callee's exit state.

use crate::annot::ICall;
use crate::guards::Track;
use crate::hwind;
use crate::pipe::{info_of, PipeState};
use crate::state::{MemFacts, State};
use crate::val::{Base, Val};
use crate::Analyzer;
use sharc_isa::machine::Flow as Cof;
use sharc_isa::{decode, Cond, Insn, Kind, MoveReg, Space, Target, Ureg};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// An active hardware loop (loop stack entry, PGR 4-46).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct HwLoop {
    pub do_pc: u32,
    pub top: u32,
    pub end: u32,
    /// Termination: LCE (counter), TRUE (FOREVER) or an arithmetic condition.
    pub term: u8,
    pub counter: bool,
}

/// What happens after the delay slots of a delayed branch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Flow {
    Jump(u32),
    /// A call from the branch at `site`, returning to `ret`.
    Call {
        site: u32,
        ret: u32,
    },
    Ret,
}

/// Sequencer context of a node.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Ctx {
    /// Delay slots left and the flow after them.
    pub delay: Option<(u8, Flow)>,
    pub loops: Vec<HwLoop>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Key {
    Insn(u32, Ctx),
    Call(u32, u32, Ctx),
    Exit,
}

/// Callee of a call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Callee {
    Func(u32),
    /// Time accounted elsewhere (annotation `icall ... = extern`).
    Extern,
}

#[derive(Clone, Debug)]
pub struct Node {
    pub key: Key,
    pub state: Option<State>,
    pub visits: u32,
    /// Successors with the flow cost of the edge (taken branches, loop exits).
    pub succs: BTreeMap<usize, u32>,
    /// Call nodes: (callee, index of the analysed invocation in `Analyzer::funcs`).
    pub calls: Vec<(Callee, Option<usize>)>,
}

impl Node {
    // TRLC-LINKS: REQ-TC-110
    pub fn pc(&self) -> Option<u32> {
        match &self.key {
            Key::Insn(pc, _) => Some(*pc),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-110
    pub fn ctx(&self) -> Option<&Ctx> {
        match &self.key {
            Key::Insn(_, c) | Key::Call(_, _, c) => Some(c),
            Key::Exit => None,
        }
    }
}

/// A problem that makes the bound unknown (or the analysis incomplete).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Issue {
    pub pc: u32,
    pub what: String,
}

/// Phase A result of one invocation.
#[derive(Clone, Debug)]
pub struct Func {
    pub entry: u32,
    pub entry_state: State,
    pub nodes: Vec<Node>,
    pub exit: usize,
    pub exit_state: Option<State>,
    pub issues: Vec<Issue>,
    /// Call sites -> callees (resolved at the branch).
    pub sites: BTreeMap<u32, Vec<Callee>>,
    /// Phase B (timing) results, filled by `timing::bound`.
    pub timing: Option<crate::timing::FuncTiming>,
}

// TRLC-LINKS: REQ-TC-110
pub fn decode_at(an: &Analyzer, pc: u32) -> Result<Insn, String> {
    let w = an
        .im
        .word(pc)
        .ok_or_else(|| format!("no code at {pc:#x}"))?;
    if (0x10_0000..0x20_0000).contains(&pc) || pc >= 0x60_0000 {
        return Err(format!("VISA code at {pc:#x} is not supported"));
    }
    decode(w, Space::Isa).map_err(|_| format!("undefined instruction {w:012x} at {pc:#x}"))
}

// TRLC-LINKS: REQ-TC-110
/// Whether `insn` pushes the PC (the second delay slot of an ABI call, docs/abi.md).
fn pushes_pc(insn: &Insn) -> bool {
    insn.mv
        .iter()
        .flatten()
        .any(|m| m.write && m.reg == MoveReg::Reg(Ureg::PC))
}

// TRLC-LINKS: REQ-TC-110
/// The caller-saved state after an unknown (extern) callee (docs/abi.md "Registers").
fn clobber_abi(s: &mut State) {
    for r in [0, 1, 2, 4, 8, 12] {
        s.r[r] = Val::Top;
    }
    for i in [4, 12, 13] {
        s.i[i] = Val::Top;
    }
    for m in [4, 12] {
        s.m[m] = Val::Top;
    }
    s.b = [Val::Top; 16];
    s.lcntr = Val::Top;
    s.flags = None;
    s.pipe = PipeState::worst();
    if s.escaped {
        s.stack.clear();
    }
    // stack words the callee may write through pointer arguments
    if [4usize, 8, 12]
        .iter()
        .any(|&r| matches!(s.r[r], Val::Rel(Base::Stack, ..)))
    {
        s.stack.clear();
    }
}

/// Callee-saved data registers (docs/abi.md).
const SAVED: [usize; 10] = [3, 5, 6, 7, 9, 10, 11, 13, 14, 15];
/// Callee-saved I and M registers (docs/abi.md).
const SAVED_I: [usize; 11] = [0, 1, 2, 3, 5, 8, 9, 10, 11, 14, 15];
const SAVED_M: [usize; 8] = [0, 1, 2, 3, 8, 9, 10, 11];
/// Stack words above the callee's frame pointer that may be its arguments.
const ARG_WORDS: i64 = 8;

// TRLC-LINKS: REQ-TC-110
/// The callee's entry state with the caller-specific parts replaced by placeholders (the
/// callee-saved registers and the caller's frames beyond the argument words): a weaker state,
/// so the callee's analysis stays sound, and the memo key no longer depends on the caller's
/// loop iteration. [`substitute`] maps the placeholders back at the return.
fn generalize(s: &State, d: u8) -> State {
    let mut g = s.clone();
    g.hw.clear();
    for r in SAVED {
        g.r[r] = Val::Rel(Base::EntryR(d, r as u8), 0, 0);
    }
    for i in SAVED_I {
        g.i[i] = Val::Rel(Base::EntryR(d, 16 + i as u8), 0, 0);
    }
    for m in SAVED_M {
        g.m[m] = Val::Rel(Base::EntryR(d, 32 + m as u8), 0, 0);
    }
    let fp = match s.i[6] {
        Val::Rel(Base::Stack, fp, q) if fp == q => Some(fp),
        _ => None,
    };
    if let Some(fp) = fp {
        for &o in s.stack.keys().filter(|&&o| o > fp + ARG_WORDS) {
            g.stack.insert(o, Val::Rel(Base::EntrySlot(d, o), 0, 0));
        }
    }
    g
}

// TRLC-LINKS: REQ-TC-110
/// The caller's value of register `r` (R 0-15, I 16-31, M 32-47).
fn entry_reg(caller: &State, r: u8) -> Val {
    match r {
        0..=15 => caller.r[r as usize],
        16..=31 => caller.i[r as usize - 16],
        _ => caller.m[(r as usize - 32) & 15],
    }
}

// TRLC-LINKS: REQ-TC-110
/// A placeholder of call depth `d` replaced by the caller's value.
fn placeholder(v: Val, caller: &State, d: u8) -> Val {
    match v {
        Val::Rel(Base::EntryR(e, r), lo, hi) if e == d => shift(entry_reg(caller, r), lo, hi),
        Val::Rel(Base::EntrySlot(e, o), lo, hi) if e == d => {
            shift(caller.stack.get(&o).copied().unwrap_or(Val::Top), lo, hi)
        }
        v => v,
    }
}

// TRLC-LINKS: REQ-TC-110
/// The callee's exit state in the caller: placeholders become the caller's values.
fn substitute(x: &State, caller: &State, d: u8) -> State {
    let mut y = x.clone();
    let regs = [&mut y.r, &mut y.i, &mut y.m, &mut y.l, &mut y.b];
    for v in regs.into_iter().flat_map(|a| a.iter_mut()) {
        *v = placeholder(*v, caller, d);
    }
    y.lcntr = placeholder(y.lcntr, caller, d);
    y.stack = y
        .stack
        .iter()
        .map(|(k, v)| (*k, placeholder(*v, caller, d)))
        .filter(|(_, v)| *v != Val::Top)
        .collect();
    y
}

// TRLC-LINKS: REQ-TC-110
fn shift(v: Val, lo: i64, hi: i64) -> Val {
    if lo == 0 && hi == 0 {
        return v;
    }
    if lo == i64::MIN || hi == i64::MAX {
        return Val::Top;
    }
    v.plus(Val::range(lo, hi))
}

const WIDEN_AFTER: u32 = 3;
/// Analysed invocations per entry (memory: each keeps its graph and states).
const MAX_FUNCS: usize = 4000;
/// Invocations abstract unrolling may add for one loop.
const UNROLL_FUNCS: usize = 300;
const MAX_STEPS: u64 = 2_000_000;

/// Successors of a node: (key, state, flow cost).
type Outs = Vec<(Key, State, u32)>;

// TRLC-LINKS: REQ-TC-110
/// Two optional states joined (either alone if the other is missing).
fn join_opt(a: Option<State>, b: Option<State>) -> Option<State> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.join(&b, false)),
        (a, b) => a.or(b),
    }
}

// ENGMODEL-LINKS: TR-WCETFP-JOIN, TR-WCETFP-STABLE, EVT-SM-WCETFP-STABLE
// TRLC-LINKS: REQ-TC-110, REQ-TC-230
/// A node's state after `so` arrives (None: unchanged).
fn joined(node: &Node, mut so: State) -> Option<State> {
    hwind::fit(&node.key, &mut so);
    match &node.state {
        None => Some(so),
        Some(old) => {
            let mut j = old.join(&so, node.visits >= WIDEN_AFTER);
            hwind::fit(&node.key, &mut j);
            (j != *old).then_some(j)
        }
    }
}

/// The worklist of phase A over one invocation.
struct Walk {
    index: HashMap<Key, usize>,
    work: BTreeSet<usize>,
    issues: BTreeSet<Issue>,
}

impl Walk {
    // TRLC-LINKS: REQ-TC-110
    /// The node of `k` (added on first use).
    fn node(&mut self, nodes: &mut Vec<Node>, k: Key) -> usize {
        *self.index.entry(k.clone()).or_insert_with(|| {
            nodes.push(Node {
                key: k,
                state: None,
                visits: 0,
                succs: BTreeMap::new(),
                calls: vec![],
            });
            nodes.len() - 1
        })
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-230
    /// State `so` flows from node `n` to `k` with `cost`.
    fn propagate(&mut self, f: &mut Func, n: usize, (k, so, cost): (Key, State, u32)) {
        let m = self.node(&mut f.nodes, k);
        let c = f.nodes[n].succs.entry(m).or_insert(cost);
        *c = (*c).max(cost);
        let node = &mut f.nodes[m];
        if let Some(ns) = joined(node, so) {
            node.state = Some(ns);
            node.visits += 1;
            self.work.insert(m);
        }
    }
}

/// The loop abstract unrolling bounds: function `fk`, header `h`, its body and the nodes
/// entering it from outside.
#[derive(Debug)]
pub struct LoopRef<'a> {
    pub fk: usize,
    pub h: usize,
    pub body: &'a BTreeSet<usize>,
    pub entries: &'a [usize],
}

/// The graph of the function being unrolled, and the call sites the steps find.
struct Unroller {
    keys: Vec<Key>,
    index: HashMap<Key, usize>,
    sites: BTreeMap<u32, Vec<Callee>>,
    sites_mut: BTreeMap<u32, Vec<Callee>>,
    dbg: bool,
}

impl Unroller {
    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    fn new(f: &Func) -> Unroller {
        let keys: Vec<Key> = f.nodes.iter().map(|n| n.key.clone()).collect();
        let index = keys
            .iter()
            .cloned()
            .enumerate()
            .map(|(i, k)| (k, i))
            .collect();
        Unroller {
            keys,
            index,
            sites: f.sites.clone(),
            sites_mut: f.sites.clone(),
            dbg: std::env::var_os("SHARC_WCET_DEBUG").is_some(),
        }
    }

    fn debug(&self, m: impl FnOnce() -> String) {
        if self.dbg {
            eprintln!("{}", m());
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    /// The successors of node `n` from `s` (None: the step fails).
    fn step(&mut self, an: &mut Analyzer, n: usize, s: &State) -> Option<Outs> {
        let Unroller {
            keys,
            sites,
            sites_mut,
            ..
        } = self;
        match &keys[n] {
            Key::Insn(pc, ctx) => an.step_insn((*pc, ctx), s, sites_mut).ok(),
            Key::Call(site, ret, ctx) => {
                let callees = sites.get(site).cloned().unwrap_or_default();
                let (o, _, iss) = an.step_call(&callees, (*ret, ctx), s);
                iss.is_empty().then_some(o)
            }
            Key::Exit => Some(vec![]),
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    /// The node of `key` (None: a node the graph does not have).
    fn node_of(&self, key: &Key) -> Option<usize> {
        let m = self.index.get(key).copied();
        if m.is_none() {
            self.debug(|| format!("  new node {key:?}"));
        }
        m
    }
}

/// One iteration of abstract unrolling: the body's states and the state at the next header.
struct Iteration {
    states: HashMap<usize, (State, u32)>,
    work: BTreeSet<usize>,
    next: Option<State>,
}

impl Iteration {
    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    /// State `so` arrives at node `m`: at the header it is the next iteration, in the body it
    /// is joined (widened after a few visits).
    fn absorb(&mut self, lp: &LoopRef, (m, key, mut so): (usize, &Key, State)) {
        hwind::fit(key, &mut so);
        if m == lp.h {
            self.next = join_opt(self.next.take(), Some(so));
            return;
        }
        if !lp.body.contains(&m) {
            return;
        }
        let upd = match self.states.get(&m) {
            None => Some((so, 1)),
            Some((old, v)) => {
                let mut j = old.join(&so, *v >= WIDEN_AFTER);
                hwind::fit(key, &mut j);
                (j != *old).then_some((j, v + 1))
            }
        };
        if let Some(u) = upd {
            self.states.insert(m, u);
            self.work.insert(m);
        }
    }
}

// TRLC-LINKS: REQ-TC-110
/// The frame pointer a call pushed, if the callee's frame pointer is a known stack word
/// holding one.
fn caller_fp(s: &State) -> Option<Val> {
    let Val::Rel(Base::Stack, o, p) = s.i[6] else {
        return None;
    };
    match (o == p, s.stack.get(&o)) {
        (true, Some(&v @ Val::Rel(Base::Stack, ..))) => Some(v),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-110
/// The state after an extern callee: the ABI clobbers, and the callee's RFRAME (docs/abi.md
/// return sequence): I7 = I6, I6 = the caller's frame pointer pushed by the call.
fn extern_call(s: &State) -> State {
    let mut x = s.clone();
    clobber_abi(&mut x);
    if let Some(v) = caller_fp(s) {
        x.i[7] = s.i[6];
        x.i[6] = v;
    }
    x
}

// TRLC-LINKS: REQ-TC-110
/// The return address slot holds the marker in the callee.
fn mark_return_slot(cs: &mut State) {
    let Val::Rel(Base::Stack, o, p) = cs.i[6] else {
        return;
    };
    if o == p && cs.stack.contains_key(&(o - 1)) {
        cs.stack.insert(o - 1, Val::Rel(Base::Ret, 0, 0));
    }
}

/// An instruction being stepped: where, in which context, from which state.
struct Here<'a> {
    pc: u32,
    ctx: &'a Ctx,
    s: &'a State,
    insn: Insn,
}

/// Executing one instruction on a state (with its pipeline effect).
struct Exec<'a> {
    insn: &'a Insn,
    pc: u32,
    facts: &'a dyn MemFacts,
    regions: &'a crate::mem::RegionMap,
}

impl Exec<'_> {
    // TRLC-LINKS: REQ-TC-110
    fn info(&self, acc: &[crate::state::Access]) -> crate::pipe::PipeInfo {
        let iop_w = acc
            .iter()
            .any(|a| a.write && self.regions.of(a.addr).iop_periph);
        info_of(self.insn, iop_w)
    }

    // TRLC-LINKS: REQ-TC-110
    /// The instruction executed.
    fn run(&self, st: &State) -> State {
        let mut x = st.clone();
        let acc = x.exec(self.insn, self.pc, self.facts);
        x.pipe = st.pipe.push(self.info(&acc));
        x
    }

    // TRLC-LINKS: REQ-TC-110
    /// Compute and moves not executed: still an instruction in the pipeline.
    fn keep(&self, st: &State) -> State {
        let mut x = st.clone();
        let mut y = st.clone();
        let acc = y.exec(self.insn, self.pc, self.facts);
        x.pipe = st.pipe.push(self.info(&acc));
        x
    }

    // TRLC-LINKS: REQ-TC-110
    fn els(&self) -> bool {
        matches!(
            self.insn.kind,
            Kind::Branch { els: true, .. } | Kind::Return { els: true, .. }
        )
    }

    // TRLC-LINKS: REQ-TC-110
    /// The taken state of a branch (an ELSE branch runs its compute when not taken).
    fn branch_taken(&self, s: &State) -> Option<State> {
        let x = s.refine(self.insn.cond, true)?;
        Some(if self.els() {
            self.keep(&x)
        } else {
            self.run(&x)
        })
    }

    // TRLC-LINKS: REQ-TC-110
    /// The not-taken state of a branch.
    fn branch_fall(&self, s: &State) -> Option<State> {
        if self.insn.cond.is_true() {
            return None;
        }
        let x = s.refine(self.insn.cond, false)?;
        Some(if self.els() {
            self.run(&x)
        } else {
            self.keep(&x)
        })
    }

    // TRLC-LINKS: REQ-TC-110
    /// (taken-or-executed state, not-taken state).
    fn paths(&self, s: &State) -> (Option<State>, Option<State>) {
        let cond = self.insn.cond;
        if is_branch(self.insn) {
            return (self.branch_taken(s), self.branch_fall(s));
        }
        if cond.is_true() {
            return (None, Some(self.run(s)));
        }
        let a = s.refine(cond, true).map(|x| self.run(&x));
        let b = s.refine(cond, false).map(|x| self.keep(&x));
        (None, join_opt(a, b))
    }
}

// TRLC-LINKS: REQ-TC-114
/// An edge into `key` reaches the instruction at `f`: directly, or through the delay slots of
/// a branch to it.
fn enters(key: &Key, f: u32) -> bool {
    match key {
        Key::Insn(p, c) => *p == f || matches!(c.delay, Some((_, Flow::Jump(t))) if t == f),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-110
fn is_branch(insn: &Insn) -> bool {
    matches!(insn.kind, Kind::Branch { .. } | Kind::Return { .. })
}

// TRLC-LINKS: REQ-TC-110
/// A PUSH/POP of the loop or PC stack.
fn loop_or_pc_stack(st: sharc_isa::insn::StackOps) -> bool {
    let push = st.push_loop || st.push_pc;
    let pop = st.pop_loop || st.pop_pc;
    push || pop
}

// TRLC-LINKS: REQ-TC-110
/// The return address of a call at `pc`.
fn ret_of(pc: u32, db: bool) -> u32 {
    if db {
        pc + 3
    } else {
        pc + 1
    }
}

// TRLC-LINKS: REQ-TC-110
/// The edges at a loop end: back to the top, or out (PGR 4-51, 4-58).
fn loop_end_edges(pc: u32, (l, c): (HwLoop, Ctx), fs: State) -> Outs {
    let mut out = vec![(Key::Insn(l.top, c.clone()), fs.clone(), 0)];
    if l.term != 31 {
        let mut x = c;
        x.loops.pop();
        let cost = loop_exit_cost(&l);
        out.push((Key::Insn(pc + 1, x), fs, cost));
    }
    out
}

// TRLC-LINKS: REQ-TC-110
/// A DO: the loop pushed on the loop stack.
fn do_edge(h: &Here, (count, term, rel): (bool, Cond, i32), fs: State) -> Result<Outs, String> {
    let end = h.pc.wrapping_add(rel as u32) & 0xFF_FFFF;
    let counter = count || term == Cond::LCE;
    let mut c = h.ctx.clone();
    if c.loops.iter().any(|l| l.end == end) {
        return Err("nested loops with the same end (PGR 4-70)".into());
    }
    if c.loops.len() >= 6 {
        return Err("loop stack overflow (6 entries, PGR 4-52)".into());
    }
    c.loops.push(HwLoop {
        do_pc: h.pc,
        top: h.pc + 1,
        end,
        term: term.0,
        counter,
    });
    Ok(vec![(Key::Insn(h.pc + 1, c), fs, 0)])
}

impl Analyzer<'_> {
    // ENGMODEL-LINKS: STATE-WCET-EXPLORING, TR-WCET-GRAPH-BUILT, EVT-SM-WCET-GRAPH-BUILT
    // TRLC-LINKS: REQ-TC-110, REQ-TC-490
    /// Phase A of `entry` from `state` (under the function's ring fact, if any); returns the
    /// index in `self.funcs` (memoised).
    pub fn explore(&mut self, entry: u32, mut state: State) -> usize {
        crate::ring::at_entry(&self.ent.rings, entry, &mut state);
        if let Some(&k) = self.memo.get(&(entry, state.clone())) {
            return k;
        }
        if self.funcs.len() >= MAX_FUNCS {
            let what = format!("analysis budget exceeded ({MAX_FUNCS} invocations): no bound");
            return self.unanalysed(entry, State::abi_entry(), what);
        }
        if self.active.contains(&entry) || self.active.len() > 64 {
            let what = "recursion (or call depth > 64): no bound".into();
            return self.unanalysed(entry, state, what);
        }
        self.active.push(entry);
        let f = self.explore_inner(entry, state.clone());
        self.active.pop();
        let k = self.funcs.len();
        self.funcs.push(f);
        self.memo.insert((entry, state), k);
        k
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    /// An invocation that is not analysed, with the issue why.
    fn unanalysed(&mut self, entry: u32, entry_state: State, what: String) -> usize {
        let k = self.funcs.len();
        self.funcs.push(Func {
            entry,
            entry_state,
            nodes: vec![],
            exit: 0,
            exit_state: None,
            issues: vec![Issue { pc: entry, what }],
            sites: BTreeMap::new(),
            timing: None,
        });
        k
    }

    // ENGMODEL-LINKS: STATE-WCETFP-ITERATING, STATE-WCETFP-CONVERGED, STATE-WCETFP-DIVERGED, TR-WCETFP-CONVERGED, TR-WCETFP-BUDGET, EVT-SM-WCETFP-EMPTY, EVT-SM-WCETFP-BUDGET
    // TRLC-LINKS: REQ-TC-110, REQ-TC-230, REQ-TC-231
    fn explore_inner(&mut self, entry: u32, st0: State) -> Func {
        let mut f = Func {
            entry,
            entry_state: st0.clone(),
            nodes: vec![],
            exit: 0,
            exit_state: None,
            issues: vec![],
            sites: BTreeMap::new(),
            timing: None,
        };
        let mut w = Walk {
            index: HashMap::new(),
            work: BTreeSet::new(),
            issues: BTreeSet::new(),
        };
        f.exit = w.node(&mut f.nodes, Key::Exit);
        let e = w.node(&mut f.nodes, Key::Insn(entry, Ctx::default()));
        f.nodes[e].state = Some(st0);
        w.work.insert(e);
        let mut steps = 0u64;
        while let Some(n) = w.work.pop_first() {
            steps += 1;
            if steps > MAX_STEPS {
                w.issues.insert(Issue {
                    pc: entry,
                    what: "value analysis did not converge".into(),
                });
                break;
            }
            for o in self.node_outs(&mut f, n, &mut w.issues) {
                w.propagate(&mut f, n, o);
            }
        }
        f.issues = w.issues.into_iter().collect();
        f
    }

    // TRLC-LINKS: REQ-TC-110
    /// The successors of node `n` of `f` (the exit records the exit state).
    fn node_outs(&mut self, f: &mut Func, n: usize, issues: &mut BTreeSet<Issue>) -> Outs {
        let Some(s) = f.nodes[n].state.clone() else {
            return vec![];
        };
        if std::env::var_os("SHARC_WCET_TRACE").is_some() {
            eprintln!("{:?} {:?}", f.nodes[n].key, s);
        }
        match f.nodes[n].key.clone() {
            Key::Exit => {
                f.exit_state = Some(s);
                vec![]
            }
            Key::Insn(pc, ctx) => {
                self.step_insn((pc, &ctx), &s, &mut f.sites)
                    .unwrap_or_else(|what| {
                        issues.insert(Issue { pc, what });
                        vec![]
                    })
            }
            Key::Call(site, ret, ctx) => {
                let callees = f.sites.get(&site).cloned().unwrap_or_default();
                let (outs, calls, iss) = self.step_call(&callees, (ret, &ctx), &s);
                issues.extend(iss);
                f.nodes[n].calls = calls;
                outs
            }
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-491
    /// A call node: the callee(s) analysed from `s`, continuing at `ret` with the exit state.
    #[allow(clippy::type_complexity)]
    fn step_call(
        &mut self,
        callees: &[Callee],
        (ret, ctx): (u32, &Ctx),
        s: &State,
    ) -> (Outs, Vec<(Callee, Option<usize>)>, Vec<Issue>) {
        let mut out: Option<State> = None;
        let mut calls = vec![];
        let mut issues = vec![];
        for &c in callees {
            let r = match c {
                Callee::Extern => {
                    calls.push((c, None));
                    Some(extern_call(s))
                }
                Callee::Func(t) => {
                    let (r, k) = self.func_call(t, s);
                    calls.push((c, Some(k)));
                    issues.extend(self.funcs[k].issues.iter().cloned());
                    r
                }
            };
            out = join_opt(out, r);
        }
        let outs = match out {
            Some(mut o) => {
                // the callee's forms belong to its own arguments
                o.sym = None;
                vec![(Key::Insn(ret, ctx.clone()), o, 0)]
            }
            None => vec![],
        };
        (outs, calls, issues)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-491
    /// A call of the function at `t` from `s`: its exit state in the caller, and the index of
    /// its analysed invocation.
    fn func_call(&mut self, t: u32, s: &State) -> (Option<State>, usize) {
        let mut cs = s.clone();
        // a callee is not in the caller's test blocks, nor under its ring fact
        cs.guard = None;
        cs.sym = None;
        mark_return_slot(&mut cs);
        let depth = self.active.len().min(250) as u8 + 1;
        let cs = generalize(&cs, depth);
        let k = self.explore(t, cs);
        let exit = self.funcs[k]
            .exit_state
            .as_ref()
            .map(|x| substitute(x, s, depth));
        (exit, k)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    /// Loop bound by abstract unrolling: iterations of the loop (header `h`, `body`) are
    /// computed one by one from the entry state, without joining iterations at the header
    /// (inner cycles are joined and widened as usual). If the back edges become infeasible in
    /// iteration k, no run executes the header more than k times. `None`: no bound within
    /// `max_iter` iterations or the work limit.
    pub fn unroll(&mut self, lp: &LoopRef, max_iter: u64) -> Option<u64> {
        let mut u = Unroller::new(&self.funcs[lp.fk]);
        let mut cur = self.unroll_entry(&mut u, lp)?;
        u.debug(|| format!("unroll {:?}: entry state {}", u.keys[lp.h], cur.is_some()));
        let funcs0 = self.funcs.len();
        let mut work_total = 0u64;
        for k in 1..=max_iter {
            u.debug(|| {
                format!(
                    "  iteration {k} R10={:?} R3={:?}",
                    cur.as_ref().map(|c| c.r[10]),
                    cur.as_ref().map(|c| c.r[3])
                )
            });
            let Some(s0) = cur.take() else {
                return Some(k - 1);
            };
            let next = self.unroll_iteration(&mut u, (lp, s0), &mut work_total)?;
            if next.is_none() {
                return Some(k);
            }
            if self.funcs.len() > funcs0 + UNROLL_FUNCS {
                u.debug(|| format!("  unroll budget exceeded at iteration {k}"));
                return None;
            }
            cur = next;
        }
        None
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    /// The state entering the header from outside (None: a step failed).
    fn unroll_entry(&mut self, u: &mut Unroller, lp: &LoopRef) -> Option<Option<State>> {
        let mut cur: Option<State> = None;
        for &e in lp.entries {
            let st = self.funcs[lp.fk].nodes[e].state.clone()?;
            u.debug(|| {
                format!(
                    "unroll entry {:?} R10={:?} R0={:?}",
                    u.keys[e], st.r[10], st.r[0]
                )
            });
            let outs = u.step(self, e, &st)?;
            for (_, so, _) in outs
                .into_iter()
                .filter(|(k, ..)| u.index.get(k) == Some(&lp.h))
            {
                cur = join_opt(cur, Some(so));
            }
        }
        Some(cur)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    /// One iteration from header state `s0`: the state at the next header (None inside: the
    /// back edges are infeasible; outer None: no bound).
    fn unroll_iteration(
        &mut self,
        u: &mut Unroller,
        (lp, s0): (&LoopRef, State),
        work_total: &mut u64,
    ) -> Option<Option<State>> {
        let mut it = Iteration {
            states: HashMap::from([(lp.h, (s0, 0))]),
            work: BTreeSet::from([lp.h]),
            next: None,
        };
        while let Some(n) = it.work.pop_first() {
            *work_total += 1;
            if *work_total > 3_000_000 {
                return None;
            }
            let s = it.states[&n].0.clone();
            let Some(outs) = u.step(self, n, &s) else {
                u.debug(|| format!("  step failed at {:?}", u.keys[n]));
                return None;
            };
            for (key, so, _) in outs {
                let m = u.node_of(&key)?;
                it.absorb(lp, (m, &key, so));
            }
        }
        Some(it.next)
    }

    // TRLC-LINKS: REQ-TC-110
    /// Resolve a branch target value.
    fn target_val(&self, pc: u32, t: Target, s: &State) -> Val {
        match t {
            Target::Abs(a) => Val::bits(a & 0xFF_FFFF),
            Target::Rel(r) => Val::bits(pc.wrapping_add(r as u32) & 0xFF_FFFF),
            Target::Indirect { i, m } => s.i[i as usize].plus(s.m[m as usize]),
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-112
    /// Callees of a call site (`indirect`: the branch target is a register, not an address).
    fn callees(&self, site: u32, t: Val, indirect: bool) -> Result<Vec<Callee>, String> {
        if let Some(c) = self.ent.icall_at(site, indirect) {
            return Ok(match c {
                ICall::Extern => vec![Callee::Extern],
                ICall::Targets(v) => v.iter().map(|&a| Callee::Func(a)).collect(),
            });
        }
        match t.konst() {
            Some(a) if self.ent.externs.contains(&(a as u32 & 0xFF_FFFF)) => {
                Ok(vec![Callee::Extern])
            }
            Some(a) => Ok(vec![Callee::Func(a as u32 & 0xFF_FFFF)]),
            None => Err(format!(
                "indirect call with unknown target ({t:?}): annotate `icall {} = ...`",
                self.im.name(site)
            )),
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-114
    /// Successors of an instruction node: (key, state, flow cost); in a versioning guard's
    /// test blocks without the edges into a discharged fallback (`guards.rs`).
    pub(crate) fn step_insn(
        &mut self,
        (pc, ctx): (u32, &Ctx),
        s: &State,
        sites: &mut BTreeMap<u32, Vec<Callee>>,
    ) -> Result<Outs, String> {
        let mut out = self.step_flow((pc, ctx), s, sites)?;
        if !self.guards.is_empty() {
            let insn = decode_at(self, pc)?;
            self.guard_edges((pc, &insn), s, &mut out);
        }
        Ok(out)
    }

    // TRLC-LINKS: REQ-TC-114
    /// Drops the edges from test-block node `pc` into a discharged guard's fallback (logged in
    /// `guard_log`), and carries the value origins into the successors inside test blocks.
    fn guard_edges(&mut self, (pc, insn): (u32, &Insn), s: &State, out: &mut Outs) {
        let started = self.track_at_entry(pc, s);
        let s = started.as_ref().unwrap_or(s);
        for k in 0..self.guards.len() {
            let g = &self.guards[k];
            let f = g.guard.fallback;
            if !g.tests(pc) || !out.iter().any(|o| enters(&o.0, f)) {
                continue;
            }
            let apart = |b| self.facts.apart_from_frames(b);
            let how = g.discharged(s.guard.as_ref().map(|t| t.deciding(insn)), &apart);
            if how.is_some() {
                out.retain(|o| !enters(&o.0, f));
            }
            let how = how.map_or("kept (charged)", |h| h);
            self.guard_log.entry(k).or_default().insert(how);
        }
        for (key, so, _) in out.iter_mut() {
            so.guard = self.track_into(key, (insn, s), so).map(Box::new);
        }
    }

    // TRLC-LINKS: REQ-TC-114
    /// State `s` with origins started at `pc` when a test block starts there but no edge
    /// started them: a test block at a function's first instruction, entered by the call
    /// (a versioned loop right at a callee's entry). `None` otherwise.
    fn track_at_entry(&self, pc: u32, s: &State) -> Option<State> {
        let starts = self
            .guards
            .iter()
            .flat_map(|g| g.guard.tests.iter())
            .any(|&(a, _)| a == pc);
        (starts && s.guard.is_none()).then(|| State {
            guard: Some(Box::new(Track::start(s))),
            ..s.clone()
        })
    }

    // TRLC-LINKS: REQ-TC-114
    /// The origins at successor `key` (state `so`) of `insn` run from `s`: started afresh at
    /// a test block's start, carried on inside a test block, none elsewhere.
    fn track_into(&self, key: &Key, (insn, s): (&Insn, &State), so: &State) -> Option<Track> {
        let Key::Insn(p, _) = key else { return None };
        let blocks = self.guards.iter().flat_map(|g| g.guard.tests.iter());
        let (mut start, mut inside) = (false, false);
        for &(a, b) in blocks {
            start |= a == *p;
            inside |= (a..b).contains(p);
        }
        if start {
            return Some(Track::start(so));
        }
        let t = s.guard.as_ref().filter(|_| inside)?;
        Some(t.step(insn, (s, so)))
    }

    // TRLC-LINKS: REQ-TC-110
    /// Successors of an instruction node by the sequencer's rules: (key, state, flow cost).
    fn step_flow(
        &mut self,
        (pc, ctx): (u32, &Ctx),
        s: &State,
        sites: &mut BTreeMap<u32, Vec<Callee>>,
    ) -> Result<Outs, String> {
        let insn = decode_at(self, pc)?;
        let ex = Exec {
            insn: &insn,
            pc,
            facts: &self.facts,
            regions: &self.regions,
        };
        let (taken, fall) = ex.paths(s);
        let branch = is_branch(&insn);
        if ctx.delay.is_some() && (branch || matches!(insn.kind, Kind::Cjump(_) | Kind::Do { .. }))
        {
            return Err("branch or DO in a delay slot (PGR 4-23): not supported".into());
        }
        let h = Here { pc, ctx, s, insn };
        let mut out = Vec::new();
        if let Some(ts) = taken {
            out.push(self.taken_edge(&h, ts, sites)?);
        }
        if let Kind::Cjump(t) = h.insn.kind {
            out.push(self.cjump_edge(&h, (t, fall), sites)?);
            return Ok(out);
        }
        let Some(fs) = fall else { return Ok(out) };
        out.extend(self.sequential(&h, fs)?);
        Ok(out)
    }

    // TRLC-LINKS: REQ-TC-110
    /// A taken branch or return: the edge to its delay slot or its target.
    fn taken_edge(
        &self,
        h: &Here,
        ts: State,
        sites: &mut BTreeMap<u32, Vec<Callee>>,
    ) -> Result<(Key, State, u32), String> {
        let (flow, db, la) = self.branch_flow(h, sites)?;
        let mut c = h.ctx.clone();
        let cost = branch_cost(&h.insn, db, la);
        if la {
            // loop abort pops the loop (PGR 4-71)
            c.loops.pop();
        }
        if db {
            c.delay = Some((2, flow));
            return Ok((Key::Insn(h.pc + 1, c), ts, cost));
        }
        Ok((self.flow_key(flow, c), ts, cost))
    }

    // TRLC-LINKS: REQ-TC-110
    /// (flow, delayed, loop abort) of a taken branch or return.
    fn branch_flow(
        &self,
        h: &Here,
        sites: &mut BTreeMap<u32, Vec<Callee>>,
    ) -> Result<(Flow, bool, bool), String> {
        match h.insn.kind {
            Kind::Branch {
                call,
                la,
                db,
                target,
                ..
            } => Ok((self.jump_flow(h, (call, db, target), sites)?, db, la)),
            Kind::Return { db, .. } => Ok((Flow::Ret, db, false)),
            _ => unreachable!(),
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// Whether the second delay slot of a delayed branch at `pc` pushes the PC (an ABI call).
    fn slot_pushes_pc(&self, pc: u32, db: bool) -> bool {
        db && decode_at(self, pc + 2)
            .map(|i| pushes_pc(&i))
            .unwrap_or(false)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-112
    /// The flow of a taken JUMP/CALL: a return through the marker, a call (also a jump with
    /// a PC push in its delay slot, or an annotated indirect jump), or a jump.
    fn jump_flow(
        &self,
        h: &Here,
        (call, db, target): (bool, bool, Target),
        sites: &mut BTreeMap<u32, Vec<Callee>>,
    ) -> Result<Flow, String> {
        let pc = h.pc;
        let t = self.target_val(pc, target, h.s);
        let indirect = matches!(target, Target::Indirect { .. });
        if let Val::Rel(Base::Ret, ..) = t {
            return Ok(Flow::Ret);
        }
        let call_flow = Flow::Call {
            site: pc,
            ret: ret_of(pc, db),
        };
        if call || self.slot_pushes_pc(pc, db) {
            sites.insert(pc, self.callees(pc, t, indirect)?);
            return Ok(call_flow);
        }
        if let Some(a) = t.konst() {
            return Ok(Flow::Jump(a as u32 & 0xFF_FFFF));
        }
        if self.ent.icall_at(pc, indirect).is_none() {
            return Err(format!("indirect jump with unknown target ({t:?})"));
        }
        sites.insert(pc, self.callees(pc, t, indirect)?);
        Ok(call_flow)
    }

    // TRLC-LINKS: REQ-TC-110
    /// CJUMP (only the direct form, type 25a): a call after its two delay slots.
    fn cjump_edge(
        &self,
        h: &Here,
        (t, fall): (Target, Option<State>),
        sites: &mut BTreeMap<u32, Vec<Callee>>,
    ) -> Result<(Key, State, u32), String> {
        let s1 = fall.ok_or("CJUMP never executes")?;
        let tv = self.target_val(h.pc, t, h.s);
        sites.insert(h.pc, self.callees(h.pc, tv, false)?);
        let mut c = h.ctx.clone();
        c.delay = Some((
            2,
            Flow::Call {
                site: h.pc,
                ret: h.pc + 3,
            },
        ));
        Ok((
            Key::Insn(h.pc + 1, c),
            s1,
            branch_cost(&h.insn, true, false),
        ))
    }

    // TRLC-LINKS: REQ-TC-110
    /// The sequential flow after an executed instruction.
    fn sequential(&self, h: &Here, fs: State) -> Result<Outs, String> {
        match h.insn.kind {
            Kind::Idle | Kind::EmuIdle => Err("IDLE: waits for an interrupt, no bound".into()),
            Kind::Stack(st) if loop_or_pc_stack(st) => {
                Err("PUSH/POP of the loop or PC stack: not supported".into())
            }
            Kind::Do { count, term, rel } => {
                let mut out = do_edge(h, (count.is_some(), term, rel), fs)?;
                for (k, s, _) in &mut out {
                    hwind::enter(self, k, s);
                }
                Ok(out)
            }
            _ => Ok(self.next_edges(h, fs)),
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// The next instruction: a delay slot or the flow after the slots, a loop end, or the
    /// following address.
    fn next_edges(&self, h: &Here, fs: State) -> Outs {
        let mut c = h.ctx.clone();
        if let Some((k, flow)) = c.delay {
            if k > 1 {
                c.delay = Some((k - 1, flow));
                return vec![(Key::Insn(h.pc + 1, c), fs, 0)];
            }
            c.delay = None;
            return vec![(self.flow_key(flow, c), fs, 0)];
        }
        match c.loops.last().copied() {
            Some(l) if l.end == h.pc => loop_end_edges(h.pc, (l, c), fs),
            _ => vec![(Key::Insn(h.pc + 1, c), fs, 0)],
        }
    }

    // TRLC-LINKS: REQ-TC-110
    fn flow_key(&self, f: Flow, c: Ctx) -> Key {
        match f {
            Flow::Jump(t) => Key::Insn(t, c),
            Flow::Call { site, ret } => Key::Call(site, ret, c),
            Flow::Ret => Key::Exit,
        }
    }
}

// TRLC-LINKS: REQ-TC-110
/// Cycles a taken branch loses at worst whatever the branch predictor holds (the machine
/// model, `sharc_isa::btb::worst`; ADSP-2146x: three, delayed one, PGR 4-20 table 4-5, 4-21
/// table 4-7), with a loop abort one more (PGR 4-119). A CJUMP is a delayed call.
fn branch_cost(insn: &Insn, db: bool, la: bool) -> u32 {
    let m = crate::machine();
    let taken = sharc_isa::btb::worst(m, (!insn.cond.is_true(), db), true);
    taken + [0, m.flow_cost(Cof::LoopAbort)][la as usize]
}

// TRLC-LINKS: REQ-TC-110
/// Cycles of leaving a hardware loop (ADSP-2146x: an arithmetic loop flushes two fetched
/// instructions, PGR 4-58).
fn loop_exit_cost(l: &HwLoop) -> u32 {
    let len = l.end.wrapping_sub(l.top) as i64 + 1;
    crate::machine().flow_cost(if l.counter {
        Cof::CounterLoopExit { len }
    } else {
        Cof::ArithLoopExit
    })
}

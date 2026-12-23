// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Symbolic execution of one `sir` function into SMT terms.
//!
//! The control-flow graph is unrolled into an acyclic graph: every natural loop runs at
//! most `k` times around its back edges per entry (one more trip sets the `oob` flag), and
//! nested loops are unrolled inside every copy of their parent. States are merged at every
//! node (if-then-else over the incoming edge conditions), so the size is linear in the
//! number of unrolled nodes, not in the number of paths.
//!
//! The memory model (stated in docs/translation-validation.md):
//!
//! * DM and PM are two word memories; globals and functions sit at the addresses the
//!   reference interpreter gives them, so a counterexample can be replayed there.
//! * A stack slot whose address never leaves the function (only loads, stores, pointer
//!   arithmetic, compares and differences use it) lives in a separate local memory that
//!   nothing else can reach, zero on allocation (an indeterminate value in C, chosen as zero
//!   on both sides; mem2reg uses zero). Other (escaping) slots live in DM in the frame
//!   `[fp - F, fp)` below a symbolic frame pointer `fp` (one fresh variable per validation,
//!   ranged inside the interpreter's stack region), at a layout shared by both sides: the
//!   slots of the validated function get canonical offsets keyed by (value number, size)
//!   over the slots of both functions, so the same slot has the same address before and
//!   after a pass however many other slots the pass removed; slots of expanded callees are
//!   allocated below them. Pointers into a fresh frame cannot exist before the call: the
//!   arguments and the initial memory words point outside the frame window
//!   ([`Shared::with_frame`], facts of `Ctx::exclude_window`). After the return the frame is dead: its words are
//!   not compared, and neither is a result word whose source value points into it (a
//!   dangling pointer is indeterminate, C11 6.2.4p2). Since `fp` is free, a value that only
//!   happens to equal a frame address (an integer) is still compared for other `fp`.
//! * Source-side assumptions (C11 6.5.6p8 and the 2146x address map): an access through a
//!   pointer derived from a global or slot stays inside that object (externs: 64 words, as
//!   the interpreter lays them out), and every DM/PM access address is below 2^30 (no
//!   address wrap-around, docs/open-questions.md 14). They are applied to the function
//!   before the pass only: the pass may rely on them, the result may not break them.
//! * Calls, volatile accesses and intrinsics are uninterpreted functions of their operands,
//!   both memories and a "world" token; they return the new memories and world, so their
//!   order, number and arguments are observable. Local memory is unaffected (frame
//!   condition: a callee cannot reach a slot whose address was never passed out).
//! * `unreachable` is undefined behaviour on the source side.

use sir::interp::Interp;
use sir::verify::idoms;
use sir::{Block, Function, Imm, Module, Opcode, Space, Term, Type, Value};
use sir_smt::sem;
use sir_smt::{Ctx, Sort, T};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Inputs shared by both sides.
#[derive(Clone, Debug)]
pub struct Shared {
    pub params: Vec<T>,
    pub dm0: T,
    pub pm0: T,
    pub w0: T,
    pub va: T,
    pub syms: HashMap<String, (Space, u32)>,
    pub sizes: HashMap<String, u32>,
    pub stack_top: u32,
    /// The symbolic frame pointer: escaping slots of the validated function sit below it.
    pub fp: T,
    /// Canonical frame offsets of the validated function's escaping slots: (value number,
    /// words) -> offset below `fp` of the slot's first word.
    pub canon: HashMap<(u32, u32), u32>,
    /// Words of the canonical frame (dynamic allocations start below it).
    pub canon_words: u32,
    /// Words of the frame window `[fp - frame_words, fp)`: a bound, fixed before the
    /// encoding, on every escaping slot of either side (checked by [`Shared::frame_check`]).
    pub frame_words: u32,
    /// Canonical local-memory offsets of the validated function's non-escaping slots of the
    /// entry block: (value number, words) -> offset below [`LOCAL_BASE`] of the first word,
    /// so a slot has one address before and after a pass that removed other slots.
    pub loc_canon: HashMap<(u32, u32), u32>,
    /// Words of the canonical local slots (other local allocations start below them).
    pub loc_words: u32,
}

/// Largest frame (words) of escaping slots: `fp` ranges over the interpreter's stack
/// region less this much, so every frame fits between the stack bottom and `fp`.
pub const MAX_FRAME: u32 = 0x1000;

/// Base of the separate local memory (addresses only matter for compares and differences).
pub const LOCAL_BASE: u32 = 0x3000_0000;
/// DM/PM accesses are assumed below this address.
pub const ADDR_LIMIT: u32 = 0x4000_0000;

// TRLC-LINKS: REQ-TC-100
/// Words of a `stack` slot (its immediate).
fn slot_words(imm: &Imm) -> u32 {
    match imm {
        Imm::Int(n) => *n as u32,
        _ => 0,
    }
}

impl Shared {
    // TRLC-LINKS: REQ-TC-100
    pub fn new(c: &mut Ctx, m: &Module, sig: &sir::Sig) -> Shared {
        let it = Interp::new(m);
        let params = sig
            .params
            .iter()
            .enumerate()
            .map(|(k, t)| c.var(&format!("arg{}", k), sem::sort(*t)))
            .collect();
        let mut sizes = HashMap::new();
        for g in &m.globals {
            sizes.insert(g.name.clone(), g.words.max(1));
        }
        for e in &m.externs {
            if let sir::Extern::Data(n, _) = e {
                sizes.insert(n.clone(), 64);
            }
        }
        let stack_top = it.layout.stack_top;
        let stack_lo = stack_top - it.layout.stack_words;
        Shared {
            params,
            dm0: c.var("dm0", Sort::Mem),
            pm0: c.var("pm0", Sort::Mem),
            w0: c.var("world0", Sort::Bv(64)),
            va: c.var("va_ptr", Sort::Bv(32)),
            syms: it.symbols.clone(),
            sizes,
            stack_top,
            fp: c.ranged_var("frame_ptr", stack_lo + MAX_FRAME, stack_top),
            canon: HashMap::new(),
            canon_words: 0,
            frame_words: 0,
            loc_canon: HashMap::new(),
            loc_words: 0,
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// Lays out the escaping slots of the validated functions `fs` (before, after) in one
    /// canonical frame: a slot is keyed by its value number and size, the first function's
    /// slots in order, then the slots only the others have. The frame window covers the
    /// canonical frame twice (the validated function's own allocations also advance the
    /// dynamic offset) plus `callees` words for expanded callees; the arguments and every
    /// initial memory word are declared outside it (the frame is fresh).
    pub fn with_frame(mut self, c: &mut Ctx, fs: &[&Function], callees: u32) -> Shared {
        let mut off = 0u32;
        for f in fs {
            off = self.canonical_slots(f, off);
        }
        self.canon_words = off;
        let mut loc = 0u32;
        for f in fs {
            loc = self.canonical_locals(f, loc);
        }
        self.loc_words = loc;
        self.frame_words = off
            .saturating_mul(2)
            .saturating_add(callees)
            .clamp(1, MAX_FRAME);
        self.exclude_inputs(c);
        self
    }

    // TRLC-LINKS: REQ-TC-100
    /// Gives the escaping slots of `f` not yet in the canonical frame their offsets,
    /// continuing from `off`; returns the new end.
    fn canonical_slots(&mut self, f: &Function, mut off: u32) -> u32 {
        let esc = analyse(f).escaped;
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            let (Opcode::Stack, Some(r)) = (i.op, i.result) else {
                continue;
            };
            let key = (r.0, slot_words(&i.imm));
            if esc.contains(&r) && !self.canon.contains_key(&key) {
                off = off.saturating_add(key.1);
                self.canon.insert(key, off);
            }
        }
        off
    }

    // TRLC-LINKS: REQ-TC-100
    /// Gives the non-escaping slots of `f`'s entry block not yet in the canonical local
    /// layout their offsets, continuing from `off`; returns the new end.
    fn canonical_locals(&mut self, f: &Function, mut off: u32) -> u32 {
        let esc = analyse(f).escaped;
        for i in &f.blocks[0].insts {
            let (Opcode::Stack, Some(r)) = (i.op, i.result) else {
                continue;
            };
            let key = (r.0, slot_words(&i.imm));
            if !esc.contains(&r) && !self.loc_canon.contains_key(&key) {
                off = off.saturating_add(key.1);
                self.loc_canon.insert(key, off);
            }
        }
        off
    }

    // TRLC-LINKS: REQ-TC-100
    /// The first local-memory address of the validated function's dynamic local slots.
    pub fn loc_start(&self) -> u32 {
        LOCAL_BASE.wrapping_sub(self.loc_words)
    }

    // TRLC-LINKS: REQ-TC-100
    /// Declares the pointer arguments and the initial memories outside the frame window.
    fn exclude_inputs(&self, c: &mut Ctx) {
        let w = self.frame_words;
        for &a in &self.params {
            if c.sort(a) == Sort::Bv(32) {
                c.exclude_window(a, self.fp, w);
            }
        }
        c.exclude_window(self.dm0, self.fp, w);
        c.exclude_window(self.pm0, self.fp, w);
    }

    // TRLC-LINKS: REQ-TC-100
    /// Words of the stack slots of every function of `m` (escaping or not): a bound on the
    /// frames of callees expanded one level deep.
    pub fn callee_words(m: &Module) -> u32 {
        m.funcs
            .iter()
            .flat_map(|f| f.blocks.iter().flat_map(|b| &b.insts))
            .filter(|i| i.op == Opcode::Stack)
            .map(|i| slot_words(&i.imm))
            .fold(0u32, u32::saturating_add)
    }

    // TRLC-LINKS: REQ-TC-100
    /// Whether the 32-bit value `x` points into the frame window below `fp`.
    pub fn in_frame(&self, c: &mut Ctx, x: T) -> T {
        c.in_window(x, self.fp, self.frame_words)
    }

    // TRLC-LINKS: REQ-TC-100
    /// `Err` when the escaping slots used `words` words, more than the frame window.
    pub fn frame_check(&self, words: u32) -> Result<(), String> {
        if words > self.frame_words {
            return Err(format!(
                "stack frame of {} words larger than the modelled {}",
                words, self.frame_words
            ));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-100
    /// Initial-memory facts: readonly globals hold their initializers, for the globals a
    /// read in the terms `roots` may hit (a constant address inside, or an absolute address
    /// range overlapping; reads through other pointers get no table facts, which only
    /// weakens the preconditions). Every fact is a read of `dm0`/`pm0`, so a query with
    /// a large readonly table pays only for the words it can read.
    pub fn facts(&self, c: &mut Ctx, m: &Module, roots: &[T]) -> Vec<T> {
        let reads = read_ranges(c, roots);
        let mut v = Vec::new();
        for g in &m.globals {
            let (Some(init), true) = (&g.init, g.readonly) else {
                continue;
            };
            let Some(&(sp, base)) = self.syms.get(&g.name) else {
                continue;
            };
            let end = base.wrapping_add(init.len() as u32);
            if !reads.iter().any(|&(lo, hi)| lo < end && base <= hi) {
                continue;
            }
            let mem = if sp == Space::Dm { self.dm0 } else { self.pm0 };
            for (k, w) in init.iter().enumerate() {
                let a = c.bv(base.wrapping_add(k as u32) as u128, 32);
                let r = c.select(mem, a);
                let kk = c.bv(self.init_word(w) as u128, 32);
                v.push(c.eq(r, kk));
            }
        }
        v
    }

    // TRLC-LINKS: REQ-TC-100
    /// The value of an initializer word.
    fn init_word(&self, w: &sir::InitWord) -> u32 {
        match w {
            sir::InitWord::Word(x) => *x,
            // bits 39-8, as `sir::interp::Mem` keeps a 40-bit word
            sir::InitWord::Wide(x) => (*x >> 8) as u32,
            sir::InitWord::Addr(s, o) => {
                self.syms.get(s).map_or(0, |x| x.1).wrapping_add(*o as u32)
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-100
/// The absolute address ranges `[lo, hi]` of the reads in the terms `roots`: a read whose
/// address has no base (a constant, or a bounded index into an absolute object).
fn read_ranges(c: &Ctx, roots: &[T]) -> Vec<(u32, u32)> {
    let mut seen: BTreeSet<T> = BTreeSet::new();
    let mut stack: Vec<T> = roots.to_vec();
    let mut out = Vec::new();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        out.extend(absolute_read(c, t));
        stack.extend(c.args(t).iter().copied());
    }
    out
}

// TRLC-LINKS: REQ-TC-100
/// The address range of `t` when it is a read at an address without a base.
fn absolute_read(c: &Ctx, t: T) -> Option<(u32, u32)> {
    if *c.op(t) != sir_smt::term::Op::Select {
        return None;
    }
    let f = c.addr_form(c.args(t)[1]);
    f.base
        .is_none()
        .then(|| (f.off, f.off.saturating_add(f.span)))
}

// TRLC-LINKS: REQ-TC-100
/// True for the instructions a cut-point seeding recomputes from their operands.
pub fn recomputed(op: Opcode) -> bool {
    sem::is_pure(op) || matches!(op, Opcode::Const | Opcode::Addr | Opcode::Stack)
}

// TRLC-LINKS: REQ-TC-100
/// A free address variable `name` and the condition that it lies outside the dead stack
/// frame (the frame window below the frame pointer).
pub fn frame_test(c: &mut Ctx, name: &str, sh: &Shared) -> (T, T) {
    let cmp = c.var(name, Sort::Bv(32));
    let inf = sh.in_frame(c, cmp);
    (cmp, c.not(inf))
}

// TRLC-LINKS: REQ-TC-100
/// "`x` (before) and `y` (after) differ", except where `x` is a 32-bit value pointing into
/// the dead frame of `words` words: that pointer is indeterminate after the return, so any
/// value refines it.
pub fn differs_live(c: &mut Ctx, sh: &Shared, xy: (T, T)) -> T {
    let (x, y) = xy;
    let d = c.ne(x, y);
    if c.sort(x) != Sort::Bv(32) {
        return d;
    }
    let dangling = sh.in_frame(c, x);
    let live = c.not(dangling);
    c.and2(live, d)
}

/// Options of one run.
#[derive(Clone, Copy, Debug)]
pub struct Opts {
    /// Loop bound (trips around back edges per loop entry).
    pub k: u32,
    /// Apply the source-side assumptions.
    pub assume: bool,
    /// Calls to functions defined in the module are executed (inlined symbolically) this
    /// many levels deep instead of being uninterpreted.
    pub expand: u32,
    /// Largest unrolled graph (nodes) before giving up.
    pub max_nodes: usize,
}

/// What a run executes: the shared inputs, the module and function, and the options.
/// `top`: the validated function itself (its escaping slots take the canonical frame
/// offsets of [`Shared::canon`]); false for expanded callees.
#[derive(Clone, Copy, Debug)]
pub struct Job<'a> {
    pub sh: &'a Shared,
    pub m: &'a Module,
    pub f: &'a Function,
    pub o: Opts,
    pub top: bool,
}

/// Where a run starts: the arguments, the entry reach, memories and world, and the
/// words of escaping slots allocated so far below the frame pointer (the validated
/// function starts at [`Shared::canon_words`]).
#[derive(Clone, Copy, Debug)]
pub struct Entry<'a> {
    pub args: &'a [T],
    pub reach: T,
    pub dm: T,
    pub pm: T,
    pub world: T,
    pub esc_off: u32,
}

/// What a run produces: merged over all returning paths.
#[derive(Clone, Debug)]
pub struct Out {
    /// Some path returns.
    pub ret_reach: T,
    pub ret: Option<T>,
    pub dm: T,
    pub pm: T,
    pub world: T,
    /// Reached `unreachable`.
    pub ub: T,
    /// A loop exceeded the bound.
    pub oob: T,
    /// Conjunction of the (path-guarded) source assumptions.
    pub assume: T,
    /// Words below the frame pointer allocated for escaping slots (the dead frame).
    pub frame_words: u32,
    /// The function has loops (so a proof is bounded).
    pub loops: bool,
    /// Memory read terms of the initial memories (for counterexample replay).
    pub calls: bool,
}

#[derive(Clone)]
struct St {
    reach: T,
    env: BTreeMap<Value, T>,
    dm: T,
    pm: T,
    loc: T,
    world: T,
    esc_off: u32,
    loc_sp: u32,
}

// TRLC-LINKS: REQ-TC-100
/// The term of value `v` in state `st`.
fn env_get(st: &St, v: &Value) -> Result<T, String> {
    st.env
        .get(v)
        .copied()
        .ok_or_else(|| format!("value {} used before definition", v))
}

// TRLC-LINKS: REQ-TC-100
/// The terms of the values `vs` in state `st`.
fn env_args(st: &St, vs: &[Value]) -> Result<Vec<T>, String> {
    vs.iter().map(|v| env_get(st, v)).collect()
}

/// Object of a pointer, as in `sir::opt` but over the values of this function.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Obj {
    Top,
    Sym(String),
    Slot(Value),
    Unknown,
}

// TRLC-LINKS: REQ-TC-100
fn meet(a: &Obj, b: &Obj) -> Obj {
    match (a, b) {
        (Obj::Top, x) | (x, Obj::Top) => x.clone(),
        (x, y) if x == y => x.clone(),
        _ => Obj::Unknown,
    }
}

struct Analysis {
    obj: Vec<Obj>,
    escaped: BTreeSet<Value>,
}

// TRLC-LINKS: REQ-TC-100
fn analyse(f: &Function) -> Analysis {
    let mut pt = PointsTo::new(f);
    while pt.sweep() {}
    for o in pt.obj.iter_mut() {
        if *o == Obj::Top {
            *o = Obj::Unknown;
        }
    }
    let mut esc = Escapes {
        f,
        obj: &pt.obj,
        escaped: BTreeSet::new(),
    };
    for b in &f.blocks {
        esc.block(b);
    }
    let escaped = esc.escaped;
    Analysis {
        obj: pt.obj,
        escaped,
    }
}

/// The object analysis to its fixed point.
struct PointsTo<'a> {
    f: &'a Function,
    obj: Vec<Obj>,
    /// Incoming values of block parameters.
    incoming: Vec<Vec<Value>>,
}

impl<'a> PointsTo<'a> {
    // TRLC-LINKS: REQ-TC-100
    fn new(f: &'a Function) -> PointsTo<'a> {
        let n = f.values.len();
        let mut obj = vec![Obj::Top; n];
        for p in &f.blocks[0].params {
            obj[p.0 as usize] = Obj::Unknown;
        }
        let mut incoming: Vec<Vec<Value>> = vec![Vec::new(); n];
        for t in f.blocks.iter().flat_map(|b| b.term.targets()) {
            let params = &f.blocks[t.block.0 as usize].params;
            for (p, a) in params.iter().zip(&t.args) {
                incoming[p.0 as usize].push(*a);
            }
        }
        PointsTo { f, obj, incoming }
    }

    // TRLC-LINKS: REQ-TC-100
    /// One pass over every block; true when an object changed.
    fn sweep(&mut self) -> bool {
        let mut changed = false;
        for b in &self.f.blocks {
            for i in &b.insts {
                changed |= self.inst(i);
            }
            for p in &b.params {
                changed |= self.param(p);
            }
        }
        changed
    }

    // TRLC-LINKS: REQ-TC-100
    fn set(&mut self, v: Value, o: Obj) -> bool {
        if self.obj[v.0 as usize] == o {
            return false;
        }
        self.obj[v.0 as usize] = o;
        true
    }

    // TRLC-LINKS: REQ-TC-100
    fn inst(&mut self, i: &sir::Inst) -> bool {
        let Some(r) = i.result else {
            return false;
        };
        let obj = &self.obj;
        let o = match (i.op, &i.imm) {
            (Opcode::Addr, Imm::Sym(s, _)) => Obj::Sym(s.clone()),
            (Opcode::Stack, _) => Obj::Slot(r),
            (Opcode::PtrAdd, _) => obj[i.args[0].0 as usize].clone(),
            (Opcode::Select, _) => meet(&obj[i.args[1].0 as usize], &obj[i.args[2].0 as usize]),
            _ => Obj::Unknown,
        };
        self.set(r, o)
    }

    // TRLC-LINKS: REQ-TC-100
    fn param(&mut self, p: &Value) -> bool {
        if self.f.blocks[0].params.contains(p) {
            return false;
        }
        let mut o = Obj::Top;
        for a in &self.incoming[p.0 as usize] {
            o = meet(&o, &self.obj[a.0 as usize]);
        }
        self.set(*p, o)
    }
}

/// Escapes: a slot-derived value used anywhere but as an address, a pointer-arithmetic
/// base, a select operand, a compare/difference operand, or a branch argument whose
/// parameter stays a pointer into the same slot.
struct Escapes<'a> {
    f: &'a Function,
    obj: &'a [Obj],
    escaped: BTreeSet<Value>,
}

impl Escapes<'_> {
    // TRLC-LINKS: REQ-TC-100
    fn slot_of(&self, v: &Value) -> Option<Value> {
        match &self.obj[v.0 as usize] {
            Obj::Slot(s) => Some(*s),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-100
    fn block(&mut self, b: &sir::BlockData) {
        for i in &b.insts {
            for (k, a) in i.args.iter().enumerate() {
                self.operand(i, (k, a));
            }
        }
        self.term_uses(&b.term);
        self.branch_args(&b.term);
    }

    // TRLC-LINKS: REQ-TC-100
    fn branch_args(&mut self, term: &Term) {
        for t in &term.targets() {
            let params = &self.f.blocks[t.block.0 as usize].params;
            for (p, a) in params.iter().zip(&t.args) {
                self.branch_arg(p, a);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// Terminator operands other than branch arguments.
    fn term_uses(&mut self, term: &Term) {
        let targets = term.targets();
        for u in term.uses() {
            let in_targets = targets.iter().any(|t| t.args.contains(&u));
            if let (Some(s), false) = (self.slot_of(&u), in_targets) {
                self.escaped.insert(s);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// Operand `k` (value `a`) of `i`.
    fn operand(&mut self, i: &sir::Inst, ka: (usize, &Value)) {
        let (k, a) = ka;
        let Some(s) = self.slot_of(a) else {
            return;
        };
        if !self.operand_ok(i, k, s) {
            self.escaped.insert(s);
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// Whether operand `k` of `i`, derived from slot `s`, keeps it from escaping.
    fn operand_ok(&self, i: &sir::Inst, k: usize, s: Value) -> bool {
        match i.op {
            Opcode::Load | Opcode::Store => k == 0 && !i.flags.vol,
            Opcode::PtrAdd => k == 0,
            Opcode::Select => {
                k > 0
                    && i.result
                        .is_some_and(|r| self.obj[r.0 as usize] == Obj::Slot(s))
            }
            Opcode::Cmp | Opcode::PtrDiff => true,
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// Argument `a` passed to block parameter `p`.
    fn branch_arg(&mut self, p: &Value, a: &Value) {
        let Some(s) = self.slot_of(a) else {
            return;
        };
        if self.obj[p.0 as usize] != Obj::Slot(s) {
            self.escaped.insert(s);
        }
    }
}

/// Natural loops: for each block, the headers of the loops containing it (outermost first).
struct Loops {
    enclosing: Vec<Vec<u32>>,
    /// Back edges (from, header).
    back: BTreeSet<(u32, u32)>,
}

// TRLC-LINKS: REQ-TC-100
/// The edges out of the reachable blocks, in block order.
fn reachable_edges(f: &Function, reachable: &BTreeSet<u32>) -> Vec<(u32, u32)> {
    reachable
        .iter()
        .flat_map(|&b| {
            f.blocks[b as usize]
                .term
                .targets()
                .into_iter()
                .map(move |t| (b, t.block.0))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-100
fn loops(f: &Function) -> Result<Loops, String> {
    let reachable: BTreeSet<u32> = f.rpo().iter().map(|b| b.0).collect();
    let edges = reachable_edges(f, &reachable);
    let (back, body) = natural_loops(f, &edges, &reachable);
    // Reducibility: removing back edges must leave an acyclic graph.
    if forward_visits(f, &edges, &back) != reachable.len() {
        return Err("irreducible control flow".into());
    }
    Ok(Loops {
        enclosing: enclosing_headers(f.blocks.len(), &body),
        back,
    })
}

/// The back edges and the blocks of the natural loop of each header.
type LoopBodies = (BTreeSet<(u32, u32)>, BTreeMap<u32, BTreeSet<u32>>);

// TRLC-LINKS: REQ-TC-100
fn natural_loops(f: &Function, edges: &[(u32, u32)], reachable: &BTreeSet<u32>) -> LoopBodies {
    let idom = idoms(f);
    let preds = f.preds();
    let mut back = BTreeSet::new();
    let mut body: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    for &(b, h) in edges {
        if !sir::verify::dominates(&idom, Block(h), Block(b)) {
            continue;
        }
        back.insert((b, h));
        let e = body.entry(h).or_default();
        e.insert(h);
        loop_body(e, (b, h), (&preds, reachable));
    }
    (back, body)
}

// TRLC-LINKS: REQ-TC-100
/// For each block, the headers of the loops containing it, outermost (largest) first.
fn enclosing_headers(n: usize, body: &BTreeMap<u32, BTreeSet<u32>>) -> Vec<Vec<u32>> {
    let mut enclosing = vec![Vec::new(); n];
    let mut hs: Vec<(usize, u32)> = body.iter().map(|(h, b)| (b.len(), *h)).collect();
    hs.sort_by(|a, b| b.cmp(a));
    for (_, h) in hs {
        for x in &body[&h] {
            enclosing[*x as usize].push(h);
        }
    }
    enclosing
}

// TRLC-LINKS: REQ-TC-100
/// Adds the blocks of the natural loop of back edge `(b, h)` to `e`.
fn loop_body(e: &mut BTreeSet<u32>, edge: (u32, u32), cfg: (&[Vec<Block>], &BTreeSet<u32>)) {
    let ((b, h), (preds, reachable)) = (edge, cfg);
    let mut stack = vec![b];
    while let Some(x) = stack.pop() {
        if !e.insert(x) && x != b {
            continue;
        }
        let more: Vec<u32> = preds[x as usize]
            .iter()
            .map(|p| p.0)
            .filter(|p| x != h && !e.contains(p) && reachable.contains(p))
            .collect();
        stack.extend(more);
    }
}

// TRLC-LINKS: REQ-TC-100
/// Decrements the in-degree of `t`; `Some(t)` when it drops to zero.
fn release(indeg: &mut [usize], t: usize) -> Option<usize> {
    indeg[t] -= 1;
    (indeg[t] == 0).then_some(t)
}

// TRLC-LINKS: REQ-TC-100
/// The number of blocks a topological walk from the entry visits without the back edges
/// (all reachable blocks exactly when that graph is acyclic).
fn forward_visits(f: &Function, edges: &[(u32, u32)], back: &BTreeSet<(u32, u32)>) -> usize {
    let mut indeg = vec![0usize; f.blocks.len()];
    for e in edges.iter().filter(|e| !back.contains(e)) {
        indeg[e.1 as usize] += 1;
    }
    let mut q: Vec<u32> = vec![0];
    let mut seen = 0;
    while let Some(b) = q.pop() {
        seen += 1;
        let targets = f.blocks[b as usize].term.targets();
        let forward = targets
            .iter()
            .map(|t| t.block.0)
            .filter(|t| !back.contains(&(b, *t)));
        let ready: Vec<usize> = forward
            .filter_map(|t| release(&mut indeg, t as usize))
            .collect();
        q.extend(ready.into_iter().map(|t| t as u32));
    }
    seen
}

type Key = (u32, Vec<u32>);
/// A returning path: reach, value, DM, PM, world.
type RetPath = (T, Option<T>, T, T, T);

struct Edge {
    from: usize,
    cond: T,
    args: Vec<T>,
}

/// The control-flow graph unrolled into an acyclic graph of (block, loop counters) nodes.
struct Unrolled {
    keys: Vec<Key>,
    /// (target node, target index) per node.
    succ: Vec<Vec<(usize, usize)>>,
    /// (node, target index) edges that exceed the loop bound.
    over: BTreeSet<(usize, usize)>,
    /// A topological order of the nodes.
    order: Vec<usize>,
}

/// Builds an [`Unrolled`] graph.
struct Unroller<'a> {
    f: &'a Function,
    lp: &'a Loops,
    o: Opts,
    index: HashMap<Key, usize>,
    stack: Vec<Key>,
    g: Unrolled,
}

impl Unroller<'_> {
    // TRLC-LINKS: REQ-TC-100
    /// Unrolled graph construction in topological order (counters only increase along
    /// back edges, so a worklist ordered by first discovery after all predecessors is a
    /// valid order: we compute in-degrees first).
    fn unroll(f: &Function, lp: &Loops, o: Opts) -> Result<Unrolled, String> {
        let mut u = Unroller {
            f,
            lp,
            o,
            index: HashMap::new(),
            stack: vec![(0u32, vec![])],
            g: Unrolled {
                keys: Vec::new(),
                succ: Vec::new(),
                over: BTreeSet::new(),
                order: Vec::new(),
            },
        };
        u.index.insert((0, vec![]), 0);
        u.g.keys.push((0, vec![]));
        u.g.succ.push(Vec::new());
        while let Some(key) = u.stack.pop() {
            u.expand(key)?;
        }
        u.g.order = topo_order(&u.g.succ)?;
        Ok(u.g)
    }

    // TRLC-LINKS: REQ-TC-100
    fn expand(&mut self, key: Key) -> Result<(), String> {
        let ni = self.index[&key];
        let targets = self.f.blocks[key.0 as usize].term.targets();
        for (ti, t) in targets.iter().enumerate() {
            let nc = self.counters(&key, t.block.0);
            if nc.iter().any(|v| *v > self.o.k) {
                self.g.over.insert((ni, ti));
                continue;
            }
            let tni = self.node((t.block.0, nc))?;
            self.g.succ[ni].push((tni, ti));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-100
    /// The loop counters at target block `tb` of an edge from node `key`.
    fn counters(&self, key: &Key, tb: u32) -> Vec<u32> {
        let (b, ctr) = key;
        let encl_b = &self.lp.enclosing[*b as usize];
        let around = self.lp.back.contains(&(*b, tb));
        self.lp.enclosing[tb as usize]
            .iter()
            .map(|h| match encl_b.iter().position(|x| x == h) {
                Some(p) if *h == tb && around => ctr[p] + 1,
                Some(p) => ctr[p],
                None => 0,
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-100
    /// The node of `k2`, created (and queued) when it is new.
    fn node(&mut self, k2: Key) -> Result<usize, String> {
        if let Some(x) = self.index.get(&k2) {
            return Ok(*x);
        }
        let x = self.g.keys.len();
        if x >= self.o.max_nodes {
            return Err(format!(
                "unrolled graph larger than {} nodes",
                self.o.max_nodes
            ));
        }
        self.index.insert(k2.clone(), x);
        self.g.keys.push(k2.clone());
        self.g.succ.push(Vec::new());
        self.stack.push(k2);
        Ok(x)
    }
}

// TRLC-LINKS: REQ-TC-100
fn topo_order(succ: &[Vec<(usize, usize)>]) -> Result<Vec<usize>, String> {
    let nn = succ.len();
    let mut indeg = vec![0usize; nn];
    for (t, _) in succ.iter().flatten() {
        indeg[*t] += 1;
    }
    let mut order = Vec::with_capacity(nn);
    let mut q = vec![0usize];
    while let Some(x) = q.pop() {
        order.push(x);
        let ready: Vec<usize> = succ[x]
            .iter()
            .filter_map(|(t, _)| release(&mut indeg, *t))
            .collect();
        q.extend(ready);
    }
    if order.len() != nn {
        return Err("internal: unrolled graph has a cycle".into());
    }
    Ok(order)
}

/// What a run accumulates besides the states.
struct Effects {
    ub: T,
    oob: T,
    assume: Vec<T>,
    frame: u32,
    calls: bool,
    /// The non-volatile accesses executed: their memory and word addresses, and reach.
    accesses: Vec<Accessed>,
}

/// A memory access a run executed: the memory (local, or the space), the address of
/// each word, and the condition under which it executes.
#[derive(Clone, Debug)]
pub struct Accessed {
    pub local: bool,
    pub space: Space,
    pub addrs: Vec<T>,
    pub reach: T,
}

/// One function being executed: the job, its analysis, the effects so far, and the
/// states and incoming edges of the nodes (or blocks) of the graph being walked.
struct Machine<'a> {
    job: Job<'a>,
    an: Analysis,
    fx: Effects,
    inc: Vec<Vec<Edge>>,
    states: Vec<Option<St>>,
    rets: Vec<RetPath>,
    /// The state of the start node and its index.
    start: Option<St>,
    start_ix: usize,
}

impl<'a> Machine<'a> {
    // TRLC-LINKS: REQ-TC-100
    fn new(c: &mut Ctx, job: Job<'a>, nn: usize) -> Machine<'a> {
        let ff = c.ff();
        Machine {
            job,
            an: analyse(job.f),
            fx: Effects {
                ub: ff,
                oob: ff,
                assume: Vec::new(),
                frame: 0,
                calls: false,
                accesses: Vec::new(),
            },
            inc: (0..nn).map(|_| Vec::new()).collect(),
            states: (0..nn).map(|_| None).collect(),
            rets: Vec::new(),
            start: None,
            start_ix: 0,
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// The state entering node `ix`: the start state, the merge of the incoming edges, or
    /// `None` when no edge comes in.
    fn incoming(
        &mut self,
        c: &mut Ctx,
        ix: usize,
        blk: &sir::BlockData,
    ) -> Result<Option<St>, String> {
        if ix == self.start_ix {
            return Ok(self.start.take());
        }
        let edges = std::mem::take(&mut self.inc[ix]);
        if edges.is_empty() {
            return Ok(None);
        }
        merge(c, (&self.states, &edges), &blk.params).map(Some)
    }

    // TRLC-LINKS: REQ-TC-100
    fn exec_block(&mut self, c: &mut Ctx, blk: &sir::BlockData, st: &mut St) -> Result<(), String> {
        for inst in &blk.insts {
            self.exec(c, inst, st)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-100
    /// The conditions of the targets of `term`, or `None` after a return or `unreachable`
    /// (recorded).
    fn exits(&mut self, c: &mut Ctx, st: &St, term: &Term) -> Result<Option<Vec<T>>, String> {
        let reach = st.reach;
        Ok(Some(match term {
            Term::Br(_) => vec![c.tt()],
            Term::CondBr(cv, _, _) => {
                let x = env_get(st, cv)?;
                let b1 = c.bit(x, 0);
                let nb = c.not(b1);
                vec![b1, nb]
            }
            Term::Switch(v, _, cases) => switch_conds(c, env_get(st, v)?, cases),
            Term::Ret(r) => {
                let rv = r.as_ref().map(|v| env_get(st, v)).transpose()?;
                self.rets.push((reach, rv, st.dm, st.pm, st.world));
                return Ok(None);
            }
            Term::Unreachable => {
                self.fx.ub = c.or2(self.fx.ub, reach);
                return Ok(None);
            }
            Term::Open => return Err("reachable block without a terminator".into()),
        }))
    }

    // TRLC-LINKS: REQ-TC-100
    /// One node of an unrolled graph.
    fn node(&mut self, c: &mut Ctx, g: &Unrolled, ni: usize) -> Result<(), String> {
        let (b, _) = g.keys[ni];
        let blk = &self.job.f.blocks[b as usize];
        let Some(mut st) = self.incoming(c, ni, blk)? else {
            return Ok(());
        };
        if c.konst(st.reach) != Some(0) {
            self.exec_block(c, blk, &mut st)?;
            if let Some(conds) = self.exits(c, &st, &blk.term)? {
                self.follow(c, (g, ni), (&st, &conds))?;
            }
        }
        self.states[ni] = Some(st);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-100
    /// The edges out of node `ni` of `g` in state `st` with target conditions `conds`.
    fn follow(
        &mut self,
        c: &mut Ctx,
        at: (&Unrolled, usize),
        out: (&St, &[T]),
    ) -> Result<(), String> {
        let ((g, ni), (st, conds)) = (at, out);
        let blk = &self.job.f.blocks[g.keys[ni].0 as usize];
        for (ti, t) in blk.term.targets().iter().enumerate() {
            let cond = c.and2(st.reach, conds[ti]);
            if g.over.contains(&(ni, ti)) {
                self.fx.oob = c.or2(self.fx.oob, cond);
                continue;
            }
            let Some(&(tn, _)) = g.succ[ni].iter().find(|(_, x)| *x == ti) else {
                continue;
            };
            let args = env_args(st, &t.args)?;
            self.inc[tn].push(Edge {
                from: ni,
                cond,
                args,
            });
        }
        Ok(())
    }
}

// TRLC-LINKS: REQ-TC-100
/// The conditions of the targets of a switch on `x`: the default first, then the cases
/// (earlier cases win, as in the interpreter's first match).
fn switch_conds(c: &mut Ctx, x: T, cases: &[(i64, sir::Target)]) -> Vec<T> {
    let mut cs = Vec::new();
    let mut none = Vec::new();
    for (k, _) in cases {
        let kk = c.bv(*k as u32 as u128, 32);
        let e = c.eq(x, kk);
        none.push(c.not(e));
        cs.push(e);
    }
    let mut v = vec![c.and(&none)];
    let mut prior: Vec<T> = Vec::new();
    for e in cs {
        let mut conj = prior.clone();
        conj.push(e);
        v.push(c.and(&conj));
        prior.push(c.not(e));
    }
    v
}

/// The returning paths merged (latest path last).
struct RetMerge {
    reach: T,
    ret: Option<T>,
    dm: T,
    pm: T,
    world: T,
}

// TRLC-LINKS: REQ-TC-100
/// Merges the returning paths; `dflt` are the memories and world without one.
fn merge_rets(c: &mut Ctx, rets: &[RetPath], dflt: (T, T, T)) -> RetMerge {
    let reach = c.or(&rets.iter().map(|r| r.0).collect::<Vec<_>>());
    let pick = |c: &mut Ctx, sel: &dyn Fn(&RetPath) -> T, dflt: T| -> T {
        let mut v = dflt;
        for r in rets.iter().rev() {
            let x = sel(r);
            v = c.ite(r.0, x, v);
        }
        v
    };
    let ret = rets.iter().find_map(|r| r.1).map(|first| {
        let d = match c.sort(first) {
            Sort::Bv(w) => c.bv(0, w),
            _ => first,
        };
        pick(c, &|r| r.1.unwrap_or(first), d)
    });
    let dm = pick(c, &|r| r.2, dflt.0);
    let pm = pick(c, &|r| r.3, dflt.1);
    let world = pick(c, &|r| r.4, dflt.2);
    RetMerge {
        reach,
        ret,
        dm,
        pm,
        world,
    }
}

// TRLC-LINKS: REQ-TC-100
/// Runs the job's function symbolically from `e`.
pub fn run(c: &mut Ctx, job: Job, e: Entry) -> Result<Out, String> {
    let lp = loops(job.f)?;
    let g = Unroller::unroll(job.f, &lp, job.o)?;
    let mut mc = Machine::new(c, job, g.keys.len());
    let loc0 = {
        let z = c.bv(0, 32);
        c.mem_const(z)
    };
    let env = job.f.blocks[0]
        .params
        .iter()
        .copied()
        .zip(e.args.iter().copied())
        .collect();
    mc.start = Some(St {
        reach: e.reach,
        env,
        dm: e.dm,
        pm: e.pm,
        loc: loc0,
        world: e.world,
        esc_off: e.esc_off,
        loc_sp: if job.top {
            job.sh.loc_start()
        } else {
            LOCAL_BASE
        },
    });
    for &ni in &g.order {
        mc.node(c, &g, ni)?;
    }
    let r = merge_rets(c, &mc.rets, (e.dm, e.pm, e.world));
    let assume = c.and(&mc.fx.assume);
    Ok(Out {
        ret_reach: r.reach,
        ret: r.ret,
        dm: r.dm,
        pm: r.pm,
        world: r.world,
        ub: mc.fx.ub,
        oob: mc.fx.oob,
        assume,
        frame_words: mc.fx.frame,
        loops: !lp.back.is_empty(),
        calls: mc.fx.calls,
    })
}

/// States arriving at one block: their conditions, states and block arguments.
struct Arrivals<'s> {
    conds: Vec<T>,
    sts: Vec<&'s St>,
    args: Vec<&'s [T]>,
}

// TRLC-LINKS: REQ-TC-100
/// `vals[k]` under `conds[k]`, the last value otherwise.
fn select_by(c: &mut Ctx, conds: &[T], vals: &[T]) -> T {
    let mut v = *vals.last().unwrap();
    for k in (0..vals.len() - 1).rev() {
        v = c.ite(conds[k], vals[k], v);
    }
    v
}

// TRLC-LINKS: REQ-TC-100
/// The conjuncts of a Boolean term (itself unless it is an `and`).
fn conjuncts(c: &Ctx, t: T) -> Vec<T> {
    if *c.op(t) == sir_smt::term::Op::And {
        c.args(t).to_vec()
    } else {
        vec![t]
    }
}

// TRLC-LINKS: REQ-TC-100
/// `conds` without the conjuncts every one of them has (equal to `conds` wherever their
/// disjunction holds).
fn strip_common(c: &mut Ctx, conds: &[T]) -> Vec<T> {
    let parts: Vec<Vec<T>> = conds.iter().map(|t| conjuncts(c, *t)).collect();
    let common: BTreeSet<T> = parts[0]
        .iter()
        .copied()
        .filter(|x| parts.iter().all(|p| p.contains(x)))
        .collect();
    if common.is_empty() {
        return conds.to_vec();
    }
    parts
        .iter()
        .map(|p| {
            let rest: Vec<T> = p.iter().copied().filter(|x| !common.contains(x)).collect();
            c.and(&rest)
        })
        .collect()
}

impl Arrivals<'_> {
    // TRLC-LINKS: REQ-TC-100
    /// The terms of `v` on every arrival, if it is defined on all.
    fn values_of(&self, v: &Value) -> Option<Vec<T>> {
        self.sts.iter().map(|s| s.env.get(v).copied()).collect()
    }

    // TRLC-LINKS: REQ-TC-100
    /// The merged state at a block with parameters `params` (the stack pointers of the
    /// first arrival).
    fn merge(&self, c: &mut Ctx, params: &[Value]) -> St {
        let reach = c.or(&self.conds);
        // The merged state matters only where `reach` holds (every use of it is guarded by
        // a reach condition implied by it), so the selection may drop the conjuncts all
        // incoming conditions share: a branch diamond then merges with the branch
        // condition alone, as the `select` of if-conversion does.
        let conds = strip_common(c, &self.conds);
        let mut env = BTreeMap::new();
        // Values defined on every incoming path.
        for v in self.sts[0].env.keys() {
            if let Some(ts) = self.values_of(v) {
                env.insert(*v, select_by(c, &conds, &ts));
            }
        }
        for (k, p) in params.iter().enumerate() {
            let ts: Vec<T> = self.args.iter().map(|a| a[k]).collect();
            env.insert(*p, select_by(c, &conds, &ts));
        }
        let field = |f: fn(&St) -> T| -> Vec<T> { self.sts.iter().map(|s| f(s)).collect() };
        let dm = select_by(c, &conds, &field(|s| s.dm));
        let pm = select_by(c, &conds, &field(|s| s.pm));
        let loc = select_by(c, &conds, &field(|s| s.loc));
        let world = select_by(c, &conds, &field(|s| s.world));
        St {
            reach,
            env,
            dm,
            pm,
            loc,
            world,
            esc_off: self.sts[0].esc_off,
            loc_sp: self.sts[0].loc_sp,
        }
    }
}

// TRLC-LINKS: REQ-TC-100
/// The merged state of the incoming `edges` (from `states`) at a block with `params`.
fn merge(c: &mut Ctx, incoming: (&[Option<St>], &[Edge]), params: &[Value]) -> Result<St, String> {
    let (states, edges) = incoming;
    let arr = Arrivals {
        conds: edges.iter().map(|e| e.cond).collect(),
        sts: edges
            .iter()
            .map(|e| states[e.from].as_ref().expect("predecessor state"))
            .collect(),
        args: edges.iter().map(|e| &e.args[..]).collect(),
    };
    let st = arr.merge(c, params);
    if arr
        .sts
        .iter()
        .any(|s| s.esc_off != st.esc_off || s.loc_sp != st.loc_sp)
    {
        return Err("stack allocation inside a loop or on one branch only".into());
    }
    Ok(st)
}

/// An instruction with the terms and types of its operands.
struct Ins<'i> {
    i: &'i sir::Inst,
    a: Vec<T>,
    tys: Vec<Type>,
}

impl Ins<'_> {
    // TRLC-LINKS: REQ-TC-100
    /// Binds the instruction's result to `t`.
    fn put(&self, st: &mut St, t: T) {
        if let Some(r) = self.i.result {
            st.env.insert(r, t);
        }
    }
}

/// An access of `words` words at `p` into object `obj` (`local`: the separate local memory).
struct Access<'o> {
    p: T,
    words: u32,
    obj: &'o Obj,
    local: bool,
}

/// The callee of a call: name, arguments, and the target of an indirect call.
struct Callee {
    name: String,
    args: Vec<T>,
    target: Option<T>,
}

impl Callee {
    // TRLC-LINKS: REQ-TC-100
    fn of(x: &Ins) -> Callee {
        let (i, a) = (x.i, &x.a);
        if i.op != Opcode::Call {
            return Callee {
                name: "indirect".to_string(),
                args: a[1..].to_vec(),
                target: Some(a[0]),
            };
        }
        let name = match &i.imm {
            Imm::Sym(s, _) => s.clone(),
            _ => unreachable!(),
        };
        Callee {
            name,
            args: a.clone(),
            target: None,
        }
    }
}

impl<'a> Machine<'a> {
    // TRLC-LINKS: REQ-TC-100
    fn exec(&mut self, c: &mut Ctx, i: &sir::Inst, st: &mut St) -> Result<(), String> {
        let x = Ins {
            i,
            a: env_args(st, &i.args)?,
            tys: i.args.iter().map(|v| self.job.f.ty(*v)).collect(),
        };
        match i.op {
            Opcode::Const => exec_const(c, &x, st),
            Opcode::Addr => self.exec_addr(c, &x, st)?,
            Opcode::Stack => self.exec_stack(c, &x, st),
            Opcode::Load | Opcode::Store => self.exec_mem(c, &x, st),
            Opcode::Call | Opcode::CallInd => self.exec_call(c, &x, st)?,
            Opcode::Intrin => self.exec_intrin(c, &x, st),
            _ => exec_pure(c, &x, st)?,
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-100
    fn exec_addr(&self, c: &mut Ctx, x: &Ins, st: &mut St) -> Result<(), String> {
        let (s, off) = match &x.i.imm {
            Imm::Sym(s, o) => (s, *o),
            _ => unreachable!(),
        };
        let base = self
            .job
            .sh
            .syms
            .get(s)
            .map(|x| x.1)
            .ok_or_else(|| format!("unknown symbol {}", s))?;
        let v = c.bv(base.wrapping_add(off as u32) as u128, 32);
        x.put(st, v);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-100
    fn exec_stack(&mut self, c: &mut Ctx, x: &Ins, st: &mut St) {
        let n = match x.i.imm {
            Imm::Int(n) => n as u32,
            _ => 0,
        };
        let r = x.i.result.unwrap();
        let sh = self.job.sh;
        let t = if self.an.escaped.contains(&r) {
            // Every escaping allocation advances the offset (so allocations in loops or on
            // one branch are still detected at merges); the validated function's own slots
            // sit at their canonical offsets inside the first `canon_words`.
            st.esc_off = st.esc_off.wrapping_add(n);
            self.fx.frame = self.fx.frame.max(st.esc_off);
            let off = match (self.job.top, sh.canon.get(&(r.0, n))) {
                (true, Some(&o)) => o,
                _ => st.esc_off,
            };
            let neg = c.bv(off.wrapping_neg() as u128, 32);
            c.add(sh.fp, neg)
        } else if let Some(o) = self.local_canon(r, n) {
            c.bv(LOCAL_BASE.wrapping_sub(o) as u128, 32)
        } else {
            st.loc_sp = st.loc_sp.wrapping_sub(n);
            c.bv(st.loc_sp as u128, 32)
        };
        x.put(st, t);
        // The slot's size, for the bounds assumption.
        st.env.insert(Value(u32::MAX - r.0), c.bv(n as u128, 32));
    }

    // TRLC-LINKS: REQ-TC-100
    /// The canonical local offset of the validated function's entry-block slot `r` of `n`
    /// words (allocated once per call), if it has one.
    fn local_canon(&self, r: Value, n: u32) -> Option<u32> {
        let entry = self.job.f.blocks[0]
            .insts
            .iter()
            .any(|i| i.result == Some(r));
        let o = self.job.sh.loc_canon.get(&(r.0, n))?;
        (self.job.top && entry).then_some(*o)
    }

    // TRLC-LINKS: REQ-TC-100
    /// The access of a load or store: address, size, object, and local or not.
    fn access(&self, x: &Ins, vt: Type) -> Access<'_> {
        let obj = &self.an.obj[x.i.args[0].0 as usize];
        Access {
            p: x.a[0],
            words: vt.words(),
            obj,
            local: matches!(obj, Obj::Slot(s) if !self.an.escaped.contains(s)),
        }
    }

    // TRLC-LINKS: REQ-TC-100
    fn exec_mem(&mut self, c: &mut Ctx, x: &Ins, st: &mut St) {
        let i = x.i;
        let space = match x.tys[0] {
            Type::Ptr(s) => s,
            _ => unreachable!(),
        };
        let vt = if i.op == Opcode::Load {
            i.ty.unwrap()
        } else {
            x.tys[1]
        };
        let acc = self.access(x, vt);
        let (p, local) = (acc.p, acc.local);
        let assumed = self.job.o.assume.then(|| {
            let cond = self.access_ok(c, st, &acc);
            c.implies(st.reach, cond)
        });
        self.fx.assume.extend(assumed);
        let addrs: Vec<T> = (0..vt.words())
            .map(|k| {
                let kk = c.bv(k as u128, 32);
                c.add(p, kk)
            })
            .collect();
        if i.flags.vol {
            self.fx.calls = true;
            return volatile(c, (x, space, vt, &addrs), st);
        }
        self.fx.accesses.push(Accessed {
            local,
            space,
            addrs: addrs.clone(),
            reach: st.reach,
        });
        let mem = memory(st, local, space);
        if i.op == Opcode::Load {
            let ws: Vec<T> = addrs.iter().map(|ad| c.select(*mem, *ad)).collect();
            let v = sem::from_words(c, vt, &ws);
            x.put(st, v);
        } else {
            let ws = sem::to_words(c, vt, x.a[1]);
            store_words(c, (mem, &addrs), ws);
        }
    }

    // TRLC-LINKS: REQ-TC-100
    fn exec_call(&mut self, c: &mut Ctx, x: &Ins, st: &mut St) -> Result<(), String> {
        self.fx.calls = true;
        let callee = Callee::of(x);
        match self.expandable(x.i, &callee.name) {
            Some(g) => self.expand_call(c, (x, g, &callee.args), st),
            None => {
                opaque_call(c, (x, callee), st);
                Ok(())
            }
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// The defined, non-variadic function `name` a call executes, if calls are expanded.
    fn expandable(&self, i: &sir::Inst, name: &str) -> Option<&'a Function> {
        if i.op != Opcode::Call || self.job.o.expand == 0 {
            return None;
        }
        self.job.m.func(name).filter(|g| !g.sig.variadic)
    }

    // TRLC-LINKS: REQ-TC-100
    /// A call executed symbolically: callee `g` on `cargs`.
    fn expand_call(
        &mut self,
        c: &mut Ctx,
        call: (&Ins, &Function, &[T]),
        st: &mut St,
    ) -> Result<(), String> {
        let (x, g, cargs) = call;
        let o = self.job.o;
        let sub = Job {
            f: g,
            o: Opts {
                expand: o.expand - 1,
                ..o
            },
            top: false,
            ..self.job
        };
        let entry = Entry {
            args: cargs,
            reach: st.reach,
            dm: st.dm,
            pm: st.pm,
            world: st.world,
            esc_off: st.esc_off,
        };
        let r = run(c, sub, entry)?;
        self.fx.ub = c.or2(self.fx.ub, r.ub);
        self.fx.oob = c.or2(self.fx.oob, r.oob);
        self.fx.assume.push(r.assume);
        self.fx.frame = self.fx.frame.max(r.frame_words);
        st.reach = r.ret_reach;
        st.dm = r.dm;
        st.pm = r.pm;
        st.world = r.world;
        match (r.ret, x.i.result, x.i.ty) {
            (Some(v), Some(_), _) => x.put(st, v),
            // No path of the callee returns within the bound: the value is never used on
            // a path that continues.
            (None, Some(_), Some(t)) => {
                let v = c.fresh("noret", sem::sort(t));
                x.put(st, v);
            }
            _ => {}
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-100
    fn exec_intrin(&mut self, c: &mut Ctx, x: &Ins, st: &mut St) {
        let name = match &x.i.imm {
            Imm::Name(n) => n.clone(),
            _ => unreachable!(),
        };
        if name == "va.start" {
            x.put(st, self.job.sh.va);
            return;
        }
        self.fx.calls = true;
        let sig: String = x
            .tys
            .iter()
            .map(|t| t.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let key = format!("intrin.{}.{}", name, sig);
        let mut ua = x.a.clone();
        ua.push(st.world);
        if let (Some(t), Some(_)) = (x.i.ty, x.i.result) {
            let v = c.app(&format!("{}.ret.{}", key, t), &ua, sem::sort(t));
            x.put(st, v);
        }
        st.world = c.app(&format!("{}.w", key), &ua, Sort::Bv(64));
    }

    // TRLC-LINKS: REQ-TC-100
    /// The source-side condition for an access.
    fn access_ok(&self, c: &mut Ctx, st: &St, acc: &Access) -> T {
        let mut conds = Vec::new();
        if let (Some(lo), Some(n)) = self.bounds(c, st, acc.obj) {
            // lo <= p and p + words <= lo + n, computed without wrap: p - lo <= n - words.
            let d = c.sub(acc.p, lo);
            let w = c.bv(acc.words as u128, 32);
            let lim = c.sub(n, w);
            let ge = c.uge(acc.p, lo);
            let le = c.ule(d, lim);
            let fits = c.uge(n, w);
            conds.push(c.and(&[ge, le, fits]));
        }
        if !acc.local {
            let w = c.bv((ADDR_LIMIT - acc.words) as u128, 32);
            conds.push(c.ule(acc.p, w));
        }
        c.and(&conds)
    }

    // TRLC-LINKS: REQ-TC-100
    /// The base and size of an object, when known.
    fn bounds(&self, c: &mut Ctx, st: &St, obj: &Obj) -> (Option<T>, Option<T>) {
        let sh = self.job.sh;
        match obj {
            Obj::Sym(s) => match (sh.syms.get(s), sh.sizes.get(s)) {
                (Some(x), Some(n)) => (Some(c.bv(x.1 as u128, 32)), Some(c.bv(*n as u128, 32))),
                _ => (None, None),
            },
            Obj::Slot(s) => {
                let base = st.env.get(s).copied();
                let n = st.env.get(&Value(u32::MAX - s.0)).copied();
                (base, n)
            }
            _ => (None, None),
        }
    }
}

// TRLC-LINKS: REQ-TC-100
fn exec_const(c: &mut Ctx, x: &Ins, st: &mut St) {
    let n = match x.i.imm {
        Imm::Int(n) => n,
        _ => 0,
    };
    let t = x.i.ty.unwrap();
    let v = match t {
        Type::F40 | Type::N40 => c.bv(n as u64 as u128 & 0xFF_FFFF_FFFF, 40),
        Type::I1 => c.bv(n as u128 & 1, 1),
        _ => sem::konst(c, n, t),
    };
    x.put(st, v);
}

// TRLC-LINKS: REQ-TC-100
fn exec_pure(c: &mut Ctx, x: &Ins, st: &mut St) -> Result<(), String> {
    let op = x.i.op;
    if !sem::is_pure(op) {
        return Err(format!("unsupported opcode {:?}", op));
    }
    let p = sem::PureApp {
        inst: x.i,
        args: &x.a,
        tys: &x.tys,
        rt: x.i.ty.unwrap_or(Type::I32),
    };
    let v = sem::pure(c, p);
    x.put(st, v);
    Ok(())
}

// TRLC-LINKS: REQ-TC-100
/// The memory a non-volatile access uses: the local memory, DM or PM.
fn memory(st: &mut St, local: bool, space: Space) -> &mut T {
    match (local, space) {
        (true, _) => &mut st.loc,
        (false, Space::Dm) => &mut st.dm,
        _ => &mut st.pm,
    }
}

// TRLC-LINKS: REQ-TC-100
/// Stores `ws` at `addrs` into the memory `mem`.
fn store_words(c: &mut Ctx, at: (&mut T, &[T]), ws: Vec<T>) {
    let (mem, addrs) = at;
    for (ad, w) in addrs.iter().zip(ws) {
        *mem = c.store(*mem, *ad, w);
    }
}

// TRLC-LINKS: REQ-TC-100
/// A volatile load or store (of type `vt` in `space`) at `addrs`: an uninterpreted
/// function of the world; a store also writes the memory.
fn volatile(c: &mut Ctx, access: (&Ins, Space, Type, &[T]), st: &mut St) {
    let (x, space, vt, addrs) = access;
    let (i, p) = (x.i, x.a[0]);
    let name = format!("{}.{}.{}", i.op.name(), space.name(), vt);
    if i.op == Opcode::Load {
        let v = c.app(&format!("vol.{}.val", name), &[p, st.world], sem::sort(vt));
        st.world = c.app(&format!("vol.{}.w", name), &[p, st.world], Sort::Bv(64));
        x.put(st, v);
        return;
    }
    st.world = c.app(
        &format!("vol.{}.w", name),
        &[p, x.a[1], st.world],
        Sort::Bv(64),
    );
    let ws = sem::to_words(c, vt, x.a[1]);
    let mem = if space == Space::Dm {
        &mut st.dm
    } else {
        &mut st.pm
    };
    store_words(c, (mem, addrs), ws);
}

// TRLC-LINKS: REQ-TC-100
/// A call as uninterpreted functions of its arguments, the memories and the world. A
/// `call.nomem` (a libm function) is a function of its arguments and the world only and
/// leaves both memories unchanged.
fn opaque_call(c: &mut Ctx, call: (&Ins, Callee), st: &mut St) {
    let (x, callee) = call;
    let nomem = x.i.flags.nomem;
    let skip = if callee.target.is_some() { 1 } else { 0 };
    let sig: String = x
        .tys
        .iter()
        .skip(skip)
        .map(|t| t.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let kind = if nomem { "call.nomem" } else { "call" };
    let key = format!("{}.{}.{}", kind, callee.name, sig);
    let mut ua: Vec<T> = Vec::new();
    ua.extend(callee.target);
    ua.extend(callee.args);
    if !nomem {
        ua.push(st.dm);
        ua.push(st.pm);
    }
    ua.push(st.world);
    if let (Some(t), Some(_)) = (x.i.ty, x.i.result) {
        let v = c.app(&format!("{}.ret.{}", key, t), &ua, sem::sort(t));
        x.put(st, v);
    }
    if nomem {
        st.world = c.app(&format!("{}.w", key), &ua, Sort::Bv(64));
        return;
    }
    let dm = c.app(&format!("{}.dm", key), &ua, Sort::Mem);
    let pm = c.app(&format!("{}.pm", key), &ua, Sort::Mem);
    let w = c.app(&format!("{}.w", key), &ua, Sort::Bv(64));
    st.dm = dm;
    st.pm = pm;
    st.world = w;
}

// --- Segments between cut points (for the inductive proof, `crate::induct`) -------------

/// The state of one side at a cut point (a loop header or the entry).
#[derive(Clone, Debug)]
pub struct CutState {
    pub env: BTreeMap<Value, T>,
    pub dm: T,
    pub pm: T,
    pub loc: T,
    pub world: T,
    pub esc_off: u32,
    pub loc_sp: u32,
}

/// What a segment produces: for every cut point reached, the merged condition and state
/// (with the target's block parameters bound in `env`), and the merged returns.
#[derive(Debug)]
pub struct Segment {
    pub exits: BTreeMap<u32, (T, CutState)>,
    pub ret_reach: T,
    pub ret: Option<T>,
    pub dm: T,
    pub pm: T,
    pub world: T,
    pub ub: T,
    pub assume: T,
    pub frame_words: u32,
    /// The non-volatile memory accesses the segment executes.
    pub accesses: Vec<Accessed>,
}

// TRLC-LINKS: REQ-TC-100
/// Loop headers of `f` (reducible control flow only).
pub fn headers(f: &Function) -> Result<BTreeSet<u32>, String> {
    let lp = loops(f)?;
    Ok(lp.back.iter().map(|(_, h)| *h).collect())
}

// TRLC-LINKS: REQ-TC-100
/// The blocks of the natural loop of every loop header of `f`.
pub fn loop_bodies(f: &Function) -> BTreeMap<u32, BTreeSet<u32>> {
    let reachable: BTreeSet<u32> = f.rpo().iter().map(|b| b.0).collect();
    let edges = reachable_edges(f, &reachable);
    natural_loops(f, &edges, &reachable).1
}

// TRLC-LINKS: REQ-TC-100
/// The slots of `f`'s entry block that live in the local memory (their address never
/// leaves the function).
pub fn local_slots(f: &Function) -> Vec<Value> {
    let esc = analyse(f).escaped;
    f.blocks[0]
        .insts
        .iter()
        .filter(|i| i.op == Opcode::Stack)
        .filter_map(|i| i.result)
        .filter(|r| !esc.contains(r))
        .collect()
}

/// Block `block` to reseed in state `st`; results that are not recomputed get the terms
/// `fresh` gives.
pub struct Reseed<'r> {
    pub block: u32,
    pub st: &'r mut CutState,
    pub fresh: &'r mut dyn FnMut(&mut Ctx, Value, Type) -> T,
}

impl std::fmt::Debug for Reseed<'_> {
    // TRLC-LINKS: REQ-TC-100
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Reseed")
            .field("block", &self.block)
            .field("st", &self.st)
            .finish_non_exhaustive()
    }
}

// TRLC-LINKS: REQ-TC-100
/// Executes the pure, constant, address and stack instructions of the job's block on the
/// state (the cut-point seeding: values recomputed from their operands); other results get
/// the terms `fresh` gives.
pub fn reseed_block(c: &mut Ctx, job: Job, r: Reseed) -> Result<(), String> {
    let st = r.st;
    let mut s = St {
        reach: c.tt(),
        env: std::mem::take(&mut st.env),
        dm: st.dm,
        pm: st.pm,
        loc: st.loc,
        world: st.world,
        esc_off: st.esc_off,
        loc_sp: st.loc_sp,
    };
    let job = Job {
        o: Opts {
            assume: false,
            ..job.o
        },
        ..job
    };
    let mut mc = Machine::new(c, job, 0);
    for i in &job.f.blocks[r.block as usize].insts {
        if recomputed(i.op) {
            mc.exec(c, i, &mut s)?;
        } else if let (Some(v), Some(t)) = (i.result, i.ty) {
            let x = (r.fresh)(c, v, t);
            s.env.insert(v, x);
        }
    }
    st.env = s.env;
    st.esc_off = s.esc_off;
    st.loc_sp = s.loc_sp;
    Ok(())
}

/// Blocks of a segment in topological order (edges into cut points are not followed).
struct SegmentDfs<'a> {
    f: &'a Function,
    cuts: &'a BTreeSet<u32>,
    /// 0 new, 1 on stack, 2 done.
    state: Vec<u8>,
    stack: Vec<(u32, usize)>,
    order: Vec<u32>,
}

impl SegmentDfs<'_> {
    // TRLC-LINKS: REQ-TC-100
    fn order(f: &Function, start: u32, cuts: &BTreeSet<u32>) -> Result<Vec<u32>, String> {
        let mut d = SegmentDfs {
            f,
            cuts,
            state: vec![0u8; f.blocks.len()],
            stack: vec![(start, 0)],
            order: Vec::new(),
        };
        d.state[start as usize] = 1;
        while let Some(&(b, i)) = d.stack.last() {
            d.step(b, i)?;
        }
        d.order.reverse();
        Ok(d.order)
    }

    // TRLC-LINKS: REQ-TC-100
    /// Visits target `i` of block `b` (on top of the stack), or finishes `b`.
    fn step(&mut self, b: u32, i: usize) -> Result<(), String> {
        let targets = self.f.blocks[b as usize].term.targets();
        let Some(t) = targets.get(i).map(|t| t.block.0) else {
            self.state[b as usize] = 2;
            self.order.push(b);
            self.stack.pop();
            return Ok(());
        };
        self.stack.last_mut().unwrap().1 += 1;
        if self.cuts.contains(&t) {
            return Ok(());
        }
        match self.state[t as usize] {
            0 => {
                self.state[t as usize] = 1;
                self.stack.push((t, 0));
            }
            1 => return Err("a cycle without a loop header".into()),
            _ => {}
        }
        Ok(())
    }
}

/// Where a segment starts: the block, the state there, and the cut points.
#[derive(Clone, Copy, Debug)]
pub struct SegStart<'a> {
    pub block: u32,
    pub st: &'a CutState,
    pub cuts: &'a BTreeSet<u32>,
}

/// The entries of each cut point: (condition, state, block arguments).
type CutIn = BTreeMap<u32, Vec<(T, St, Vec<T>)>>;

impl Machine<'_> {
    // TRLC-LINKS: REQ-TC-100
    /// One block of a segment.
    fn seg_block(
        &mut self,
        c: &mut Ctx,
        b: u32,
        cut: (&BTreeSet<u32>, &mut CutIn),
    ) -> Result<(), String> {
        let blk = &self.job.f.blocks[b as usize];
        let Some(mut s) = self.incoming(c, b as usize, blk)? else {
            return Ok(());
        };
        if c.konst(s.reach) != Some(0) {
            self.exec_block(c, blk, &mut s)?;
            if let Some(conds) = self.exits(c, &s, &blk.term)? {
                self.seg_follow(c, (b, &s, &conds), cut)?;
            }
        }
        self.states[b as usize] = Some(s);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-100
    /// The edges out of block `b` of a segment: into a cut point, or to a later block.
    fn seg_follow(
        &mut self,
        c: &mut Ctx,
        out: (u32, &St, &[T]),
        cut: (&BTreeSet<u32>, &mut CutIn),
    ) -> Result<(), String> {
        let ((b, s, conds), (cuts, cut_in)) = (out, cut);
        for (ti, t) in self.job.f.blocks[b as usize]
            .term
            .targets()
            .iter()
            .enumerate()
        {
            let cond = c.and2(s.reach, conds[ti]);
            let av = env_args(s, &t.args)?;
            if cuts.contains(&t.block.0) {
                cut_in
                    .entry(t.block.0)
                    .or_default()
                    .push((cond, s.clone(), av));
            } else {
                self.inc[t.block.0 as usize].push(Edge {
                    from: b as usize,
                    cond,
                    args: av,
                });
            }
        }
        Ok(())
    }
}

// TRLC-LINKS: REQ-TC-100
/// The merged condition and state at a cut point entered by `v`.
fn merge_cut(c: &mut Ctx, v: &[(T, St, Vec<T>)], params: &[Value]) -> (T, CutState) {
    let arr = Arrivals {
        conds: v.iter().map(|x| x.0).collect(),
        sts: v.iter().map(|x| &x.1).collect(),
        args: v.iter().map(|x| &x.2[..]).collect(),
    };
    let st = arr.merge(c, params);
    (
        st.reach,
        CutState {
            env: st.env,
            dm: st.dm,
            pm: st.pm,
            loc: st.loc,
            world: st.world,
            esc_off: st.esc_off,
            loc_sp: st.loc_sp,
        },
    )
}

// TRLC-LINKS: REQ-TC-100
/// Runs the job's function from a cut point (block parameters of the start block bound in
/// its state's env) until every path returns, reaches `unreachable`, or enters a loop
/// header (a cut).
pub fn run_segment(c: &mut Ctx, job: Job, seg: SegStart) -> Result<Segment, String> {
    let f = job.f;
    let order = SegmentDfs::order(f, seg.block, seg.cuts)?;
    let mut mc = Machine::new(c, job, f.blocks.len());
    let st = seg.st;
    mc.start_ix = seg.block as usize;
    mc.start = Some(St {
        reach: c.tt(),
        env: st.env.clone(),
        dm: st.dm,
        pm: st.pm,
        loc: st.loc,
        world: st.world,
        esc_off: st.esc_off,
        loc_sp: st.loc_sp,
    });
    let mut cut_in: CutIn = BTreeMap::new();
    for &b in &order {
        mc.seg_block(c, b, (seg.cuts, &mut cut_in))?;
    }
    // Merge the entries of each cut point.
    let exits = cut_in
        .into_iter()
        .map(|(d, v)| (d, merge_cut(c, &v, &f.blocks[d as usize].params)))
        .collect();
    let r = merge_rets(c, &mc.rets, (st.dm, st.pm, st.world));
    let assume = c.and(&mc.fx.assume);
    Ok(Segment {
        exits,
        ret_reach: r.reach,
        ret: r.ret,
        dm: r.dm,
        pm: r.pm,
        world: r.world,
        ub: mc.fx.ub,
        assume,
        frame_words: mc.fx.frame,
        accesses: mc.fx.accesses,
    })
}

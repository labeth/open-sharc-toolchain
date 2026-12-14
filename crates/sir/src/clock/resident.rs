// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! A bound kernel's instance in the program's instance (docs/design/clocking.md 4.16,
//! REQ-TC-869).
//!
//! A front end that states `reserve %k OFF WORDS` ([`crate::ir::Reserve`]) gives the
//! compiler words of its instance and says who changes the others: the functions of the
//! module that state the fact, and the environment through the one-word addresses they pass
//! out. Then a kernel's instance can live there, from call to call, instead of in the frame
//! of each call:
//!
//! ```text
//!   k = instance + base                    (no block of the call)
//!   a table word is *resident* when it is a constant, or computed only from instance words
//!   that change in `init` functions and in the bound loop alone: it is stored when the
//!   kernel's dirty word says so (zero: before the first call, after an `init` function or
//!   the fallback loop ran; the bound block then sets it to one) and again by the exact
//!   iteration when the iteration changes it; every other table word is stored on every
//!   call, as before.
//! ```
//!
//! [`survey`] reads the module once, before its functions are optimised: for each function
//! with the fact, the words it stores or passes out. `init` functions with the fact are
//! not inlined, so their stores stay in the functions that mark the kernels dirty. The
//! marks themselves (a store of 0 to the dirty word of every resident kernel before every
//! return of every `init` function with the fact) are added with the kernels
//! ([`mark_inits`]). Zero is dirty so that an instance whose words start zero is.
//!
//! With `pm AT WORDS` ([`crate::ir::PmReserve`], docs/design/clocking.md 4.18) the kernel's
//! instance may have a part in program memory: it takes words of the block word `AT`
//! points to, and word 0 of its part in the reserve holds that part's address (the
//! engine's instance, REQ-TC-882). The survey drops the part when a function with the
//! fact stores word `AT` or passes out its address.

use super::expr::{Dag, Id, Node};
use super::lift::Lifted;
use super::plan::Plan;
use super::table::{self, Sink};
use crate::ir::*;
use crate::opt::{AddrFacts, Root};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

/// The words a function changes of an object.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Writes {
    pub words: BTreeSet<i64>,
    /// Any word.
    pub all: bool,
}

impl Writes {
    // TRLC-LINKS: REQ-TC-869
    fn add(&mut self, other: &Writes) {
        self.words.extend(&other.words);
        self.all |= other.all;
    }

    // TRLC-LINKS: REQ-TC-869
    fn has(&self, w: i64) -> bool {
        self.all || self.words.contains(&w)
    }

    // TRLC-LINKS: REQ-TC-869
    /// Adds word `at`, or (`None`) any word.
    fn note(&mut self, at: Option<i64>) {
        match at {
            Some(at) => _ = self.words.insert(at),
            None => self.all = true,
        }
    }
}

/// What the module does to the words of the objects with a reserve.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Survey {
    /// The module's reserve (`off`, `words`); `None`: no reserve, or none a kernel may use.
    pub reserve: Option<(u32, u32)>,
    /// Its part in program memory (`at`, `words`, [`crate::ir::PmReserve`]); `None`: none,
    /// or one a kernel may not use (a function with the fact writes word `at`).
    pub pm: Option<(u32, u32)>,
    /// The words each function without `init` stores or passes out, by name.
    pub by_fn: BTreeMap<String, Writes>,
    /// The words an `init` function passes out.
    pub escaped: Writes,
    /// The reserve's words taken by kernels so far, and those of its part in program
    /// memory.
    pub taken: u32,
    pub taken_pm: u32,
}

thread_local! {
    static SURVEY: RefCell<Survey> = RefCell::new(Survey::default());
}

// TRLC-LINKS: REQ-TC-869
/// Surveys module `m` for the kernels the clocking pass binds in it (on this thread). With
/// a reserve, the `init` functions that state it are not inlined: their returns mark the
/// kernels dirty, so their stores stay in them.
pub fn survey(m: &mut Module) {
    let s = survey_of(m);
    if s.reserve.is_some() {
        let inits = m
            .funcs
            .iter_mut()
            .filter(|f| f.attrs.init && f.attrs.reserve.is_some());
        inits.for_each(|f| f.attrs.noinline = true);
    }
    SURVEY.with(|x| *x.borrow_mut() = s);
}

/// A reserve fact as the survey compares them: `off`, `words`, its part in program memory.
type Fact = (u32, u32, Option<(u32, u32)>);

// TRLC-LINKS: REQ-TC-869
/// The survey of module `m`, read with its stack slots as values (a front end's
/// unoptimised code keeps the instance pointer in one).
pub fn survey_of(m: &Module) -> Survey {
    let mut m = m.clone();
    m.funcs.iter_mut().for_each(crate::opt::mem2reg);
    let m = &m;
    let facts: BTreeSet<Fact> = m
        .funcs
        .iter()
        .filter_map(|f| f.attrs.reserve)
        .map(|r| (r.off, r.words, r.pm.map(|p| (p.at, p.words))))
        .collect();
    let [(off, words, pm)] = facts.into_iter().collect::<Vec<_>>()[..] else {
        return Survey::default();
    };
    let reserve = (off, words);
    let with: BTreeMap<&str, u32> = m
        .funcs
        .iter()
        .filter_map(|f| Some((f.name.as_str(), f.attrs.reserve?.param)))
        .collect();
    let mut s = Survey {
        reserve: Some(reserve),
        pm: pm.filter(|(at, n)| *n > 0 && !(off..off + words).contains(at)),
        ..Survey::default()
    };
    for f in m.funcs.iter().filter(|f| f.attrs.reserve.is_some()) {
        let Some(w) = writes_of(f, &with) else {
            return Survey::default();
        };
        // The word that points to the part in program memory: no function with the fact
        // stores it or passes out its address, `init` functions included. The fact says so
        // (as it says that the program never writes the reserve's words); a store the
        // survey sees at that word contradicts it. A store at a word it cannot tell (an
        // array's element) is the fact's to rule out.
        let stores = writes_as(f, &with, false).unwrap_or_default();
        if s.pm
            .is_some_and(|(at, _)| stores.words.contains(&i64::from(at)))
        {
            s.pm = None;
        }
        match f.attrs.init {
            true => s.escaped.add(&w),
            false => {
                s.by_fn.insert(f.name.clone(), w);
            }
        }
    }
    s
}

// TRLC-LINKS: REQ-TC-869
/// The words function `f` changes of the object its reserve fact is about (a function
/// without `init` by its stores and the addresses it passes out, one with `init` by the
/// addresses alone, its stores being covered by its marks). Passing the object itself to
/// a module function that states the fact on that parameter (`with`) is no write: that
/// function is read on its own. Passing out the object's pointer itself is any word.
/// `None`: the fact is on a parameter that is no pointer.
fn writes_of(f: &Function, with: &BTreeMap<&str, u32>) -> Option<Writes> {
    writes_as(f, with, f.attrs.init)
}

// TRLC-LINKS: REQ-TC-869
/// [`writes_of`] with the stores of an `init` function left out (`init`) or counted.
fn writes_as(f: &Function, with: &BTreeMap<&str, u32>, init: bool) -> Option<Writes> {
    let r = f.attrs.reserve?;
    let p = *f.params().get(r.param as usize)?;
    if !matches!(f.ty(p), Type::Ptr(_)) {
        return None;
    }
    let scan = Scan {
        f,
        p,
        facts: AddrFacts::new(f),
        with,
        init,
    };
    let based = based_on(f, p);
    let mut w = Writes::default();
    let uses = f.blocks.iter().flat_map(|b| &b.insts).flat_map(|i| {
        let used = i.args.iter().enumerate().filter(|(_, a)| based.contains(a));
        used.map(move |(n, &a)| (i, n, a))
    });
    for (i, n, a) in uses {
        match scan.use_of(i, n, a) {
            Use::Read => {}
            Use::Word(at) => _ = w.words.insert(at),
            Use::Any => w.all = true,
        }
    }
    let returned = f.blocks.iter().filter_map(|b| match b.term {
        Term::Ret(Some(v)) => Some(v),
        _ => None,
    });
    w.all |= returned.into_iter().any(|v| based.contains(&v));
    Some(w)
}

/// What a use of a value based on the reserve's object does to its words.
enum Use {
    /// Nothing the survey counts (a load, an address computed, a comparison).
    Read,
    /// Writes or passes out the word at this offset.
    Word(i64),
    /// Writes or passes out a word it cannot tell.
    Any,
}

/// The uses of the object `p` of function `f` with the reserve fact: [`writes_as`].
struct Scan<'a> {
    f: &'a Function,
    p: Value,
    facts: AddrFacts,
    with: &'a BTreeMap<&'a str, u32>,
    init: bool,
}

impl Scan<'_> {
    /// The word of `p` that address `a` is, if known.
    // TRLC-LINKS: REQ-TC-869
    fn word(&self, a: Value) -> Option<i64> {
        match self.facts.key_of(a) {
            (Root::Val(v), at) if v == self.p => Some(at),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-869, REQ-TC-930
    /// The address `a` passed out: of one word, or of any (`p` itself).
    fn out(&self, a: Value) -> Use {
        match self.word(a).filter(|_| a != self.p) {
            Some(at) => Use::Word(at),
            None => Use::Any,
        }
    }

    // TRLC-LINKS: REQ-TC-869, REQ-TC-930
    /// Use `n` of instruction `i`, the value `a` based on `p`.
    fn use_of(&self, i: &Inst, n: usize, a: Value) -> Use {
        match (i.op, n) {
            (Opcode::Load | Opcode::PtrAdd, 0) | (Opcode::Cmp | Opcode::PtrDiff, _) => Use::Read,
            (Opcode::Store, 0) => self.store(a),
            (Opcode::Call, _) => self.call(i, n, a),
            // Pointer arithmetic: its uses are read as those of `based` values.
            _ if i
                .result
                .is_some_and(|v| matches!(self.f.ty(v), Type::Ptr(_))) =>
            {
                Use::Read
            }
            // Passed out: stored as a value, passed to a call, converted.
            _ => self.out(a),
        }
    }

    /// A store at address `a`: none in an `init` function that the survey leaves out.
    // TRLC-LINKS: REQ-TC-869
    fn store(&self, a: Value) -> Use {
        match self.init {
            true => Use::Read,
            false => self.word(a).map_or(Use::Any, Use::Word),
        }
    }

    /// `a` as argument `n` of call `i`: the object itself passed to a function with the
    /// fact as its own is no use the survey counts.
    // TRLC-LINKS: REQ-TC-869
    fn call(&self, i: &Inst, n: usize, a: Value) -> Use {
        match self.own(i, n) && a == self.p {
            true => Use::Read,
            false => self.out(a),
        }
    }

    /// Whether call `i` passes its argument `n` to a function with the fact, as the object
    /// of that function's reserve.
    // TRLC-LINKS: REQ-TC-869
    fn own(&self, i: &Inst, n: usize) -> bool {
        let Imm::Sym(c, _) = &i.imm else {
            return false;
        };
        self.with.get(c.as_str()).is_some_and(|k| *k as usize == n)
    }
}

// TRLC-LINKS: REQ-TC-869
/// The values of `f` based on pointer `p` (`p`, and pointer arithmetic on it).
fn based_on(f: &Function, p: Value) -> BTreeSet<Value> {
    let mut out = BTreeSet::from([p]);
    let mut grew = true;
    while grew {
        let derived = derive(f, &mut out);
        let passed = pass(f, &mut out);
        grew = derived || passed;
    }
    out
}

// TRLC-LINKS: REQ-TC-869
/// Adds to `out` the pointer results of `f`'s instructions over values in it; whether it
/// grew.
fn derive(f: &Function, out: &mut BTreeSet<Value>) -> bool {
    let mut grew = false;
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        let derived = matches!(i.ty, Some(Type::Ptr(_))) && i.args.iter().any(|a| out.contains(a));
        if let (true, Some(r)) = (derived, i.result) {
            grew |= out.insert(r);
        }
    }
    grew
}

// TRLC-LINKS: REQ-TC-869
/// Adds to `out` the block parameters of `f` that a branch passes a value in it to;
/// whether it grew.
fn pass(f: &Function, out: &mut BTreeSet<Value>) -> bool {
    let mut grew = false;
    for t in f.blocks.iter().flat_map(|b| b.term.targets()) {
        let params = &f.blocks[t.block.0 as usize].params;
        for (a, q) in t.args.iter().zip(params) {
            grew |= out.contains(a) && out.insert(*q);
        }
    }
    grew
}

// TRLC-LINKS: REQ-TC-869
/// The first free word of the reserve (its offset in the object) and the words left from
/// it, which a kernel's instance and its dirty word may take; `None` when the module has
/// no reserve, function `f` states none or none is left.
pub(super) fn room(f: &Function) -> Option<(u32, u32)> {
    let r = f.attrs.reserve?;
    SURVEY.with(|s| {
        let s = s.borrow();
        let (off, words) = s.reserve.filter(|x| *x == (r.off, r.words))?;
        let noalias = f.attrs.noalias.iter().find(|n| n.0 == r.param);
        let covered = noalias.is_some_and(|n| u64::from(n.1) >= u64::from(off) + u64::from(words));
        (covered && s.taken < words).then_some((off + s.taken, words - s.taken))
    })
}

// TRLC-LINKS: REQ-TC-869
/// Takes `words` words of the reserve (a kernel's instance and its dirty word); the offset
/// of the first one in the object.
pub(super) fn take(words: u32) -> Option<u32> {
    SURVEY.with(|s| {
        let mut s = s.borrow_mut();
        let (off, all) = s.reserve?;
        let at = s.taken;
        (at + words <= all).then(|| {
            s.taken += words;
            off + at
        })
    })
}

// TRLC-LINKS: REQ-TC-930
/// The first free word of the reserve's part in program memory (its offset in that part)
/// and the words left from it, which the program-memory part of a kernel's instance may
/// take, with the word of the object that points to the part; `None` when there is no
/// such part a kernel may use, or none of it is left (or no room in the reserve itself).
pub(super) fn pm_room(f: &Function) -> Option<PmRoom> {
    room(f)?;
    let r = f.attrs.reserve?;
    SURVEY.with(|s| {
        let s = s.borrow();
        let (at, words) =
            s.pm.filter(|p| r.pm.is_some_and(|q| (q.at, q.words) == *p))?;
        let noalias = f.attrs.noalias.iter().find(|n| n.0 == r.param);
        let covered = noalias.is_some_and(|n| n.1 > at);
        (covered && s.taken_pm < words).then_some(PmRoom {
            at,
            base: s.taken_pm,
            words: words - s.taken_pm,
        })
    })
}

/// Room in the reserve's part in program memory ([`pm_room`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PmRoom {
    /// The word of the program's instance that holds the part's address.
    pub at: u32,
    /// The first free word of the part, and the words left from it.
    pub base: u32,
    pub words: u32,
}

// TRLC-LINKS: REQ-TC-930
/// Takes `words` words of the reserve's part in program memory; the offset of the first
/// one in that part.
pub(super) fn take_pm(words: u32) -> Option<u32> {
    SURVEY.with(|s| {
        let mut s = s.borrow_mut();
        let (_, all) = s.pm?;
        let at = s.taken_pm;
        (at + words <= all).then(|| {
            s.taken_pm += words;
            at
        })
    })
}

/// The loop of a bound kernel as residency reads it.
pub(super) struct Loop<'a> {
    pub f: &'a Function,
    pub lf: &'a Lifted,
    pub plan: &'a Plan,
    pub inst: Value,
    pub facts: AddrFacts,
}

impl Loop<'_> {
    // TRLC-LINKS: REQ-TC-869
    /// The words other code than the `init` functions and the loop may change: those of
    /// the other functions, those passed out, those this function stores outside the loop
    /// (the shadows the binding stores after the call among them).
    pub(super) fn foreign(&self) -> Writes {
        let mut w = SURVEY.with(|s| {
            let s = s.borrow();
            let mut w = s.escaped.clone();
            let others = s.by_fn.iter().filter(|(n, _)| **n != self.f.name);
            others.for_each(|(_, x)| w.add(x));
            w
        });
        let based = based_on(self.f, self.inst);
        let outside = (0..self.f.blocks.len()).filter(|b| !self.lf.l.body.contains(b));
        for i in outside.flat_map(|b| &self.f.blocks[b].insts) {
            match i.op {
                Opcode::Store if based.contains(&i.args[0]) => w.note(self.word(i.args[0])),
                Opcode::Call | Opcode::CallInd => w.all |= i.args.iter().any(|a| based.contains(a)),
                _ => {}
            }
        }
        w.words.extend(self.plan.shadows.iter().map(|(s, _)| s.1));
        w
    }

    // TRLC-LINKS: REQ-TC-869
    /// The instance word address `a` is of; `None` when it is not a known word.
    fn word(&self, a: Value) -> Option<i64> {
        match self.facts.key_of(a) {
            (Root::Val(v), at) if v == self.inst => Some(at),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-869
    /// Whether a table word holding `r` stays right from call to call: a constant, or a
    /// value of instance words that no code changes but the `init` functions and the loop
    /// (words read before the loop: not even the loop). `foreign`: [`Loop::foreign`];
    /// `below`: the first word of the reserve.
    pub(super) fn resident(
        &self,
        r: Option<&super::kdesc::Ref>,
        (foreign, below): (&Writes, i64),
    ) -> bool {
        use super::kdesc::Ref;
        let mut src = Sources::default();
        let ok = match r {
            None | Some(Ref::Bits(_) | Ref::Int(_)) => true,
            Some(Ref::Word(w)) => {
                src.loop_words.insert(*w);
                true
            }
            Some(Ref::Value(v)) => self.leaf(*v, &mut src),
            Some(Ref::Coef(ix)) => self.coef(*ix, &mut src, &mut BTreeSet::new()),
        };
        let fine = |w: &i64| (0..below).contains(w) && !foreign.has(*w);
        let unstored = |w: &i64| !self.lf.next.contains_key(&(Root::Val(self.inst), *w));
        ok && src.loop_words.iter().all(fine) && src.before.iter().all(|w| fine(w) && unstored(w))
    }

    // TRLC-LINKS: REQ-TC-869
    /// The sources of coefficient word `ix`; false if one is not an instance word.
    fn coef(&self, ix: u32, src: &mut Sources, seen: &mut BTreeSet<u32>) -> bool {
        if !seen.insert(ix) {
            return true;
        }
        let Some((c, _)) = self.plan.coefs().nth(ix as usize) else {
            return false;
        };
        let mut nodes = Nodes {
            dag: &self.plan.dag,
            seen: BTreeSet::new(),
        };
        table::coef_value(&mut nodes, c);
        nodes.seen.into_iter().all(|n| match self.plan.dag.node(n) {
            Node::Prev(k) if k.0 == Root::Val(self.inst) => {
                src.loop_words.insert(k.1);
                true
            }
            Node::Prev(_) => false,
            Node::Leaf(v) => self.leaf(*v, src),
            Node::Word(j) => self.coef(*j, src, seen),
            Node::Op(..) => true,
        })
    }

    // TRLC-LINKS: REQ-TC-869
    /// The sources of value `v` from outside the loop: true if it is computed from
    /// constants, the instance pointer and instance words (`src.before`) alone.
    fn leaf(&self, v: Value, src: &mut Sources) -> bool {
        if v == self.inst {
            return true;
        }
        let def = self.f.blocks.iter().enumerate().find_map(|(b, blk)| {
            let i = blk.insts.iter().find(|i| i.result == Some(v))?;
            (!self.lf.l.body.contains(&b)).then_some(i)
        });
        let Some(i) = def else {
            return false;
        };
        match i.op {
            Opcode::Const => true,
            Opcode::Load => self.read_before(i.args[0], src),
            _ if opaque(i) => false,
            _ => i.args.iter().all(|a| self.leaf(*a, src)),
        }
    }

    // TRLC-LINKS: REQ-TC-869
    /// Whether address `a` is of an instance word, which a load before the loop reads
    /// (added to `src.before`).
    fn read_before(&self, a: Value, src: &mut Sources) -> bool {
        let Some(at) = self.word(a) else {
            return false;
        };
        src.before.insert(at);
        true
    }
}

// TRLC-LINKS: REQ-TC-869
/// Whether instruction `i` (neither a constant nor a load) gives a value [`Loop::leaf`]
/// does not follow: a stack slot, a call, or one with side effects or without a result.
fn opaque(i: &Inst) -> bool {
    let call_or_slot = matches!(i.op, Opcode::Stack | Opcode::Call | Opcode::CallInd);
    call_or_slot || i.op.has_side_effects() || i.result.is_none()
}

/// The instance words a table word is computed from: words as the loop finds them, and
/// words read before the loop.
#[derive(Default)]
struct Sources {
    loop_words: BTreeSet<i64>,
    before: BTreeSet<i64>,
}

/// The nodes a computation over the equations reads (a [`Sink`] that builds nothing).
struct Nodes<'a> {
    dag: &'a Dag,
    seen: BTreeSet<Id>,
}

impl Sink for Nodes<'_> {
    type V = ();

    // TRLC-LINKS: REQ-TC-869
    fn push(&mut self, _: (Opcode, Type), _: Imm, _: Vec<()>) {}

    // TRLC-LINKS: REQ-TC-869
    fn node(&mut self, n: Id) {
        if self.seen.insert(n) {
            for k in self.dag.kids(n).to_vec() {
                self.node(k);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-869
    fn node_ty(&self, n: Id) -> Type {
        self.dag.ty(n)
    }
}

// TRLC-LINKS: REQ-TC-869
/// Marks the kernels whose dirty words are `dirty` (offsets in the object) dirty at every
/// return of every `init` function of `m` with the module's reserve fact: the next call
/// stores their resident table words.
pub fn mark_inits(m: &mut Module, dirty: &[u32]) {
    if dirty.is_empty() {
        return;
    }
    for f in m.funcs.iter_mut().filter(|f| f.attrs.init) {
        let Some(r) = f.attrs.reserve else {
            continue;
        };
        if let Some(p) = f.params().get(r.param as usize).copied() {
            mark_returns(f, p, dirty);
        }
    }
}

// TRLC-LINKS: REQ-TC-869
/// Stores zero to the dirty words `dirty` (offsets in object `p`) at every return of `f`.
fn mark_returns(f: &mut Function, p: Value, dirty: &[u32]) {
    for b in 0..f.blocks.len() {
        if !matches!(f.blocks[b].term, Term::Ret(_)) {
            continue;
        }
        for d in dirty {
            let insts = zero_store(f, p, *d);
            f.blocks[b].insts.extend(insts);
        }
    }
}

// TRLC-LINKS: REQ-TC-869
/// The instructions of `f` that store zero to word `d` of object `p`.
fn zero_store(f: &mut Function, p: Value, d: u32) -> [Inst; 4] {
    let one = f.new_value(Type::I32);
    let off = f.new_value(Type::I32);
    let a = f.new_value(f.ty(p));
    [
        konst(one, 0),
        konst(off, i64::from(d)),
        Inst {
            result: Some(a),
            ty: Some(f.ty(p)),
            op: Opcode::PtrAdd,
            flags: Flags::default(),
            imm: Imm::None,
            args: vec![p, off],
        },
        Inst {
            result: None,
            ty: None,
            op: Opcode::Store,
            flags: Flags::default(),
            imm: Imm::None,
            args: vec![a, one],
        },
    ]
}

// TRLC-LINKS: REQ-TC-869
/// The integer constant `n` as value `r`.
fn konst(r: Value, n: i64) -> Inst {
    Inst {
        result: Some(r),
        ty: Some(Type::I32),
        op: Opcode::Const,
        flags: Flags::default(),
        imm: Imm::Int(n),
        args: Vec::new(),
    }
}

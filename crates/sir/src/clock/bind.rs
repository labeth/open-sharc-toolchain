// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Binding a clocked loop to a kernel (docs/design/clocking.md section 4.7, REQ-TC-833).
//!
//! The hot path of the loop becomes a call of a synthesised kernel, the exact iteration a
//! function of its own that the kernel's exit guard calls:
//!
//! ```text
//!   pre:    ok = the loop runs for at least the kernel's fewest iterations and no written
//!           stream overlaps another one
//!           cbr ok -> bound | header(start)        (the loop itself stays: the fallback)
//!   bound:  k = the kernel's instance: a block of this call's frame, its state words zero
//!           every table word of the kernel in k (constants, coefficient words, instance words)
//!           call kernel(k, instance, stream pointers.., count, outside values..)
//!           each shadow word = its home word
//!           br header(bound)                       (the loop's own exit follows)
//!
//!   exact(instance, stream pointers.., k, env):    (C ABI; called through a shim)
//!           one iteration of the original body at these pointers
//!           the table words (in k) the iteration may have changed, again
//! ```
//!
//! The kernel keeps nothing of its own from call to call (its state is the loop's
//! instance, which it reaches through a pointer), so its instance (docs/design/ksyn.md
//! 5.6) is memory of the call: no kernel of a clocked loop has static storage
//! (REQ-TC-861).
//!
//! The outside values the exact iteration needs are arguments of the kernel's call behind
//! its count: words of the caller's frame, one set per call (nothing of a call is in static
//! storage here: REQ-TC-837). The kernel does not read them; the routine hands their
//! address (`env`) to the exact iteration.
//!
//! The split of an iteration into a part computed ahead (A) and the rest (C,
//! [`super::split`]) is the general form; without lane pairs across iterations A is empty
//! and C is the exact iteration.

use super::emit::Builder;
use super::expr::{Id, Key, Node};
use super::kdesc::{KernelDesc, Place, Pointer, Ref, Touched};
use super::lift::Lifted;
use super::plan::Plan;
use super::table;
use crate::ir::*;
use crate::opt::{AddrFacts, Root};
use std::collections::{BTreeMap, BTreeSet};

/// One word of a kernel's table: where it is and what it holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableWord {
    /// The word's offset in its part of the kernel's instance: the DM part, or with `pm`
    /// the part in program memory ([`Bound::pm_words`]).
    pub word: u32,
    pub pm: bool,
    /// `None`: the word is zero.
    pub value: Option<Ref>,
    /// The word holds integer bits.
    pub int: bool,
}

/// What a kernel maker is asked for.
#[derive(Clone, Debug)]
pub struct Request<'a> {
    pub desc: &'a KernelDesc,
    /// The symbol of the routine the kernel's guard calls (the maker defines it).
    pub routine: &'a str,
    /// The function the routine has to call with the C ABI: the kernel's pointers, in
    /// their order, as they are for the fired iteration.
    pub exact: &'a str,
    /// The symbol of the function whose loop it is (its plain loop is the one a driver
    /// compares the kernel with, sharc-cc `clockgain`).
    pub func: &'a str,
    /// Instructions of one iteration of the loop as it is (an early estimate of today's
    /// cost: every path, before the backend).
    pub today: usize,
    /// The stack argument word of the kernel's call (docs/abi.md: word `k` is at
    /// `I6 + 1 + k` in the kernel) where the outside values of the exact iteration start;
    /// the routine passes that address as the last argument of `exact`. `None`: the exact
    /// iteration takes no such argument.
    pub env: Option<u32>,
    /// Where in the program's instance the kernel's instance would start and the words
    /// it and its dirty word may take (a front end's reserve, docs/design/clocking.md
    /// 4.16); `None`: the kernel's instance is a block of the call.
    pub reserve: Option<(u32, u32)>,
    /// The words of the reserve's part in program memory the kernel's instance may have a
    /// part in (docs/design/clocking.md 4.18); `None`: its instance is data memory alone.
    pub reserve_pm: Option<u32>,
    /// Whether the fast-fire mechanism (`SIR_CLOCK_FAST_FIRE=1`) is enabled for this loop.
    pub fast_fire: bool,
    /// The symbol of the loop's other kernel, for the kernel of its quiet plan (the second
    /// kernel of a loop, clocking.md 4.33): a driver weighs the two together.
    pub pairs_with: Option<String>,
}

/// A kernel for a [`Request`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bound {
    /// The kernel function's symbol: its instance, the pointers in the description's
    /// order, then the count.
    pub kernel: String,
    /// The words of the kernel's instance (DM part) and the table words among them (of
    /// either part). Every other word is state the kernel wants zero before its first
    /// call; with a part in program memory, word 0 of the DM part holds its address.
    pub inst_words: u32,
    pub tables: Vec<TableWord>,
    /// The words of its part in program memory: 0 without one, else only for an instance
    /// in the reserve ([`Request::reserve_pm`]).
    pub pm_words: u32,
    /// The fewest iterations the kernel may be called for.
    pub min_count: u32,
    /// The kernel's instance is in the reserve of the program's instance
    /// ([`Request::reserve`]): the routine passes no pointer to it, the exact iteration
    /// finds it at its place.
    pub resident: bool,
    /// The word of the kernel's instance of each object of the description's record
    /// ([`KernelDesc::record`], lane x; lane y's follows it): in its DM part, or with `pm`
    /// in its part in program memory.
    pub record: Vec<(u32, bool)>,
    /// All record objects placed by the engine, by object name without `REC.` (e.g. `"w198"`,
    /// `"m0"`): word offset in the kernel's instance and whether in its part in program memory.
    pub rec_places: BTreeMap<String, (u32, bool)>,
    /// The word of the kernel's instance (DM part) holding the elapsed hot-iteration count
    /// passed to the exact iteration (`None` when the description does not track elapsed).
    pub elapsed_word: Option<u32>,
    /// The word of the kernel's instance (DM part) holding the samples it left undone when
    /// it left on its `leave` word (0 otherwise; `None`: no `leave`, REQ-TC-1103).
    pub left_word: Option<u32>,
    /// File-scope assembly: the kernel, its blocks and the guard's routine.
    pub asm: String,
    /// The kernel's initiation interval: cycles an iteration in its steady state.
    pub ii: u32,
    /// The callee-saved data registers the guard's exact iteration may use without saving
    /// them ([`crate::FuncAttrs::fire_scratch`], REQ-TC-1150).
    pub scratch: u16,
}

/// What binding adds to the module of the function.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Added {
    pub funcs: Vec<Function>,
    pub globals: Vec<Global>,
    pub externs: Vec<Extern>,
    pub asm: Vec<String>,
    /// The dirty words of the kernels whose instance is in the program's instance (offsets
    /// in it): every `init` function marks them ([`super::resident::mark_inits`]).
    pub dirty: Vec<u32>,
    /// The words those kernels keep for the program between calls: every `init` function
    /// takes them back first (clocking.md 4.31).
    pub back: Vec<super::resident::TakeBack>,
    /// The blocks of the bound function that refill a kernel's resident words (its dirty
    /// word was zero): a second kernel of the loop marks itself there (clocking.md 4.37).
    pub fills: Vec<Block>,
}

impl Added {
    // TRLC-LINKS: REQ-TC-833
    /// Appends `other`.
    pub fn extend(&mut self, other: Added) {
        self.funcs.extend(other.funcs);
        self.globals.extend(other.globals);
        self.externs.extend(other.externs);
        self.asm.extend(other.asm);
        self.dirty.extend(other.dirty);
        self.back.extend(other.back);
        self.fills.extend(other.fills);
    }

    // TRLC-LINKS: REQ-TC-833
    /// Moves everything into module `m`; the index of the first function added.
    pub fn into_module(self, m: &mut Module) -> usize {
        let first = m.funcs.len();
        m.funcs.extend(self.funcs);
        m.globals.extend(self.globals);
        for e in self.externs {
            if !m.externs.contains(&e) {
                m.externs.push(e);
            }
        }
        m.asm.extend(self.asm);
        super::resident::mark_inits(m, &self.dirty, &self.back);
        first
    }
}

/// A kernel maker: the kernel of a description, or why there is none.
pub type Maker<'m> = dyn FnMut(&Request) -> Result<Bound, String> + 'm;

pub(super) type R<T> = Result<T, String>;

/// The argument words the C ABI passes in registers (docs/abi.md); later ones are words of
/// the caller's frame.
const ARG_REGS: usize = 3;

/// The loop as binding reads it.
pub(super) struct Cx<'a> {
    pub(super) lf: &'a Lifted,
    pub(super) plan: &'a Plan,
    /// The instance pointer (the root of every word).
    pub(super) inst: Value,
    pub(super) count: Count,
    /// Stream base pointers in the kernel's order, and whether the kernel writes them.
    pub(super) streams: Vec<(Value, bool)>,
    /// Where the kernel's instance is in the program's instance, if it is there
    /// ([`Bound::resident`]); its dirty word follows it.
    pub(super) place: Option<u32>,
    /// The kernel reads the program's instance (it has no record).
    reads_inst: bool,
    /// The record's words: the instance word and its word in the kernel's instance
    /// ([`Bound::record`]), with whether that is in its part in program memory.
    record: Vec<(i64, u32, bool)>,
    /// The kernel's instance has a part in program memory: the word of the program's
    /// instance that points to the reserve's part there, and the part's place in it.
    pub(super) pm: Option<(u32, u32)>,
    /// The DM word of the kernel's instance holding `elapsed` (`None` when not tracked;
    /// placeholder `Some(0)` during pre-synthesis probe).
    pub(super) elapsed_word: Option<u32>,
    /// Skew-pair metadata when the kernel runs leading units one iteration ahead.
    skew: Option<&'a super::kdesc::SkewDesc>,
    /// All record objects placed by the engine, by object name without `REC.`.
    rec_places: BTreeMap<String, (u32, bool)>,
    /// How the fire and the bound block are built.
    pub(super) fire: FireOpts,
    /// Offset (relative to `k`, in DM words) of the wrapping epoch word `E`, followed by
    /// per-horizon deadline words `T_0..T_{m-1}` (`None` when incremental budget is inactive).
    pub(super) horizon_base: Option<u32>,
    /// What the kernel keeps for the program between calls (clocking.md 4.31).
    keep: Keep,
}

/// What a resident kernel keeps for the program between calls ([`plan_take_back`],
/// clocking.md 4.31).
#[derive(Clone, Debug, Default)]
struct Keep {
    /// The record's words live in the kernel's instance from call to call
    /// (`SIR_CLOCK_HOME`).
    home: bool,
    /// The shadows are not stored after every call (`SIR_CLOCK_LAZY_SHADOWS`).
    lazy_shadows: bool,
    /// The record's words stay in the kernel's instance from call to call and are written
    /// through: copied in where the kernel refills, copied back (those the loop stores)
    /// after every call, so the program's words are always current
    /// (`SIR_CLOCK_WRITE_THROUGH`, clocking.md 4.40).
    through: bool,
    /// What the fallback loop and the `init` functions take back first: with `home` the
    /// record's words, with `lazy_shadows` the shadows.
    back: super::resident::TakeBack,
    /// The lane y words of the record's single-word objects, which nothing reads.
    spare: BTreeSet<(u32, bool)>,
}

/// How the loop counts: `for (ind = start; ind < bound; ind++)`.
#[derive(Clone, Copy)]
pub(super) struct Count {
    pub(super) ind: Value,
    /// The first value: a constant that is not negative, or the parameter of a resume
    /// block (`from` -1, clocking.md 4.36).
    start: Value,
    from: i64,
    bound: Value,
}

/// The definitions of a function's values, and the blocks of one loop of it.
pub(super) struct Scope<'a> {
    pub(super) f: &'a Function,
    pub(super) body: &'a BTreeSet<usize>,
    pub(super) defs: BTreeMap<Value, (usize, usize)>,
}

impl Scope<'_> {
    // TRLC-LINKS: REQ-TC-833
    /// The instruction that defines `v`.
    pub(super) fn def(&self, v: Value) -> Option<&Inst> {
        self.defs.get(&v).map(|(b, k)| &self.f.blocks[*b].insts[*k])
    }

    // TRLC-LINKS: REQ-TC-833
    /// Whether `v` is defined in the loop (an instruction or a block parameter).
    fn inside(&self, v: Value) -> bool {
        let by_inst = self
            .defs
            .get(&v)
            .is_some_and(|(b, _)| self.body.contains(b));
        let param = |b: &usize| self.f.blocks[*b].params.contains(&v);
        by_inst || self.body.iter().any(param)
    }

    // TRLC-LINKS: REQ-TC-833
    /// The bound of the header's test `ind < bound` (signed, the bound from outside the
    /// loop, the loop entered on the true edge).
    fn bound(&self, header: usize, ind: Value) -> R<Value> {
        let Term::CondBr(c, t, _) = &self.f.blocks[header].term else {
            return Err("the header does not test".into());
        };
        if !self.body.contains(&(t.block.0 as usize)) {
            return Err("the loop is entered on the false edge".into());
        }
        let lt = |i: &&Inst| i.op == Opcode::Cmp && i.imm == Imm::Cond(Cond::Lt);
        let int = self.f.ty(ind) == Type::I32;
        match self.def(*c).filter(lt).map(|i| &i.args[..]) {
            Some([a, n]) if *a == ind && int && !self.inside(*n) => Ok(*n),
            _ => Err("the header's test is not induction < bound".into()),
        }
    }

    // TRLC-LINKS: REQ-TC-833
    /// How the loop with header `header` and preheader `pre` counts.
    fn count(&self, header: usize, pre: usize) -> R<Count> {
        let [ind] = self.f.blocks[header].params[..] else {
            return Err("the loop carries more than its induction value".into());
        };
        let bound = self.bound(header, ind)?;
        let Term::Br(enter) = &self.f.blocks[pre].term else {
            return Err("the preheader does not end in a branch".into());
        };
        let start = enter.args[0];
        if self.f.blocks[pre].params.contains(&start) {
            // The resume block of a loop with two kernels (clocking.md 4.36): any start.
            return Ok(Count {
                ind,
                start,
                from: -1,
                bound,
            });
        }
        let konst = self.def(start).filter(|i| i.op == Opcode::Const);
        match konst.map(|i| &i.imm) {
            Some(Imm::Int(n)) if *n >= 0 => Ok(Count {
                ind,
                start,
                from: *n,
                bound,
            }),
            _ => Err("the induction does not start at a constant".into()),
        }
    }
}

// TRLC-LINKS: REQ-TC-833
/// The instruction that defines each value of `f`, by block.
pub(super) fn defs(f: &Function) -> BTreeMap<Value, (usize, usize)> {
    let blocks = f.blocks.iter().enumerate();
    let all = blocks.flat_map(|(b, blk)| {
        let insts = blk.insts.iter().enumerate();
        insts.filter_map(move |(k, i)| Some((i.result?, (b, k))))
    });
    all.collect()
}

/// An operation and the type of its result.
pub(super) type Head = (Opcode, Type);

// TRLC-LINKS: REQ-TC-833
/// Appends an instruction with a result to block `b` of `f`.
pub(super) fn push(
    (f, b): (&mut Function, usize),
    (op, ty): Head,
    (imm, args): (Imm, Vec<Value>),
) -> Value {
    let r = f.new_value(ty);
    f.blocks[b].insts.push(Inst {
        result: Some(r),
        ty: Some(ty),
        op,
        flags: Flags::default(),
        imm,
        args,
    });
    r
}

// TRLC-LINKS: REQ-TC-833
/// The instruction `op` with result `r` of type `ty`.
pub(super) fn inst((r, ty): (Value, Type), op: Opcode, (imm, args): (Imm, Vec<Value>)) -> Inst {
    Inst {
        result: Some(r),
        ty: Some(ty),
        op,
        flags: Flags::default(),
        imm,
        args,
    }
}

// TRLC-LINKS: REQ-TC-833
/// The instance pointer: the parameter of `f` every word of `lf` is a word of.
fn instance(f: &Function, lf: &Lifted) -> R<Value> {
    let roots: BTreeSet<&Root> = lf.word_ty.keys().map(|k| &k.0).collect();
    match roots.into_iter().collect::<Vec<_>>()[..] {
        [Root::Val(v)] if f.params().contains(v) => Ok(*v),
        _ => Err("the words are not those of one instance parameter".into()),
    }
}

/// How the fire and the bound block of a binding are built.
#[derive(Clone, Debug, Default)]
pub(super) struct FireOpts {
    /// Whether sliced fast-fire (`SIR_CLOCK_SLICE=1`, with `fast_fire`) is enabled.
    pub(super) slice: bool,
    /// Whether a call guard's rest is built from the equations (`SIR_CLOCK_REST=1`, with
    /// `fast_fire`; clocking.md 4.28).
    pub(super) rest_eq: bool,
    /// With `rest_eq`: the rest from the equations whatever its length (the probe of
    /// [`rest_of`]); else the shorter of it and the copy of the blocks.
    pub(super) rest_only: bool,
    /// Words other code may change that resident table words read (clocking.md 4.28,
    /// `SIR_CLOCK_WATCH`): each with the word of the program's instance that keeps its
    /// value at the last refill.
    pub(super) watch: Vec<(i64, u32)>,
}

impl<'a> Cx<'a> {
    // TRLC-LINKS: REQ-TC-833, REQ-TC-942
    /// The loop of `lf` in `f` as binding needs it, or why it does not bind.
    fn new(f: &Function, (lf, plan): (&'a Lifted, &'a Plan), d: &'a KernelDesc) -> R<Cx<'a>> {
        let l = &lf.l;
        let scope = Scope {
            f,
            body: &l.body,
            defs: defs(f),
        };
        let inst = instance(f, lf)?;
        let count = scope.count(l.header, l.pre)?;
        let streams = d.pointers.iter().filter_map(|p| match p {
            Pointer::Stream { base, written } => Some((*base, *written)),
            Pointer::Instance => None,
        });
        let streams: Vec<(Value, bool)> = streams.collect();
        let refs = d.table.iter().flat_map(|t| [&t.1, &t.2]);
        let outer = |r: &Ref| !matches!(r, Ref::Value(v) if scope.inside(*v));
        let apart = |s: &(Value, bool)| !scope.inside(s.0) && s.0 != inst;
        if !streams.iter().all(apart) || !refs.into_iter().all(outer) {
            return Err("a kernel operand is defined in the loop".into());
        }
        Ok(Cx {
            lf,
            plan,
            inst,
            count,
            streams,
            place: None,
            reads_inst: d.pointers.contains(&Pointer::Instance),
            record: Vec::new(),
            pm: None,
            elapsed_word: plan.has_lazy().then_some(0),
            skew: d.skew.as_ref(),
            rec_places: BTreeMap::new(),
            fire: FireOpts::default(),
            horizon_base: None,
            keep: Keep::default(),
        })
    }

    // TRLC-LINKS: REQ-TC-833
    /// Whether `v` is a stream base pointer.
    pub(super) fn base(&self, v: Value) -> bool {
        self.streams.iter().any(|s| s.0 == v)
    }

    // TRLC-LINKS: REQ-TC-833
    /// Whether `v` is the induction value or a stream base pointer: values the exact
    /// iteration may only read as `base + induction`.
    pub(super) fn special(&self, v: Value) -> bool {
        v == self.count.ind || self.base(v)
    }

    // TRLC-LINKS: REQ-TC-1030
    /// The type of instance word `w`, if the loop reads or writes it.
    fn word_type(&self, w: i64) -> Option<Type> {
        self.lf.word_ty.get(&(Root::Val(self.inst), w)).copied()
    }

    // TRLC-LINKS: REQ-TC-1171
    /// Whether the loop's body stores instance word `w`: a record word it never stores
    /// holds in the kernel's instance what was copied in (the kernel and the exact
    /// iteration store only what the loop stores).
    fn stored(&self, w: i64) -> bool {
        self.lf.next.contains_key(&(Root::Val(self.inst), w))
    }

    // TRLC-LINKS: REQ-TC-1171, REQ-TC-1172
    /// Whether instance word `w` is a record word that a kernel writing its record through
    /// copies back after every call ([`copy_back_stored`]).
    fn copied_back(&self, w: i64) -> bool {
        self.record.iter().any(|r| r.0 == w) && self.stored(w)
    }

    // TRLC-LINKS: REQ-TC-833
    /// The instance word at offset `k` as it is in memory.
    fn word(&self, b: &mut Builder, k: i64) -> R<Value> {
        let key: Key = (Root::Val(self.inst), k);
        let ty = self
            .lf
            .word_ty
            .get(&key)
            .ok_or("an unknown instance word")?;
        let a = b.address(&key);
        Ok(b.push((Opcode::Load, *ty), Imm::None, vec![a]))
    }

    // TRLC-LINKS: REQ-TC-833
    /// Coefficient word `ix` for the mode words as they are in memory (once per `coefs`).
    fn coef(&self, b: &mut Builder, ix: u32, coefs: &mut BTreeMap<u32, Value>) -> R<Value> {
        if let Some(v) = coefs.get(&ix) {
            return Ok(*v);
        }
        let mut words = self.plan.coefs();
        let (c, _) = words
            .nth(ix as usize)
            .ok_or("an unknown coefficient word")?;
        let v = table::coef_value(b, c);
        coefs.insert(ix, v);
        Ok(v)
    }

    // TRLC-LINKS: REQ-TC-833
    /// What table word `t` holds, as a value.
    fn held(&self, b: &mut Builder, t: &TableWord, coefs: &mut BTreeMap<u32, Value>) -> R<Value> {
        let ty = if t.int { Type::I32 } else { Type::F32 };
        let konst = |b: &mut Builder, n: i64| b.push((Opcode::Const, ty), Imm::Int(n), vec![]);
        Ok(match &t.value {
            None => konst(b, 0),
            Some(Ref::Bits(x)) => konst(b, i64::from(*x)),
            Some(Ref::Int(n)) => konst(b, *n),
            Some(Ref::Value(v)) => *v,
            Some(Ref::Word(k)) => self.word(b, *k)?,
            Some(Ref::Coef(ix)) => self.coef(b, *ix, coefs)?,
        })
    }

    // TRLC-LINKS: REQ-TC-833, REQ-TC-869
    /// Whether the exact iteration may change table word `t`: a coefficient word, or an
    /// instance word the loop's body stores (a word it never stores keeps its value).
    pub(super) fn moves(&self, t: &TableWord) -> bool {
        match t.value {
            Some(Ref::Coef(_)) => true,
            Some(Ref::Word(w)) => self.lf.next.contains_key(&(Root::Val(self.inst), w)),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-833, REQ-TC-869, REQ-TC-930
    /// The stores of the table words (`all`), or of those the exact iteration may change
    /// ([`Cx::moves`]), in the kernel's instance at `k` (its part in program memory at
    /// `k.1`). Every value first, then the stores: no load of the loop's instance follows
    /// a store to the kernel's (the two are not known to be apart where the stores are
    /// read).
    fn fill(&self, b: &mut Builder, (k, tables): (Kernel, &[TableWord]), all: bool) -> R<()> {
        let mut coefs: BTreeMap<u32, Value> = BTreeMap::new();
        let moves = |t: &&TableWord| self.moves(t);
        let tables: Vec<&TableWord> = tables.iter().filter(|t| all || moves(t)).collect();
        let held = tables.iter().map(|t| self.held(b, t, &mut coefs));
        let held: Vec<Value> = held.collect::<R<_>>()?;
        for (t, v) in tables.iter().zip(held) {
            let a = part_word(b, k, (t.word, t.pm))?;
            b.store(a, v);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-930
    /// The kernel's instance at `k` (DM part) with its part in program memory, if it has
    /// one: the reserve's part as word `at` of the program's instance points to it, plus
    /// the kernel's place there.
    fn kernel(&self, b: &mut Builder, k: Value) -> Kernel {
        let pm = self.pm.map(|(at, base)| {
            let a = word_at(b, self.inst, at);
            let part = b.push((Opcode::Load, Type::Ptr(Space::Pm)), Imm::None, vec![a]);
            (part, base)
        });
        (k, pm)
    }
}

/// The kernel's instance: its DM part, and the reserve's part in program memory with the
/// place of the kernel's part in it.
pub(super) type Kernel = (Value, Option<(Value, u32)>);

// TRLC-LINKS: REQ-TC-930
/// The address of word `w` of the kernel's instance `k`, in its part in program memory
/// when `pm`.
fn part_word(b: &mut Builder, k: Kernel, (w, pm): (u32, bool)) -> R<Value> {
    match (pm, k.1) {
        (false, _) => Ok(word_at(b, k.0, w)),
        (true, Some((p, base))) => {
            let off = i64::from(base) + i64::from(w);
            let off = b.push((Opcode::Const, Type::I32), Imm::Int(off), vec![]);
            let ty = Type::Ptr(Space::Pm);
            Ok(b.push((Opcode::PtrAdd, ty), Imm::None, vec![p, off]))
        }
        (true, None) => Err("a word of a part in program memory the instance has not".into()),
    }
}

// TRLC-LINKS: REQ-TC-861
/// The address of word `w` of the kernel's instance at `k`.
fn word_at(b: &mut Builder, k: Value, w: u32) -> Value {
    let off = b.push((Opcode::Const, Type::I32), Imm::Int(i64::from(w)), vec![]);
    b.push(
        (Opcode::PtrAdd, Type::Ptr(Space::Dm)),
        Imm::None,
        vec![k, off],
    )
}

/// The exact iteration under construction: a copy of the function whose loop blocks stay.
pub(super) struct Exact<'a> {
    pub(super) cx: &'a Cx<'a>,
    /// The function the loop is in (definitions outside the loop are read from it).
    pub(super) scope: Scope<'a>,
    pub(super) c: Function,
    /// The pointer to the outside values handed over (a parameter).
    pub(super) env: Value,
    /// The pointer to the kernel's instance (a parameter), and to its part in program
    /// memory (loaded where the table words are stored again).
    pub(super) kernel: Value,
    pub(super) kernel_pm: Option<Value>,
    /// Outside values handed over, by word.
    pub(super) handed: Vec<Value>,
    pub(super) done: BTreeSet<Value>,
    pub(super) entry: Vec<Inst>,
    /// The rest of an iteration after the hot one ([`Form::Rest`]): where its values come
    /// from, and the frame of the words kept as the iteration found them.
    pub(super) subs: BTreeMap<Value, Sub>,
    pub(super) frame: Frame,
}

/// What the hot iteration left in memory, for the rest of the exact iteration.
struct Left<'a> {
    lf: &'a Lifted,
    plan: &'a Plan,
    facts: AddrFacts,
    /// The instance word the hot iteration stored each value in, by node.
    stored: BTreeMap<Id, i64>,
    outs: BTreeSet<(Id, Id)>,
}

impl<'a> Left<'a> {
    // TRLC-LINKS: REQ-TC-839
    fn new(f: &Function, (lf, plan): (&'a Lifted, &'a Plan)) -> Left<'a> {
        Left {
            lf,
            plan,
            facts: AddrFacts::new(f),
            stored: plan.stores.iter().map(|(k, v)| (*v, k.1)).collect(),
            outs: plan.outs.iter().copied().collect(),
        }
    }

    // TRLC-LINKS: REQ-TC-839
    /// The instance word address `a` is, if it is one.
    fn word(&self, a: Value) -> Option<Key> {
        Some(self.facts.key_of(a)).filter(|k| self.lf.word_ty.contains_key(k))
    }

    // TRLC-LINKS: REQ-TC-839
    /// The hot iteration stored the exact value of word `k`.
    fn same(&self, k: &Key) -> bool {
        self.plan.stores.get(k) == self.lf.next.get(k)
    }

    // TRLC-LINKS: REQ-TC-839
    /// The hot iteration did store `i`: an instance word it stored with the exact value,
    /// or a stream store with the address and value of one of its own.
    fn did(&self, i: &Inst) -> bool {
        let node = |v: Value| self.lf.node_of.get(&v).copied();
        match self.word(i.args[0]) {
            Some(k) => self.same(&k),
            None => node(i.args[0])
                .zip(node(i.args[1]))
                .is_some_and(|p| self.outs.contains(&p)),
        }
    }

    // TRLC-LINKS: REQ-TC-839
    /// Where the rest reads the value `v` of instruction `i` instead of computing it, if
    /// the hot iteration left it somewhere; the error is the word of a load that has no
    /// place: an earlier value of a word whose stores the rest does not do.
    fn place(&self, i: &Inst, v: Value) -> Result<Option<Sub>, i64> {
        let Some(n) = self.lf.node_of.get(&v).copied() else {
            return Ok(None);
        };
        let held = self.stored.get(&n).copied();
        let loaded = (i.op == Opcode::Load).then(|| self.word(i.args[0]));
        let prev = match self.plan.dag.node(n) {
            Node::Prev(k) => Some(k.clone()),
            _ => None,
        };
        let overwritten = |k: &Key| self.plan.stores.get(k).is_some_and(|v| *v != n);
        match (prev, loaded.flatten()) {
            // A word as the iteration found it that the hot iteration overwrote: another
            // word may hold it (a shift), else the frame does.
            (Some(k), _) if overwritten(&k) => Ok(Some(held.map_or(Sub::Old(k.1), Sub::Word))),
            (Some(_), _) => Ok(None),
            // A value the hot iteration computed and stored.
            (None, _) if held.is_some() && !self.plan.dag.kids(n).is_empty() => {
                Ok(held.map(Sub::Word))
            }
            (None, Some(k)) if self.same(&k) => Err(k.1),
            _ => Ok(None),
        }
    }
}

/// How the routine of a kernel's guard runs the exact iteration.
#[derive(Clone, Copy)]
pub(super) enum Form<'a> {
    /// The whole exact iteration (the guard is an exit before the hot stores).
    Whole,
    /// The rest of it after the hot iteration and its stores (the guard is a call after
    /// them), with the frame index of every instance word kept as the iteration found it;
    /// `None`: the words are collected and numbered as they come.
    Rest(Option<&'a BTreeMap<i64, u32>>),
}

/// Where the rest of an iteration reads a value the hot iteration left.
#[derive(Clone, Copy)]
pub(super) enum Sub {
    /// The instance word at this offset holds it.
    Word(i64),
    /// The frame holds it: the instance word at this offset as the iteration found it.
    Old(i64),
}

/// The words of the frame: the pointer to it (a parameter), the index of each word, and
/// whether new words get the next index.
pub(super) struct Frame {
    pub(super) ptr: Value,
    pub(super) at: BTreeMap<i64, u32>,
    open: bool,
}

impl Frame {
    // TRLC-LINKS: REQ-TC-839
    /// The frame of an exact iteration of `form` in function `c` (its pointer a new value):
    /// the kept words [`Form::Rest`] names, or none and open for new ones.
    pub(super) fn new(c: &mut Function, form: Form) -> Frame {
        Frame {
            ptr: c.new_value(Type::Ptr(Space::Dm)),
            at: match form {
                Form::Rest(Some(at)) => at.clone(),
                _ => BTreeMap::new(),
            },
            open: matches!(form, Form::Rest(None)),
        }
    }
}

// TRLC-LINKS: REQ-TC-833
/// Whether instruction `i` computes its result from its operands alone.
pub(super) fn pure(i: &Inst) -> bool {
    let fixed = matches!(i.op, Opcode::Load | Opcode::Stack);
    !fixed && !i.op.has_side_effects() && i.result.is_some()
}

pub(super) const STRAY: &str = "an induction value or stream pointer outside a stream address";

impl Exact<'_> {
    // TRLC-LINKS: REQ-TC-869
    /// The kernel's instance is a part of the program's: the entry sets the kernel pointer
    /// to word `base` of the instance.
    pub(super) fn placed(&mut self, base: u32) {
        let off = self.c.new_value(Type::I32);
        self.entry.push(inst(
            (off, Type::I32),
            Opcode::Const,
            (Imm::Int(i64::from(base)), vec![]),
        ));
        let at = (Imm::None, vec![self.cx.inst, off]);
        self.entry.push(inst(
            (self.kernel, Type::Ptr(Space::Dm)),
            Opcode::PtrAdd,
            at,
        ));
    }

    // TRLC-LINKS: REQ-TC-833
    /// Whether outside value `v` can be computed again from constants and the instance
    /// pointer (a stream base cannot: the function gets the pointer of its iteration).
    fn again(&self, v: Value) -> bool {
        if v == self.cx.inst {
            return true;
        }
        let def = self.scope.def(v).filter(|i| !self.cx.special(v) && pure(i));
        def.is_some_and(|i| i.args.iter().all(|a| self.again(*a)))
    }

    // TRLC-LINKS: REQ-TC-833
    /// Defines outside value `v` in the entry block as a word at the environment pointer.
    fn hand_over(&mut self, v: Value) -> R<()> {
        let ty = self.c.ty(v);
        if ty.words() != 1 {
            return Err("an outside value of more than one word".into());
        }
        let at = Imm::Int(self.handed.len() as i64);
        self.handed.push(v);
        let ptr = Type::Ptr(Space::Dm);
        let k = self.c.new_value(Type::I32);
        self.entry
            .push(inst((k, Type::I32), Opcode::Const, (at, vec![])));
        let a = self.c.new_value(ptr);
        let add = (Imm::None, vec![self.env, k]);
        self.entry.push(inst((a, ptr), Opcode::PtrAdd, add));
        self.entry
            .push(inst((v, ty), Opcode::Load, (Imm::None, vec![a])));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-833
    /// Defines outside value `v` in the entry block: a parameter (the instance, a stream
    /// pointer, the kernel's instance), zero for the induction value, the computation
    /// again, or a word at the environment pointer.
    pub(super) fn define(&mut self, v: Value) -> R<()> {
        let param = v == self.cx.inst || v == self.kernel || self.cx.base(v);
        if !self.done.insert(v) || param {
            return Ok(());
        }
        if self.given(v)? {
            return Ok(());
        }
        let i = self.scope.def(v).cloned();
        let i = i.ok_or("an outside value without definition")?;
        for a in &i.args {
            self.define(*a)?;
        }
        self.entry.push(i);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-833, REQ-TC-839
    /// Defines `v` in the entry block if it is not computed again there: what the hot
    /// iteration left, the counter of the one iteration (zero), or a value handed over.
    /// Whether it did.
    fn given(&mut self, v: Value) -> R<bool> {
        if let Some(sub) = self.subs.get(&v).copied() {
            self.left(v, sub)?;
        } else if v == self.cx.count.ind {
            let zero = (Imm::Int(0), vec![]);
            let ty = self.c.ty(v);
            self.entry.push(inst((v, ty), Opcode::Const, zero));
        } else if !self.again(v) {
            self.hand_over(v)?;
        } else {
            return Ok(false);
        }
        Ok(true)
    }

    // TRLC-LINKS: REQ-TC-839
    /// The frame index of the instance word at offset `w` as the iteration found it.
    fn framed(&mut self, w: i64) -> R<u32> {
        let next = self.frame.at.len() as u32;
        match self.frame.at.get(&w) {
            Some(at) => Ok(*at),
            None if self.frame.open => Ok(*self.frame.at.entry(w).or_insert(next)),
            None => Err(format!("word {w} is not kept for the routine")),
        }
    }

    // TRLC-LINKS: REQ-TC-839
    /// Appends to `insts` the load of word `at` from pointer `base` as value `v`.
    fn word_load(&mut self, (base, at): (Value, i64), v: Value) -> Vec<Inst> {
        let ptr = Type::Ptr(Space::Dm);
        let k = self.c.new_value(Type::I32);
        let a = self.c.new_value(ptr);
        vec![
            inst((k, Type::I32), Opcode::Const, (Imm::Int(at), vec![])),
            inst((a, ptr), Opcode::PtrAdd, (Imm::None, vec![base, k])),
            inst((v, self.c.ty(v)), Opcode::Load, (Imm::None, vec![a])),
        ]
    }

    // TRLC-LINKS: REQ-TC-839
    /// Defines value `v` of the rest in the entry block: a load of what the hot iteration
    /// left (`sub`).
    fn left(&mut self, v: Value, sub: Sub) -> R<()> {
        let from = match sub {
            Sub::Word(w) => (self.cx.inst, w),
            Sub::Old(w) => (self.frame.ptr, i64::from(self.framed(w)?)),
        };
        let load = self.word_load(from, v);
        self.entry.extend(load);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-839
    /// Turns the one iteration into its rest after the hot iteration (clocking.md 4.8).
    /// A value the hot iteration left in an instance word is read from that word, a word
    /// the hot iteration overwrote is read from the frame, the stores the hot iteration
    /// did with the exact value are removed; `back` gets the stores that put the words
    /// the hot iteration stored with another value back as the iteration found them
    /// (they run after every load of the entry block).
    pub(super) fn rest(&mut self, back: &mut Vec<Inst>) -> R<()> {
        let (lf, plan) = (self.cx.lf, self.cx.plan);
        let left = Left::new(self.scope.f, (lf, plan));
        let same = |k: &Key| left.same(k);
        let mut subs = BTreeMap::new();
        let mut bad = None;
        let mut keep = |i: &Inst| match (i.op, i.result) {
            (Opcode::Store, _) => !left.did(i),
            (_, Some(v)) => {
                let sub = left.place(i, v);
                bad = bad.or(sub.as_ref().err().copied());
                let sub = sub.ok().flatten();
                subs.extend(sub.map(|s| (v, s)));
                sub.is_none()
            }
            _ => true,
        };
        for b in &lf.l.body {
            self.c.blocks[*b].insts.retain(&mut keep);
        }
        if let Some(w) = bad {
            return Err(format!(
                "word {w} is read between two stores of the iteration"
            ));
        }
        self.subs = subs;
        // The words the hot iteration stored with another value than the exact one: as
        // the iteration found them again, then the original code stores what it stores.
        let again = plan.stores.keys().filter(|k| !same(k));
        for k in again.cloned().collect::<Vec<Key>>() {
            let v = self.c.new_value(lf.word_ty[&k]);
            let at = i64::from(self.framed(k.1)?);
            back.extend(self.word_load((self.frame.ptr, at), v));
            let a = self.c.new_value(Type::Ptr(Space::Dm));
            let off = self.c.new_value(Type::I32);
            back.push(inst(
                (off, Type::I32),
                Opcode::Const,
                (Imm::Int(k.1), vec![]),
            ));
            let add = (Imm::None, vec![self.cx.inst, off]);
            back.push(inst((a, Type::Ptr(Space::Dm)), Opcode::PtrAdd, add));
            back.push(Inst {
                result: None,
                ty: None,
                op: Opcode::Store,
                flags: Flags::default(),
                imm: Imm::None,
                args: vec![a, v],
            });
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-833
    /// Makes the copy run one iteration: the header enters the body without its test,
    /// every edge back to the header or out of the loop goes to block `after`, and the
    /// blocks outside the loop are emptied.
    pub(super) fn one_iteration(&mut self, after: Block) {
        let l = &self.cx.lf.l;
        let header = Block(l.header as u32);
        let leaves = |t: &Target| t.block == header || !l.body.contains(&(t.block.0 as usize));
        for b in 0..self.scope.f.blocks.len() {
            let blk = &mut self.c.blocks[b];
            (blk.loop_count, blk.prob, blk.wcet_guard) = (None, None, None);
            blk.private.clear();
            if !l.body.contains(&b) {
                (blk.params, blk.insts, blk.term) = (Vec::new(), Vec::new(), Term::Unreachable);
            }
            let out = blk.term.targets_mut().into_iter().filter(|t| leaves(t));
            out.for_each(|t| (t.block, t.args) = (after, Vec::new()));
        }
        let enter = self.scope.f.blocks[l.header].term.targets();
        let entry = self.cx.lf.entry;
        let enter = enter.into_iter().find(|t| t.block.0 as usize == entry);
        let blk = &mut self.c.blocks[l.header];
        blk.params.clear();
        blk.term = Term::Br(enter.cloned().expect("clock: the header enters the body"));
    }

    // TRLC-LINKS: REQ-TC-833
    /// The values the kept blocks (`kept`: the loop's and block `after`, whose every
    /// instruction counts) need whatever else is removed: operands of stores, calls and
    /// terminators.
    fn roots(&self, kept: &[usize], after: usize) -> Vec<Value> {
        let mut work = Vec::new();
        for b in kept {
            let blk = &self.c.blocks[*b];
            let needed = |i: &&Inst| *b == after || i.op.has_side_effects();
            let insts = blk.insts.iter().filter(needed);
            work.extend(insts.flat_map(|i| i.args.iter().copied()));
            work.extend(blk.term.uses());
        }
        work
    }

    // TRLC-LINKS: REQ-TC-833
    /// The values the one iteration computes or reads (from `work` on), and those of them
    /// from outside the kept blocks. An induction value or a stream base may only be read
    /// as `base + induction`.
    pub(super) fn live(
        &self,
        kept: &[usize],
        mut work: Vec<Value>,
    ) -> R<(BTreeSet<Value>, BTreeSet<Value>)> {
        let cx = self.cx;
        let own = defs(&self.c);
        let stream =
            |i: &Inst| i.op == Opcode::PtrAdd && cx.base(i.args[0]) && i.args[1] == cx.count.ind;
        let stray = |i: &Inst| i.args.iter().any(|a| cx.special(*a)) && !stream(i);
        let param = |v: &Value| kept.iter().any(|b| self.c.blocks[*b].params.contains(v));
        if work.iter().any(|v| cx.special(*v)) {
            return Err(STRAY.into());
        }
        let (mut live, mut outside) = (BTreeSet::new(), BTreeSet::new());
        while let Some(v) = work.pop() {
            if !live.insert(v) {
                continue;
            }
            let def = own.get(&v).filter(|(b, _)| kept.contains(b));
            let Some((b, k)) = def else {
                outside.extend((!param(&v)).then_some(v));
                continue;
            };
            let i = &self.c.blocks[*b].insts[*k];
            if stray(i) {
                return Err(STRAY.into());
            }
            work.extend(i.args.iter().copied());
        }
        Ok((live, outside))
    }

    // TRLC-LINKS: REQ-TC-833
    /// Removes what the one iteration does not need from the loop blocks and returns the
    /// outside values it reads.
    fn needed(&mut self, after: Block) -> R<BTreeSet<Value>> {
        let body = &self.cx.lf.l.body;
        let after = after.0 as usize;
        let kept: Vec<usize> = body.iter().copied().chain([after]).collect();
        let (live, outside) = self.live(&kept, self.roots(&kept, after))?;
        let keep = |i: &Inst| i.result.is_none_or(|r| live.contains(&r)) || i.op.has_side_effects();
        for b in body {
            self.c.blocks[*b].insts.retain(keep);
        }
        Ok(outside)
    }
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-942
/// The function `name` that runs one exact iteration of the loop of `cx` in `f` and then
/// stores the table words of `tables` the iteration may have changed, with the outside
/// values the caller has to hand over (by word). With `env` the function has a parameter
/// that points to those words; without, an outside value to hand over is an error. For
/// [`Form::Rest`] the function is the rest of the iteration after the hot one, and its
/// last parameter points to the frame of kept words when there are any.
fn exact(
    (f, cx): (&Function, &Cx),
    (name, env, form): (&str, bool, Form),
    tables: &[TableWord],
) -> R<Routine> {
    let scope = Scope {
        f,
        body: &cx.lf.l.body,
        defs: defs(f),
    };
    let mut c = f.clone();
    let at = c.new_value(Type::Ptr(Space::Dm));
    let kernel = c.new_value(Type::Ptr(Space::Dm));
    let frame = Frame::new(&mut c, form);
    let mut x = Exact {
        cx,
        scope,
        c,
        env: at,
        kernel,
        kernel_pm: None,
        handed: Vec::new(),
        done: BTreeSet::new(),
        entry: Vec::new(),
        subs: BTreeMap::new(),
        frame,
    };
    if let Some(base) = cx.place {
        x.placed(base);
    }
    let after = x.c.add_block();
    x.one_iteration(after);
    let mut back = Vec::new();
    if matches!(form, Form::Rest(_)) {
        x.rest(&mut back)?;
    }
    let mut b = Builder::outside(&mut x.c, cx.lf, cx.plan);
    let k = cx.kernel(&mut b, kernel);
    cx.fill(&mut b, (k, tables), false)?;
    let insts = std::mem::take(&mut b.insts);
    x.kernel_pm = k.1.map(|p| p.0);
    (x.c.block_mut(after).insts, x.c.block_mut(after).term) = (insts, Term::Ret(None));
    for v in x.needed(after)? {
        x.define(v)?;
    }
    emit_ahead_in_exact(&mut x, after, k)?;
    x.entry.extend(back);
    signed(x, (f, cx), (name, env, tables))
}

/// The function a guard's routine calls, the outside values its caller hands over (by
/// word of the environment), the instance words kept for it (by word of the frame) and
/// what it reads and writes of the loop's memory.
pub(super) struct Routine {
    pub(super) func: Function,
    pub(super) handed: Vec<Value>,
    pub(super) old: BTreeMap<i64, u32>,
    pub(super) touched: Touched,
}

// TRLC-LINKS: REQ-TC-862
/// What function `c`, the routine's function of the loop of `cx`, reads and writes of the
/// loop's memory: instance words and the streams' words of its iteration. `own`: the
/// pointers to memory of the call (outside values, frame, the kernel's instance). An
/// access anywhere else, or a call, may be to any of it.
pub(super) fn touched(c: &Function, cx: &Cx, own: &[Value]) -> Touched {
    let facts = AddrFacts::new(c);
    let defs = defs(c);
    let stream = |v: Value| {
        let def = defs.get(&v).map(|(b, k)| &c.blocks[*b].insts[*k]);
        let base = def.filter(|i| i.op == Opcode::PtrAdd).map(|i| i.args[0]);
        [Some(v), base].into_iter().flatten().find(|p| cx.base(*p))
    };
    // The places of an access of `words` words at `a`; `None`: not known.
    let places = |a: Value, words: i64| match facts.key_of(a) {
        (Root::Val(v), at) if v == cx.inst => Some((at..at + words).map(Place::Word).collect()),
        (Root::Val(v), _) if own.contains(&v) => Some(Vec::new()),
        (Root::Val(v), _) => stream(v).map(|base| vec![Place::Stream(base)]),
        (Root::Sym(_), _) => None,
    };
    let mut t = Touched::default();
    for i in c.blocks.iter().flat_map(|b| &b.insts) {
        let (list, words) = match i.op {
            Opcode::Load => (&mut t.reads, i.ty.map_or(1, |ty| ty.words())),
            Opcode::Store => (&mut t.writes, c.ty(i.args[1]).words()),
            _ => {
                t.all |= matches!(i.op, Opcode::Call | Opcode::CallInd);
                continue;
            }
        };
        let found = places(i.args[0], words as i64);
        t.all |= found.is_none();
        list.extend(found.unwrap_or_default());
    }
    t
}

// TRLC-LINKS: REQ-TC-942
/// Finds the first `(word, pm)` slot in `tables` holding carried coefficient `coef_ix`.
pub(super) fn coef_slot(tables: &[TableWord], coef_ix: u32) -> R<(u32, bool)> {
    tables
        .iter()
        .find(|t| t.value == Some(Ref::Coef(coef_ix)))
        .map(|t| (t.word, t.pm))
        .ok_or_else(|| format!("missing carried word c:{coef_ix} in kernel tables"))
}

// TRLC-LINKS: REQ-TC-942
/// Appends a load of `kernel[word]` (the per-instance `elapsed` word) into block `b` of `c`.
pub(super) fn load_elapsed((c, b): (&mut Function, usize), (kernel, word): (Value, u32)) -> Value {
    let off = push(
        (c, b),
        (Opcode::Const, Type::I32),
        (Imm::Int(i64::from(word)), vec![]),
    );
    let ptr = push(
        (c, b),
        (Opcode::PtrAdd, Type::Ptr(Space::Dm)),
        (Imm::None, vec![kernel, off]),
    );
    push((c, b), (Opcode::Load, Type::I32), (Imm::None, vec![ptr]))
}

// TRLC-LINKS: REQ-TC-942
/// Emits `c += elapsed` stores into `b` for every lazy counter in `counters`.
fn emit_counter_commits(b: &mut Builder, counters: &[Key], elapsed: Value) {
    for k in counters {
        let a = b.address(k);
        let cur = b.push((Opcode::Load, Type::I32), Imm::None, vec![a]);
        let next = b.push((Opcode::Add, Type::I32), Imm::None, vec![cur, elapsed]);
        b.store(a, next);
    }
}

// TRLC-LINKS: REQ-TC-942
/// Emits `w = k[coef]` stores into `b` for every lazy latch in `cx.plan.lazy_latches`.
fn emit_latch_commits(b: &mut Builder, (cx, k, tables): (&Cx, Kernel, &[TableWord])) -> R<()> {
    for (key, word_id) in &cx.plan.lazy_latches {
        let Node::Word(ix) = *cx.plan.dag.node(*word_id) else {
            return Err("lazy latch is not a carried word".into());
        };
        let slot = coef_slot(tables, ix)?;
        let src = part_word(b, k, slot)?;
        let ty = cx.lf.word_ty[key];
        let val = b.push((Opcode::Load, ty), Imm::None, vec![src]);
        let dst = b.address(key);
        b.store(dst, val);
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-942
/// Resolves the kernel handle (with PM part loaded if any lazy latch resides in PM) and
/// returns `(kernel_handle, loaded_pm_ptr)`.
fn latch_kernel(
    b: &mut Builder,
    (cx, kernel, tables): (&Cx, Value, &[TableWord]),
) -> (Kernel, Option<Value>) {
    let need_pm = cx.plan.lazy_latches.iter().any(|&(_, word_id)| {
        matches!(cx.plan.dag.node(word_id), Node::Word(ix) if coef_slot(tables, *ix).is_ok_and(|(_, pm)| pm))
    });
    if !need_pm {
        return ((kernel, None), None);
    }
    let kk = cx.kernel(b, kernel);
    let pm_ptr = kk.1.map(|p| p.0);
    (kk, pm_ptr)
}

// TRLC-LINKS: REQ-TC-942
/// Builds the lazy-counter (`c += elapsed`) and lazy-latch (`w = k[coef]`) commit blocks
/// guarded by `elapsed > 0` (cold branch, reading `elapsed` from `kernel[elapsed_word]`) at
/// the entry of an exact-iteration function, entering `cont` afterwards. Returns
/// `(entry_term, pm_ptr_loaded_if_any)`.
pub(super) fn commit_in_exact(
    (c, cx): (&mut Function, &Cx),
    (kernel, tables): (Value, &[TableWord]),
    cont: Block,
) -> R<(Term, Option<Value>)> {
    let to_cont = Target {
        block: cont,
        args: Vec::new(),
    };
    if cx.plan.lazy_counters.is_empty() && cx.plan.lazy_latches.is_empty() {
        return Ok((Term::Br(to_cont), None));
    }
    let el_word = cx
        .elapsed_word
        .ok_or("a tracked kernel without an elapsed word")?;
    let elapsed = load_elapsed((c, 0), (kernel, el_word));
    let zero = push((c, 0), (Opcode::Const, Type::I32), (Imm::Int(0), vec![]));
    let gt = push(
        (c, 0),
        (Opcode::Cmp, Type::I1),
        (Imm::Cond(Cond::Gt), vec![elapsed, zero]),
    );
    c.blocks[0].prob = Some(1);
    let commit = c.add_block();
    let cb = commit.0 as usize;
    let mut b = Builder::outside(c, cx.lf, cx.plan);
    emit_counter_commits(&mut b, &cx.plan.lazy_counters, elapsed);
    let pm_ptr = if cx.plan.lazy_latches.is_empty() {
        None
    } else {
        let (kk, pm_ptr) = latch_kernel(&mut b, (cx, kernel, tables));
        emit_latch_commits(&mut b, (cx, kk, tables))?;
        pm_ptr
    };
    let insts = std::mem::take(&mut b.insts);
    (c.blocks[cb].insts, c.blocks[cb].term) = (insts, Term::Br(to_cont.clone()));
    let to_commit = Target {
        block: commit,
        args: Vec::new(),
    };
    Ok((Term::CondBr(gt, to_commit, to_cont), pm_ptr))
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-942
/// Entry terminator for an exact-iteration function: branches straight to `header`, or
/// guards it with [`commit_in_exact`] when `cx.plan.has_lazy()`.
pub(super) fn exact_entry_term(
    (c, cx): (&mut Function, &Cx),
    (kernel, tables): (Value, &[TableWord]),
    header: Block,
) -> R<(Term, Option<Value>)> {
    if cx.plan.has_lazy() {
        return commit_in_exact((c, cx), (kernel, tables), header);
    }
    Ok((
        Term::Br(Target {
            block: header,
            args: Vec::new(),
        }),
        None,
    ))
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-837, REQ-TC-839, REQ-TC-942
/// The parameter list of an exact-iteration function: instance, stream pointers, kernel
/// instance (when not resident), optional `env`, and optional kept-word `frame`.
pub(super) fn exact_params(
    cx: &Cx,
    (kernel, env, frame): (Value, Option<Value>, Option<Value>),
) -> Vec<Value> {
    let streams = cx.streams.iter().map(|s| s.0);
    let own = cx.place.is_none().then_some(kernel);
    std::iter::once(cx.inst)
        .chain(streams)
        .chain(own)
        .chain(env)
        .chain(frame)
        .collect()
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-837, REQ-TC-839, REQ-TC-942
/// The function `name` of the finished copy `x` of `f` with the values handed over: its
/// parameters are the instance, the stream pointers, the kernel's instance (when not
/// resident), with `env` the pointer to those values, and the pointer to the frame if the
/// frame has words. When the plan tracks `elapsed`, it is loaded from the kernel's instance.
fn signed(
    x: Exact,
    (f, cx): (&Function, &Cx),
    (name, env, tables): (&str, bool, &[TableWord]),
) -> R<Routine> {
    let (at, frame, kernel, kernel_pm) = (x.env, x.frame, x.kernel, x.kernel_pm);
    let (mut c, handed, entry) = (x.c, x.handed, x.entry);
    if !env && !handed.is_empty() {
        return Err("an outside value the table words bring in".into());
    }
    let framed = (!frame.at.is_empty()).then_some(frame.ptr);
    let params = exact_params(cx, (kernel, env.then_some(at), framed));
    c.sig = Sig {
        params: params.iter().map(|p| c.ty(*p)).collect(),
        ret: None,
        variadic: false,
    };
    let header = Block(cx.lf.l.header as u32);
    c.blocks[0].params = params;
    c.blocks[0].insts = entry;
    let (term, commit_pm) = exact_entry_term((&mut c, cx), (kernel, tables), header)?;
    c.blocks[0].term = term;
    c.name = name.to_string();
    c.attrs = exact_attrs(f, cx.inst);
    crate::opt::remove_unreachable(&mut c);
    let own: Vec<Value> = [at, frame.ptr, kernel]
        .into_iter()
        .chain(kernel_pm)
        .chain(commit_pm)
        .collect();
    let touched = touched(&c, cx, &own);
    Ok(Routine {
        func: c,
        handed,
        old: frame.at,
        touched,
    })
}

// TRLC-LINKS: REQ-TC-833
/// The attributes of the exact iteration's function: those of `f` about the instance
/// (now parameter 0) and about globals; exported, because assembly calls it.
pub(super) fn exact_attrs(f: &Function, inst: Value) -> FuncAttrs {
    let at = f.params().iter().position(|p| *p == inst).unwrap_or(0) as u32;
    let mut a = f.attrs.clone();
    a.export = true;
    a.init = false;
    a.noalias.retain(|n| n.0 == at);
    a.noalias.iter_mut().for_each(|n| n.0 = 0);
    let global = |r: &Region| matches!(r.obj, ObjRef::Global(_));
    a.regions
        .retain(|r| r.obj == ObjRef::Param(at) || global(r));
    let own = a.regions.iter_mut().filter(|r| !global(r));
    own.for_each(|r| r.obj = ObjRef::Param(0));
    a.lanes.clear();
    a.objects.clear();
    a.reserve = None;
    a
}

/// Instructions appended to a block of a function.
struct At<'a> {
    f: &'a mut Function,
    b: usize,
}

impl At<'_> {
    // TRLC-LINKS: REQ-TC-833
    fn int(&mut self, op: Opcode, imm: Imm, args: Vec<Value>) -> Value {
        push((self.f, self.b), (op, Type::I32), (imm, args))
    }

    // TRLC-LINKS: REQ-TC-833
    fn bit(&mut self, op: Opcode, args: Vec<Value>) -> Value {
        push((self.f, self.b), (op, Type::I1), (Imm::None, args))
    }

    // TRLC-LINKS: REQ-TC-833
    fn cmp(&mut self, c: Cond, a: Value, b: Value) -> Value {
        push(
            (self.f, self.b),
            (Opcode::Cmp, Type::I1),
            (Imm::Cond(c), vec![a, b]),
        )
    }

    // TRLC-LINKS: REQ-TC-833
    /// Whether the `left` words from `s` and from `t` overlap: `|s - t| < left`.
    fn overlap(&mut self, (s, t): (Value, Value), left: Value) -> Value {
        let d = self.int(Opcode::PtrDiff, Imm::None, vec![s, t]);
        let zero = self.int(Opcode::Const, Imm::Int(0), vec![]);
        let neg = self.int(Opcode::Sub, Imm::None, vec![zero, left]);
        let lo = self.cmp(Cond::Lt, d, left);
        let hi = self.cmp(Cond::Gt, d, neg);
        self.bit(Opcode::And, vec![lo, hi])
    }

    // TRLC-LINKS: REQ-TC-833
    /// Whether any two streams of `ptrs` (pointer, written) in one memory space, one of
    /// them written, overlap over `left` words; `None` when no pair has to be tested.
    fn overlaps(&mut self, ptrs: &[(Value, bool)], left: Value) -> Option<Value> {
        let pairs = (0..ptrs.len()).flat_map(|k| (k + 1..ptrs.len()).map(move |j| (k, j)));
        let pairs = pairs.map(|(k, j)| (ptrs[k], ptrs[j]));
        let same = |(s, t): &((Value, bool), (Value, bool))| {
            self.f.ty(s.0) == self.f.ty(t.0) && (s.1 || t.1)
        };
        let tested: Vec<_> = pairs.filter(same).collect();
        let mut any = None;
        for (s, t) in tested {
            let bad = self.overlap((s.0, t.0), left);
            any = Some(match any {
                Some(a) => self.bit(Opcode::Or, vec![a, bad]),
                None => bad,
            });
        }
        any
    }
}

/// The kernel's operands in the preheader: the stream pointers of the first iteration
/// (with whether the kernel writes them) and the iteration count.
struct Entry {
    ptrs: Vec<(Value, bool)>,
    left: Value,
}

// TRLC-LINKS: REQ-TC-833
/// Computes the kernel's operands at the end of the preheader.
fn entry(f: &mut Function, cx: &Cx) -> Entry {
    let (pre, n) = (cx.lf.l.pre, cx.count);
    if n.from == 0 {
        return Entry {
            ptrs: cx.streams.clone(),
            left: n.bound,
        };
    }
    let mut at = At { f, b: pre };
    let left = at.int(Opcode::Sub, Imm::None, vec![n.bound, n.start]);
    let first = |s: &(Value, bool)| {
        let ty = f.ty(s.0);
        let p = push(
            (&mut *f, pre),
            (Opcode::PtrAdd, ty),
            (Imm::None, vec![s.0, n.start]),
        );
        (p, s.1)
    };
    Entry {
        ptrs: cx.streams.iter().map(first).collect(),
        left,
    }
}

// TRLC-LINKS: REQ-TC-833
/// Whether the kernel runs, computed at the end of the preheader: the loop runs, for at
/// least `least` iterations, and no written stream overlaps another one.
fn runs(f: &mut Function, cx: &Cx, (e, least): (&Entry, u32)) -> R<Value> {
    let l = &cx.lf.l;
    let rp = crate::latch::ran_parts(f, l).ok_or("the header computes more than its test")?;
    let ran = crate::latch::ran_in_preheader(f, l, &rp);
    let mut at = At { f, b: l.pre };
    let least = at.int(Opcode::Const, Imm::Int(i64::from(least)), vec![]);
    let enough = at.cmp(Cond::Ge, e.left, least);
    let ok = at.bit(Opcode::And, vec![ran, enough]);
    Ok(match at.overlaps(&e.ptrs, e.left) {
        Some(bad) => {
            let apart = at.bit(Opcode::Not, vec![bad]);
            at.bit(Opcode::And, vec![ok, apart])
        }
        None => ok,
    })
}

// TRLC-LINKS: REQ-TC-1053, REQ-TC-1121
/// Whether one of the modes `on` is on, for the mode words as they are at the end of the
/// preheader (computed there).
fn modes_lit(f: &mut Function, cx: &Cx, on: &table::ModeDnf) -> Value {
    let pre = cx.lf.l.pre;
    let mut b = Builder::outside(f, cx.lf, cx.plan);
    let lit = super::modes::modes_on(&mut b, on);
    let insts = std::mem::take(&mut b.insts);
    f.blocks[pre].insts.extend(insts);
    lit
}

// TRLC-LINKS: REQ-TC-1053, REQ-TC-1121
/// `ok` and the mode test `lit` off (computed at the end of the preheader).
fn and_off(f: &mut Function, cx: &Cx, (ok, lit): (Value, Value)) -> Value {
    let mut at = At { f, b: cx.lf.l.pre };
    let off = at.bit(Opcode::Not, vec![lit]);
    at.bit(Opcode::And, vec![ok, off])
}

// TRLC-LINKS: REQ-TC-1053, REQ-TC-1121
/// The preheader's branch to the kernel's run path `enter` when `ok`, else to `slow`. With
/// another kernel (`on`: the mode test and where a mode on goes, [`mode_on_target`]) the
/// conjunction `ok && !on` is two branches (clocking.md 4.37): a mode on goes to the other
/// kernel's binding at once, so that path tests nothing of this kernel's.
fn dispatch(
    f: &mut Function,
    (pre, ok, on): (usize, Value, Option<(Value, Target)>),
    (enter, slow): (Target, Target),
) -> Term {
    let Some((lit, on_go)) = on else {
        return Term::CondBr(ok, enter, slow);
    };
    let quiet = f.add_block();
    put(f, quiet, (Vec::new(), Term::CondBr(ok, enter, slow)));
    // The other kernel's path as the second target, which the layout puts next.
    let off = At { f, b: pre }.bit(Opcode::Not, vec![lit]);
    Term::CondBr(
        off,
        Target {
            block: quiet,
            args: Vec::new(),
        },
        on_go,
    )
}

// TRLC-LINKS: REQ-TC-1053
/// Marks the other kernel of the loop dirty (`alt`, clocking.md 4.33): its resident words
/// were computed from words this kernel's calls change, so it refills them at its next call.
fn other_dirty(b: &mut Builder, cx: &Cx, alt: Option<&Alt>) {
    // A kernel that keeps words takes them back first ([`other_back`]), which marks it.
    let alt = alt.filter(|a| a.back.is_empty());
    for d in alt.iter().flat_map(|a| &a.dirty) {
        let a = word_at(b, cx.inst, *d);
        let zero = b.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
        b.store(a, zero);
    }
}

// TRLC-LINKS: REQ-TC-1053, REQ-TC-1032
/// The entry of this kernel's run path at `run` when the loop's other kernel keeps words
/// for the program between calls (`alt`, clocking.md 4.31, 4.33): this kernel reads the
/// program's words, so the other one's are taken back first when it keeps them.
fn other_back(f: &mut Function, cx: &Cx, (alt, run): (Option<&Alt>, Block)) -> Block {
    let Some(back) = alt.map(|a| &a.back).filter(|b| !b.is_empty()) else {
        return run;
    };
    let to = |block: Block| Target {
        block,
        args: Vec::new(),
    };
    let (check, take) = (f.add_block(), f.add_block());
    let (test, kept) = back.test(f, cx.inst);
    put(f, check, (test, Term::CondBr(kept, to(take), to(run))));
    let code = back.code(f, cx.inst);
    put(f, take, (code, Term::Br(to(run))));
    check
}

/// A block's instructions and its terminator.
type Code = (Vec<Inst>, Term);

// TRLC-LINKS: REQ-TC-833, REQ-TC-869
/// Wires the optional dirty-word refill branch from `run` and returns the block where the
/// kernel call starts, and the refill's block.
fn wire_refill(
    f: &mut Function,
    (run, first): (Block, Vec<Inst>),
    (test, refill): (Option<Value>, Option<Vec<Inst>>),
) -> (Block, Option<Block>) {
    let (Some(t), Some(insts)) = (test, refill) else {
        f.block_mut(run).insts = first;
        return (run, None);
    };
    let to = |block: Block| Target {
        block,
        args: Vec::new(),
    };
    let (fill, go) = (f.add_block(), f.add_block());
    put(f, run, (first, Term::CondBr(t, to(fill), to(go))));
    put(f, fill, (insts, Term::Br(to(go))));
    (go, Some(fill))
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-942
/// Appends the post-call lazy commit guard (if any) and shadow fixups (`tail`) after `go`,
/// ending at `end`.
fn wire_commit(
    f: &mut Function,
    (go, mut insts, tail): (Block, Vec<Inst>, Vec<Inst>),
    (commit, end): (Option<(Value, Vec<Inst>)>, Target),
) {
    let Some((gt, commit_insts)) = commit else {
        insts.extend(tail);
        put(f, go, (insts, Term::Br(end)));
        return;
    };
    let to = |block: Block| Target {
        block,
        args: Vec::new(),
    };
    let (commit_blk, done_blk) = (f.add_block(), f.add_block());
    let to_done = to(done_blk);
    put(
        f,
        go,
        (insts, Term::CondBr(gt, to(commit_blk), to_done.clone())),
    );
    put(f, commit_blk, (commit_insts, Term::Br(to_done)));
    put(f, done_blk, (tail, Term::Br(end)));
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-869, REQ-TC-942, REQ-TC-1122
/// Rewrites `f`: the preheader tests whether the kernel may run and enters a new block
/// that makes the kernel's instance (state words zero, tables filled), calls the kernel for
/// every iteration with the outside values `env` of the exact iteration behind its own
/// arguments (in stack words from [`env_word`] on), fixes the shadow words and enters the
/// header with the bound, which leaves the loop. The types of the call's arguments.
///
/// The kernel's instance is a block of the frame, or with [`Cx::place`] the words there
/// in the program's instance: then only the table words that are not `resident` are
/// stored on every call, the resident ones when the dirty word is zero (it is set to one),
/// and the fallback loop clears it (it may change what they are computed from).
fn rewrite(
    f: &mut Function,
    cx: &Cx,
    (bound, env, resident, alt): (&Bound, &[Value], &[bool], Option<&Alt>),
) -> R<(Vec<Type>, Option<Block>)> {
    let l = &cx.lf.l;
    let e = entry(f, cx);
    let tail_n = cx.skew.map_or(0, |s| s.tail);
    let ok = runs(f, cx, (&e, bound.min_count + tail_n))?;
    let on = alt.map(|a| modes_lit(f, cx, &a.on));
    let mut b = Builder::outside(f, cx.lf, cx.plan);
    let site = Site::new(&mut b, cx, (bound, resident))?;
    let (test, first, refill) = setup_and_refill(&mut b, &site, alt)?;
    let (tys, elapsed) = site.call(&mut b, (&e, env))?;
    let commit = elapsed
        .map(|el| site.commit(&mut b, el))
        .transpose()?
        .flatten();
    let call = std::mem::take(&mut b.insts);
    shadows(&mut b, cx);
    let dirty_check = prepare_dirty_check(&mut b, &site, tail_n);
    let end_ind = skew_tail(&mut b, &site, (tail_n, &dirty_check));
    let tail = std::mem::take(&mut b.insts);
    let resume = resume_test(&mut b, &site, (alt, tail_n));
    let fallback = site.clear(&mut b);
    // This kernel's clears for the other kernel's refills and its way to the plain loop.
    let n = alt.map_or(0, |a| a.fills.len() + 1);
    let clears: Vec<Vec<Inst>> = (0..n).filter_map(|_| site.clear(&mut b)).collect();
    let to = |block: Block, args: Vec<Value>| Target { block, args };
    let header = Block(l.header as u32);
    // With another kernel: what the preheader did before this one.
    let start = alt.map_or(to(header, vec![cx.count.start]), |a| {
        to(a.other, Vec::new())
    });
    let run = f.add_block();
    let (go, fill) = wire_refill(f, (run, first), (test, refill));
    // The call follows what the block has (the fill, when there is no dirty word).
    let mut insts = std::mem::take(&mut f.block_mut(go).insts);
    insts.extend(call);
    let end = to(header, vec![end_ind]);
    let end = wire_resume(f, resume, end);
    wire_commit(f, (go, insts, tail), (commit, end));
    let ran = match (on, &dirty_check) {
        (Some(lit), DirtyCheck::Watch { .. }) => and_off(f, cx, (ok, lit)),
        _ => ok,
    };
    wire_dirty_check(f, cx, (ran, dirty_check));
    let slow = fallback_entry(f, cx, (fallback, start));
    let enter = other_back(f, cx, (alt, run));
    let on_go = on.map(|lit| (lit, mode_on_target(f, (clears, alt), slow.clone())));
    f.blocks[l.pre].term = dispatch(f, (l.pre, ok, on_go), (to(enter, Vec::new()), slow));
    Ok((tys, fill))
}

/// What [`setup_and_refill`] builds: the dirty test, the stores of every call, the refill.
type Setup = (Option<Value>, Vec<Inst>, Option<Vec<Inst>>);

// TRLC-LINKS: REQ-TC-869, REQ-TC-1053, REQ-TC-1122
/// Before the call, built with `b`: the test whether `site`'s dirty word says refill, the
/// stores of every call and the refill. The other kernel of the loop (`alt`) is marked
/// dirty in the refill when this kernel has a dirty word (clocking.md 4.37), else on every
/// call.
fn setup_and_refill(b: &mut Builder, site: &Site, alt: Option<&Alt>) -> R<Setup> {
    let cx = site.cx;
    if site.dirty.is_none() {
        other_dirty(b, cx, alt);
    }
    let test = site.setup(b)?;
    let first = std::mem::take(&mut b.insts);
    let refill = site.refill(b)?.map(|fill| {
        other_dirty(b, cx, alt);
        let mut marks = std::mem::take(&mut b.insts);
        marks.extend(fill);
        marks
    });
    Ok((test, first, refill))
}

// TRLC-LINKS: REQ-TC-1053, REQ-TC-1122
/// Where a call with a mode on goes from the preheader of this kernel, the loop's second
/// (`alt`): `slow`, this kernel's fallback entry (its dirty word cleared, then the other
/// kernel's binding), or, when the other kernel refills in blocks of its own
/// ([`Added::fills`]) and neither keeps words, straight to the other binding's end: this
/// kernel's dirty word is then cleared in those refills and on the way from that end to
/// the plain loop (clocking.md 4.37). Each kernel marks the other where it refills, so at
/// most one of the two dirty words is set, and a kernel whose own is set runs after no call
/// of the other one.
fn mode_on_target(
    f: &mut Function,
    (mut clears, alt): (Vec<Vec<Inst>>, Option<&Alt>),
    slow: Target,
) -> Target {
    let Some(a) = alt.filter(|a| a.back.is_empty() && !a.fills.is_empty()) else {
        return slow;
    };
    let other = a.other.0 as usize;
    let Term::CondBr(c, run, plain) = f.blocks[other].term.clone() else {
        return slow;
    };
    if clears.len() != a.fills.len() + 1 {
        return slow;
    }
    let marks = clears.remove(0);
    for (&fill, mine) in a.fills.iter().zip(clears) {
        let fill = &mut f.blocks[fill.0 as usize].insts;
        let rest = std::mem::replace(fill, mine);
        fill.extend(rest);
    }
    let clear = f.add_block();
    put(f, clear, (marks, Term::Br(plain)));
    let to_clear = Target {
        block: clear,
        args: Vec::new(),
    };
    f.blocks[other].term = Term::CondBr(c, run, to_clear);
    Target {
        block: a.other,
        args: Vec::new(),
    }
}

/// The resume after a call that left ([`resume_test`]): its code, whether samples are
/// left, the first of them, and the resume block.
type Resume = (Vec<Inst>, Value, Value, Block);

// TRLC-LINKS: REQ-TC-1103
/// With a resume block ([`Alt::resume`]) and a kernel that leaves ([`Bound::left_word`]),
/// no skew tail: the code after the call that loads the samples left, tests them above
/// zero and computes the first of them (`bound - left`).
fn resume_test(b: &mut Builder, site: &Site, (alt, tail): (Option<&Alt>, u32)) -> Option<Resume> {
    let p = alt.and_then(|a| a.resume).filter(|_| tail == 0)?;
    let w = site.bound.left_word?;
    let a = word_at(b, site.k.0, w);
    let left = b.push((Opcode::Load, Type::I32), Imm::None, vec![a]);
    let zero = b.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
    let more = b.push(
        (Opcode::Cmp, Type::I1),
        Imm::Cond(Cond::Gt),
        vec![left, zero],
    );
    let next = (Opcode::Sub, Type::I32);
    let at = b.push(next, Imm::None, vec![site.cx.count.bound, left]);
    Some((std::mem::take(&mut b.insts), more, at, p))
}

// TRLC-LINKS: REQ-TC-1103
/// The target after the call: `end`, or with [`resume_test`]'s code a block that enters
/// the resume block at the first sample left when the kernel left, else `end`.
fn wire_resume(f: &mut Function, resume: Option<Resume>, end: Target) -> Target {
    let Some((insts, more, at, p)) = resume else {
        return end;
    };
    let blk = f.add_block();
    let again = Target {
        block: p,
        args: vec![at],
    };
    put(f, blk, (insts, Term::CondBr(more, again, end)));
    Target {
        block: blk,
        args: Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-869, REQ-TC-1032
/// The entry of the fallback loop (which starts at `start`): its code `fallback`, if any.
/// The fallback loop reads the program's words: when the kernel keeps words
/// ([`Cx::keep`]), it takes them back first, which also marks the kernel dirty.
fn fallback_entry(
    f: &mut Function,
    cx: &Cx,
    (fallback, start): (Option<Vec<Inst>>, Target),
) -> Target {
    let to = |block: Block| Target {
        block,
        args: Vec::new(),
    };
    match fallback {
        Some(_) if !cx.keep.back.is_empty() => {
            let (slow, take) = (f.add_block(), f.add_block());
            let (test, kept) = cx.keep.back.test(f, cx.inst);
            put(f, slow, (test, Term::CondBr(kept, to(take), start.clone())));
            let code = cx.keep.back.code(f, cx.inst);
            put(f, take, (code, Term::Br(start)));
            to(slow)
        }
        Some(insts) => {
            let slow = f.add_block();
            put(f, slow, (insts, Term::Br(start)));
            to(slow)
        }
        None => start,
    }
}

/// Where and how the rewritten loop calls its kernel ([`rewrite`]).
struct Site<'a> {
    cx: &'a Cx<'a>,
    bound: &'a Bound,
    /// The kernel's instance.
    k: Kernel,
    /// The dirty word, with [`Cx::place`].
    dirty: Option<u32>,
    /// The table words stored on every call.
    each: Vec<TableWord>,
    /// The resident table words, stored when the dirty word says so.
    once: Vec<TableWord>,
}

impl<'a> Site<'a> {
    // TRLC-LINKS: REQ-TC-833, REQ-TC-869, REQ-TC-930
    /// The kernel's instance of `bound` (built with `b`, word 0 of its DM part pointing to
    /// its part in program memory if it has one) and its table words, `resident` ones
    /// apart with [`Cx::place`].
    fn new(b: &mut Builder, cx: &'a Cx<'a>, (bound, resident): (&'a Bound, &[bool])) -> R<Self> {
        if let (true, Some(base)) = (cx.keep.home, cx.place) {
            // Every word of the record is read and written where the kernel keeps it.
            let to = cx
                .record
                .iter()
                .map(|r| (r.0, i64::from(base) + i64::from(r.1)));
            b.moved = Some((cx.inst, to.collect()));
        }
        let k = match cx.place {
            Some(base) => word_at(b, cx.inst, base),
            None => {
                let extra = cx
                    .horizon_base
                    .map_or(0, |_| super::fire::budget_extra_words(cx, Form::Whole));
                let words = Imm::Int(i64::from(bound.inst_words.max(1) + extra));
                b.push((Opcode::Stack, Type::Ptr(Space::Dm)), words, vec![])
            }
        };
        let kk = cx.kernel(b, k);
        if kk.1.is_some() && !(cx.keep.home && cx.place.is_some()) {
            // Word 0 of the DM part: the address of the part in program memory.
            let part = part_word(b, kk, (0, true))?;
            let a = word_at(b, k, 0);
            b.store(a, part);
        }
        let (once, each): (Vec<_>, Vec<_>) = bound
            .tables
            .iter()
            .zip(resident)
            .partition(|(_, r)| cx.place.is_some() && **r);
        Ok(Site {
            cx,
            bound,
            k: kk,
            dirty: cx.place.map(|base| base + bound.inst_words),
            each: each.into_iter().map(|t| t.0.clone()).collect(),
            once: once.into_iter().map(|t| t.0.clone()).collect(),
        })
    }

    // TRLC-LINKS: REQ-TC-833, REQ-TC-869, REQ-TC-900, REQ-TC-930, REQ-TC-1008, REQ-TC-1009
    /// Fills the instance before the call: the table words stored on every call, the other
    /// words of both parts zero, the record's words; the test whether the dirty word is
    /// zero, if any.
    fn setup(&self, b: &mut Builder) -> R<Option<Value>> {
        if !self.cx.keep.home {
            self.prepare(b)?;
        }
        Ok(self.dirty_test(b))
    }

    // TRLC-LINKS: REQ-TC-833, REQ-TC-869, REQ-TC-900, REQ-TC-930, REQ-TC-1009, REQ-TC-1030, REQ-TC-1034
    /// The stores before every call: the table words stored on every call, the other words
    /// of both parts zero, the record's words (copied in; with [`Keep::home`] they are the
    /// kernel's own and neither cleared nor copied).
    fn prepare(&self, b: &mut Builder) -> R<()> {
        let (cx, kk, bound) = (self.cx, self.k, self.bound);
        cx.fill(b, (kk, &self.each), true)?;
        if let Some(hb) = cx
            .horizon_base
            .filter(|_| self.resident_budget_slots().is_empty())
        {
            super::fire::init_horizons(b, cx, (kk, hb));
        }
        let table = self.uncleared();
        let dm = (0..bound.inst_words).filter(|w| *w > 0 || kk.1.is_none());
        let state = dm
            .map(|w| (w, false))
            .chain((0..bound.pm_words).map(|w| (w, true)));
        for w in state.filter(|w| !table.contains(w)) {
            let zero = b.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
            let a = part_word(b, kk, w)?;
            b.store(a, zero);
        }
        if !cx.keep.home && !cx.keep.through {
            copy(b, cx, (kk, true))?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-833, REQ-TC-1009, REQ-TC-1030, REQ-TC-1034
    /// The words of the kernel's instance that the stores before a call do not clear: the
    /// table words; the record's words (the copy in stores every one of them, or they are
    /// the kernel's own); with a kept record the lane y words of single-word objects
    /// (nothing reads them, clocking.md 4.17, and the instance is the kernel's from call to
    /// call).
    fn uncleared(&self) -> BTreeSet<(u32, bool)> {
        let (cx, bound) = (self.cx, self.bound);
        let mut table: BTreeSet<(u32, bool)> =
            bound.tables.iter().map(|t| (t.word, t.pm)).collect();
        let kept = cx.keep.home || cx.keep.through;
        if kept || super::settings::on("SIR_CLOCK_COPYIN") {
            table.extend(cx.record.iter().map(|(_, at, pm)| (*at, *pm)));
        }
        if kept {
            table.extend(&cx.keep.spare);
        }
        table
    }

    // TRLC-LINKS: REQ-TC-869, REQ-TC-1008
    /// The test whether the dirty word is zero (or a watched word changed), if any.
    fn dirty_test(&self, b: &mut Builder) -> Option<Value> {
        let cx = self.cx;
        self.dirty.map(|d| {
            let a = word_at(b, cx.inst, d);
            let v = b.push((Opcode::Load, Type::I32), Imm::None, vec![a]);
            let zero = b.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
            if cx.fire.watch.is_empty() {
                return b.push((Opcode::Cmp, Type::I1), Imm::Cond(Cond::Eq), vec![v, zero]);
            }
            // Dirty (zero), or a watched word is not as at the last refill: the dirty word
            // is 0 or 1, so `dirty ^ 1` is not zero exactly when it is dirty.
            let one = b.push((Opcode::Const, Type::I32), Imm::Int(1), vec![]);
            let mut acc = b.push((Opcode::Xor, Type::I32), Imm::None, vec![v, one]);
            for (w, at) in &cx.fire.watch {
                let a = word_at_i64(b, cx.inst, *w);
                let now = b.push((Opcode::Load, Type::I32), Imm::None, vec![a]);
                let s = word_at(b, cx.inst, *at);
                let then = b.push((Opcode::Load, Type::I32), Imm::None, vec![s]);
                let diff = b.push((Opcode::Xor, Type::I32), Imm::None, vec![now, then]);
                acc = b.push((Opcode::Or, Type::I32), Imm::None, vec![acc, diff]);
            }
            b.push(
                (Opcode::Cmp, Type::I1),
                Imm::Cond(Cond::Ne),
                vec![acc, zero],
            )
        })
    }

    // TRLC-LINKS: REQ-TC-869, REQ-TC-1008, REQ-TC-1030, REQ-TC-1034
    /// With a dirty word: the code that stores the resident table words and sets the dirty
    /// word to one.
    fn refill(&self, b: &mut Builder) -> R<Option<Vec<Inst>>> {
        let Some(d) = self.dirty else {
            return Ok(None);
        };
        if self.cx.keep.home {
            // The program's words are the record's values: into the kernel's instance,
            // where it keeps them until they are taken back (clocking.md 4.31).
            let moved = b.moved.take();
            copy(b, self.cx, (self.k, true))?;
            b.moved = moved;
            if let (k, Some(_)) = self.k {
                // Word 0 of the DM part: the address of the part in program memory, which
                // the environment writes before the first call and nothing after it.
                let part = part_word(b, self.k, (0, true))?;
                let a = word_at(b, k, 0);
                b.store(a, part);
            }
        }
        if self.cx.keep.through {
            // The program's words are current: into the kernel's instance, where they stay
            // until the next refill; every call writes the stored ones back.
            copy(b, self.cx, (self.k, true))?;
        }
        self.cx.fill(b, (self.k, &self.once), true)?;
        if let Some(hb) = self
            .cx
            .horizon_base
            .filter(|_| !self.resident_budget_slots().is_empty())
        {
            super::fire::init_horizons(b, self.cx, (self.k, hb));
        }
        let a = word_at(b, self.cx.inst, d);
        let one = b.push((Opcode::Const, Type::I32), Imm::Int(1), vec![]);
        b.store(a, one);
        for (w, at) in &self.cx.fire.watch {
            let a = word_at_i64(b, self.cx.inst, *w);
            let now = b.push((Opcode::Load, Type::I32), Imm::None, vec![a]);
            let s = word_at(b, self.cx.inst, *at);
            b.store(s, now);
        }
        Ok(Some(std::mem::take(&mut b.insts)))
    }

    // TRLC-LINKS: REQ-TC-833, REQ-TC-837, REQ-TC-900, REQ-TC-942
    /// The kernel's call with the pointers and count of entry `e` and the outside values
    /// `env`, and the record's words copied back; returns the call's argument types and the
    /// `elapsed` return value when the plan tracks elapsed / budget.
    fn call(&self, b: &mut Builder, (e, env): (&Entry, &[Value])) -> R<(Vec<Type>, Option<Value>)> {
        let cx = self.cx;
        if cx.keep.home {
            // After the refill, which takes the record into the kernel's instance: the words
            // stored on every call may read it there. The refill's values are in its block.
            b.forget();
            self.prepare(b)?;
        }
        let ptrs: Vec<Value> = e.ptrs.iter().map(|p| p.0).collect();
        let count = match cx.skew {
            Some(sk) => {
                emit_ahead(b, (cx, self.k), (&ptrs, 0))?;
                let sub = b.push(
                    (Opcode::Const, Type::I32),
                    Imm::Int(i64::from(sk.tail)),
                    vec![],
                );
                b.push((Opcode::Sub, Type::I32), Imm::None, vec![e.left, sub])
            }
            None => e.left,
        };
        let inst = cx.reads_inst.then_some(cx.inst);
        let mut args: Vec<Value> = [Some(self.k.0), inst]
            .into_iter()
            .flatten()
            .chain(ptrs)
            .collect();
        args.push(count);
        // Unused argument words up to the first stack word: every outside value is in the
        // caller's frame, none in a register the kernel would have to keep.
        while !env.is_empty() && args.len() < ARG_REGS {
            args.push(b.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]));
        }
        args.extend(env);
        let tys: Vec<Type> = args.iter().map(|a| b.f.ty(*a)).collect();
        let elapsed = cx.plan.has_lazy().then(|| b.f.new_value(Type::I32));
        b.insts.push(Inst {
            result: elapsed,
            ty: elapsed.map(|_| Type::I32),
            op: Opcode::Call,
            flags: Flags::default(),
            imm: Imm::Sym(self.bound.kernel.clone(), 0),
            args,
        });
        if cx.keep.through {
            copy_back_stored(b, cx, self.k)?;
        } else if !cx.keep.home {
            copy(b, cx, (self.k, false))?;
        }
        Ok((tys, elapsed))
    }

    // TRLC-LINKS: REQ-TC-942
    /// Resident table slots in `self.once` holding the carried budget coefficient word.
    fn resident_budget_slots(&self) -> Vec<(u32, bool)> {
        let Some(&Node::Word(ix)) = self.cx.plan.budget.map(|n| self.cx.plan.dag.node(n)) else {
            return Vec::new();
        };
        self.once
            .iter()
            .filter(|t| t.value == Some(Ref::Coef(ix)))
            .map(|t| (t.word, t.pm))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-942
    /// Decrements every resident budget slot in `slots` by `elapsed`.
    fn decrement_budget(&self, b: &mut Builder, slots: &[(u32, bool)], elapsed: Value) -> R<()> {
        for &slot in slots {
            let a = part_word(b, self.k, slot)?;
            let cur = b.push((Opcode::Load, Type::I32), Imm::None, vec![a]);
            let next = b.push((Opcode::Sub, Type::I32), Imm::None, vec![cur, elapsed]);
            b.store(a, next);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-942
    /// Builds the `elapsed > 0` test (appended to `b`) and the commit instructions
    /// (lazy counters `c += elapsed`, lazy latches `w = k[coef]`, and resident budget word
    /// decrement `D -= elapsed`) when any of them are present.
    fn commit(&self, b: &mut Builder, elapsed: Value) -> R<Option<(Value, Vec<Inst>)>> {
        let cx = self.cx;
        let res_budget = self.resident_budget_slots();
        let nothing = cx.plan.lazy_counters.is_empty()
            && cx.plan.lazy_latches.is_empty()
            && res_budget.is_empty();
        if nothing {
            return Ok(None);
        }
        let zero = b.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
        let gt = b.push(
            (Opcode::Cmp, Type::I1),
            Imm::Cond(Cond::Gt),
            vec![elapsed, zero],
        );
        let before = std::mem::take(&mut b.insts);
        emit_counter_commits(b, &cx.plan.lazy_counters, elapsed);
        emit_latch_commits(b, (cx, self.k, &self.bound.tables))?;
        self.decrement_budget(b, &res_budget, elapsed)?;
        if let Some(hb) = cx.horizon_base.filter(|_| !res_budget.is_empty()) {
            super::fire::advance_epoch_on_commit(b, (self.k, hb), elapsed);
        }
        let commit_insts = std::mem::replace(&mut b.insts, before);
        Ok(Some((gt, commit_insts)))
    }

    // TRLC-LINKS: REQ-TC-869
    /// With a dirty word: the code of the fallback loop's entry that clears it.
    fn clear(&self, b: &mut Builder) -> Option<Vec<Inst>> {
        let d = self.dirty?;
        let a = word_at(b, self.cx.inst, d);
        let zero = b.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
        b.store(a, zero);
        Some(std::mem::take(&mut b.insts))
    }
}

// TRLC-LINKS: REQ-TC-900, REQ-TC-930
/// The record's words of `cx` copied into the kernel's instance at `k` (`into`), or back
/// into the program's instance.
fn copy(b: &mut Builder, cx: &Cx, (k, into): (Kernel, bool)) -> R<()> {
    for (w, at, pm) in &cx.record {
        let key: Key = (Root::Val(cx.inst), *w);
        let ty = cx.lf.word_ty[&key];
        let (home, own) = (b.address(&key), part_word(b, k, (*at, *pm))?);
        let (from, to) = if into { (home, own) } else { (own, home) };
        let v = b.push((Opcode::Load, ty), Imm::None, vec![from]);
        b.store(to, v);
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-1171, REQ-TC-1172
/// The record's words of `cx` that the loop stores ([`Cx::stored`]) copied back from the
/// kernel's instance at `k` into the program's, after a call of a kernel that keeps its
/// record ([`Keep::through`]); each shadow of such a word stored from the same value
/// ([`fused_shadow`]).
fn copy_back_stored(b: &mut Builder, cx: &Cx, k: Kernel) -> R<()> {
    for (w, at, pm) in cx.record.iter().filter(|r| cx.stored(r.0)) {
        let key: Key = (Root::Val(cx.inst), *w);
        let ty = cx.lf.word_ty[&key];
        let (home, own) = (b.address(&key), part_word(b, k, (*at, *pm))?);
        let v = b.push((Opcode::Load, ty), Imm::None, vec![own]);
        b.store(home, v);
        let shadows = cx.plan.shadows.iter().filter(|(_, h)| *h == key);
        for (shadow, _) in shadows.filter(|s| fused_shadow(cx, s)) {
            let to = b.address(shadow);
            b.store(to, v);
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-1172
/// Whether shadow `(shadow, home)` of `cx` is stored where the record is copied back
/// ([`copy_back_stored`]) and not after the commits ([`shadows`]): the kernel writes its
/// record through, the shadows are stored after every call (not lazy), the home is a record
/// word the loop stores, and no lazy commit stores the shadow (the commits store no record
/// word, [`keeps_through`]), so the home's value then is the one after the commits.
fn fused_shadow(cx: &Cx, (shadow, home): &(Key, Key)) -> bool {
    if !cx.keep.through || cx.keep.lazy_shadows {
        return false;
    }
    let copied = home.0 == Root::Val(cx.inst) && cx.copied_back(home.1);
    copied && !committed(cx).contains(shadow)
}

// TRLC-LINKS: REQ-TC-1170, REQ-TC-1172
/// The words the lazy commits of `cx` store after a call: its lazy counters and latches.
fn committed(cx: &Cx) -> BTreeSet<Key> {
    let latches = cx.plan.lazy_latches.iter().map(|(k, _)| k);
    let words = cx.plan.lazy_counters.iter().chain(latches);
    words.cloned().collect()
}

// TRLC-LINKS: REQ-TC-900
/// Function `c` of the exact iteration of `cx` with its accesses of the record's words in
/// the kernel's instance (at `base` in the program's instance, parameter 0) instead of
/// the program's: during a call they are the kernel's words.
fn redirect(c: &mut Function, cx: &Cx, base: u32) -> R<()> {
    let at: BTreeMap<i64, (u32, bool)> = cx.record.iter().map(|r| (r.0, (r.1, r.2))).collect();
    let facts = AddrFacts::new(c);
    let p0 = c.params()[0];
    for b in 0..c.blocks.len() {
        let insts = std::mem::take(&mut c.blocks[b].insts);
        let mut out = Vec::with_capacity(insts.len());
        for mut i in insts {
            let Some(word) = record_word((c, &facts), &at, &i)? else {
                out.push(i);
                continue;
            };
            let (a, reach) = reach_word(c, (cx, base, p0), word)?;
            i.args[0] = a;
            out.extend(reach);
            out.push(i);
        }
        c.blocks[b].insts = out;
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-900, REQ-TC-931
/// The record word (its word in the kernel's part, and whether that part is in program
/// memory) that load or store `i` of `c` accesses, or `None` for an access of none.
fn record_word(
    (c, facts): (&Function, &AddrFacts),
    at: &BTreeMap<i64, (u32, bool)>,
    i: &Inst,
) -> R<Option<(u32, bool)>> {
    let words = match i.op {
        Opcode::Load => i.ty.map_or(1, |t| t.words()),
        Opcode::Store => c.ty(i.args[1]).words(),
        _ => 0,
    };
    let key = (words > 0).then(|| facts.key_of(i.args[0]));
    let Some((_, w)) = key.filter(|k| k.0 == Root::Val(c.params()[0])) else {
        return Ok(None);
    };
    let own: Vec<Option<&(u32, bool)>> = (w..w + words as i64).map(|k| at.get(&k)).collect();
    if own.iter().all(Option::is_none) {
        return Ok(None);
    }
    let first = own[0].copied();
    let apart = own
        .iter()
        .enumerate()
        .any(|(n, o)| o.copied() != first.map(|f| (f.0 + n as u32, f.1)));
    match first.filter(|_| !apart) {
        Some(f) => Ok(Some(f)),
        None => Err("an access of the record's words that is not one of them".into()),
    }
}

// TRLC-LINKS: REQ-TC-900, REQ-TC-931
/// The address of record word `(first, pm)` of the kernel's instance (at `base` in the
/// program's instance `p0`, its part in program memory as `cx.pm` says) and the
/// instructions that compute it.
fn reach_word(
    c: &mut Function,
    (cx, base, p0): (&Cx, u32, Value),
    (first, pm): (u32, bool),
) -> R<(Value, Vec<Inst>)> {
    let dm = Type::Ptr(Space::Dm);
    match (pm, cx.pm) {
        (false, _) => {
            let (off, ci) = num_inst(c, i64::from(base) + i64::from(first));
            let (a, ai) = add_inst(c, (p0, dm), off);
            Ok((a, vec![ci, ai]))
        }
        (true, Some((word, part))) => {
            // The reserve's part in program memory, as word `word` points to it.
            let pmt = Type::Ptr(Space::Pm);
            let (off, ci) = num_inst(c, i64::from(word));
            let (a, ai) = add_inst(c, (p0, dm), off);
            let ptr = c.new_value(pmt);
            let load = inst((ptr, pmt), Opcode::Load, (Imm::None, vec![a]));
            let (off2, ci2) = num_inst(c, i64::from(part) + i64::from(first));
            let (b2, bi) = add_inst(c, (ptr, pmt), off2);
            Ok((b2, vec![ci, ai, load, ci2, bi]))
        }
        (true, None) => Err("a record word in a part in program memory that is not".into()),
    }
}

/// A new constant `n` of `c` and its instruction.
// TRLC-LINKS: REQ-TC-900
fn num_inst(c: &mut Function, n: i64) -> (Value, Inst) {
    let r = c.new_value(Type::I32);
    (
        r,
        inst((r, Type::I32), Opcode::Const, (Imm::Int(n), vec![])),
    )
}

/// A new address `p` + `off` of type `ty` in `c` and its instruction.
// TRLC-LINKS: REQ-TC-900
fn add_inst(c: &mut Function, (p, ty): (Value, Type), off: Value) -> (Value, Inst) {
    let a = c.new_value(ty);
    (a, inst((a, ty), Opcode::PtrAdd, (Imm::None, vec![p, off])))
}

// TRLC-LINKS: REQ-TC-833
/// Each shadow word of the loop of `cx` = its home word; none with lazy shadows
/// ([`Keep::lazy_shadows`]), and none stored where the record is copied back
/// ([`fused_shadow`]).
fn shadows(b: &mut Builder, cx: &Cx) {
    if cx.keep.lazy_shadows {
        return;
    }
    let rest = cx.plan.shadows.iter().filter(|s| !fused_shadow(cx, s));
    for (shadow, home) in rest {
        let ty = cx.lf.word_ty[home];
        let (from, to) = (b.address(home), b.address(shadow));
        let v = b.push((Opcode::Load, ty), Imm::None, vec![from]);
        b.store(to, v);
    }
}

// TRLC-LINKS: REQ-TC-833
/// Sets the instructions and the terminator of block `b` of `f`.
fn put(f: &mut Function, b: Block, (insts, term): Code) {
    (f.block_mut(b).insts, f.block_mut(b).term) = (insts, term);
}

// TRLC-LINKS: REQ-TC-837
/// The stack argument word of the kernel's call at which the outside values of the exact
/// iteration start, for a kernel of `pointers` pointers: behind its instance, the
/// pointers and the count, and not in an argument register.
fn env_word(pointers: usize) -> u32 {
    (pointers + 2).saturating_sub(ARG_REGS) as u32
}

// TRLC-LINKS: REQ-TC-837
/// Table words that stand for every coefficient word of the plan of `cx`: what the exact
/// iteration of any kernel of the loop may have to store again, so the outside values it
/// reads are known before there is a kernel.
fn every_coef(cx: &Cx) -> Vec<TableWord> {
    let word = |(ix, (_, ty)): (usize, (&table::Coef, Type))| TableWord {
        word: ix as u32,
        pm: false,
        value: Some(Ref::Coef(ix as u32)),
        int: ty != Type::F32,
    };
    cx.plan.coefs().enumerate().map(word).collect()
}

// TRLC-LINKS: REQ-TC-833
/// Instructions of one iteration of the loop as it is (constants and addresses aside).
fn today(f: &Function, lf: &Lifted) -> usize {
    let insts = lf.l.body.iter().flat_map(|b| &f.blocks[*b].insts);
    insts
        .filter(|i| !matches!(i.op, Opcode::Const | Opcode::PtrAdd))
        .count()
}

/// Names of what a bound loop adds.
pub(super) struct Names {
    /// The kernel's name (its symbol has a leading underscore).
    pub kernel: String,
    /// The guard routine's symbol.
    pub routine: String,
    /// The exact iteration's function.
    pub exact: String,
}

impl Names {
    // TRLC-LINKS: REQ-TC-833
    /// The names for loop `header` of function `f`.
    pub(super) fn of(f: &Function, header: usize) -> Names {
        let name: String = f.name.chars().filter(char::is_ascii_alphanumeric).collect();
        let base = format!("ck{name}_{header}");
        Names {
            routine: format!("_{base}_cold"),
            exact: format!("_{base}_exact"),
            kernel: base,
        }
    }

    // TRLC-LINKS: REQ-TC-1053, REQ-TC-1054
    /// The names of the loop's kernel while its modes are off (clocking.md 4.33).
    pub(super) fn quiet(&self) -> Names {
        let base = format!("{}q", self.kernel);
        Names {
            routine: format!("_{base}_cold"),
            exact: format!("_{base}_exact"),
            kernel: base,
        }
    }
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-942
/// What the module gets for a bound loop: the exact iteration `cold`, the kernel (called
/// with arguments of types `params` and return `ret`) as an external, the assembly, and
/// what the `init` functions take back for it (`back`, when not empty).
fn added(
    bound: Bound,
    (cold, params, ret): (Function, Vec<Type>, Option<Type>),
    back: &super::resident::TakeBack,
) -> Added {
    let sig = Sig {
        params,
        ret,
        variadic: false,
    };
    let externs = vec![Extern::Func(bound.kernel.clone(), sig)];
    let mut cold = cold;
    cold.attrs.fire_scratch = bound.scratch;
    Added {
        funcs: vec![cold],
        globals: Vec::new(),
        externs,
        asm: vec![bound.asm],
        dirty: Vec::new(),
        back: (!back.is_empty())
            .then(|| back.clone())
            .into_iter()
            .collect(),
        fills: Vec::new(),
    }
}

/// A planned loop with its kernel description and names.
pub(super) struct Job<'a> {
    pub lf: &'a Lifted,
    pub plan: &'a Plan,
    pub desc: &'a KernelDesc,
    pub names: &'a Names,
    pub fast_fire: bool,
    pub slice: bool,
    pub rest_eq: bool,
    /// The loop has another kernel already: this one runs only while its modes are off
    /// (clocking.md 4.33).
    pub alt: Option<&'a Alt>,
}

/// What a loop's second kernel knows of the first (clocking.md 4.33, REQ-TC-1053).
pub(super) struct Alt {
    /// The modes: the kernel runs only while they are off at the call's entry, else the
    /// loop takes what the preheader did before (the other kernel or the plain loop).
    pub on: table::ModeDnf,
    /// The other kernel's dirty words: its resident words were computed from words this
    /// kernel's calls change, so they are cleared before it runs.
    pub dirty: Vec<u32>,
    /// The block with what the preheader did after the first binding ([`reopen`]).
    pub other: Block,
    /// The other kernel's symbol.
    pub kernel: String,
    /// What the other kernel keeps for the program between calls ([`other_back`]).
    pub back: super::resident::TakeBack,
    /// The other kernel's refills ([`Added::fills`]): this kernel's dirty word is cleared
    /// there instead of on every call of the other one (clocking.md 4.37).
    pub fills: Vec<Block>,
    /// The blocks the other kernel's binding added ([`super::resident::Loop::sibling`]).
    pub sibling: BTreeSet<usize>,
    /// The resume block (clocking.md 4.36): the loop's preheader end, with the first sample
    /// as its parameter. When this kernel leaves with samples left, the loop enters it again
    /// from the first sample not done, and the other kernel (the modes are on) runs them.
    pub resume: Option<Block>,
    /// This kernel's leave word: the force's coefficient word ([`super::modes::Quiet`]).
    pub leave: Option<u32>,
}

// TRLC-LINKS: REQ-TC-1053
/// Moves the end of the preheader of `lf`'s loop, as a binding left it, into a block of
/// its own and gives the preheader back its branch `enter` into the loop (the one it had
/// before that binding), so that a second binding finds the loop as the first did; the
/// block, which the second binding's fallback enters ([`Alt::other`]).
pub(super) fn reopen(f: &mut Function, lf: &Lifted, enter: Term) -> Block {
    let pre = lf.l.pre;
    let other = f.add_block();
    let bound = std::mem::replace(&mut f.blocks[pre].term, enter);
    put(f, other, (Vec::new(), bound));
    other
}

// TRLC-LINKS: REQ-TC-839, REQ-TC-862
/// The instance words the rest of the iteration of `job` after the hot one needs as the
/// iteration found them although the hot iteration overwrites them, and what that rest
/// reads and writes of the loop's memory.
///
/// With the rest from the equations (`job.rest_eq`, clocking.md 4.28) the binding takes
/// the shorter of it and the copy of the blocks, which it knows only with the table words
/// it binds: the words and accesses are those of both, so the description holds for
/// either.
pub(super) fn rest_of(f: &Function, job: &Job) -> R<(Vec<i64>, Touched)> {
    let mut cx = Cx::new(f, (job.lf, job.plan), job.desc)?;
    cx.fire.slice = job.slice;
    let shape = (job.names.exact.as_str(), true, Form::Rest(None));
    let tables = every_coef(&cx);
    let probe = exact_for((f, &cx), shape, (&tables, job.fast_fire))?;
    let mut old: BTreeSet<i64> = probe.old.into_keys().collect();
    let mut touched = probe.touched;
    if job.rest_eq && job.fast_fire {
        (cx.fire.rest_eq, cx.fire.rest_only) = (true, true);
        let eq = exact_for((f, &cx), shape, (&tables, true))?;
        old.extend(eq.old.into_keys());
        touched.reads.extend(eq.touched.reads);
        touched.writes.extend(eq.touched.writes);
        touched.all |= eq.touched.all;
    }
    Ok((old.into_iter().collect(), touched))
}

// TRLC-LINKS: REQ-TC-930
/// The place of the kernel's part in program memory, `words` of the instance's part
/// `room` (its word in the instance and its first word): `None` without one. Only a
/// `resident` kernel's instance has one.
fn place_pm(
    (f, lf): (&Function, &Lifted),
    room: Option<super::resident::PmRoom>,
    (words, resident): (u32, bool),
) -> R<Option<(u32, u32)>> {
    match (words, resident) {
        (0, _) => return Ok(None),
        (_, false) => {
            return Err("a part in program memory for an instance that is not resident".into())
        }
        _ => {}
    }
    let room = room.ok_or("no part in program memory")?;
    let part = super::resident::take_pm(words).filter(|p| *p == room.base);
    let part = part.ok_or("the kernel's part in program memory is not where it said")?;
    let note = format!(
        "the kernel's instance has words {part}..{} of the part in program memory",
        part + words
    );
    super::trace(f, lf.l.header, &note);
    Ok(Some((room.at, part)))
}

// TRLC-LINKS: REQ-TC-869, REQ-TC-1008
/// Reserves `bound.inst_words + 1` words (plus incremental horizon storage when it fits)
/// in the resident reserve and returns `(base, has_horizons)`.
fn take_resident_slot(cx: &Cx, bound: &Bound, (form, watch): (Form, u32)) -> R<(u32, bool)> {
    let extra = super::fire::budget_extra_words(cx, form);
    let with_extra = extra
        .checked_add(bound.inst_words + 1 + watch)
        .filter(|_| extra > 0)
        .and_then(super::resident::take);
    match with_extra {
        Some(base) => Ok((base, true)),
        None => Ok((
            super::resident::take(bound.inst_words + 1 + watch)
                .ok_or("the kernel's instance does not fit the reserve")?,
            false,
        )),
    }
}

// TRLC-LINKS: REQ-TC-869
/// Logs resident instance placement and per-call table words to `super::trace`.
fn trace_resident(
    (f, lf): (&Function, &Lifted),
    (base, tables): (u32, &[TableWord]),
    resident: &[bool],
) {
    let n = resident.iter().filter(|r| **r).count();
    let note = format!(
        "the kernel's instance is words {base}.. of the instance, {n} of {} table words resident",
        tables.len()
    );
    super::trace(f, lf.l.header, &note);
    let each: Vec<String> = tables
        .iter()
        .zip(resident)
        .filter(|t| !*t.1)
        .filter_map(|t| t.0.value.as_ref().map(Ref::text))
        .collect();
    super::trace(
        f,
        lf.l.header,
        &format!("stored on every call: {}", each.join(" ")),
    );
}

// TRLC-LINKS: REQ-TC-869, REQ-TC-1007, REQ-TC-1008
/// Places the instance of kernel `bound` of `job` in the reserve (`reserve`: where the
/// request said it would be) and sets [`Cx::place`]; its dirty words and which of its
/// table words are resident.
fn reside(
    f: &Function,
    cx: &mut Cx,
    (job, bound, reserve, form): (&Job, &Bound, Option<(u32, u32)>, Form),
) -> R<(Vec<u32>, Vec<bool>)> {
    let lf = job.lf;
    let lp = super::resident::Loop {
        f,
        lf,
        plan: job.plan,
        inst: cx.inst,
        facts: AddrFacts::new(f),
        sibling: job.alt.map(|a| a.sibling.clone()).unwrap_or_default(),
    };
    let below = f.attrs.reserve.map_or(0, |r| i64::from(r.off));
    let foreign = lp.foreign();
    let stays = |t: &TableWord| lp.watched(t.value.as_ref(), (&foreign, below));
    let stays: Vec<Option<BTreeSet<i64>>> = bound.tables.iter().map(stays).collect();
    let watch: BTreeSet<i64> = stays.iter().flatten().flatten().copied().collect();
    let resident: Vec<bool> = stays.iter().map(Option::is_some).collect();
    let (base, has_horizons) = take_resident_slot(cx, bound, (form, watch.len() as u32))?;
    if reserve.is_some_and(|r| r.0 != base) {
        return Err("the kernel's instance is not where the reserve said".into());
    }
    cx.place = Some(base);
    let extra = match has_horizons {
        true => {
            cx.horizon_base = Some(bound.inst_words + 1);
            super::fire::budget_extra_words(cx, form)
        }
        false => 0,
    };
    let snap = base + bound.inst_words + 1 + extra;
    cx.fire.watch = watch.iter().zip(snap..).map(|(w, at)| (*w, at)).collect();
    let dirty = vec![base + bound.inst_words];
    trace_resident((f, lf), (base, &bound.tables), &resident);
    trace_reasons((&lp, &foreign, below), (&bound.tables, &resident), &watch);
    Ok((dirty, resident))
}

// TRLC-LINKS: REQ-TC-869, REQ-TC-1008
/// `SIR_CLOCK_TRACE`: the words other code may change that resident table words watch,
/// and why each table word that is not resident is not.
fn trace_reasons(
    (lp, foreign, below): (&super::resident::Loop, &super::resident::Writes, i64),
    (tables, resident): (&[TableWord], &[bool]),
    watch: &BTreeSet<i64>,
) {
    if std::env::var_os("SIR_CLOCK_TRACE").is_none() {
        return;
    }
    let (f, header) = (lp.f, lp.lf.l.header);
    if !watch.is_empty() {
        let note = format!("resident table words watch words {watch:?} of other code");
        super::trace(f, header, &note);
    }
    for (t, _) in tables.iter().zip(resident).filter(|t| !*t.1) {
        let why = lp.why_not(t.value.as_ref(), (foreign, below));
        super::trace(f, header, &format!("not resident: {} {why}", t.word));
    }
}

// TRLC-LINKS: REQ-TC-1030, REQ-TC-1031, REQ-TC-1032, REQ-TC-1033
/// Whether the record's words live in the kernel's instance from call to call
/// ([`Keep::home`], `SIR_CLOCK_HOME`) and whether the shadows wait ([`Keep::lazy_shadows`],
/// `SIR_CLOCK_LAZY_SHADOWS`), and what the fallback loop and the `init` functions then
/// take back ([`Keep::back`]; clocking.md 4.31). Both need the kernel's instance in the
/// reserve (its dirty word says whether the kernel keeps the words), no skew tail (the
/// tail runs the loop on the program's words) and the words the loop's alone between
/// `init` functions ([`super::resident::Loop::owned`]). A record kept in the kernel's
/// instance needs no watched word (a refill for a watched word would take the program's
/// words in again) and no part of it in program memory. A shadow that a table word
/// stored on every call reads keeps its stores.
fn plan_take_back((f, job): (&Function, &Job), cx: &mut Cx, (bound, resident): (&Bound, &[bool])) {
    let Some(base) = cx.place.filter(|_| cx.skew.is_none()) else {
        return;
    };
    let lp = super::resident::Loop {
        f,
        lf: job.lf,
        plan: job.plan,
        inst: cx.inst,
        facts: AddrFacts::new(f),
        sibling: job.alt.map(|a| a.sibling.clone()).unwrap_or_default(),
    };
    let trace = |why: String| super::trace(f, job.lf.l.header, &why);
    cx.keep.home = keeps_record(&lp, cx).map_err(trace).is_ok();
    cx.keep.through = !cx.keep.home && keeps_through(&lp, cx).map_err(trace).is_ok();
    if cx.keep.through {
        let back = cx.record.iter().filter(|r| cx.stored(r.0)).count();
        trace(format!(
            "the kernel keeps its record of {} words, {back} written through after each call",
            cx.record.len()
        ));
    }
    cx.keep.lazy_shadows = keeps_shadows(&lp, cx, (bound, resident))
        .map_err(trace)
        .is_ok();
    cx.keep.back = take_back_of(cx, base + bound.inst_words, base);
    if !cx.keep.back.is_empty() {
        let (words, shadows) = (cx.keep.back.words.len(), cx.keep.back.shadows.len());
        trace(format!(
            "the kernel keeps {words} record words and {shadows} shadows from call to call"
        ));
    }
}

// TRLC-LINKS: REQ-TC-1030, REQ-TC-1033
/// Whether the record's words of `cx` may live in the kernel's instance ([`plan_take_back`]);
/// `Err`: why not.
fn keeps_record(lp: &super::resident::Loop, cx: &Cx) -> R<()> {
    if !super::settings::on("SIR_CLOCK_HOME") || cx.record.is_empty() {
        return Err("the record is copied: no record kept".into());
    }
    let dm = cx
        .record
        .iter()
        .all(|r| !r.2 && cx.word_type(r.0).is_some());
    if !dm || !cx.fire.watch.is_empty() {
        return Err("the record is copied: a word in program memory or a watched word".into());
    }
    let words: BTreeSet<i64> = cx.record.iter().map(|r| r.0).collect();
    lp.owned(&words)
        .map_err(|why| format!("the record is copied: {why}"))
}

// TRLC-LINKS: REQ-TC-1170
/// Whether the record's words of `cx` may stay in the kernel's instance from call to call,
/// written through to the program's ([`Keep::through`], clocking.md 4.40): only the loop
/// (its kernel and exact iteration) and the `init` functions change them. No other
/// function stores one or passes out its address, the loop's function stores none outside
/// the loop (the binding's shadows and lazy commits among those stores) and gives the
/// instance to no call there. Other code may read them: the program's words are current
/// after every call. A refill (the dirty word zero: before the first call, after an `init`
/// function, the fallback loop or the loop's other kernel; or a watched word changed)
/// copies them in again. `Err`: why not.
fn keeps_through(lp: &super::resident::Loop, cx: &Cx) -> R<()> {
    if !super::settings::on("SIR_CLOCK_WRITE_THROUGH") || cx.record.is_empty() {
        return Err("the record is copied in on every call: not written through".into());
    }
    if cx.record.iter().any(|r| cx.word_type(r.0).is_none()) {
        return Err("the record is copied in on every call: a word of no known type".into());
    }
    let foreign = lp.foreign();
    let committed = committed(cx);
    let other = |w: &i64| foreign.has(*w) || committed.contains(&(Root::Val(cx.inst), *w));
    match cx.record.iter().find(|r| other(&r.0)) {
        Some(r) => Err(format!(
            "the record is copied in on every call: other code may change word {}",
            r.0
        )),
        None => Ok(()),
    }
}

// TRLC-LINKS: REQ-TC-1031, REQ-TC-1033
/// Whether the shadows of `cx` may wait for the code that reads them ([`plan_take_back`]):
/// no table word stored on every call (`resident` false) reads one; `Err`: why not.
fn keeps_shadows(
    lp: &super::resident::Loop,
    cx: &Cx,
    (bound, resident): (&Bound, &[bool]),
) -> R<()> {
    let shadows = &cx.plan.shadows;
    let on_inst = |k: &Key| k.0 == Root::Val(cx.inst) && cx.word_type(k.1).is_some();
    let fine = shadows.iter().all(|(s, h)| on_inst(s) && on_inst(h));
    if !super::settings::on("SIR_CLOCK_LAZY_SHADOWS") || shadows.is_empty() || !fine {
        return Err("shadows stored: none to keep".into());
    }
    let words: BTreeSet<i64> = shadows.iter().map(|(s, _)| s.1).collect();
    let mut each = bound.tables.iter().zip(resident).filter(|t| !*t.1);
    if each.any(|t| lp.reads_any(t.0.value.as_ref(), &words)) {
        return Err("shadows stored: a table word reads one".into());
    }
    lp.owned(&words)
        .map_err(|why| format!("shadows stored: {why}"))
}

// TRLC-LINKS: REQ-TC-1032
/// What the fallback loop and the `init` functions take back for the kernel of `cx` at
/// `base` in the program's instance, with its dirty word `dirty` ([`Keep::back`]).
fn take_back_of(cx: &Cx, dirty: u32, base: u32) -> super::resident::TakeBack {
    let mut back = super::resident::TakeBack {
        dirty,
        ..Default::default()
    };
    if cx.keep.home {
        let at = |r: &(i64, u32, bool)| i64::from(base) + i64::from(r.1);
        let words = cx.record.iter();
        back.words = words
            .filter_map(|r| Some((at(r), r.0, cx.word_type(r.0)?)))
            .collect();
    }
    if cx.keep.lazy_shadows {
        let pairs = cx.plan.shadows.iter();
        back.shadows = pairs
            .filter_map(|(s, h)| Some((h.1, s.1, cx.word_type(h.1)?)))
            .collect();
    }
    back
}

// TRLC-LINKS: REQ-TC-869, REQ-TC-900, REQ-TC-930, REQ-TC-942
/// Applies `bound`'s placement (residency, PM part, `elapsed_word`, and record mapping) to
/// `cx`, returning `(dirty_words, resident_table_flags)`.
fn configure_bound(
    (f, job, form): (&Function, &Job, Form),
    cx: &mut Cx,
    (bound, reserve, pm_room): (&Bound, Option<(u32, u32)>, Option<super::resident::PmRoom>),
) -> R<(Vec<u32>, Vec<bool>)> {
    let (dirty, resident) = match bound.resident {
        true => reside(f, cx, (job, bound, reserve, form))?,
        false => {
            if super::fire::budget_extra_words(cx, form) > 0 {
                cx.horizon_base = Some(bound.inst_words.max(1));
            }
            (Vec::new(), vec![false; bound.tables.len()])
        }
    };
    cx.pm = place_pm((f, job.lf), pm_room, (bound.pm_words, bound.resident))?;
    cx.elapsed_word = match cx.plan.has_lazy() {
        true => Some(
            bound
                .elapsed_word
                .ok_or("a tracked kernel without an elapsed word")?,
        ),
        false => None,
    };
    let words = job.desc.record.iter().zip(&bound.record);
    let words =
        words.flat_map(|((x, y), (at, pm))| [Some((*x, *at, *pm)), y.map(|y| (y, at + 1, *pm))]);
    cx.record = words.flatten().collect();
    let single = job.desc.record.iter().zip(&bound.record);
    let single = single.filter(|((_, y), _)| y.is_none());
    cx.keep.spare = single.map(|(_, (at, pm))| (at + 1, *pm)).collect();
    cx.rec_places = bound.rec_places.clone();
    plan_take_back((f, job), cx, (bound, &resident));
    Ok((dirty, resident))
}

// TRLC-LINKS: REQ-TC-833, REQ-TC-834, REQ-TC-839, REQ-TC-942
/// Binds the loop of `job` in `f` to the kernel `make` gives for its description; what the
/// module gets, or why the loop stays as it is (`f` is then unchanged).
pub(super) fn bind(f: &mut Function, job: &Job, make: &mut Maker) -> R<Added> {
    let (lf, names) = (job.lf, job.names);
    let mut cx = Cx::new(f, (lf, job.plan), job.desc)?;
    skew_split_holds(lf, job.desc.skew.as_ref())?;
    (cx.fire.slice, cx.fire.rest_eq) = (job.slice, job.rest_eq);
    let name = names.exact.as_str();
    let form = match job.desc.after {
        true => Form::Rest(Some(&job.desc.old)),
        false => Form::Whole,
    };
    // Without a kernel yet: whether the routine's function can be built at all, and
    // whether it reads outside values that have to be handed over.
    let fast = job.fast_fire;
    let probe = exact_for((f, &cx), (name, true, form), (&every_coef(&cx), fast))?;
    let env = !probe.handed.is_empty();
    let pm_room = super::resident::pm_room(f);
    // A loop a driver's cost decision refused keeps its plain form (no search).
    if super::refused(&names.kernel) {
        return Err(
            "kept as it is: the kernel does not beat the plain loop (the gain decision)".into(),
        );
    }
    let func = f.name.clone();
    let req = Request {
        desc: job.desc,
        routine: &names.routine,
        exact: &names.exact,
        func: &func,
        today: today(f, lf),
        env: env.then(|| env_word(job.desc.pointers.len())),
        reserve: super::resident::room(f),
        reserve_pm: pm_room.map(|r| r.words),
        fast_fire: fast,
        pairs_with: job.alt.map(|a| a.kernel.clone()),
    };
    let bound = make(&req)?;
    let (dirty, resident) =
        configure_bound((f, job, form), &mut cx, (&bound, req.reserve, pm_room))?;
    let mut cold = exact_for((&*f, &cx), (name, env, form), (&bound.tables, fast))?;
    record_exact(f, &cx, &mut cold.func)?;
    let (params, fill) = rewrite(f, &cx, (&bound, &cold.handed, &resident, job.alt))?;
    let ret = cx.plan.has_lazy().then_some(Type::I32);
    let mut added = added(bound, (cold.func, params, ret), &cx.keep.back);
    added.dirty = dirty;
    added.fills.extend(fill);
    Ok(added)
}

// TRLC-LINKS: REQ-TC-1007
/// With a record of the kernel's instance, the exact iteration `exact` reads and writes
/// the hot path's words there ([`redirect`]).
fn record_exact(f: &Function, cx: &Cx, exact: &mut Function) -> R<()> {
    if let (Some(base), false) = (cx.place, cx.record.is_empty()) {
        redirect(exact, cx, base)?;
        let note = format!(
            "the hot path's {} words are a record of the kernel's instance",
            cx.record.len()
        );
        super::trace(f, cx.lf.l.header, &note);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Fast-fire exact iteration and demand-driven table refill (SIR_CLOCK_FAST_FIRE)
// ---------------------------------------------------------------------------

// TRLC-LINKS: REQ-TC-951
/// Builds the routine's exact-iteration function: the existing path when `fast` is false,
/// or the fast-fire path ([`super::fire::exact_fast`]) when `fast` is true.
fn exact_for(
    (f, cx): (&Function, &Cx),
    (name, env, form): (&str, bool, Form),
    (tables, fast): (&[TableWord], bool),
) -> R<Routine> {
    if !fast {
        return exact((f, cx), (name, env, form), tables);
    }
    let mut r = super::fire::exact_fast((f, cx), (name, env, form), tables)?;
    append_ahead_to_routine(&mut r, (f, cx), env)?;
    Ok(r)
}

// ---------------------------------------------------------------------------
// Skew-pair split proof, A(0) / A(k + 1) emission, and tail hand-off
// ---------------------------------------------------------------------------

// TRLC-LINKS: REQ-TC-832, REQ-TC-835, REQ-TC-988
/// Checks that the iteration split (empty when unskewed, [`super::split::Split::for_skew`]
/// when skewed) holds on `lf`.
fn skew_split_holds(lf: &Lifted, skew: Option<&super::kdesc::SkewDesc>) -> R<()> {
    let split = match skew {
        Some(sk) => super::split::Split::for_skew(lf, sk)
            .ok_or("the skewed equations do not match the exact iteration")?,
        None => super::split::Split::default(),
    };
    if !split.holds(lf) {
        return Err("the split of the iteration is not exact".into());
    }
    Ok(())
}

/// Stream base pointers and element offset for ahead evaluation `A(off)`.
struct AheadStreams<'a> {
    ptrs: &'a [Value],
    off: i64,
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-986
/// Root DAG nodes evaluated by A: every ahead state word's next value and every crossing node.
fn ahead_roots(skew: &super::kdesc::SkewDesc) -> Vec<Id> {
    skew.ahead_words
        .iter()
        .map(|w| w.next)
        .chain(skew.objs.iter().map(|o| o.x_node))
        .collect()
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-986, REQ-TC-987
/// Whether leaf value `v` is an outside value (not induction, instance, or a stream base).
fn is_ahead_outside(cx: &Cx, v: Value) -> bool {
    v != cx.count.ind && v != cx.inst && !cx.base(v)
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-986
/// Resolves a `Node::Leaf(v)` inside the ahead cone to the induction offset, stream base, or `v`.
fn eval_ahead_leaf(b: &mut Builder, (cx, st): (&Cx, &AheadStreams<'_>), v: Value) -> Value {
    if v == cx.count.ind {
        return b.push((Opcode::Const, Type::I32), Imm::Int(st.off), vec![]);
    }
    match cx.streams.iter().position(|s| s.0 == v) {
        Some(idx) => st.ptrs[idx],
        None => v,
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-986
/// Evaluates one DAG node `n` in the ahead cone into `b`.
fn eval_ahead_node(
    b: &mut Builder,
    (cx, st): (&Cx, &AheadStreams<'_>),
    (n, val): (Id, &BTreeMap<Id, Value>),
) -> R<Value> {
    let ty = cx.plan.dag.ty(n);
    match cx.plan.dag.node(n).clone() {
        Node::Leaf(v) => Ok(eval_ahead_leaf(b, (cx, st), v)),
        Node::Prev(key) => {
            let a = b.address(&key);
            Ok(b.push((Opcode::Load, ty), Imm::None, vec![a]))
        }
        Node::Op(i, kids) => {
            let r = b.f.new_value(ty);
            let args = kids.iter().map(|c| val[c]).collect();
            b.insts.push(Inst {
                result: Some(r),
                ty: Some(ty),
                args,
                ..i
            });
            Ok(r)
        }
        Node::Word(_) => Err("ahead unit reads a carried coefficient word".into()),
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-986
/// Evaluates the full ahead cone for `roots` into `b`, returning node -> SSA value.
fn eval_ahead_cone(
    b: &mut Builder,
    env: (&Cx, &AheadStreams<'_>),
    roots: &[Id],
) -> R<BTreeMap<Id, Value>> {
    let mut val = BTreeMap::new();
    for n in env.0.plan.dag.cone(roots) {
        let v = eval_ahead_node(b, env, (n, &val))?;
        val.insert(n, v);
    }
    Ok(val)
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-986
/// Loads next-next stream samples at `st.off + 1` for pre-merged `REC.mN` objects.
fn load_ahead_next_samples(
    b: &mut Builder,
    objs: &[super::kdesc::SkewObj],
    st: &AheadStreams<'_>,
) -> BTreeMap<usize, Value> {
    let mut next_samples = BTreeMap::new();
    for so in objs {
        let Some((s, ty)) = so.y_stream else {
            continue;
        };
        next_samples.entry(s).or_insert_with(|| {
            let base = st.ptrs[s];
            let off = b.push((Opcode::Const, Type::I32), Imm::Int(st.off + 1), vec![]);
            let ptr = b.push((Opcode::PtrAdd, b.f.ty(base)), Imm::None, vec![base, off]);
            b.push((Opcode::Load, ty), Imm::None, vec![ptr])
        });
    }
    next_samples
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-986
/// Looks up record object `name`'s `(slot, pm)` placement in `cx.rec_places`.
fn rec_place(cx: &Cx, name: &str) -> R<(u32, bool)> {
    cx.rec_places
        .get(name)
        .copied()
        .ok_or_else(|| format!("missing record object {name}"))
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-986
/// Stores every ahead state word into lane y (`slot + 1`) of its partner's record object.
fn store_ahead_words(
    b: &mut Builder,
    (cx, k): (&Cx, Kernel),
    (words, val): (&[super::kdesc::AheadWord], &BTreeMap<Id, Value>),
) -> R<()> {
    for aw in words {
        let (slot, pm) = rec_place(cx, &aw.obj)?;
        let dst = part_word(b, k, (slot + 1, pm))?;
        b.store(dst, val[&aw.next]);
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-986
/// Stores crossing values (lane x) and optional next-next stream samples (lane y) into `REC`.
fn store_ahead_objs(
    b: &mut Builder,
    (cx, k): (&Cx, Kernel),
    (objs, val, next_samples): (
        &[super::kdesc::SkewObj],
        &BTreeMap<Id, Value>,
        &BTreeMap<usize, Value>,
    ),
) -> R<()> {
    for so in objs {
        let (slot, pm) = rec_place(cx, &so.obj)?;
        let dst_x = part_word(b, k, (slot, pm))?;
        b.store(dst_x, val[&so.x_node]);
        if let Some((s, _)) = so.y_stream {
            let dst_y = part_word(b, k, (slot + 1, pm))?;
            b.store(dst_y, next_samples[&s]);
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-986
/// Emits A(`stream_off`) into `b`: evaluates the ahead cone on current home words and
/// `stream_ptrs[s] + stream_off`, loads any next-next stream sample at `stream_off + 1`,
/// and stores ahead words (`slot + 1`) and crossing/mixed objects into kernel instance `k`.
fn emit_ahead(
    b: &mut Builder,
    (cx, k): (&Cx, Kernel),
    (stream_ptrs, stream_off): (&[Value], i64),
) -> R<()> {
    let Some(skew) = cx.skew else {
        return Ok(());
    };
    let st = AheadStreams {
        ptrs: stream_ptrs,
        off: stream_off,
    };
    let roots = ahead_roots(skew);
    let val = eval_ahead_cone(b, (cx, &st), &roots)?;
    let next_samples = load_ahead_next_samples(b, &skew.objs, &st);
    store_ahead_words(b, (cx, k), (&skew.ahead_words, &val))?;
    store_ahead_objs(b, (cx, k), (&skew.objs, &val, &next_samples))
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-986, REQ-TC-987
/// Outside leaf values referenced by the ahead cone of `roots` in `cx.plan.dag`.
fn ahead_outside_leaves(cx: &Cx, roots: &[Id]) -> Vec<Value> {
    cx.plan
        .dag
        .cone(roots)
        .into_iter()
        .filter_map(|n| match *cx.plan.dag.node(n) {
            Node::Leaf(v) if is_ahead_outside(cx, v) => Some(v),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-986, REQ-TC-987
/// Defines any outside values read by A in `x` (so probes compute `handed` accurately), and
/// after synthesis appends `A(k + 1)` to `after` in the exact-iteration function.
fn emit_ahead_in_exact(x: &mut Exact, after: Block, k: Kernel) -> R<()> {
    let Some(skew) = x.cx.skew else {
        return Ok(());
    };
    for v in ahead_outside_leaves(x.cx, &ahead_roots(skew)) {
        x.define(v)?;
    }
    if x.cx.rec_places.is_empty() {
        return Ok(());
    }
    let stream_ptrs: Vec<Value> = x.cx.streams.iter().map(|s| s.0).collect();
    let insts = {
        let mut b = Builder::outside(&mut x.c, x.cx.lf, x.cx.plan);
        emit_ahead(&mut b, (x.cx, k), (&stream_ptrs, 1))?;
        b.insts
    };
    x.c.block_mut(after).insts.extend(insts);
    Ok(())
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-951, REQ-TC-987
/// Whether outside value `v` of `scope` is purely recomputable from `inst` and constants
/// (mirrors [`Exact::again`]).
fn outside_again(scope: &Scope, cx: &Cx, v: Value) -> bool {
    if v == cx.inst {
        return true;
    }
    let def = scope.def(v).filter(|i| !cx.special(v) && pure(i));
    def.is_some_and(|i| i.args.iter().all(|a| outside_again(scope, cx, *a)))
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-951, REQ-TC-987
/// Loads a non-recomputable outside value `v` from the fast-fire routine's `env` pointer and
/// records `v` in `r.handed`.
fn load_fast_env_outside(r: &mut Routine, v: Value, env: bool) -> R<()> {
    if !env {
        return Err("an outside value the ahead cone brings in".into());
    }
    let ty = r.func.ty(v);
    if ty.words() != 1 {
        return Err("an outside value of more than one word".into());
    }
    let env_ptr = *r.func.blocks[0]
        .params
        .last()
        .ok_or("missing env parameter in fast-fire routine")?;
    let at = Imm::Int(r.handed.len() as i64);
    r.handed.push(v);
    let ptr = Type::Ptr(Space::Dm);
    let k = r.func.new_value(Type::I32);
    let a = r.func.new_value(ptr);
    r.func.blocks[0].insts.extend([
        inst((k, Type::I32), Opcode::Const, (at, vec![])),
        inst((a, ptr), Opcode::PtrAdd, (Imm::None, vec![env_ptr, k])),
        inst((v, ty), Opcode::Load, (Imm::None, vec![a])),
    ]);
    Ok(())
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-951, REQ-TC-987
/// Ensures outside value `v` is defined in block 0 of `r.func` (recomputing pure defs or
/// loading from `env` and recording in `r.handed`), for fast-fire skewed routines.
fn define_fast_outside(
    (r, defined): (&mut Routine, &mut BTreeSet<Value>),
    (scope, cx): (&Scope, &Cx),
    (v, env): (Value, bool),
) -> R<()> {
    let param = v == cx.inst || cx.base(v) || r.func.blocks[0].params.contains(&v);
    if !defined.insert(v) || param {
        return Ok(());
    }
    if !outside_again(scope, cx, v) {
        return load_fast_env_outside(r, v, env);
    }
    let i = scope
        .def(v)
        .cloned()
        .ok_or("an outside value without definition")?;
    for a in &i.args {
        define_fast_outside((r, defined), (scope, cx), (*a, env))?;
    }
    r.func.blocks[0].insts.push(i);
    Ok(())
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-951, REQ-TC-987
/// Checks the ahead cone reads no omitted shadow word and defines its outside leaves in `r`.
fn prepare_fast_ahead_outside(
    r: &mut Routine,
    (f, cx): (&Function, &Cx),
    (roots, env): (&[Id], bool),
) -> R<()> {
    let shadows: BTreeSet<&Key> = cx.plan.shadows.iter().map(|(s, _)| s).collect();
    let has_shadow = cx
        .plan
        .dag
        .cone(roots)
        .into_iter()
        .any(|n| matches!(cx.plan.dag.node(n), Node::Prev(k) if shadows.contains(k)));
    if has_shadow {
        return Err("ahead unit reads a shadow word".into());
    }
    let scope = Scope {
        f,
        body: &cx.lf.l.body,
        defs: defs(f),
    };
    let mut defined: BTreeSet<Value> = defs(&r.func).into_keys().collect();
    for v in ahead_outside_leaves(cx, roots) {
        define_fast_outside((r, &mut defined), (&scope, cx), (v, env))?;
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-951, REQ-TC-987
/// Builds the `A(k + 1)` instructions to append to a fast-fire routine's return path.
fn build_fast_ahead_insts(r: &mut Routine, cx: &Cx) -> R<Vec<Inst>> {
    let stream_ptrs: Vec<Value> = cx.streams.iter().map(|s| s.0).collect();
    let kernel_param = cx
        .place
        .is_none()
        .then(|| r.func.blocks[0].params[1 + cx.streams.len()]);
    let mut b = Builder::outside(&mut r.func, cx.lf, cx.plan);
    let kernel_val = match (cx.place, kernel_param) {
        (Some(base), _) => word_at(&mut b, cx.inst, base),
        (None, Some(k)) => k,
        (None, None) => return Err("missing kernel parameter in fast-fire routine".into()),
    };
    let kk = cx.kernel(&mut b, kernel_val);
    emit_ahead(&mut b, (cx, kk), (&stream_ptrs, 1))?;
    Ok(b.insts)
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-951, REQ-TC-987
/// Appends `insts` before every `Term::Ret(None)` in `func` (using a shared tail block if
/// multiple return blocks exist).
fn attach_insts_to_rets(func: &mut Function, insts: Vec<Inst>) -> R<()> {
    let rets: Vec<usize> = func
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(bi, blk)| matches!(blk.term, Term::Ret(None)).then_some(bi))
        .collect();
    match rets.as_slice() {
        [] => return Err("fast-fire routine has no return block".into()),
        &[ret] => func.blocks[ret].insts.extend(insts),
        _ => {
            let tail = func.add_block();
            put(func, tail, (insts, Term::Ret(None)));
            for bi in rets {
                func.blocks[bi].term = Term::Br(Target {
                    block: tail,
                    args: Vec::new(),
                });
            }
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-951, REQ-TC-987
/// Appends `A(k + 1)` to the return path of a fast-fire routine built by
/// [`super::fire::exact_fast`], ensuring any outside values needed by A are defined in
/// block 0 (for both the pre-synthesis probe and final routine) and checking A reads no
/// omitted shadow word.
fn append_ahead_to_routine(r: &mut Routine, (f, cx): (&Function, &Cx), env: bool) -> R<()> {
    let Some(skew) = cx.skew else {
        return Ok(());
    };
    let roots = ahead_roots(skew);
    prepare_fast_ahead_outside(r, (f, cx), (&roots, env))?;
    if cx.rec_places.is_empty() {
        return Ok(());
    }
    let insts = build_fast_ahead_insts(r, cx)?;
    attach_insts_to_rets(&mut r.func, insts)
}

/// How a skewed kernel's resident dirty word is handled across the loop's own tail
/// iterations (`tail > 0` and `site.dirty.is_some()`).
enum DirtyCheck {
    /// No dirty check needed (`tail == 0`, no dirty word, or no watched word can change).
    None,
    /// Word set cannot be determined (or lazy budget is active): clear dirty
    /// unconditionally before entering the tail iterations.
    ClearAlways,
    /// Snapshot `words` `(instance_offset, expected_step)` into `snap` before the tail
    /// iterations; after the header exits on the kernel path, clear `dirty` only if any
    /// word differs from its expected bits.
    Watch {
        dirty: u32,
        snap: Value,
        words: Vec<(i64, i64)>,
    },
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
/// Address of instance word `off` (signed `i64` offset from `base`).
fn word_at_i64(b: &mut Builder, base: Value, off: i64) -> Value {
    let k = b.push((Opcode::Const, Type::I32), Imm::Int(off), vec![]);
    b.push((Opcode::PtrAdd, b.f.ty(base)), Imm::None, vec![base, k])
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
/// Stepping counter key of a deadline entry `(step, word)` if `step == Add(Prev(k), 1)`
/// stored back into `k`.
fn deadline_counter_key(cx: &Cx, step: Id) -> Option<Key> {
    let dag = &cx.plan.dag;
    let [lhs, rhs] = dag.args_of(step, Opcode::Add)? else {
        return None;
    };
    if dag.const_of(*rhs) != Some(1) {
        return None;
    }
    let Node::Prev(k) = dag.node(*lhs) else {
        return None;
    };
    (cx.plan.stores.get(k) == Some(&step)).then(|| k.clone())
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
/// Collects deadline coefficient indices and stepping deadline counter keys from `cx.plan`.
fn collect_deadline_info(cx: &Cx) -> (BTreeSet<u32>, BTreeSet<Key>) {
    let mut coefs = BTreeSet::new();
    let mut counters = BTreeSet::new();
    for &(step, word) in &cx.plan.deadline {
        if let Node::Word(ix) = *cx.plan.dag.node(word) {
            coefs.insert(ix);
        }
        if let Some(k) = deadline_counter_key(cx, step) {
            counters.insert(k);
        }
    }
    (coefs, counters)
}

/// Stateful walker collecting resident-fill instance word dependencies for [`resident_watch_words`].
struct WatchWalker<'a> {
    cx: &'a Cx<'a>,
    coefs: Vec<(&'a table::Coef, Type)>,
    deadline_coefs: BTreeSet<u32>,
    deadline_counters: BTreeSet<Key>,
    tail: u32,
    seen_nodes: BTreeSet<(Id, bool, bool)>,
    seen_coefs: BTreeSet<u32>,
    watch: BTreeMap<i64, i64>,
}

impl<'a> WatchWalker<'a> {
    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Creates a walker for `cx` over `tail` loop iterations.
    fn new(cx: &'a Cx<'a>, tail: u32) -> Self {
        let (deadline_coefs, deadline_counters) = collect_deadline_info(cx);
        Self {
            cx,
            coefs: cx.plan.coefs().collect(),
            deadline_coefs,
            deadline_counters,
            tail,
            seen_nodes: BTreeSet::new(),
            seen_coefs: BTreeSet::new(),
            watch: BTreeMap::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Records one resident table entry `t` from `site.once`.
    fn walk_once_word(&mut self, t: &TableWord) -> Option<()> {
        match &t.value {
            None | Some(Ref::Bits(_) | Ref::Int(_)) => Some(()),
            Some(Ref::Value(v)) => (*v != self.cx.count.ind && !self.cx.base(*v)).then_some(()),
            Some(Ref::Word(w)) => self.walk_direct_word(*w),
            Some(Ref::Coef(ix)) => self.walk_coef(*ix),
        }
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Records a direct `Ref::Word(w)` resident table entry if mutable and 1-word wide.
    fn walk_direct_word(&mut self, w: i64) -> Option<()> {
        let k: Key = (Root::Val(self.cx.inst), w);
        if self.cx.lf.word_ty.get(&k).is_none_or(|ty| ty.words() != 1) {
            return None;
        }
        if self.cx.lf.next.contains_key(&k) {
            self.watch.insert(w, 0);
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Collects instance words read by carried coefficient word `ix`.
    fn walk_coef(&mut self, ix: u32) -> Option<()> {
        if !self.seen_coefs.insert(ix) {
            return Some(());
        }
        let &(c, _) = self.coefs.get(ix as usize)?;
        let in_deadline = self.deadline_coefs.contains(&ix);
        for (cond, src) in &c.cases {
            self.walk_coef_case((cond, src), in_deadline)?;
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Walks one `(cond, src)` case of a carried coefficient word.
    fn walk_coef_case(
        &mut self,
        (cond, src): (&table::ModeDnf, &table::Src),
        in_deadline: bool,
    ) -> Option<()> {
        for conj in cond {
            self.walk_mode_conj(conj, in_deadline)?;
        }
        if let table::Src::Node(n) = *src {
            self.walk_dag((n, in_deadline, false))?;
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Walks every mode condition node in conjunction `conj`.
    fn walk_mode_conj(&mut self, conj: &table::ModeConj, in_deadline: bool) -> Option<()> {
        for &(m, _) in conj {
            self.walk_dag((m, in_deadline, false))?;
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Collects instance words read by DAG node `n` in a resident coefficient expression.
    fn walk_dag(&mut self, state: (Id, bool, bool)) -> Option<()> {
        let (n, in_deadline, in_float_cmp) = state;
        if !self.seen_nodes.insert(state) {
            return Some(());
        }
        match self.cx.plan.dag.node(n) {
            Node::Prev(k) => self.walk_prev(k, (in_deadline, in_float_cmp)),
            Node::Word(j) => self.walk_coef(*j),
            Node::Leaf(v) => (*v != self.cx.count.ind && !self.cx.base(*v)).then_some(()),
            Node::Op(i, kids) => self.walk_op((i, kids), (in_deadline, in_float_cmp)),
        }
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Classifies a `Node::Prev(k)` dependency as fixed, stepping counter, float-cmp guess, or
    /// exact-equality watched word.
    fn walk_prev(&mut self, k: &Key, (in_deadline, in_float_cmp): (bool, bool)) -> Option<()> {
        if k.0 != Root::Val(self.cx.inst) {
            return None;
        }
        if self.cx.lf.word_ty.get(k).is_none_or(|ty| ty.words() != 1) {
            return None;
        }
        if !self.cx.lf.next.contains_key(k) {
            return Some(());
        }
        if !self.cx.plan.is_hot_stored(k) {
            self.watch.insert(k.1, 0);
            return Some(());
        }
        self.walk_hot_stored_prev(k, (in_deadline, in_float_cmp));
        Some(())
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Classifies a hot-stored `Node::Prev(k)` dependency inside a coefficient expression.
    fn walk_hot_stored_prev(&mut self, k: &Key, (in_deadline, in_float_cmp): (bool, bool)) {
        if self.deadline_counters.contains(k) && (in_deadline || in_float_cmp) {
            self.watch.entry(k.1).or_insert(i64::from(self.tail));
            return;
        }
        if !in_float_cmp {
            self.watch.insert(k.1, 0);
        }
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Walks operands of a pure DAG operation `i` inside a coefficient expression.
    fn walk_op(
        &mut self,
        (i, kids): (&Inst, &[Id]),
        (in_deadline, in_float_cmp): (bool, bool),
    ) -> Option<()> {
        let disallowed = matches!(
            i.op,
            Opcode::Load | Opcode::Stack | Opcode::Call | Opcode::CallInd
        ) || i.op.has_side_effects();
        if disallowed {
            return None;
        }
        let dag = &self.cx.plan.dag;
        let is_f32_cmp =
            i.op == Opcode::Cmp && kids.first().is_some_and(|c| dag.ty(*c) == Type::F32);
        let next_cmp = in_float_cmp || is_f32_cmp;
        for &kid in kids {
            self.walk_dag((kid, in_deadline, next_cmp))?;
        }
        Some(())
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
/// Instance words `(offset, expected_step)` that the resident table fill (`site.once` via
/// [`Cx::fill`]) depends on and that the loop's own `tail` iterations can invalidate:
///
/// - Fixed words (`!lf.next.contains_key`) cannot be written by the loop and are omitted.
/// - Non-hot-stored words (`Ref::Word`, mode words, held words, edge-only operands) and
///   hot-stored words read outside float compares (e.g. frozen latches) require exact bit
///   equality (`expected_step = 0`).
/// - Stepping deadline counters (`plan.deadline`) appearing only in deadline horizons or
///   float-compare guesses require `after == before.wrapping_add(tail)` (`expected_step =
///   tail`), catching resets while staying quiet on normal ticks.
/// - Hot-stored varying float words appearing solely inside float `Cmp` guesses are sound
///   under any free guess (each flip test is proved for an arbitrary guess) and omitted.
/// - Returns `None` (caller falls back to unconditional clear) when `plan.has_lazy()` or
///   when any dependency cannot be resolved to a 1-word instance offset.
fn resident_watch_words(site: &Site, tail: u32) -> Option<Vec<(i64, i64)>> {
    if site.cx.plan.has_lazy() {
        return None;
    }
    let mut walker = WatchWalker::new(site.cx, tail);
    for t in &site.once {
        walker.walk_once_word(t)?;
    }
    Some(walker.watch.into_iter().collect())
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
/// Decides how the resident dirty word is maintained across `tail` loop iterations and,
/// when watching words, allocates the snapshot buffer in block 0 of `b.f`.
fn prepare_dirty_check(b: &mut Builder, site: &Site, tail: u32) -> DirtyCheck {
    let Some(dirty) = site.dirty.filter(|_| tail > 0) else {
        return DirtyCheck::None;
    };
    let Some(words) = resident_watch_words(site, tail) else {
        super::trace(
            b.f,
            site.cx.lf.l.header,
            "skew: resident dirty word cleared unconditionally after tail",
        );
        return DirtyCheck::ClearAlways;
    };
    if words.is_empty() {
        super::trace(
            b.f,
            site.cx.lf.l.header,
            "skew: resident table words invariant across tail (no dirty clear needed)",
        );
        return DirtyCheck::None;
    }
    super::trace(
        b.f,
        site.cx.lf.l.header,
        &format!(
            "skew: dirty snapshot watches {} instance word(s) across tail (offset, step): {words:?}",
            words.len()
        ),
    );
    let snap = b.f.new_value(Type::Ptr(Space::Dm));
    b.f.blocks[0].insts.insert(
        0,
        inst(
            (snap, Type::Ptr(Space::Dm)),
            Opcode::Stack,
            (Imm::Int(words.len() as i64), vec![]),
        ),
    );
    DirtyCheck::Watch { dirty, snap, words }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
/// Clears `dirty` word in `inst` to `0` when present.
fn clear_dirty_word(b: &mut Builder, inst: Value, dirty: Option<u32>) {
    if let Some(d) = dirty {
        let a = word_at(b, inst, d);
        let zero = b.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
        b.store(a, zero);
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
/// Snapshots expected post-tail `i32` bits of each watched word `(off, step)` into `snap`.
fn emit_watch_snapshots(b: &mut Builder, (inst, snap): (Value, Value), words: &[(i64, i64)]) {
    for (i, &(off, step)) in words.iter().enumerate() {
        let src = word_at_i64(b, inst, off);
        let mut val = b.push((Opcode::Load, Type::I32), Imm::None, vec![src]);
        if step != 0 {
            let d = b.push((Opcode::Const, Type::I32), Imm::Int(step), vec![]);
            val = b.push((Opcode::Add, Type::I32), Imm::None, vec![val, d]);
        }
        let dst = word_at(b, snap, i as u32);
        b.store(dst, val);
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
/// Post-call hand-off to the loop header: returns `bound` when `tail == 0`, else snapshots
/// watched resident-fill words (or clears dirty when watching is unavailable) before the
/// loop runs its own last `tail` iterations and returns `bound - tail`.
fn skew_tail(b: &mut Builder, site: &Site, (tail, check): (u32, &DirtyCheck)) -> Value {
    if tail == 0 {
        return site.cx.count.bound;
    }
    match check {
        DirtyCheck::None => {}
        DirtyCheck::ClearAlways => clear_dirty_word(b, site.cx.inst, site.dirty),
        DirtyCheck::Watch { snap, words, .. } => {
            emit_watch_snapshots(b, (site.cx.inst, *snap), words);
        }
    }
    let sub = b.push(
        (Opcode::Const, Type::I32),
        Imm::Int(i64::from(tail)),
        vec![],
    );
    b.push(
        (Opcode::Sub, Type::I32),
        Imm::None,
        vec![site.cx.count.bound, sub],
    )
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
/// Builds the post-tail bitwise XOR-OR comparison against `snap`, returning `(insts, changed)`.
fn build_dirty_compare(
    f: &mut Function,
    cx: &Cx,
    (snap, words): (Value, &[(i64, i64)]),
) -> (Vec<Inst>, Value) {
    let mut b = Builder::outside(f, cx.lf, cx.plan);
    let mut acc: Option<Value> = None;
    for (i, &(off, _)) in words.iter().enumerate() {
        let a_cur = word_at_i64(&mut b, cx.inst, off);
        let cur = b.push((Opcode::Load, Type::I32), Imm::None, vec![a_cur]);
        let a_exp = word_at(&mut b, snap, i as u32);
        let exp = b.push((Opcode::Load, Type::I32), Imm::None, vec![a_exp]);
        let diff = b.push((Opcode::Xor, Type::I32), Imm::None, vec![cur, exp]);
        acc = Some(match acc {
            None => diff,
            Some(prev) => b.push((Opcode::Or, Type::I32), Imm::None, vec![prev, diff]),
        });
    }
    let acc = acc.expect("DirtyCheck::Watch has at least one watched word");
    let zero = b.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
    let changed = b.push(
        (Opcode::Cmp, Type::I1),
        Imm::Cond(Cond::Ne),
        vec![acc, zero],
    );
    (std::mem::take(&mut b.insts), changed)
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
/// Builds instructions that store `0` to `cx.inst + dirty`.
fn build_dirty_clear(f: &mut Function, cx: &Cx, dirty: u32) -> Vec<Inst> {
    let mut b = Builder::outside(f, cx.lf, cx.plan);
    clear_dirty_word(&mut b, cx.inst, Some(dirty));
    std::mem::take(&mut b.insts)
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
/// Splits the loop header's exit edge when `check` is [`DirtyCheck::Watch`]: on the
/// kernel path (`ok`), compares every watched instance word against its pre-tail snapshot
/// (bitwise `i32` XOR-OR) and clears `dirty` only if at least one word differs.
fn wire_dirty_check(f: &mut Function, cx: &Cx, (ok, check): (Value, DirtyCheck)) {
    let DirtyCheck::Watch { dirty, snap, words } = check else {
        return;
    };
    let post_tail = f.add_block();
    let check_blk = f.add_block();
    let clear_blk = f.add_block();
    let to = |block: Block| Target {
        block,
        args: Vec::new(),
    };
    let Term::CondBr(_, _, exit_target) = &mut f.blocks[cx.lf.l.header].term else {
        unreachable!("clock: header was verified to end in CondBr");
    };
    let orig_exit = std::mem::replace(exit_target, to(post_tail));
    put(
        f,
        post_tail,
        (
            Vec::new(),
            Term::CondBr(ok, to(check_blk), orig_exit.clone()),
        ),
    );
    let (check_insts, changed) = build_dirty_compare(f, cx, (snap, &words));
    put(
        f,
        check_blk,
        (
            check_insts,
            Term::CondBr(changed, to(clear_blk), orig_exit.clone()),
        ),
    );
    f.block_mut(check_blk).prob = Some(50);
    let clear_insts = build_dirty_clear(f, cx, dirty);
    put(f, clear_blk, (clear_insts, Term::Br(orig_exit)));
}

#[cfg(test)]
mod tests {
    use super::super::expr::Dag;
    use super::super::table::{Coef, ModeConj, ModeDnf, Src};
    use super::*;
    use crate::loopcopy::Loop;

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Minimal synthetic [`Lifted`] + [`Plan`] for unit-testing [`resident_watch_words`].
    fn dummy_env(
        (dag, plan): (Dag, Plan),
        (next, word_ty): (BTreeMap<Key, Id>, BTreeMap<Key, Type>),
    ) -> (Lifted, Plan) {
        let lf = Lifted {
            dag,
            l: Loop {
                header: 1,
                pre: 0,
                body: BTreeSet::from([1, 2]),
                exit: (1, 3),
            },
            entry: 2,
            node_of: BTreeMap::new(),
            next,
            word_ty,
            addr: BTreeMap::new(),
            carried: Vec::new(),
            outs: Vec::new(),
        };
        (lf, plan)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Evaluates [`resident_watch_words`] on a synthetic `Site` with `once` table words and `tail`.
    fn run_watch(
        (lf, plan): (&Lifted, &Plan),
        (once, tail): (Vec<TableWord>, u32),
    ) -> Option<Vec<(i64, i64)>> {
        let cx = Cx {
            lf,
            plan,
            inst: Value(0),
            count: Count {
                ind: Value(10),
                start: Value(11),
                from: 0,
                bound: Value(1),
            },
            streams: vec![(Value(2), false)],
            place: Some(32),
            reads_inst: false,
            record: Vec::new(),
            pm: None,
            elapsed_word: None,
            skew: None,
            rec_places: BTreeMap::new(),
            fire: FireOpts::default(),
            horizon_base: None,
            keep: Keep::default(),
        };
        let bound = watch_bound();
        let site = Site {
            cx: &cx,
            bound: &bound,
            k: (Value(20), None),
            dirty: Some(48),
            each: Vec::new(),
            once,
        };
        resident_watch_words(&site, tail)
    }

    /// The resident kernel of [`run_watch`].
    fn watch_bound() -> Bound {
        Bound {
            kernel: "_k".into(),
            inst_words: 16,
            tables: Vec::new(),
            pm_words: 0,
            min_count: 1,
            resident: true,
            record: Vec::new(),
            rec_places: BTreeMap::new(),
            elapsed_word: None,
            left_word: None,
            asm: String::new(),
            ii: 1,
            scratch: 0,
        }
    }

    /// Synthetic DAG and plan nodes for [`resident_watch_words_classifies_all_sources`].
    struct WatchFixture {
        dag: Dag,
        keys: [Key; 6],
        p_mode: Id,
        p_env: Id,
        k_thr: Id,
        cnt_next: Id,
        latch_sel: Id,
        dl_edge: Id,
        dl_word: Id,
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Builds the synthetic DAG exercising all six resident-watch word classifications.
    fn build_watch_fixture(inst: Value) -> WatchFixture {
        let key = |w: i64| -> Key { (Root::Val(inst), w) };
        let keys = [key(1), key(2), key(3), key(4), key(5), key(6)];
        let mut dag = Dag::default();
        let p_mode = dag.prev(&keys[2], Type::I32);
        let p_latch = dag.prev(&keys[3], Type::F32);
        let p_env = dag.prev(&keys[4], Type::F32);
        let p_cnt = dag.prev(&keys[5], Type::I32);
        let k_one = dag.konst(Type::I32, 1);
        let k_thr = dag.konst(Type::F32, 0x3f00_0000);
        let cnt_next = dag.plain((Opcode::Add, Type::I32), Imm::None, vec![p_cnt, k_one]);
        let env_cmp = dag.plain(
            (Opcode::Cmp, Type::I1),
            Imm::Cond(Cond::Gt),
            vec![p_env, k_thr],
        );
        let latch_sel = dag.plain(
            (Opcode::Select, Type::F32),
            Imm::None,
            vec![env_cmp, k_thr, p_latch],
        );
        let k_lim = dag.konst(Type::I32, 100);
        let dl_edge = dag.plain((Opcode::Add, Type::I32), Imm::None, vec![cnt_next, k_lim]);
        let dl_word = dag.word(1, Type::I32);
        WatchFixture {
            dag,
            keys,
            p_mode,
            p_env,
            k_thr,
            cnt_next,
            latch_sel,
            dl_edge,
            dl_word,
        }
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Builds the synthetic [`Plan`] from [`WatchFixture`].
    fn build_watch_plan(f: &WatchFixture) -> Plan {
        let always = ModeDnf::from([ModeConj::new()]);
        let on_mode = ModeDnf::from([ModeConj::from([(f.p_mode, true)])]);
        let c0_latch = Coef {
            cases: vec![(on_mode, Src::Node(f.latch_sel))],
            off: 0,
        };
        let c1_deadline = Coef {
            cases: vec![(always, Src::Node(f.dl_edge))],
            off: 0,
        };
        let stores = BTreeMap::from([
            (f.keys[3].clone(), f.latch_sel),
            (f.keys[4].clone(), f.p_env),
            (f.keys[5].clone(), f.cnt_next),
        ]);
        Plan {
            dag: f.dag.clone(),
            rows: Vec::new(),
            tests: Vec::new(),
            levels: 0,
            test_vals: Vec::new(),
            words: vec![(c0_latch, Type::F32), (c1_deadline, Type::I32)],
            stores,
            carried: Vec::new(),
            outs: Vec::new(),
            shadows: Vec::new(),
            assumed: 0,
            hoisted: true,
            deadline: vec![(f.cnt_next, f.dl_word)],
            budget: None,
            lazy_counters: Vec::new(),
            lazy_latches: Vec::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// Assembles `(Lifted, Plan)` from [`WatchFixture`].
    fn build_watch_env(f: WatchFixture) -> (Lifted, Plan, Id) {
        let plan = build_watch_plan(&f);
        let tys = [
            Type::F32,
            Type::F32,
            Type::I32,
            Type::F32,
            Type::F32,
            Type::I32,
        ];
        let word_ty: BTreeMap<Key, Type> = f.keys.iter().cloned().zip(tys).collect();
        let next: BTreeMap<Key, Id> = [
            (&f.keys[1], f.k_thr),
            (&f.keys[2], f.p_mode),
            (&f.keys[3], f.latch_sel),
            (&f.keys[4], f.p_env),
            (&f.keys[5], f.cnt_next),
        ]
        .into_iter()
        .map(|(k, v)| (k.clone(), v))
        .collect();
        let (lf, plan) = dummy_env((f.dag, plan), (next, word_ty));
        (lf, plan, f.dl_word)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-869, REQ-TC-989
    /// `resident_watch_words` skips fixed words and hot-stored float-compare guess inputs,
    /// watches mode/held/latch words for exact equality (`step = 0`), watches stepping
    /// deadline counters for `+tail`, and returns `None` when lazy or undetermined.
    #[test]
    fn resident_watch_words_classifies_all_sources() {
        let (lf, mut plan, dl_word) = build_watch_env(build_watch_fixture(Value(0)));
        let tw = |word, value, int| TableWord {
            word,
            pm: false,
            value,
            int,
        };
        let once = vec![
            tw(0, Some(Ref::Bits(0x3f80_0000)), false),
            tw(1, Some(Ref::Word(1)), false), // fixed -> skipped
            tw(2, Some(Ref::Word(2)), false), // held -> step 0
            tw(3, Some(Ref::Coef(0)), false), // mode + latch -> step 0; env inside float Cmp -> skipped
            tw(4, Some(Ref::Coef(1)), true),  // deadline counter -> step = tail
        ];
        assert_eq!(
            run_watch((&lf, &plan), (once.clone(), 1)),
            Some(vec![(2, 0), (3, 0), (4, 0), (6, 1)])
        );
        assert_eq!(
            run_watch((&lf, &plan), (once.clone(), 2)),
            Some(vec![(2, 0), (3, 0), (4, 0), (6, 2)])
        );

        // Lazy plans fall back to unconditional clear.
        plan.budget = Some(dl_word);
        assert_eq!(run_watch((&lf, &plan), (once.clone(), 1)), None);
        plan.budget = None;

        // Unknown / out-of-range coefficient falls back to unconditional clear.
        let mut bad = once;
        bad.push(tw(5, Some(Ref::Coef(99)), false));
        assert_eq!(run_watch((&lf, &plan), (bad, 1)), None);
    }
}

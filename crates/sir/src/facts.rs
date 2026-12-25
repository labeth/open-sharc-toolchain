// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Facts a producer states about a module (`noalias`, `private`, `ring`, `ronly`, `range`,
//! `init_const`, `lanes`, `prob`, `prec`), their rules, and their check in the interpreter.
//!
//! Facts come from producers that know more than the IR shows: the Faust backend
//! (tools/faust-sir) knows that the DSP state is reached only through its `dsp` pointer, how
//! long each delay line is, which fields only the user interface writes, and which branches are
//! sample-and-hold events. They are of two kinds:
//!
//! - **promises** change what a pass may assume, so a wrong one could make a pass wrong:
//!   `noalias N` (parameter), `private`, `ring`, `init_const` (global), `ring`, `ronly`,
//!   `range` (function region: the words hold integers in a range, REQ-TC-410). Each is checked here when the interpreter runs with
//!   [`crate::interp::Interp::check_facts`] (the producer's test runs, sir-tv's concrete runs),
//!   and statically where it can be (`private` escapes, extents, sizes: [`verify_function`],
//!   [`verify_global`]);
//! - **hints** never change what the program computes, only how it is laid out or paired:
//!   `prob` on `cbr`, `lanes`, and the reserved `prec` (refused by the backend until it is
//!   implemented). The interpreter's fact checks still confirm `lanes` (no value of one lane
//!   reaches another, [`crate::lanecheck`]), so a pass that pairs lanes can rely on a module
//!   that passed them; sir-tv does not assume it.
//!
//! A pass may drop any fact but never add one: sir-tv checks that the facts of its output are a
//! subset of its input's ([`subset`]).
//!
//! Sources: the facts, their carriers and their rules are those of the Faust backend design
//! (research note compiler-ideas/faust-backend/DESIGN.md §2 and §2.1, F1-F8); "based on" for
//! `noalias` is the LLVM Language Reference's definition for `noalias` arguments (§ Pointer
//! Aliasing Rules). Unlike LLVM's `noalias`, `noalias N` also promises that the N words exist
//! (LLVM's `dereferenceable`): if-conversion may load them speculatively
//! (ADR-TC-IFCONV-SPECLOAD). It excludes every other access during the call, also those of an
//! interrupt handler, the DMA or a second processor, so that a pass may store a word of the
//! extent again unchanged ([`crate::opt`]'s promotion).

use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-154, REQ-TC-437, REQ-TC-438
/// Whether the optimiser's use of fact `name` (`noalias`, `ronly`, `ring`, `private`,
/// `init_const`, `prob`, `lanes`) is switched off by `SIR_NO_FACTS` (a comma-separated list,
/// or `all`): for measuring what each fact gains. The facts themselves stay in the module.
pub fn fact_off(name: &str) -> bool {
    std::env::var("SIR_NO_FACTS").is_ok_and(|v| v.split(',').any(|x| x == name || x == "all"))
}

// TRLC-LINKS: REQ-TC-434
/// The extent in words and space of a fact's object in function `f` of module `m`.
fn obj_extent(m: &Module, f: &Function, o: &ObjRef) -> Result<(u32, Space), String> {
    match o {
        ObjRef::Param(k) => {
            let n = f
                .attrs
                .noalias_of(*k)
                .ok_or_else(|| format!("%{} has no noalias extent", k))?;
            match f.sig.params.get(*k as usize) {
                Some(Type::Ptr(s)) => Ok((n, *s)),
                _ => Err(format!("%{} is not a pointer parameter", k)),
            }
        }
        ObjRef::Global(g) => m
            .global(g)
            .map(|g| (g.words, g.space))
            .ok_or_else(|| format!("unknown global @{}", g)),
    }
}

// TRLC-LINKS: REQ-TC-410, REQ-TC-434
/// The rules for a function's facts: `noalias` on pointer parameters with a positive extent,
/// regions inside their object and disjoint (`range` regions from each other only, with
/// LO <= HI), lanes inside their object and disjoint from each
/// other (a lane may hold a ring or read-only words: they say different things), rings a power
/// of two long with at most that many guard words, `prob` only on a `cbr`, `prec` only `f40`.
pub fn verify_function(m: &Module, f: &Function) -> Result<(), String> {
    verify_noalias(f)?;
    let mut claims = Claims::new(m, f);
    let mut ranges = Claims::new(m, f);
    for r in &f.attrs.regions {
        verify_ring_shape(r)?;
        match r.kind {
            RegionKind::Range { lo, hi } if lo > hi => {
                return Err(format!("range {} {} is empty", lo, hi))
            }
            RegionKind::Range { .. } => ranges.claim(&r.obj, r.off, r.words)?,
            _ => claims.claim(&r.obj, r.off, r.words)?,
        }
    }
    let mut lanes = Claims::new(m, f);
    for l in &f.attrs.lanes {
        lanes.lanes(l)?;
    }
    verify_prec(f.attrs.prec)?;
    verify_probs(f)
}

// TRLC-LINKS: REQ-TC-434
/// `noalias` parameters sorted, each a pointer with a positive extent.
fn verify_noalias(f: &Function) -> Result<(), String> {
    let na = &f.attrs.noalias;
    if na.windows(2).any(|w| w[0].0 >= w[1].0) {
        return Err("noalias parameters out of order".into());
    }
    na.iter().try_for_each(|&(k, n)| noalias_param(f, k, n))
}

// TRLC-LINKS: REQ-TC-434
/// One `noalias N` on parameter `k`.
fn noalias_param(f: &Function, k: u32, n: u32) -> Result<(), String> {
    if !matches!(f.sig.params.get(k as usize), Some(Type::Ptr(_))) {
        return Err(format!(
            "noalias on %{}, which is not a pointer parameter",
            k
        ));
    }
    if n == 0 {
        return Err(format!("noalias extent of %{} is 0", k));
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-434
/// A ring region is a power of two long, with at most that many guard words after it.
fn verify_ring_shape(r: &Region) -> Result<(), String> {
    match r.kind {
        RegionKind::Ring { len, guard } if ring_words(len, guard) != Some(u64::from(r.words)) => {
            Err(format!("ring of {} + {} words", len, guard))
        }
        _ => Ok(()),
    }
}

// TRLC-LINKS: REQ-TC-434
/// The words of a well-formed ring of `len` (a power of two) and `guard` (at most `len`)
/// words.
fn ring_words(len: u32, guard: u32) -> Option<u64> {
    (len.is_power_of_two() && guard <= len).then(|| u64::from(len) + u64::from(guard))
}

// TRLC-LINKS: REQ-TC-434
/// `prec` is `f40` or absent.
fn verify_prec(p: Option<Type>) -> Result<(), String> {
    if p.is_some_and(|t| t != Type::F40) {
        return Err("prec is f40 only".into());
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-434
/// `prob` at most 1000 and only on blocks that end in a `cbr`.
fn verify_probs(f: &Function) -> Result<(), String> {
    let bad = f.blocks.iter().enumerate().find(|(_, b)| {
        b.prob
            .is_some_and(|p| p > 1000 || !matches!(b.term, Term::CondBr(..)))
    });
    match bad {
        Some((bi, b)) => Err(format!("bb{}: prob {:?} without a cbr", bi, b.prob)),
        None => Ok(()),
    }
}

/// The word ranges of each object that a function's facts already claim.
struct Claims<'a> {
    m: &'a Module,
    f: &'a Function,
    used: BTreeMap<ObjRef, Vec<(u32, u32)>>,
}

impl<'a> Claims<'a> {
    // TRLC-LINKS: REQ-TC-434
    /// No claims yet on the objects of `f` in `m`.
    fn new(m: &'a Module, f: &'a Function) -> Claims<'a> {
        Claims {
            m,
            f,
            used: BTreeMap::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-434
    /// Claims `lo..lo + words` of `o`: inside the object and disjoint from earlier claims.
    fn claim(&mut self, o: &ObjRef, lo: u32, words: u32) -> Result<(), String> {
        let (n, _) = obj_extent(self.m, self.f, o)?;
        let hi = lo
            .checked_add(words)
            .filter(|&h| words > 0 && h <= n)
            .ok_or_else(|| {
                format!(
                    "region at {} of {} words outside its object of {} words",
                    lo, words, n
                )
            })?;
        let v = self.used.entry(o.clone()).or_default();
        if v.iter().any(|&(a, b)| lo < b && a < hi) {
            return Err(format!("region {}..{} overlaps another fact", lo, hi));
        }
        v.push((lo, hi));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-434
    /// Claims every lane of a `lanes` group (a width and two or more lanes, a channel per lane
    /// in each channel list given).
    fn lanes(&mut self, l: &Lanes) -> Result<(), String> {
        if l.width == 0 || l.offs.len() < 2 {
            return Err("lanes need a width and two or more lanes".into());
        }
        if [&l.ins, &l.outs, &l.strides]
            .iter()
            .any(|c| !c.is_empty() && c.len() != l.offs.len())
        {
            return Err("lanes need one channel per lane and one stride per lane".into());
        }
        if l.strides.iter().any(|s| !(1..=2).contains(s)) {
            return Err("lanes strides are 1 or 2".into());
        }
        (0..l.offs.len()).try_for_each(|k| self.lane_words(l, k))
    }

    // TRLC-LINKS: REQ-TC-434, REQ-TC-176
    /// Claims the words of lane `k` of `l`: its block, or, for an interleaved pair (stride 2,
    /// offsets o and o + 1), both lanes' words once from the first lane of the pair.
    fn lane_words(&mut self, l: &Lanes, k: usize) -> Result<(), String> {
        let o = l.offs[k];
        if l.stride(k) == 1 {
            return self.claim(&l.obj, o, l.width);
        }
        let paired = |j: usize| l.stride(j) == 2;
        if (0..l.offs.len()).any(|j| paired(j) && l.offs[j] + 1 == o) {
            return Ok(());
        }
        match (0..l.offs.len()).find(|&j| paired(j) && l.offs[j] == o + 1) {
            Some(_) => self.claim(&l.obj, o, 2 * l.width),
            None => Err("a lane of stride 2 without its pair at the next word".into()),
        }
    }
}

// TRLC-LINKS: REQ-TC-434
/// The rules for a global's facts, including that the address of a `private` global does not
/// leave the module.
pub fn verify_global(m: &Module, g: &Global) -> Result<(), String> {
    let fa = &g.facts;
    if let Some((len, guard)) = fa
        .ring
        .filter(|&(l, gd)| ring_words(l, gd).is_none_or(|n| n > u64::from(g.words)))
    {
        return Err(format!(
            "ring {} {} in a global of {} words",
            len, guard, g.words
        ));
    }
    verify_prec(fa.prec)?;
    if fa.private {
        verify_private(m, g)?;
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-434
/// A `private` global is not exported, its address is only in initializers of other private
/// globals, and no function lets it escape.
fn verify_private(m: &Module, g: &Global) -> Result<(), String> {
    if g.export {
        return Err("a private global is not exported".into());
    }
    if let Some(o) = m
        .globals
        .iter()
        .find(|o| !o.facts.private && refers_to(o, &g.name))
    {
        return Err(format!("its address is in the initializer of @{}", o.name));
    }
    m.funcs.iter().try_for_each(|f| {
        let mut esc = Escape {
            m,
            name: &g.name,
            stack: Vec::new(),
        };
        esc.func(f, &[])
            .map(|_| ())
            .map_err(|e| format!("its address escapes in @{}: {}", f.name, e))
    })
}

// TRLC-LINKS: REQ-TC-434
/// Whether the initializer of `o` holds the address of `name`.
fn refers_to(o: &Global, name: &str) -> bool {
    o.init
        .iter()
        .flatten()
        .any(|w| matches!(w, InitWord::Addr(s, _) if s == name))
}

/// The escape analysis of one `private` global's address across the module's functions.
struct Escape<'a> {
    m: &'a Module,
    name: &'a str,
    /// The (function, parameters carrying the address) being analysed: a recursive call
    /// with the address is refused rather than followed.
    stack: Vec<(String, Vec<usize>)>,
}

impl Escape<'_> {
    // TRLC-LINKS: REQ-TC-434, REQ-TC-384
    /// Err if a value of `f` derived from `addr @name` or from its parameters `ps` is stored to
    /// memory, passed to anything but a function of the module that keeps it, or returned from
    /// an exported function; Ok(whether `f` returns such a value).
    fn func(&mut self, f: &Function, ps: &[usize]) -> Result<bool, String> {
        let key = (f.name.clone(), ps.to_vec());
        if self.stack.contains(&key) {
            return Err(format!("@{} passes it on recursively", f.name));
        }
        self.stack.push(key);
        let r = self.body(f, ps);
        self.stack.pop();
        r
    }

    // TRLC-LINKS: REQ-TC-434, REQ-TC-384
    /// [`Escape::func`] once the recursion guard is in place.
    fn body(&mut self, f: &Function, ps: &[usize]) -> Result<bool, String> {
        let d = self.derived(f, ps)?;
        let slots = local_slots(f);
        if let Some(i) = f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .find(|i| !into_slot(i, &slots) && leaks(self.m, i, &d))
        {
            return Err(format!("{} uses it", crate::text::inst_str(i)));
        }
        let returns = f
            .blocks
            .iter()
            .any(|b| matches!(&b.term, Term::Ret(Some(v)) if d.contains(v)));
        if returns && f.attrs.export {
            return Err("an exported function returns it".into());
        }
        Ok(returns)
    }

    // TRLC-LINKS: REQ-TC-434, REQ-TC-384
    /// The values of `f` derived from `addr @name` or its parameters `ps`, through pointer
    /// arithmetic, selects, conversions, block parameters and calls of module functions that
    /// return what they were given.
    fn derived(&mut self, f: &Function, ps: &[usize]) -> Result<BTreeSet<Value>, String> {
        let mut d = derived_from(f, self.name);
        d.extend(ps.iter().filter_map(|k| f.params().get(*k).copied()));
        while self.grow(f, &mut d)? {}
        Ok(d)
    }

    // TRLC-LINKS: REQ-TC-434, REQ-TC-384
    /// One round of [`Escape::derived`]: closes `d` within `f`, then adds the loads of local
    /// slots that hold a value of it ([`slot_loads`]) and the results of the calls that return
    /// a value of it; true when either added one.
    fn grow(&mut self, f: &Function, d: &mut BTreeSet<Value>) -> Result<bool, String> {
        while derive_step(f, d) {}
        let n = d.len();
        d.extend(slot_loads(f, d));
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            if self.call_returns(i, d)? {
                d.extend(i.result);
            }
        }
        Ok(d.len() != n)
    }

    // TRLC-LINKS: REQ-TC-434, REQ-TC-384
    /// For a call of a module function with arguments in `d`: the callee is checked with those
    /// parameters carrying the address, and the answer is whether it returns one of them.
    fn call_returns(&mut self, i: &Inst, d: &BTreeSet<Value>) -> Result<bool, String> {
        let callee = match (&i.op, &i.imm) {
            (Opcode::Call, Imm::Sym(s, _)) => self.m.func(s),
            _ => None,
        };
        let Some(g) = callee else {
            return Ok(false);
        };
        let ks: Vec<usize> = (0..i.args.len())
            .filter(|k| d.contains(&i.args[*k]))
            .collect();
        if ks.is_empty() {
            return Ok(false);
        }
        self.func(g, &ks)
    }
}

// TRLC-LINKS: REQ-TC-434, REQ-TC-384
/// The `stack` slots of `f` used only as the address of loads and stores (never stored, passed,
/// offset or compared): a value stored there stays in `f`, readable only by its loads.
fn local_slots(f: &Function) -> BTreeSet<Value> {
    let insts = || f.blocks.iter().flat_map(|b| &b.insts);
    let slots = insts()
        .filter(|i| i.op == Opcode::Stack)
        .filter_map(|i| i.result);
    let only_address = |s: &Value| {
        let in_term = f.blocks.iter().any(|b| term_uses(&b.term, *s));
        let other = insts().any(|i| {
            let addr = matches!(i.op, Opcode::Load | Opcode::Store) && i.args.first() == Some(s);
            i.args
                .iter()
                .enumerate()
                .any(|(k, a)| a == s && !(addr && k == 0))
        });
        !in_term && !other
    };
    slots.filter(only_address).collect()
}

// TRLC-LINKS: REQ-TC-434, REQ-TC-384
/// Whether the terminator `t` passes or returns `v`.
fn term_uses(t: &Term, v: Value) -> bool {
    let ret = matches!(t, Term::Ret(Some(x)) if *x == v);
    ret || t.targets().iter().any(|e| e.args.contains(&v))
}

// TRLC-LINKS: REQ-TC-434, REQ-TC-384
/// `i` stores into one of the local `slots` ([`local_slots`]).
fn into_slot(i: &Inst, slots: &BTreeSet<Value>) -> bool {
    i.op == Opcode::Store && i.args.first().is_some_and(|a| slots.contains(a))
}

// TRLC-LINKS: REQ-TC-434, REQ-TC-384
/// The loads of the local slots of `f` into which a value of `d` is stored: they read it back.
fn slot_loads(f: &Function, d: &BTreeSet<Value>) -> Vec<Value> {
    let slots = local_slots(f);
    let insts = || f.blocks.iter().flat_map(|b| &b.insts);
    let holding: BTreeSet<Value> = insts()
        .filter(|i| into_slot(i, &slots) && i.args.get(1).is_some_and(|v| d.contains(v)))
        .filter_map(|i| i.args.first().copied())
        .collect();
    insts()
        .filter(|i| i.op == Opcode::Load && i.args.first().is_some_and(|a| holding.contains(a)))
        .filter_map(|i| i.result)
        .collect()
}

// TRLC-LINKS: REQ-TC-434
/// Whether instruction `i` lets a value of `d` leave the module's view (a call of a module
/// function is followed by [`Escape::call_returns`] instead).
fn leaks(m: &Module, i: &Inst, d: &BTreeSet<Value>) -> bool {
    let any = || i.args.iter().any(|v| d.contains(v));
    match i.op {
        Opcode::Store => i.args.get(1).is_some_and(|v| d.contains(v)),
        Opcode::Call => !matches!(&i.imm, Imm::Sym(s, _) if m.func(s).is_some()) && any(),
        Opcode::CallInd | Opcode::Intrin => any(),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-434
/// The values of `f` derived from `addr @name`: through pointer arithmetic, selects,
/// conversions and block parameters.
fn derived_from(f: &Function, name: &str) -> BTreeSet<Value> {
    let mut d: BTreeSet<Value> = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter(|i| i.op == Opcode::Addr && matches!(&i.imm, Imm::Sym(s, _) if s == name))
        .filter_map(|i| i.result)
        .collect();
    while derive_step(f, &mut d) {}
    d
}

// TRLC-LINKS: REQ-TC-434
/// One round of closing `d` over the function; true when it grew.
fn derive_step(f: &Function, d: &mut BTreeSet<Value>) -> bool {
    let before = d.len();
    for b in &f.blocks {
        let new: Vec<Value> = b
            .insts
            .iter()
            .filter(|i| derives(i, d))
            .filter_map(|i| i.result)
            .collect();
        d.extend(new);
        for t in b.term.targets() {
            let to = &f.blocks[t.block.0 as usize].params;
            let new: Vec<Value> = t
                .args
                .iter()
                .zip(to)
                .filter(|(a, _)| d.contains(a))
                .map(|(_, p)| *p)
                .collect();
            d.extend(new);
        }
    }
    d.len() != before
}

// TRLC-LINKS: REQ-TC-434
/// Whether the result of `i` is derived from a value of `d`.
fn derives(i: &Inst, d: &BTreeSet<Value>) -> bool {
    let from = |k: usize| i.args.get(k).is_some_and(|a| d.contains(a));
    match i.op {
        Opcode::PtrAdd | Opcode::CircAdd | Opcode::CircPtr | Opcode::Bitcast | Opcode::Conv => {
            from(0)
        }
        Opcode::CircNew => from(0) || from(2),
        Opcode::Select => from(1) || from(2),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-150
/// The promises of `tgt` that `src` does not make (empty when a pass only kept or dropped
/// facts). Hints (`prob`, `lanes`) may change freely.
pub fn subset(src: &Function, tgt: &Function) -> Vec<String> {
    let (s, t) = (&src.attrs, &tgt.attrs);
    let mut extra: Vec<String> = t
        .noalias
        .iter()
        .filter(|&&(k, n)| s.noalias_of(k).is_none_or(|w| w < n))
        .map(|&(k, n)| format!("noalias {} on %{}", n, k))
        .collect();
    extra.extend(
        t.regions
            .iter()
            .filter(|r| !s.regions.contains(r))
            .map(|r| format!("region {:?} {} {}", r.kind, r.off, r.words)),
    );
    if gained(t.init, s.init) {
        extra.push("init".into());
    }
    extra
}

// TRLC-LINKS: REQ-TC-150
/// The global promises of `tgt` that `src` does not make, by global name.
pub fn global_subset(src: &Module, tgt: &Module) -> Vec<String> {
    tgt.globals
        .iter()
        .filter(|g| {
            let s = src
                .global(&g.name)
                .map(|s| s.facts.clone())
                .unwrap_or_default();
            adds_promise(&s, &g.facts)
        })
        .map(|g| format!("@{}", g.name))
        .collect()
}

// TRLC-LINKS: REQ-TC-150
/// Whether `t` promises something about a global that `s` does not.
fn adds_promise(s: &GlobalFacts, t: &GlobalFacts) -> bool {
    let ring = t.ring.is_some_and(|r| s.ring != Some(r));
    gained(t.private, s.private) || gained(t.init_const, s.init_const) || ring
}

// TRLC-LINKS: REQ-TC-150
/// A flag set in the target and not in the source.
fn gained(t: bool, s: bool) -> bool {
    t && !s
}

// TRLC-LINKS: REQ-TC-150
/// Whether the module asks for `prec` anywhere (reserved: the backend refuses it).
pub fn uses_prec(m: &Module) -> bool {
    m.globals.iter().any(|g| g.facts.prec.is_some())
        || m.funcs.iter().any(|f| f.attrs.prec.is_some())
}

/// A promise the interpreter found broken.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Broken(pub String);

/// Words `lo..hi` of a memory space.
#[derive(Clone, Copy, Debug)]
struct Range {
    space: Space,
    lo: u32,
    hi: u32,
}

impl Range {
    // TRLC-LINKS: REQ-TC-410
    /// Whether word `at` of `space` is in the range.
    fn holds(&self, space: Space, at: u32) -> bool {
        self.space == space && (self.lo..self.hi).contains(&at)
    }

    // TRLC-LINKS: REQ-TC-435
    /// Whether the access touches the range.
    fn hits(&self, x: &Access) -> bool {
        self.space == x.space && x.addr < self.hi && x.addr.wrapping_add(x.words) > self.lo
    }
}

/// A memory access the interpreter is about to make.
#[derive(Clone, Copy, Debug)]
pub struct Access {
    pub space: Space,
    pub addr: u32,
    pub words: u32,
    /// The provenance tag of the pointer used.
    pub prov: Option<u32>,
    pub store: bool,
}

/// A call being entered: its frame depth, argument words and their provenance.
#[derive(Clone, Copy, Debug)]
pub struct Call<'a> {
    pub depth: u32,
    pub args: &'a [u32],
    pub provs: &'a [Option<u32>],
}

/// An active `noalias` object, opened by the call frame at `depth`, and the provenance tag of
/// pointers based on it.
#[derive(Clone, Debug)]
struct Obj {
    r: Range,
    tag: u32,
    depth: u32,
}

/// A ring with guard words, opened by the frame at `depth` (0: a global ring).
#[derive(Clone, Copy, Debug)]
struct Ring {
    space: Space,
    base: u32,
    len: u32,
    guard: u32,
    depth: u32,
}

impl Ring {
    // TRLC-LINKS: REQ-TC-435, REQ-TC-362
    /// The other word of the mirrored pair `a` belongs to, if any: the word a guard word
    /// mirrors, or the guard word of one of the line's first `guard` words.
    fn mirror(&self, space: Space, a: u32) -> Option<u32> {
        let off = a.wrapping_sub(self.base);
        let pair = if off < self.guard {
            Some(a.wrapping_add(self.len))
        } else {
            let g = off.wrapping_sub(self.len);
            (g < self.guard).then(|| self.base.wrapping_add(g))
        };
        pair.filter(|_| self.space == space)
    }
}

/// Interpreter state for checking promises (`Interp::check_facts`).
///
/// Pointers carry a provenance tag: the `noalias` parameter they are based on (LLVM's
/// "based on": derived by pointer arithmetic, selects, block arguments, or loaded from memory
/// where such a pointer was stored). An access inside an active `noalias` object must be through
/// a pointer based on it (or on a parameter of a callee that was itself based on it).
#[derive(Clone, Debug, Default)]
pub struct Checker {
    objs: Vec<Obj>,
    /// Parent of each tag (the tag of the argument a callee's `noalias` parameter came from).
    parent: BTreeMap<u32, Option<u32>>,
    next_tag: u32,
    /// Provenance of pointers stored in memory.
    shadow: BTreeMap<(Space, u32), u32>,
    /// Read-only ranges and the frame depth that opened them.
    ronly: Vec<(Range, u32)>,
    rings: Vec<Ring>,
    /// `range` regions: the words, the bounds and the frame depth that opened them.
    ranges: Vec<(Range, (i32, i32), u32)>,
    /// Call depth of `init` functions on the stack.
    init_depth: u32,
    /// `init_const` globals.
    init_const: Vec<Range>,
}

impl Checker {
    // TRLC-LINKS: REQ-TC-435
    /// Global rings and `init_const` ranges of a module, from its symbol addresses.
    pub fn for_module(m: &Module, addr: impl Fn(&str) -> Option<(Space, u32)>) -> Checker {
        let mut c = Checker::default();
        for g in &m.globals {
            if let Some((space, a)) = addr(&g.name) {
                c.add_global(g, space, a);
            }
        }
        c
    }

    // TRLC-LINKS: REQ-TC-435
    /// The ring and `init_const` facts of global `g` at `space`/`a`.
    fn add_global(&mut self, g: &Global, space: Space, a: u32) {
        if let Some((len, guard)) = g.facts.ring {
            self.rings.push(Ring {
                space,
                base: a,
                len,
                guard,
                depth: 0,
            });
        }
        if g.facts.init_const {
            self.init_const.push(Range {
                space,
                lo: a,
                hi: a.wrapping_add(g.words),
            });
        }
    }

    // TRLC-LINKS: REQ-TC-435
    /// Entering `f` with the call `c`: opens its `noalias` objects and its regions. Returns the
    /// provenance of the parameters.
    pub fn enter(
        &mut self,
        f: &Function,
        c: &Call,
        addr: impl Fn(&str) -> Option<(Space, u32)>,
    ) -> Vec<Option<u32>> {
        let mut out: Vec<Option<u32>> = c.provs.to_vec();
        out.resize(f.sig.params.len(), None);
        if f.attrs.init {
            self.init_depth += 1;
        }
        for &(k, n) in &f.attrs.noalias {
            let from = out[k as usize];
            out[k as usize] = param_base(f, c, k)
                .map(|(space, a)| {
                    let r = Range {
                        space,
                        lo: a,
                        hi: a.wrapping_add(n),
                    };
                    self.open_obj(r, from, c.depth)
                })
                .or(from);
        }
        let bases: Vec<Option<(Space, u32)>> = f
            .attrs
            .regions
            .iter()
            .map(|r| match &r.obj {
                ObjRef::Param(k) => param_base(f, c, *k),
                ObjRef::Global(g) => addr(g),
            })
            .collect();
        for (r, b) in f.attrs.regions.iter().zip(bases) {
            b.inspect(|&b| self.open_region(r, b, c.depth));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-435
    /// Opens a `noalias` object for range `r`, based on the argument's provenance `from`;
    /// returns the new tag.
    fn open_obj(&mut self, r: Range, from: Option<u32>, depth: u32) -> u32 {
        self.next_tag += 1;
        let tag = self.next_tag;
        self.parent.insert(tag, from);
        self.objs.push(Obj { r, tag, depth });
        tag
    }

    // TRLC-LINKS: REQ-TC-435
    /// Opens region `r` of an object at `base` for the frame at `depth`.
    fn open_region(&mut self, r: &Region, base: (Space, u32), depth: u32) {
        let (space, b) = base;
        let lo = b.wrapping_add(r.off);
        match r.kind {
            RegionKind::ReadOnly => {
                let hi = lo.wrapping_add(r.words);
                self.ronly.push((Range { space, lo, hi }, depth));
            }
            RegionKind::Ring { len, guard } => self.rings.push(Ring {
                space,
                base: lo,
                len,
                guard,
                depth,
            }),
            RegionKind::Range { lo: a, hi: b } => {
                let hi = lo.wrapping_add(r.words);
                self.ranges.push((Range { space, lo, hi }, (a, b), depth));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-435
    /// Leaving the frame at `depth` (of function `f`).
    pub fn exit(&mut self, f: &Function, depth: u32) {
        if f.attrs.init {
            self.init_depth = self.init_depth.saturating_sub(1);
        }
        self.objs.retain(|o| o.depth != depth);
        self.ronly.retain(|r| r.1 != depth);
        self.ranges.retain(|r| r.2 != depth);
        self.rings.retain(|r| r.depth == 0 || r.depth != depth);
    }

    // TRLC-LINKS: REQ-TC-435
    /// Whether provenance `p` is based on `tag` (directly or through callee parameters).
    fn based_on(&self, mut p: Option<u32>, tag: u32) -> bool {
        while let Some(t) = p {
            if t == tag {
                return true;
            }
            p = self.parent.get(&t).copied().flatten();
        }
        false
    }

    // TRLC-LINKS: REQ-TC-435
    /// The rules of the promises for one access.
    pub fn access(&self, x: &Access) -> Result<(), Broken> {
        self.check_noalias(x)?;
        if x.store {
            self.check_store(x)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-435
    /// An access inside an active `noalias` object goes through a pointer based on it.
    fn check_noalias(&self, x: &Access) -> Result<(), Broken> {
        let bad = self
            .objs
            .iter()
            .find(|o| o.r.hits(x) && !self.based_on(x.prov, o.tag));
        match bad {
            Some(o) => Err(Broken(format!(
                "noalias: {} of {:#x} inside the object {:#x}..{:#x} through a pointer not based on it",
                if x.store { "store" } else { "load" },
                x.addr,
                o.r.lo,
                o.r.hi
            ))),
            None => Ok(()),
        }
    }

    // TRLC-LINKS: REQ-TC-435
    /// A store hits no `ronly` region, and no `init_const` global outside `init`.
    fn check_store(&self, x: &Access) -> Result<(), Broken> {
        if let Some((r, _)) = self.ronly.iter().find(|(r, _)| r.hits(x)) {
            return Err(Broken(format!(
                "ronly: store to {:#x} in {:#x}..{:#x}",
                x.addr, r.lo, r.hi
            )));
        }
        if self.init_depth == 0 && self.init_const.iter().any(|r| r.hits(x)) {
            return Err(Broken(format!(
                "init_const: store to {:#x} outside init",
                x.addr
            )));
        }
        Ok(())
    }

    // ENGMODEL-LINKS: STATE-RGC-STOPPED, TR-RGC-LOAD-EQUAL, TR-RGC-LOAD-DIFFER
    // TRLC-LINKS: REQ-TC-435, REQ-TC-362
    /// A load of `a`: a guard word of a ring, or a word a guard word mirrors, must equal the
    /// other word of its pair (`read` reads a word), so a pass may read either.
    pub fn guard_read(
        &self,
        space: Space,
        a: u32,
        read: impl Fn(u32) -> u32,
    ) -> Result<(), Broken> {
        match self
            .rings
            .iter()
            .filter_map(|r| r.mirror(space, a))
            .find(|&m| read(a) != read(m))
        {
            Some(m) => Err(Broken(format!(
                "ring: guard word {:#x} differs from {:#x}",
                a, m
            ))),
            None => Ok(()),
        }
    }

    // TRLC-LINKS: REQ-TC-410
    /// A load (`store` false) or store of the words `w` (word `k` at `a + k`) in `space`:
    /// each word inside an open `range` region must be a signed integer in its bounds.
    pub fn range_words(
        &self,
        (space, a): (Space, u32),
        w: &[u32],
        store: bool,
    ) -> Result<(), Broken> {
        for (k, x) in w.iter().enumerate() {
            let at = a.wrapping_add(k as u32);
            let outside = |(lo, hi): &(i32, i32)| !(*lo..=*hi).contains(&(*x as i32));
            let bad = self
                .ranges
                .iter()
                .find(|(r, b, _)| r.holds(space, at) && outside(b));
            if let Some((_, (lo, hi), _)) = bad {
                return Err(Broken(format!(
                    "range: {} of {} at {:#x} outside {}..={}",
                    if store { "store" } else { "load" },
                    *x as i32,
                    at,
                    lo,
                    hi
                )));
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-410
    /// Whether some `range` region is open (the interpreter reads the words only then).
    pub fn has_ranges(&self) -> bool {
        !self.ranges.is_empty()
    }

    // TRLC-LINKS: REQ-TC-435
    /// A pointer of provenance `prov` stored at `a` (None: forget what was there).
    pub fn store_ptr(&mut self, space: Space, a: u32, prov: Option<u32>) {
        match prov {
            Some(t) => self.shadow.insert((space, a), t),
            None => self.shadow.remove(&(space, a)),
        };
    }

    // TRLC-LINKS: REQ-TC-435
    /// The provenance of a pointer loaded from `a`.
    pub fn load_ptr(&self, space: Space, a: u32) -> Option<u32> {
        self.shadow.get(&(space, a)).copied()
    }
}

// TRLC-LINKS: REQ-TC-435
/// The space and address of pointer parameter `k`'s argument in call `c`.
fn param_base(f: &Function, c: &Call, k: u32) -> Option<(Space, u32)> {
    match (c.args.get(k as usize), f.sig.params.get(k as usize)) {
        (Some(&a), Some(Type::Ptr(s))) => Some((*s, a)),
        _ => None,
    }
}

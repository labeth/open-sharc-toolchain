// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Call-site specialisation (interprocedural constant propagation with procedure cloning,
//! Cooper, Hall and Kennedy 1993): a function that is not inlined (`noinline`) gets a copy
//! specialised for what every direct call of the module passes, and the calls go to the copy.
//! The original stays for calls from outside the module.
//!
//! Per argument, the call sites may agree on:
//!
//! - an integer constant or the address of a global: the copy uses it instead of the
//!   parameter;
//! - the global object a pointer points into (ISO C11 6.5.6p8: pointer arithmetic stays in its
//!   object, the rule [`super::promote::Obj`] uses): the copy rebuilds the pointer from that
//!   global, `ptradd @g, (ptrdiff p, @g)`, which is the same address, so the loop memory passes
//!   see pointers into different objects ([`fold_object_casts`] removes the arithmetic after
//!   them);
//! - a private stack slot (an argument block such as `dk_bq_a a; dk_bq(&a)`): the caller only
//!   stores words to the slot and passes it to this function, and the function only loads
//!   from it. Nothing else can reach the slot during the call, so the copy gets `noalias N`
//!   on the parameter, and a loaded word that every call site stored with one constant,
//!   global address or global object becomes that constant, address or object.
//!
//! The copies are exact: a constant or address replaces a value that equals it at every call,
//! and the rebuilt pointers are the same addresses. Only facts the C object rule already gives
//! the caller reach the copy.

use super::promote::{object_of, Obj};
use super::util::apply_subst;
use crate::ir::*;
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// Largest function (instructions) that gets a specialised copy.
const CLONE_MAX: usize = 400;

/// Largest private argument slot (words) whose words are tracked.
const SLOT_MAX: i64 = 16;

/// What every call site passes for an argument, or stored in a word of an argument slot.
#[derive(Clone, Debug, PartialEq)]
enum Known {
    /// No call site seen yet.
    Top,
    /// An integer constant of this type.
    Int(Type, i64),
    /// The address `@sym + off`.
    Addr(String, i64),
    /// A pointer into the global `@sym`.
    Obj(String),
    /// Nothing common.
    Bottom,
}

impl Known {
    // TRLC-LINKS: REQ-TC-696
    /// What two call sites have in common.
    fn meet(&self, o: &Known) -> Known {
        match (self, o) {
            (Known::Top, x) | (x, Known::Top) => x.clone(),
            (x, y) if x == y => x.clone(),
            (Known::Addr(s, _) | Known::Obj(s), Known::Addr(t, _) | Known::Obj(t)) if s == t => {
                Known::Obj(s.clone())
            }
            _ => Known::Bottom,
        }
    }

    // TRLC-LINKS: REQ-TC-696
    /// Whether the copy can use it.
    fn useful(&self) -> bool {
        !matches!(self, Known::Top | Known::Bottom)
    }
}

/// What the calls of one function agree on: per parameter, and per word of the parameters
/// that are private argument slots.
#[derive(Clone, Debug, Default)]
struct Facts {
    args: Vec<Known>,
    slots: BTreeMap<usize, Vec<Known>>,
}

impl Facts {
    // TRLC-LINKS: REQ-TC-696
    /// Whether a copy would know anything the original does not.
    fn useful(&self) -> bool {
        self.args.iter().any(Known::useful) || !self.slots.is_empty()
    }
}

/// One caller, with what the site analysis needs of it.
struct Caller<'a> {
    f: &'a Function,
    obj: Vec<Obj>,
    def: BTreeMap<Value, (usize, usize)>,
    idom: Vec<Option<Block>>,
}

impl<'a> Caller<'a> {
    // TRLC-LINKS: REQ-TC-696
    fn new(f: &'a Function) -> Caller<'a> {
        let def = f
            .blocks
            .iter()
            .enumerate()
            .flat_map(|(b, blk)| {
                blk.insts
                    .iter()
                    .enumerate()
                    .filter_map(move |(k, i)| Some((i.result?, (b, k))))
            })
            .collect();
        Caller {
            f,
            obj: object_of(f),
            def,
            idom: idoms(f),
        }
    }

    // TRLC-LINKS: REQ-TC-696
    /// The instruction that defines `v`, if one does.
    fn inst(&self, v: Value) -> Option<&Inst> {
        let &(b, k) = self.def.get(&v)?;
        Some(&self.f.blocks[b].insts[k])
    }

    // TRLC-LINKS: REQ-TC-696
    /// What the value `v` is at a call: a constant, an address or a pointer into a global.
    fn known(&self, v: Value) -> Known {
        match self.inst(v).map(|i| (i.op, &i.imm)) {
            Some((Opcode::Const, Imm::Int(n))) if matches!(self.f.ty(v), Type::I32 | Type::U32) => {
                Known::Int(self.f.ty(v), *n)
            }
            Some((Opcode::Addr, Imm::Sym(s, o))) => Known::Addr(s.clone(), *o),
            _ => match &self.obj[v.0 as usize] {
                Obj::Sym(s) => Known::Obj(s.clone()),
                _ => Known::Bottom,
            },
        }
    }

    // TRLC-LINKS: REQ-TC-696
    /// Whether position `(b, k)` comes before the call at `(cb, ck)` on every path to it.
    fn before(&self, (b, k): (usize, usize), (cb, ck): (usize, usize)) -> bool {
        if b == cb {
            return k < ck;
        }
        dominates(&self.idom, Block(b as u32), Block(cb as u32))
    }
}

/// The stores to a private argument slot, per word: (position, stored value).
type SlotStores = Vec<Vec<((usize, usize), Value)>>;

// TRLC-LINKS: REQ-TC-696
/// The stores to slot `s` of `cx` if the slot is private to the calls of `g`: it is used only
/// as the address of stores (directly or at a constant word offset inside it) and as one
/// argument of calls to `g`.
fn private_slot(cx: &Caller, s: Value, g: &str) -> Option<SlotStores> {
    let words = slot_size(cx, s)?;
    let mut addrs: BTreeMap<Value, usize> = BTreeMap::from([(s, 0)]);
    for i in cx.f.blocks.iter().flat_map(|b| &b.insts) {
        if i.args.contains(&s) {
            slot_use((cx, i), (s, g), (&mut addrs, words))?;
        }
    }
    (!slot_escapes(cx.f, s, &addrs)).then(|| slot_stores(cx.f, &addrs, words))
}

// TRLC-LINKS: REQ-TC-696
/// The words of stack slot `s` of `cx`, if it is a slot of at most [`SLOT_MAX`] words.
fn slot_size(cx: &Caller, s: Value) -> Option<usize> {
    let i = cx.inst(s).filter(|i| i.op == Opcode::Stack)?;
    match i.imm {
        Imm::Int(w) if (1..=SLOT_MAX).contains(&w) => usize::try_from(w).ok(),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-696
/// Whether a word address `addrs` makes of slot `s` leaves `f`'s stores: a terminator uses
/// it, or an instruction other than a store uses it as other than the address.
fn slot_escapes(f: &Function, s: Value, addrs: &BTreeMap<Value, usize>) -> bool {
    let in_term = f
        .blocks
        .iter()
        .any(|b| addrs.keys().any(|&a| term_uses(&b.term, a)));
    in_term || addrs.keys().any(|&a| a != s && !only_store_address(f, a))
}

// TRLC-LINKS: REQ-TC-696
/// Whether terminator `t` uses `v`: as its condition, result or a branch argument.
fn term_uses(t: &Term, v: Value) -> bool {
    matches!(t, Term::CondBr(c, ..) | Term::Switch(c, ..) | Term::Ret(Some(c)) if *c == v)
        || t.targets().iter().any(|x| x.args.contains(&v))
}

// TRLC-LINKS: REQ-TC-696
/// Checks one instruction's use of slot `s` of `words` words, recording the word addresses
/// it makes in `addrs`; `None` when the use makes the slot reachable by others.
fn slot_use(
    (cx, i): (&Caller, &Inst),
    (s, g): (Value, &str),
    (addrs, words): (&mut BTreeMap<Value, usize>, usize),
) -> Option<()> {
    match i.op {
        Opcode::PtrAdd if i.args[0] == s && i.args[1] != s => {
            let off = cx.inst(i.args[1]).and_then(|c| match (c.op, &c.imm) {
                (Opcode::Const, Imm::Int(n)) => Some(*n),
                _ => None,
            })?;
            let w = usize::try_from(off).ok().filter(|&w| w < words)?;
            addrs.insert(i.result?, w);
            Some(())
        }
        Opcode::Store if i.args[0] == s && i.args[1] != s => Some(()),
        Opcode::Call if matches!(&i.imm, Imm::Sym(n, _) if n == g) => {
            (i.args.iter().filter(|&&a| a == s).count() == 1).then_some(())
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-696
/// Whether word address `a` is used only as the address of stores.
fn only_store_address(f: &Function, a: Value) -> bool {
    f.blocks
        .iter()
        .flat_map(|b| &b.insts)
        .all(|i| !i.args.contains(&a) || (i.op == Opcode::Store && i.args[1] != a))
}

// TRLC-LINKS: REQ-TC-696
/// The stores of `f` to the slot's word addresses `addrs`, per word: (position, value). A store
/// of several words is one to each of them.
fn slot_stores(f: &Function, addrs: &BTreeMap<Value, usize>, words: usize) -> SlotStores {
    let mut stores: SlotStores = vec![Vec::new(); words];
    let insts = f
        .blocks
        .iter()
        .enumerate()
        .flat_map(|(b, blk)| blk.insts.iter().enumerate().map(move |(k, i)| ((b, k), i)));
    let to_slot = insts
        .filter(|(_, i)| i.op == Opcode::Store)
        .filter_map(|(at, i)| Some((at, *addrs.get(&i.args[0])?, i.args[1])));
    for (at, first, v) in to_slot {
        let covered = stores.iter_mut().skip(first);
        for word in covered.take(f.ty(v).words() as usize) {
            word.push((at, v));
        }
    }
    stores
}

// TRLC-LINKS: REQ-TC-696
/// What the stored words of a private slot hold at the call at `site`: per word, the meet of
/// every value stored to it, if one of those stores comes before the call on every path.
fn slot_words(cx: &Caller, stores: &SlotStores, site: (usize, usize)) -> Vec<Known> {
    stores
        .iter()
        .map(|ws| {
            if !ws.iter().any(|&(at, _)| cx.before(at, site)) {
                return Known::Bottom;
            }
            let one_word = ws.iter().all(|&(_, v)| cx.f.ty(v).words() == 1);
            let k = ws
                .iter()
                .fold(Known::Top, |k, &(_, v)| k.meet(&cx.known(v)));
            if one_word {
                k
            } else {
                Known::Bottom
            }
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-696
/// What the call of `g` at `(b, k)` in `cx` passes: per argument, and the words of private
/// argument slots whose parameter `g` only loads from, inside the slot (`reach`, per
/// parameter: the words its loads reach, see [`param_reach`]).
fn site_facts(cx: &Caller, (b, k): (usize, usize), (g, reach): (&str, &[Option<i64>])) -> Facts {
    let call = &cx.f.blocks[b].insts[k];
    let args = call.args.iter().map(|&a| cx.known(a)).collect();
    let slots = call
        .args
        .iter()
        .enumerate()
        .filter_map(|(p, &a)| {
            let end = reach.get(p).copied().flatten()?;
            let stores = private_slot(cx, a, g).filter(|st| end <= st.len() as i64)?;
            Some((p, slot_words(cx, &stores, (b, k))))
        })
        .collect();
    Facts { args, slots }
}

// TRLC-LINKS: REQ-TC-696
/// Per parameter of `g`: the end of the words its loads reach (`off + words`) if it is used
/// only to load at offsets from 0 on ([`param_loads`]).
fn param_reach(g: &Function) -> Vec<Option<i64>> {
    (0..g.sig.params.len())
        .map(|p| {
            let loads = param_loads(g, p)?;
            let mut ends = loads.iter().map(|&((b, k), o)| {
                let w = g.blocks[b].insts[k].ty.map_or(1, |t| i64::from(t.words()));
                (o >= 0).then_some(o + w)
            });
            ends.try_fold(0, |m, e| Some(m.max(e?)))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-696
/// What two sets of call-site facts have in common.
fn meet_facts(a: Option<Facts>, b: Facts) -> Facts {
    let Some(a) = a else {
        return b;
    };
    let args = a.args.iter().zip(&b.args).map(|(x, y)| x.meet(y)).collect();
    let slots = a
        .slots
        .iter()
        .filter_map(|(p, ws)| {
            let wb = b.slots.get(p)?;
            Some((*p, ws.iter().zip(wb).map(|(x, y)| x.meet(y)).collect()))
        })
        .collect();
    Facts { args, slots }
}

// TRLC-LINKS: REQ-TC-696
/// The loads through parameter `p` of `g` by word offset, if `p` is used only as the base of
/// constant word offsets and as the address of loads (`None` otherwise).
fn param_loads(g: &Function, p: usize) -> Option<Vec<((usize, usize), i64)>> {
    let pv = *g.blocks.first()?.params.get(p)?;
    if !matches!(g.ty(pv), Type::Ptr(_)) {
        return None;
    }
    let consts = super::util::int_consts(g);
    let mut off: BTreeMap<Value, i64> = BTreeMap::from([(pv, 0)]);
    let mut loads = Vec::new();
    for (b, blk) in g.blocks.iter().enumerate() {
        let in_term = off.keys().any(|&v| term_uses(&blk.term, v))
            || blk
                .term
                .targets()
                .iter()
                .any(|t| t.args.iter().any(|a| off.contains_key(a)));
        if in_term {
            return None;
        }
        for (k, i) in blk.insts.iter().enumerate() {
            param_use(i, (&consts, &mut off), |o| loads.push(((b, k), o)))?;
        }
    }
    Some(loads)
}

// TRLC-LINKS: REQ-TC-696
/// Checks one instruction's use of the parameter's addresses `off`; records a load through
/// one with `load`. `None` when the instruction uses one any other way.
fn param_use(
    i: &Inst,
    (consts, off): (&BTreeMap<Value, i64>, &mut BTreeMap<Value, i64>),
    mut load: impl FnMut(i64),
) -> Option<()> {
    let Some(pos) = i.args.iter().position(|a| off.contains_key(a)) else {
        return Some(());
    };
    let base = off[&i.args[pos]];
    match i.op {
        Opcode::Load if !i.flags.vol => load(base),
        Opcode::PtrAdd if pos == 0 && !off.contains_key(&i.args[1]) => {
            let o = consts.get(&i.args[1])?;
            off.insert(i.result?, base.checked_add(*o)?);
        }
        _ => return None,
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-696
/// The functions that may get a specialised copy: not inlined (`noinline`), compiled for
/// speed, small enough, not variadic, not interrupt handlers, not calling themselves.
fn candidates(m: &Module) -> Vec<String> {
    m.funcs
        .iter()
        .filter(|g| g.attrs.noinline && g.attrs.version() && g.attrs.inline_large())
        .filter(|g| !g.sig.variadic && !g.attrs.interrupt)
        .filter(|g| g.blocks.iter().map(|b| b.insts.len()).sum::<usize>() <= CLONE_MAX)
        .filter(|g| calls_of(g, &g.name).is_empty())
        .map(|g| g.name.clone())
        .collect()
}

// TRLC-LINKS: REQ-TC-696
/// The positions of the direct calls of `name` in `f`.
fn calls_of(f: &Function, name: &str) -> Vec<(usize, usize)> {
    f.blocks
        .iter()
        .enumerate()
        .flat_map(|(b, blk)| {
            blk.insts.iter().enumerate().filter_map(move |(k, i)| {
                let hit = i.op == Opcode::Call && matches!(&i.imm, Imm::Sym(n, _) if n == name);
                hit.then_some((b, k))
            })
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-696
/// What every direct call of `g` in `m` agrees on (`None` without calls).
fn module_facts(m: &Module, g: &Function) -> Option<Facts> {
    let reach = param_reach(g);
    let mut acc: Option<Facts> = None;
    for f in m.funcs.iter().filter(|f| f.name != g.name) {
        let sites = calls_of(f, &g.name);
        if sites.is_empty() {
            continue;
        }
        let cx = Caller::new(f);
        for site in sites {
            acc = Some(meet_facts(acc, site_facts(&cx, site, (&g.name, &reach))));
        }
    }
    acc
}

/// How a copy rebuilds a value: what it becomes, given the space of its type.
enum Rebuild {
    Const(i64),
    Addr(String, i64),
    Cast(String),
}

// TRLC-LINKS: REQ-TC-696
/// How `k` replaces a value of type `ty` in the copy, if the types agree (an integer of the
/// same type, an address or pointer into a global of the pointer's space).
fn rebuild_of(m: &Module, k: &Known, ty: Type) -> Option<Rebuild> {
    let in_space = |s: &str| matches!(ty, Type::Ptr(sp) if m.space_of(s) == Some(sp));
    match k {
        Known::Int(t, n) if *t == ty => Some(Rebuild::Const(*n)),
        Known::Addr(s, o) if in_space(s) => Some(Rebuild::Addr(s.clone(), *o)),
        Known::Obj(s) if in_space(s) => Some(Rebuild::Cast(s.clone())),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-696
/// The instructions that define `v` (of type `ty`) by `r`, reading the original value from
/// `orig` for a cast.
fn rebuild_insts(
    c: &mut Function,
    (v, ty): (Value, Type),
    (r, orig): (&Rebuild, Value),
) -> Vec<Inst> {
    let def = |op, imm, args| Inst {
        result: Some(v),
        ty: Some(ty),
        op,
        flags: Flags::default(),
        imm,
        args,
    };
    match r {
        Rebuild::Const(n) => vec![def(Opcode::Const, Imm::Int(*n), vec![])],
        Rebuild::Addr(s, o) => vec![def(Opcode::Addr, Imm::Sym(s.clone(), *o), vec![])],
        Rebuild::Cast(s) => {
            let (a, ai) = super::util::mk(c, (ty, Opcode::Addr, Imm::Sym(s.clone(), 0)), vec![]);
            let (d, di) =
                super::util::mk(c, (Type::I32, Opcode::PtrDiff, Imm::None), vec![orig, a]);
            vec![ai, di, def(Opcode::PtrAdd, Imm::None, vec![a, d])]
        }
    }
}

// TRLC-LINKS: REQ-TC-696
/// Specialises the parameters of copy `c` for the call-site facts `args`: each known one is
/// renamed, and its old value is defined at the entry from what every call passes. A pointer
/// stays in its register (rebuilt from its global, not replaced by the address: an absolute
/// address cannot share an instruction with a computation) and is recorded in `objects`.
fn specialise_params(m: &Module, c: &mut Function, args: &[Known]) {
    let mut entry = Vec::new();
    for (p, k) in args.iter().enumerate() {
        let v = c.blocks[0].params[p];
        let ty = c.ty(v);
        let Some(r) = param_rebuild(m, c, (p, k)) else {
            continue;
        };
        if let Rebuild::Cast(g) = &r {
            c.attrs.objects.push((p as u32, g.clone()));
        }
        let fresh = c.new_value(ty);
        c.blocks[0].params[p] = fresh;
        let insts = rebuild_insts(c, (v, ty), (&r, fresh));
        entry.extend(insts);
    }
    c.blocks[0].insts.splice(0..0, entry);
}

// TRLC-LINKS: REQ-TC-696
/// How copy `c` defines parameter `p`, which every call passes as `k` (`None`: as passed).
fn param_rebuild(m: &Module, c: &Function, (p, k): (usize, &Known)) -> Option<Rebuild> {
    let ty = c.ty(c.blocks[0].params[p]);
    match rebuild_of(m, k, ty)? {
        // An array base: its accesses are then known apart from the stores through other
        // pointers.
        Rebuild::Addr(g, _) if indexed(c, p) => Some(Rebuild::Cast(g)),
        // A struct read in a loop: cast if the copy writes it back (syn_fm_kern), as passed
        // if it only reads it (amp_tri: the cast cost a register of the constant pool). Not
        // on SHARC+: its loop gains nothing from the fields hoisted out, which are spilled,
        // and every call copies them (syn_fm_kern +299 cycles, the 2146x -1581).
        Rebuild::Addr(g, _) if fields_in_loop(c, p) => {
            (stored_through(c, p) && !sharc_plus()).then_some(Rebuild::Cast(g))
        }
        r => Some(r),
    }
}

// TRLC-LINKS: REQ-TC-696
/// Whether the code is for SHARC+ (the target's `double` model, set by the compiler for the
/// whole compilation, crate::dpplus).
fn sharc_plus() -> bool {
    crate::dpplus::model() == crate::dpplus::DoubleModel::SharcPlus
}

// TRLC-LINKS: REQ-TC-696
/// Whether `c` stores through parameter `p` (at a constant word offset of it or at it).
fn stored_through(c: &Function, p: usize) -> bool {
    let pv = c.blocks[0].params[p];
    let insts = || c.blocks.iter().flat_map(|b| &b.insts);
    let fields: BTreeSet<Value> = insts()
        .filter(|i| i.op == Opcode::PtrAdd && i.args[0] == pv)
        .filter_map(|i| i.result)
        .collect();
    insts().any(|i| i.op == Opcode::Store && (i.args[0] == pv || fields.contains(&i.args[0])))
}

// TRLC-LINKS: REQ-TC-696
/// Whether parameter `p` of `c` is the base of a run-time offset (`buf[i]`) or the start of
/// a stepped pointer (`v++`): the pointer is in a register for that address anyway.
fn indexed(c: &Function, p: usize) -> bool {
    let pv = c.blocks[0].params[p];
    // The start of a pointer the loop steps (`v++`): a branch argument.
    let moves = c
        .blocks
        .iter()
        .any(|b| b.term.targets().iter().any(|t| t.args.contains(&pv)));
    moves
        || c.blocks.iter().flat_map(|b| &b.insts).any(|i| {
            i.op == Opcode::PtrAdd
                && i.args[0] == pv
                && super::util::const_of(c, i.args[1]).is_none()
        })
}

// TRLC-LINKS: REQ-TC-696
/// The successor block indices of every block of `c`.
fn successors(c: &Function) -> Vec<Vec<usize>> {
    c.blocks
        .iter()
        .map(|b| {
            b.term
                .targets()
                .iter()
                .map(|t| t.block.0 as usize)
                .collect()
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-696
/// Whether a loop of `c` loads or stores at a constant word offset of parameter `p`
/// (`t->g` in a filter loop): such a pointer stays in an index register, where the access
/// can share an instruction with a computation.
fn fields_in_loop(c: &Function, p: usize) -> bool {
    let pv = c.blocks[0].params[p];
    let field_of = |i: &Inst| {
        i.op == Opcode::PtrAdd && i.args[0] == pv && super::util::const_of(c, i.args[1]).is_some()
    };
    let field = |a: Value| {
        a == pv
            || c.blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| i.result == Some(a) && field_of(i))
    };
    let succs = successors(c);
    c.blocks.iter().enumerate().any(|(b, blk)| {
        let access = blk
            .insts
            .iter()
            .any(|i| matches!(i.op, Opcode::Load | Opcode::Store) && field(i.args[0]));
        access && on_cycle(&succs, b)
    })
}

// TRLC-LINKS: REQ-TC-696
/// Whether block `b` can reach itself through the successor lists `succs`.
fn on_cycle(succs: &[Vec<usize>], b: usize) -> bool {
    let mut seen = vec![false; succs.len()];
    let mut work: Vec<usize> = succs[b].clone();
    while let Some(x) = work.pop() {
        if x == b {
            return true;
        }
        if !std::mem::replace(&mut seen[x], true) {
            work.extend(&succs[x]);
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-696
/// Gives the private slot parameter `p` of copy `c` its `noalias` extent and replaces the
/// loads of its known words (`words`) by what every call site stored there.
fn specialise_slot(m: &Module, c: &mut Function, (p, words): (usize, &[Known])) {
    if c.attrs.noalias_of(p as u32).is_none() {
        c.attrs.noalias.push((p as u32, words.len() as u32));
        c.attrs.noalias.sort();
    }
    let Some(loads) = param_loads(c, p) else {
        return;
    };
    // Back to front, so that inserted instructions do not move the positions still to do.
    for ((b, k), o) in loads.into_iter().rev() {
        let Some(known) = usize::try_from(o).ok().and_then(|w| words.get(w)) else {
            continue;
        };
        let load = &c.blocks[b].insts[k];
        let (Some(v), Some(ty)) = (load.result, load.ty) else {
            continue;
        };
        let Some(r) = rebuild_of(m, known, ty) else {
            continue;
        };
        let fresh = c.new_value(ty);
        let insts = rebuild_insts(c, (v, ty), (&r, fresh));
        let keep_load = matches!(r, Rebuild::Cast(_));
        c.blocks[b].insts[k].result = Some(fresh);
        let at = if keep_load { k + 1 } else { k };
        let drop = usize::from(!keep_load);
        c.blocks[b].insts.splice(at..at + drop, insts);
    }
}

// TRLC-LINKS: REQ-TC-696
/// A name for the copy of `g` that no function of `m` has.
fn copy_name(m: &Module, g: &str) -> String {
    (0..)
        .map(|n| match n {
            0 => format!("{g}.cp"),
            _ => format!("{g}.cp{n}"),
        })
        .find(|n| m.func(n).is_none() && m.global(n).is_none())
        .unwrap_or_default()
}

// TRLC-LINKS: REQ-TC-696
/// The copy of `g` specialised for `facts`, named `name` (local to the module).
fn specialised_copy(m: &Module, (g, name): (&Function, String), facts: &Facts) -> Function {
    let mut c = g.clone();
    c.name = name;
    c.attrs.export = false;
    for (&p, words) in &facts.slots {
        specialise_slot(m, &mut c, (p, words));
    }
    specialise_params(m, &mut c, &facts.args);
    c
}

// TRLC-LINKS: REQ-TC-696
/// Points every direct call of `from` in `m` at `to`, passing only the arguments `keep` marks.
fn redirect_calls(m: &mut Module, (from, to): (&str, &str), keep: &[bool]) {
    let calls = m
        .funcs
        .iter_mut()
        .filter(|f| f.name != to)
        .flat_map(|f| f.blocks.iter_mut().flat_map(|b| &mut b.insts))
        .filter(|i| i.op == Opcode::Call && matches!(&i.imm, Imm::Sym(n, _) if n == from));
    for i in calls {
        i.imm = Imm::Sym(to.to_string(), 0);
        let mut k = keep.iter();
        i.args.retain(|_| k.next().copied().unwrap_or(true));
    }
}

// TRLC-LINKS: REQ-TC-696
/// Removes the parameters of copy `c` that nothing uses any more (every call passed the same
/// constant or address); returns which parameters stay. Parameters stay when the copy has
/// region or lane facts or a reserve, which name parameters by position.
fn drop_dead_params(c: &mut Function) -> Vec<bool> {
    let params = c.blocks[0].params.clone();
    let by_position = !c.attrs.regions.is_empty() || !c.attrs.lanes.is_empty();
    if by_position || c.attrs.reserve.is_some() {
        return vec![true; params.len()];
    }
    let used = |v: Value| {
        c.blocks
            .iter()
            .any(|b| b.insts.iter().any(|i| i.args.contains(&v)) || term_uses(&b.term, v))
    };
    let keep: Vec<bool> = params.iter().map(|&v| used(v)).collect();
    let new_index: Vec<u32> = keep
        .iter()
        .scan(0u32, |n, &k| {
            let i = *n;
            *n += u32::from(k);
            Some(i)
        })
        .collect();
    c.attrs.noalias = c
        .attrs
        .noalias
        .iter()
        .filter(|(k, _)| keep[*k as usize])
        .map(|&(k, w)| (new_index[k as usize], w))
        .collect();
    c.attrs.objects = c
        .attrs
        .objects
        .iter()
        .filter(|(k, _)| keep[*k as usize])
        .map(|(k, g)| (new_index[*k as usize], g.clone()))
        .collect();
    let mut it = keep.iter();
    c.blocks[0].params.retain(|_| *it.next().unwrap_or(&true));
    let mut it = keep.iter();
    c.sig.params.retain(|_| *it.next().unwrap_or(&true));
    keep
}

// TRLC-LINKS: REQ-TC-696
/// Whether call-site specialisation is switched off (`SIR_NO_SPECIALIZE`).
fn disabled() -> bool {
    std::env::var_os("SIR_NO_SPECIALIZE").is_some()
}

// TRLC-LINKS: REQ-TC-696
/// The local function `name` keeps no address derived from its argument `k`.
fn forgets_arg(m: &Module, name: &str, k: usize) -> bool {
    let Some(g) = m.func(name) else { return false };
    if g.attrs.export || g.sig.ret.is_some() || g.sig.variadic {
        return false;
    }
    let param = g.blocks[0].params.get(k);
    param.is_some_and(|p| crate::noalias::derived(g, *p).is_some())
}

/// A slot and the addresses made from it with one offset.
struct SlotAddresses {
    slot: Value,
    all: BTreeSet<Value>,
}

impl SlotAddresses {
    // TRLC-LINKS: REQ-TC-696
    /// Whether `i` uses the slot only by a load, a store, an offset, or as the argument of a
    /// call that forgets it.
    fn used_privately(&self, m: &Module, i: &Inst) -> bool {
        let mut uses = i.args.iter().enumerate();
        let Some((k, &v)) = uses.find(|(_, v)| self.all.contains(v)) else {
            return true;
        };
        if uses.any(|(_, v)| self.all.contains(v)) {
            return false;
        }
        match (&i.op, &i.imm) {
            (Opcode::Load | Opcode::Store, _) => k == 0,
            (Opcode::PtrAdd, _) => k == 0 && v == self.slot,
            (Opcode::Call, Imm::Sym(name, 0)) => v == self.slot && forgets_arg(m, name, k),
            _ => false,
        }
    }
}

// TRLC-LINKS: REQ-TC-696
/// A caller may read back a small output slot and reuse it across several
/// helpers. Each call still has exclusive access if no helper retains it and
/// the caller uses derived addresses only for its own loads and stores.
fn private_output(m: &Module, cx: &Caller, slot: Value) -> Option<u32> {
    let words = slot_size(cx, slot)? as u32;
    let insts = cx.f.blocks.iter().flat_map(|b| &b.insts);
    let offsets = insts
        .clone()
        .filter(|i| i.op == Opcode::PtrAdd && i.args[0] == slot)
        .filter_map(|i| i.result);
    let addresses = SlotAddresses {
        slot,
        all: offsets.chain([slot]).collect(),
    };
    let mut ends = cx.f.blocks.iter().flat_map(|b| b.term.uses());
    let escapes = ends.any(|v| addresses.all.contains(&v));
    let mut body = insts;
    (!escapes && body.all(|i| addresses.used_privately(m, i))).then_some(words)
}

// TRLC-LINKS: REQ-TC-696
/// The pointer arguments of call `i` and their positions.
fn pointer_args<'a>(f: &'a Function, i: &'a Inst) -> impl Iterator<Item = (usize, Value)> + 'a {
    let args = i.args.iter().copied().enumerate();
    args.filter(|(_, a)| matches!(f.ty(*a), Type::Ptr(_)))
}

// TRLC-LINKS: REQ-TC-696
/// An instruction that names a symbol, with the name and the offset.
fn named(i: &Inst) -> Option<(&Inst, &String, i64)> {
    match &i.imm {
        Imm::Sym(name, off) => Some((i, name, *off)),
        _ => None,
    }
}

/// What the calls of a module show about its functions.
#[derive(Default)]
struct CallFacts {
    /// Functions whose address is taken: not all their callers are known.
    hidden: BTreeSet<String>,
    /// Private words behind pointer argument `k` in every call of a function (0: none).
    words: BTreeMap<(String, usize), u32>,
}

impl CallFacts {
    // TRLC-LINKS: REQ-TC-696
    fn of(m: &Module) -> CallFacts {
        let mut facts = CallFacts::default();
        let words = m.globals.iter().flat_map(|g| g.init.iter().flatten());
        facts.hidden.extend(words.filter_map(|w| match w {
            InitWord::Addr(name, _) => Some(name.clone()),
            _ => None,
        }));
        m.funcs.iter().for_each(|f| facts.caller(m, f));
        facts
    }

    // TRLC-LINKS: REQ-TC-696
    /// Adds the calls and the other uses of symbols in `f`.
    fn caller(&mut self, m: &Module, f: &Function) {
        let cx = std::cell::LazyCell::new(|| Caller::new(f));
        let insts = f.blocks.iter().flat_map(|b| &b.insts);
        for (i, name, off) in insts.filter_map(named) {
            if i.op == Opcode::Call && off == 0 {
                self.call(name, pointer_args(f, i), |a| private_output(m, &cx, a));
            } else {
                self.hidden.insert(name.clone());
            }
        }
    }

    // TRLC-LINKS: REQ-TC-696
    /// Intersects the extents known for `name` with those of a call that passes the pointers
    /// `args`; `private`: the private words at an address of the caller.
    fn call(
        &mut self,
        name: &str,
        args: impl Iterator<Item = (usize, Value)>,
        private: impl Fn(Value) -> Option<u32>,
    ) {
        for (k, a) in args {
            let n = self.words.entry((name.to_string(), k)).or_insert(u32::MAX);
            if *n != 0 {
                *n = (*n).min(private(a).unwrap_or(0));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-696
    /// Every caller of `f` is a direct call in this module.
    fn all_calls_known(&self, f: &Function, asm: &[String]) -> bool {
        let entered = f.attrs.export || f.attrs.interrupt || f.attrs.init;
        let named = self.hidden.contains(&f.name) || asm.iter().any(|a| a.contains(&f.name));
        !entered && !named
    }

    // TRLC-LINKS: REQ-TC-696
    /// Marks the parameters of `f` whose private words every call shows.
    fn annotate(&self, f: &mut Function) {
        for k in 0..f.sig.params.len() {
            let words = self.words.get(&(f.name.clone(), k)).copied().unwrap_or(0);
            if words > 0 && f.attrs.noalias_of(k as u32).is_none() {
                f.attrs.noalias.push((k as u32, words));
                f.attrs.noalias.sort();
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-696
/// Only local, directly called helpers have a closed set of callers. Intersect
/// slot extents across all their calls before annotating the original body.
fn infer_private_outputs(m: &mut Module) {
    let facts = CallFacts::of(m);
    let asm = &m.asm;
    let known = m.funcs.iter_mut().filter(|f| facts.all_calls_known(f, asm));
    known.for_each(|f| facts.annotate(f));
}

/// Gives every `noinline` function of `m` whose direct calls agree on a constant, a global
/// address, a global object or the words of a private argument slot a copy specialised for
/// them (see the module documentation), and points those calls at it. Returns how many
/// copies it made. An unexported original that nothing calls any more is left for
/// [`super::remove_unused_functions`].
// TRLC-LINKS: REQ-TC-696
pub fn specialize_calls(m: &mut Module) -> usize {
    if disabled() {
        return 0;
    }
    infer_private_outputs(m);
    let mut made = 0;
    for name in candidates(m) {
        let Some(g) = m.func(&name) else {
            continue;
        };
        let Some(facts) = module_facts(m, g).filter(Facts::useful) else {
            continue;
        };
        let copy = copy_name(m, &name);
        let mut c = specialised_copy(m, (g, copy.clone()), &facts);
        let keep = drop_dead_params(&mut c);
        redirect_calls(m, (&name, &copy), &keep);
        m.funcs.push(c);
        made += 1;
    }
    made
}

/// Removes the pointer rebuilds of [`specialize_calls`] once the memory passes have used
/// them: `ptradd @g, (ptrdiff p, @g)` is `p`. Returns whether it changed anything.
// TRLC-LINKS: REQ-TC-696
pub fn fold_object_casts(f: &mut Function) -> bool {
    let def: BTreeMap<Value, Inst> = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|i| Some((i.result?, i.clone())))
        .collect();
    let sym = |v: &Value| match def.get(v) {
        Some(Inst {
            op: Opcode::Addr,
            imm: Imm::Sym(s, o),
            ..
        }) => Some((s.clone(), *o)),
        _ => None,
    };
    let mut map = BTreeMap::new();
    for i in def.values().filter(|i| i.op == Opcode::PtrAdd) {
        let Some(d) = def.get(&i.args[1]).filter(|d| d.op == Opcode::PtrDiff) else {
            continue;
        };
        let (p, r) = (d.args[0], i.result.unwrap_or(d.args[0]));
        let same = sym(&i.args[0]).is_some() && sym(&i.args[0]) == sym(&d.args[1]);
        if same && f.ty(p) == f.ty(r) {
            map.insert(r, p);
        }
    }
    apply_subst(f, &map);
    !map.is_empty()
}

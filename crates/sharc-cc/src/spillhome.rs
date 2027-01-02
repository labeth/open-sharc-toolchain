// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-REGALLOC
//! Spill to home: spill slots moved onto the memory word their value comes from.
//!
//! A carried value of a loop that keeps a struct word in a register (`x = s->w` before the
//! loop, `s->w = x` after it) and does not fit in the registers takes a round trip: the
//! allocator loads the word, stores it to a spill slot, reloads it in the loop, and after
//! the loop reloads the slot and stores it back to the word. When nothing else reads or
//! writes that word while the value lives, the word itself can be the spill slot: the copy
//! to the slot and the copy back go, and the loop spills and reloads through the word.
//!
//! [`apply`] runs on an allocation's final code (virtual registers, slots still symbolic).
//! It groups the one-word spill slots with the struct word ("home") they are copied from or
//! to, and moves a group onto its home only if a forward must-analysis over the whole
//! function shows the move unobservable. The analysis tracks which names equal the home
//! word's content in the new program: `Mem`, the original program's word, and every slot of
//! the group (the old program's slot contents), plus the registers that hold that content:
//!
//! - a reload of slot `s` needs `s`; a load of the word by the program, a call and any access
//!   that may touch the word (or a return) need `Mem`;
//! - a store of a register that already holds the content changes nothing (it is dropped:
//!   the copy into the slot after the load from the word, the store back from a reload),
//!   any other store makes the stored register and the stored-to name the content;
//! - a store that may touch the word keeps only `Mem`; paths meet by intersection.
//!
//! Which accesses may touch a word, [`Oracle`]: the function's own stack frame and other
//! words at constant offsets from the same root never do; with a `noalias N` root
//! ([`MFunc::noalias`], the SIR path) whose derived pointers never escape (no store of one,
//! no copy to a physical register, no call or inline assembly reading one) an access
//! through a pointer not derived from the root misses the root's N words (the promise of
//! `sir::noalias`). Everything else may touch the word.
//!
//! The pass leaves out a function that accesses volatile memory or runs an intrinsic
//! ([`MFunc::waits`]): the instructions do not say which word is volatile, and the function may
//! wait there. In the others a word that is not the root's alone takes no value ahead of the
//! program's own store around a loop that may never leave (any but a DO loop). A call, inline
//! assembly and the function's end need the program's word anyway. Otherwise what an interrupt
//! handler puts into the word would be lost, though the program never stores it.
//!
//! The register allocation checker ([`crate::racheck`]) validates the result independently
//! (homes as locations next to the slots). `SHARC_CC_NO_SPILL_HOME=1` turns the pass off,
//! `SHARC_CC_NO_EXCLUSIVE=1` only the use of exclusive words in packing and slot filling,
//! `SHARC_CC_SPILL_HOME_TRACE=1` reports the groups.

use crate::addrspan::Spans;
use crate::mir::{Addr, Class, MFunc, Reg, MI};
use crate::regalloc::{cfg, segments, Cfg};
use crate::regs::Regs;
use std::collections::{BTreeMap, BTreeSet};

/// Word `off` of the object `root` (a virtual register defined once, in the entry block)
/// points to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Home {
    pub root: u32,
    pub off: i32,
}

/// A word that only accesses `DM(off, base)` touch ([`MFunc::exclusive`]): in the whole
/// function (`scope` `None`) or inside the DO loop with end label `scope`. With `loads`
/// false, other accesses may still read it (none writes it).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exclusive {
    pub scope: Option<u32>,
    pub base: Reg,
    pub off: i32,
    pub loads: bool,
}

/// How an original instruction relates to a home word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Touch {
    /// It does not access the word.
    No,
    /// A load of exactly the word (top-level `Ld`).
    Load,
    /// A store of exactly the word (top-level `St`).
    Store,
    /// It may read the word (an access through another pointer, a load inside a bundle).
    MayRead,
    /// It may read and write it (a store through another pointer, a call, inline assembly).
    MayWrite,
    /// It leaves the function: the word must hold the original program's value.
    Exit,
}

/// Per home word, the loops (by index into a list of bodies) that keep it to themselves and
/// whether no other access of such a loop reads it either.
type PrivateIndex = BTreeMap<Home, Vec<(usize, bool)>>;

/// What the original code says about the words homes may live in.
#[derive(Debug)]
pub struct Oracle<'a> {
    spans: Spans<'a>,
    /// Possible roots: virtual registers defined once, in the entry block, by a copy of a
    /// physical register.
    roots: BTreeSet<u32>,
    /// `noalias` roots whose derived pointers do not escape, with their extent in words.
    owned: BTreeMap<u32, u32>,
    /// Per root, the registers that may hold a pointer derived from it by computation.
    derived: BTreeMap<u32, BTreeSet<u32>>,
    /// The instructions of the loops with `private` words ([`MFunc::private`]).
    bodies: Vec<BTreeSet<usize>>,
    /// Per word, the loops that keep it to themselves and whether no other access of such a
    /// loop reads it either.
    private: PrivateIndex,
    insts: &'a [MI],
}

// TRLC-LINKS: REQ-TC-514
/// The address registers of `a`.
fn addr_regs(a: &Addr) -> Vec<Reg> {
    match a {
        Addr::Off(b, _) | Addr::PostImm(b, _) => vec![*b],
        Addr::Post(b, m) | Addr::PreM(m, b) => vec![*b, *m],
        Addr::Abs(..) | Addr::Slot(..) => vec![],
    }
}

// TRLC-LINKS: REQ-TC-514
/// The instruction and the parts of a bundle.
fn parts(mi: &MI) -> Vec<&MI> {
    match mi {
        MI::Multi(v) => v.iter().collect(),
        m => vec![m],
    }
}

// TRLC-LINKS: REQ-TC-514
/// The address of a memory access, if `mi` is one.
fn access(mi: &MI) -> Option<(&Addr, bool)> {
    match mi {
        MI::Ld(_, _, a) | MI::LdC(_, _, a) => Some((a, false)),
        MI::St(_, _, a) | MI::StC(_, _, a) => Some((a, true)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-514
/// Single-definition virtual registers of the entry block defined by a copy of a physical
/// register (arguments): fixed addresses for the whole call.
fn entry_roots(orig: &[MI]) -> BTreeSet<u32> {
    let defs = def_counts(orig);
    let entry_end = orig
        .iter()
        .position(|m| matches!(m, MI::Label(_) | MI::Jump(..) | MI::Do(..)))
        .unwrap_or(orig.len());
    orig[..entry_end]
        .iter()
        .filter_map(|m| match m {
            MI::Mov(None, Reg::V(n), p) if !p.is_virtual() && defs.get(n) == Some(&1) => Some(*n),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-514
/// How often each virtual register of `insts` is defined.
fn def_counts(insts: &[MI]) -> BTreeMap<u32, usize> {
    let mut defs: BTreeMap<u32, usize> = BTreeMap::new();
    let all = insts.iter().flat_map(|m| m.defs_uses().0);
    for n in all.filter_map(vnum) {
        *defs.entry(n).or_default() += 1;
    }
    defs
}

// TRLC-LINKS: REQ-TC-514
/// The number of a virtual register.
fn vnum(r: Reg) -> Option<u32> {
    match r {
        Reg::V(n) => Some(n),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-514
/// `r` is a virtual register of `set`.
fn is_in(set: &BTreeSet<u32>, r: &Reg) -> bool {
    matches!(r, Reg::V(n) if set.contains(n))
}

// TRLC-LINKS: REQ-TC-514
/// One pass of [`derived`]: grows `set`, notes an escape in `esc`.
fn derive_pass(orig: &[MI], set: &mut BTreeSet<u32>, esc: &mut bool) -> bool {
    let mut grew = false;
    for mi in orig.iter().flat_map(parts) {
        if !mi.defs_uses().1.iter().any(|r| is_in(set, r)) {
            continue;
        }
        let (defs, e) = derived_defs(mi, set);
        *esc |= e || defs.iter().any(|r| !r.is_virtual());
        for n in defs.into_iter().filter_map(vnum) {
            grew |= set.insert(n);
        }
    }
    grew
}

// TRLC-LINKS: REQ-TC-514
/// The registers `mi`, which reads a register of `set`, defines as derived pointers, and
/// whether it lets one escape (a store of one, a call, inline assembly).
fn derived_defs(mi: &MI, set: &BTreeSet<u32>) -> (Regs, bool) {
    let d = mi.defs_uses().0;
    let updates = |a: &Addr| addr_regs(a).into_iter().filter(|r| d.contains(r)).collect();
    match mi {
        MI::Ld(_, _, a) | MI::LdC(_, _, a) => (updates(a), false),
        MI::St(x, _, a) | MI::StC(x, _, a) => (updates(a), is_in(set, x)),
        MI::Call(_) | MI::CallInd(_) | MI::Asm(_) | MI::Raw(_) => (Regs::default(), true),
        _ => (d.clone(), false),
    }
}

// TRLC-LINKS: REQ-TC-514
/// The registers that may hold a pointer derived from `root` by computation (copies,
/// arithmetic, address updates; not through memory), and whether one escapes: stored to
/// memory, copied to a physical register, or read by a call or inline assembly (a loaded
/// pointer could then be based on the root).
fn derived(orig: &[MI], root: u32) -> (BTreeSet<u32>, bool) {
    let mut set = BTreeSet::from([root]);
    let mut esc = false;
    while derive_pass(orig, &mut set, &mut esc) {}
    (set, esc)
}

// TRLC-LINKS: REQ-TC-515
/// The instructions of each loop with `private` words ([`MFunc::private`]): the loop the
/// labelled block heads, or the DO loop it sets up (the loop whose header starts right after
/// a `DO` in that block).
fn private_loops(shadow: &MFunc) -> Vec<(BTreeSet<usize>, Home, bool)> {
    let g = cfg(shadow);
    let loops = crate::regalloc::natural_loops(&g);
    let at = |i: usize| g.blocks.iter().position(|b| b.0 == i);
    let mut out = Vec::new();
    for w in &shadow.private {
        let Reg::V(root) = w.root else { continue };
        let Some(l) = shadow.insts.iter().position(|m| *m == MI::Label(w.label)) else {
            continue;
        };
        let Some(b) = g.blocks.iter().position(|b| b.0 <= l && l < b.1) else {
            continue;
        };
        // The block's own code up to the next label (its exit test, the count) may set up a
        // DO loop.
        let after_do = shadow.insts[l + 1..]
            .iter()
            .take_while(|m| !matches!(m, MI::Label(_)))
            .position(|m| matches!(m, MI::Do(..)))
            .and_then(|i| at(l + 1 + i + 1));
        let header = if loops.iter().any(|x| x.0 == b) {
            Some(b)
        } else {
            after_do
        };
        let Some(body) = header.and_then(|h| loops.iter().find(|x| x.0 == h)) else {
            continue;
        };
        let insts = body
            .1
            .iter()
            .flat_map(|k| g.blocks[*k].0..g.blocks[*k].1)
            .collect();
        out.push((insts, Home { root, off: w.off }, w.loads));
    }
    out
}

// TRLC-LINKS: REQ-TC-515
/// The loop bodies of `loops` once each, and per word with a root in `roots` its loops.
fn private_index(
    loops: Vec<(BTreeSet<usize>, Home, bool)>,
    roots: &BTreeSet<u32>,
) -> (Vec<BTreeSet<usize>>, PrivateIndex) {
    let mut bodies: Vec<BTreeSet<usize>> = Vec::new();
    let mut private: PrivateIndex = BTreeMap::new();
    for (body, h, loads) in loops.into_iter().filter(|p| roots.contains(&p.1.root)) {
        let b = match bodies.iter().position(|x| *x == body) {
            Some(b) => b,
            None => {
                bodies.push(body);
                bodies.len() - 1
            }
        };
        private.entry(h).or_default().push((b, loads));
    }
    (bodies, private)
}

// TRLC-LINKS: REQ-TC-514
/// An access at offset `k` from a home's root touches word `off` (and the next word in SIMD
/// mode, `simd`).
fn same_root_touch(k: i32, off: i32, simd: bool) -> bool {
    k <= off && off <= k + i32::from(simd)
}

impl<'a> Oracle<'a> {
    // TRLC-LINKS: REQ-TC-514
    /// The facts of `shadow`, a function whose code is the original code.
    pub fn new(shadow: &'a MFunc) -> Oracle<'a> {
        let roots = entry_roots(&shadow.insts);
        let (bodies, private) = private_index(private_loops(shadow), &roots);
        let mut owned = BTreeMap::new();
        let mut der = BTreeMap::new();
        let wanted: BTreeSet<u32> = shadow
            .noalias
            .keys()
            .filter_map(|r| match r {
                Reg::V(v) => Some(*v),
                _ => None,
            })
            .chain(private.keys().map(|h| h.root))
            .filter(|v| roots.contains(v))
            .collect();
        for v in wanted {
            let (set, esc) = derived(&shadow.insts, v);
            if let (Some(n), false) = (shadow.noalias.get(&Reg::V(v)), esc) {
                owned.insert(v, *n);
            }
            der.insert(v, set);
        }
        Oracle {
            spans: Spans::new(shadow),
            roots,
            owned,
            derived: der,
            bodies,
            private,
            insts: &shadow.insts,
        }
    }

    // TRLC-LINKS: REQ-TC-514
    /// The home an address names exactly: a constant offset from a root.
    pub fn home_of(&self, a: &Addr) -> Option<Home> {
        match a {
            Addr::Off(Reg::V(r), k) if self.roots.contains(r) => Some(Home { root: *r, off: *k }),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-514
    /// `h` lies inside the extent of a `noalias` root whose pointers do not escape.
    fn owned(&self, h: Home) -> bool {
        self.owned
            .get(&h.root)
            .is_some_and(|n| h.off >= 0 && (h.off as i64) < i64::from(*n))
    }

    // TRLC-LINKS: REQ-TC-514
    /// No address register of `a` holds a pointer computed from `h`'s root.
    fn not_derived(&self, a: &Addr, h: Home) -> bool {
        let Some(set) = self.derived.get(&h.root) else {
            return false;
        };
        !addr_regs(a)
            .iter()
            .any(|r| matches!(r, Reg::V(n) if set.contains(n)))
    }

    // TRLC-LINKS: REQ-TC-515
    /// Original instruction `i` lies in a loop that keeps `h` to itself against an access
    /// that reads (`!store`) or writes it.
    fn kept_private(&self, i: usize, h: Home, store: bool) -> bool {
        self.private.get(&h).is_some_and(|ls| {
            ls.iter()
                .any(|(b, loads)| (store || *loads) && self.bodies[*b].contains(&i))
        })
    }

    // TRLC-LINKS: REQ-TC-514, REQ-TC-515
    /// Whether access `acc` (address, store) of original instruction `i` may touch the word
    /// `h`; in SIMD mode (`simd`) an access also moves the next word (PGR table 6-4).
    pub fn may_touch(&self, (a, store): (&Addr, bool), h: Home, (i, simd): (usize, bool)) -> bool {
        match a {
            // The function's own frame: no pointer from before the call reaches it.
            Addr::Slot(..) => false,
            Addr::Abs(..) => !self.owned(h) && !self.kept_private(i, h, store),
            Addr::Off(Reg::V(b), k) if *b == h.root => same_root_touch(*k, h.off, simd),
            _ => !self.unrelated(a, h, (i, store)) && !self.span_apart(a, h, simd),
        }
    }

    // TRLC-LINKS: REQ-TC-514, REQ-TC-515
    /// `a` cannot reach `h`: not computed from its root, which owns the word or whose loop
    /// around instruction `i` keeps it to itself against this kind of access.
    fn unrelated(&self, a: &Addr, h: Home, (i, store): (usize, bool)) -> bool {
        let fact = self.owned(h) || self.kept_private(i, h, store);
        fact && self.not_derived(a, h)
    }

    // TRLC-LINKS: REQ-TC-514
    /// Address spans keep `a` off `h` (one-word accesses only, not in SIMD mode).
    fn span_apart(&self, a: &Addr, h: Home, simd: bool) -> bool {
        !simd && self.apart(a, h)
    }

    // TRLC-LINKS: REQ-TC-514
    /// Address spans ([`crate::addrspan`]) keep `a` off `h`.
    fn apart(&self, a: &Addr, h: Home) -> bool {
        let w = Addr::Off(Reg::V(h.root), h.off);
        match (self.spans.of(a), self.spans.of(&w)) {
            (Some(x), Some(y)) => self.spans.apart(&x, &y),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-514
    /// How original instruction `i` (in SIMD mode: `simd`) relates to the word `h`.
    pub fn touch(&self, i: usize, h: Home, simd: bool) -> Touch {
        let mi = &self.insts[i];
        if let Some(t) = self.whole(mi, h, simd) {
            return t;
        }
        let mut t = Touch::No;
        for acc in parts(mi).into_iter().filter_map(access) {
            match acc {
                _ if !self.may_touch(acc, h, (i, simd)) => {}
                (_, true) => return Touch::MayWrite,
                (_, false) => t = Touch::MayRead,
            }
        }
        t
    }

    // TRLC-LINKS: REQ-TC-514
    /// How `mi` relates to `h` as a whole: leaving the function, a call or assembly the word's
    /// root does not own, a plain access of exactly the word; `None` for anything else.
    fn whole(&self, mi: &MI, h: Home, simd: bool) -> Option<Touch> {
        let exact = |a: &Addr| !simd && self.home_of(a) == Some(h);
        match mi {
            MI::Ret | MI::Rti | MI::RestoreRet(_) | MI::JumpInd(..) => Some(Touch::Exit),
            MI::Call(_) | MI::CallInd(_) | MI::Asm(_) | MI::Raw(_) => {
                (!self.owned(h)).then_some(Touch::MayWrite)
            }
            MI::Ld(_, false, a) if exact(a) => Some(Touch::Load),
            MI::St(_, false, a) if exact(a) => Some(Touch::Store),
            _ => None,
        }
    }
}

/// A spill slot or a home word: the nodes of [`groups`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Node {
    Slot(u32),
    Home(Home),
}

/// The allocation [`apply`] works on.
#[derive(Debug)]
pub struct Final<'a> {
    pub mf: &'a mut MFunc,
    /// Original instruction of every final one (`None`: inserted).
    pub origin: &'a mut Vec<Option<usize>>,
    /// The code the allocator was given.
    pub orig: &'a [MI],
    /// The register of every final virtual register.
    pub assign: &'a BTreeMap<u32, Reg>,
}

/// Read-only view of the final code with the facts [`apply`] uses.
struct View<'a> {
    fin: &'a [MI],
    origin: &'a [Option<usize>],
    orig: &'a [MI],
    oracle: &'a Oracle<'a>,
    /// One-word spill slots referred to only by plain loads and stores outside SIMD regions.
    slots: BTreeSet<u32>,
    simd: Vec<bool>,
    g: Cfg,
    /// [`loaded_once`]: registers that always hold one node's value.
    loaded: BTreeMap<Reg, Node>,
}

impl View<'_> {
    // TRLC-LINKS: REQ-TC-514
    /// The home final instruction `j` loads or stores exactly (an original access), with
    /// its data register.
    fn exact(&self, j: usize) -> Option<(Home, Reg, bool)> {
        let o = self.origin[j]?;
        match (&self.orig[o], &self.fin[j]) {
            (MI::Ld(_, false, a), MI::Ld(x, false, _)) => {
                Some((self.oracle.home_of(a)?, *x, false))
            }
            (MI::St(_, false, a), MI::St(x, false, _)) => Some((self.oracle.home_of(a)?, *x, true)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-514
    /// The node (home or candidate slot) final instruction `j` loads or stores, with its data
    /// register and whether it stores.
    fn node_ref(&self, j: usize) -> Option<(Node, Reg, bool)> {
        match (self.exact(j), self.slot_ref(j)) {
            (Some((h, x, st)), _) => Some((Node::Home(h), x, st)),
            (_, Some((sl, x, st))) => Some((Node::Slot(sl), x, st)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-514, REQ-TC-1621
    /// The edge from block `b` to `s` is the way back of a DO loop, whose rounds are counted.
    fn counted(&self, b: usize, s: usize) -> bool {
        let (from, to) = (self.g.blocks[b], self.g.blocks[s].0);
        let Some(MI::Do(_, end)) = to.checked_sub(1).map(|k| &self.fin[k]) else {
            return false;
        };
        self.fin[from.0..from.1].contains(&MI::LoopEnd(*end))
    }

    // TRLC-LINKS: REQ-TC-514
    /// The candidate slot final instruction `j` loads or stores, with its data register.
    fn slot_ref(&self, j: usize) -> Option<(u32, Reg, bool)> {
        match &self.fin[j] {
            MI::Ld(x, false, Addr::Slot(s, 0)) if self.slots.contains(s) => Some((*s, *x, false)),
            MI::St(x, false, Addr::Slot(s, 0)) if self.slots.contains(s) => Some((*s, *x, true)),
            _ => None,
        }
    }
}

// TRLC-LINKS: REQ-TC-514
/// Per instruction, whether it lies in a SIMD region.
fn simd_flags(fin: &[MI]) -> Vec<bool> {
    let mut on = false;
    fin.iter()
        .map(|m| {
            match m {
                MI::SimdOn(..) => on = true,
                MI::SimdOff(..) => on = false,
                _ => {}
            }
            on
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-514
/// One-word spill slots (not named by the original code) accessed only by top-level data
/// register loads and stores of word 0 outside SIMD regions.
fn plain_slots(mf: &MFunc, orig: &[MI], simd: &[bool]) -> BTreeSet<u32> {
    let mut bad: BTreeSet<u32> = BTreeSet::new();
    let mut seen: BTreeSet<u32> = BTreeSet::new();
    let named = |m: &MI, out: &mut BTreeSet<u32>| {
        for p in parts(m) {
            if let MI::SlotAddr(_, s, _) = p {
                out.insert(*s);
            }
            if let Some((Addr::Slot(s, _), _)) = access(p) {
                out.insert(*s);
            }
        }
    };
    for m in orig {
        named(m, &mut bad);
    }
    for (j, m) in mf.insts.iter().enumerate() {
        let plain = match m {
            MI::Ld(Reg::V(x), false, Addr::Slot(s, 0))
            | MI::St(Reg::V(x), false, Addr::Slot(s, 0)) => {
                (mf.vclass[*x as usize] == Class::R && !simd[j]).then_some(*s)
            }
            _ => None,
        };
        match plain {
            Some(s) => {
                seen.insert(s);
            }
            None => named(m, &mut bad),
        }
    }
    seen.into_iter()
        .filter(|s| !bad.contains(s) && mf.slots.get(*s as usize) == Some(&1))
        .collect()
}

/// Union-find over [`Node`]s, plus slot-only links so a failing loop's slots can be separated
/// from another loop's slots that share only the same home.
#[derive(Default)]
struct Links {
    up: BTreeMap<Node, Node>,
    slot_up: BTreeMap<u32, u32>,
    /// Links per home (how often a value moves between it and a slot), by direction:
    /// (loaded from the word, stored to it).
    weight: BTreeMap<Home, (u32, u32)>,
}

impl Links {
    // TRLC-LINKS: REQ-TC-514
    fn find(&self, mut n: Node) -> Node {
        while let Some(p) = self.up.get(&n) {
            n = *p;
        }
        n
    }

    // TRLC-LINKS: REQ-TC-514
    fn join(&mut self, a: Node, b: Node) {
        let (x, y) = (self.find(a), self.find(b));
        if x != y {
            self.up.insert(x, y);
        }
        if let (Node::Slot(sa), Node::Slot(sb)) = (a, b) {
            self.join_slot(sa, sb);
        }
    }

    // TRLC-LINKS: REQ-TC-514, REQ-TC-653
    fn find_slot(&self, mut s: u32) -> u32 {
        while let Some(p) = self.slot_up.get(&s) {
            s = *p;
        }
        s
    }

    // TRLC-LINKS: REQ-TC-514, REQ-TC-653
    fn join_slot(&mut self, a: u32, b: u32) {
        let (x, y) = (self.find_slot(a), self.find_slot(b));
        if x != y {
            self.slot_up.insert(x, y);
        }
    }

    // TRLC-LINKS: REQ-TC-514, REQ-TC-653
    /// Partitions `slots` by direct slot-to-slot transfers (ignoring links through a home).
    fn slot_components(&self, slots: &BTreeSet<u32>) -> Vec<BTreeSet<u32>> {
        let mut by_root: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
        for &s in slots {
            by_root.entry(self.find_slot(s)).or_default().insert(s);
        }
        by_root.into_values().collect()
    }
}

// TRLC-LINKS: REQ-TC-514
/// Links of one block: a value loaded from one node and stored to another, unchanged.
fn link_block(v: &View, (s, e): (usize, usize), links: &mut Links) {
    let mut src: BTreeMap<Reg, Node> = BTreeMap::new();
    for j in s..e {
        let here = v.node_ref(j);
        let moved = here
            .filter(|h| h.2)
            .and_then(|(n, x, _)| Some((*src.get(&x).or_else(|| v.loaded.get(&x))?, n)));
        if let Some((from, to)) = moved {
            link_pair(links, from, to);
        }
        for d in v.fin[j].defs_uses().0 {
            src.remove(&d);
        }
        if let Some((n, x, false)) = here {
            src.insert(x, n);
        }
    }
}

// TRLC-LINKS: REQ-TC-514
/// The registers of `v` defined once, by a load of a home or candidate slot: the node each
/// one always holds (so a store of it anywhere moves that node's value).
fn loaded_once(v: &View) -> BTreeMap<Reg, Node> {
    let defs = def_counts(v.fin);
    (0..v.fin.len())
        .filter_map(|j| v.node_ref(j))
        .filter(|(_, x, st)| !st && vnum(*x).is_some_and(|n| defs.get(&n) == Some(&1)))
        .map(|(n, x, _)| (x, n))
        .collect()
}

// TRLC-LINKS: REQ-TC-514
/// Records the move of a value from node `from` to node `to`.
fn link_pair(links: &mut Links, from: Node, to: Node) {
    if from == to || matches!((from, to), (Node::Home(_), Node::Home(_))) {
        return;
    }
    if let Node::Home(h) = from {
        links.weight.entry(h).or_default().0 += 1;
    }
    if let Node::Home(h) = to {
        links.weight.entry(h).or_default().1 += 1;
    }
    links.join(from, to);
}

/// A group: the slots that may move onto one of its homes, homes best first.
struct Group {
    slots: BTreeSet<u32>,
    homes: Vec<Home>,
}

// TRLC-LINKS: REQ-TC-514
/// The groups of linked slots and homes; homes loaded from first, then by links.
fn groups(v: &View) -> (Vec<Group>, Links) {
    let mut links = Links::default();
    for b in &v.g.blocks {
        link_block(v, *b, &mut links);
    }
    let mut by_root: BTreeMap<Node, Group> = BTreeMap::new();
    for s in &v.slots {
        let r = links.find(Node::Slot(*s));
        by_root
            .entry(r)
            .or_insert_with(|| Group {
                slots: BTreeSet::new(),
                homes: Vec::new(),
            })
            .slots
            .insert(*s);
    }
    for (h, _) in links.weight.iter() {
        if let Some(g) = by_root.get_mut(&links.find(Node::Home(*h))) {
            g.homes.push(*h);
        }
    }
    let mut out: Vec<Group> = by_root
        .into_values()
        .filter(|g| !g.homes.is_empty())
        .collect();
    for g in &mut out {
        g.homes.sort_by_key(|h| {
            let (l, s) = links.weight[h];
            (std::cmp::Reverse(l > 0), std::cmp::Reverse(l + s))
        });
        g.homes.truncate(2);
    }
    (out, links)
}

/// What the home word holds at a point of the new program: the names equal to it
/// (`None`: the original program's word, `Some(s)`: slot `s`) and the registers holding it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct HState {
    names: BTreeSet<Option<u32>>,
    regs: BTreeSet<Reg>,
}

impl HState {
    // TRLC-LINKS: REQ-TC-514
    fn entry() -> HState {
        HState {
            names: BTreeSet::from([None]),
            regs: BTreeSet::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-514
    fn meet(&self, o: &HState) -> HState {
        HState {
            names: self.names.intersection(&o.names).copied().collect(),
            regs: self.regs.intersection(&o.regs).copied().collect(),
        }
    }

    // TRLC-LINKS: REQ-TC-514
    /// A store of `x` to the word as name `n`; whether it changes nothing (redundant).
    fn store(&mut self, x: Reg, n: Option<u32>) -> bool {
        let same = self.regs.contains(&x);
        if !same {
            self.names.clear();
            self.regs = BTreeSet::from([x]);
        }
        self.names.insert(n);
        same
    }

    // TRLC-LINKS: REQ-TC-514
    /// A load `mi` of the word into `x` that needs name `n`.
    fn reload(&mut self, mi: &MI, (x, n): (Reg, Option<u32>)) -> Result<(), ()> {
        self.kill(mi);
        if !self.names.contains(&n) {
            return Err(());
        }
        self.regs.insert(x);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-514
    /// The registers `mi` writes no longer hold the content.
    fn kill(&mut self, mi: &MI) {
        for d in mi.defs_uses().0 {
            self.regs.remove(&d);
        }
    }

    // TRLC-LINKS: REQ-TC-514
    /// An instruction that may read (`t`: or write, or leave the function) the word: it must
    /// hold the original word; a write keeps only that.
    fn touched(&mut self, mi: &MI, t: Touch) -> Result<(), ()> {
        if !self.names.contains(&None) {
            return Err(());
        }
        self.kill(mi);
        if t == Touch::MayWrite {
            self.names.retain(Option::is_none);
            self.regs.clear();
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-514
    /// Any other instruction: a copy of a register holding the content holds it too.
    fn other(&mut self, mi: &MI) {
        self.kill(mi);
        if let MI::Mov(None, d, s) = mi {
            if self.regs.contains(s) {
                self.regs.insert(*d);
            }
        }
    }
}

/// The role of a final instruction for one group and home.
#[derive(Clone, Copy, Debug)]
enum Role {
    Other,
    SlotLd(Reg, u32),
    SlotSt(Reg, u32),
    HomeLd(Reg),
    HomeSt(Reg),
    Touch(Touch),
    /// A reference the analysis cannot follow (a home access in a SIMD region or a bundle).
    Fail,
}

// TRLC-LINKS: REQ-TC-514
/// The role of final instruction `j` for slots `slots` and home `h`.
fn role(v: &View, j: usize, (slots, h): (&BTreeSet<u32>, Home)) -> Role {
    if let Some((s, x, st)) = v.slot_ref(j).filter(|r| slots.contains(&r.0)) {
        return if st {
            Role::SlotSt(x, s)
        } else {
            Role::SlotLd(x, s)
        };
    }
    if let Some((_, x, st)) = v.exact(j).filter(|e| e.0 == h) {
        return exact_role(v.simd[j], (x, st));
    }
    v.origin[j].map_or(Role::Other, |o| touch_role(v.oracle.touch(o, h, v.simd[j])))
}

// TRLC-LINKS: REQ-TC-514
/// The role of a program load or store (`st`) of exactly the home, of register `x`.
fn exact_role(simd: bool, (x, st): (Reg, bool)) -> Role {
    match (simd, st) {
        (true, _) => Role::Fail,
        (false, true) => Role::HomeSt(x),
        (false, false) => Role::HomeLd(x),
    }
}

// TRLC-LINKS: REQ-TC-514
/// The role of another original instruction that relates to the home by `t`.
fn touch_role(t: Touch) -> Role {
    match t {
        Touch::Load | Touch::Store => Role::Fail,
        Touch::No => Role::Other,
        t => Role::Touch(t),
    }
}

// TRLC-LINKS: REQ-TC-514
/// The effect of role `r` (final instruction `mi`) on `st`; `Ok(true)`: a store that changes
/// nothing.
fn step(st: &mut HState, (r, mi): (Role, &MI)) -> Result<bool, ()> {
    match r {
        Role::Fail => Err(()),
        Role::SlotSt(x, s) => Ok(st.store(x, Some(s))),
        Role::HomeSt(x) => Ok(st.store(x, None)),
        Role::SlotLd(x, s) => st.reload(mi, (x, Some(s))).map(|_| false),
        Role::HomeLd(x) => st.reload(mi, (x, None)).map(|_| false),
        Role::Touch(t) => st.touched(mi, t).map(|_| false),
        Role::Other => {
            st.other(mi);
            Ok(false)
        }
    }
}

/// The analysis of one group on one home: roles and the state at every block entry.
struct Flow<'a> {
    v: &'a View<'a>,
    roles: Vec<Role>,
    /// The home is the root's alone ([`Oracle::owned`]).
    owned: bool,
}

impl Flow<'_> {
    // TRLC-LINKS: REQ-TC-514
    /// Runs block `b` from `st`; with `out`, records the redundant stores.
    fn block(
        &self,
        b: usize,
        st: &mut HState,
        out: Option<&mut BTreeSet<usize>>,
    ) -> Result<(), usize> {
        let (s, e) = self.v.g.blocks[b];
        let mut red = Vec::new();
        for j in s..e {
            if step(st, (self.roles[j], &self.v.fin[j])).map_err(|_| j)? {
                red.push(j);
            }
        }
        out.into_iter().for_each(|o| o.extend(red.iter().copied()));
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-514
    /// The fixpoint; the redundant stores, or `Err` if a requirement fails anywhere.
    fn solve(&self) -> Result<BTreeSet<usize>, usize> {
        let ins = self.fixpoint()?;
        if !self.owned && self.held_for_ever(&ins) {
            return Err(usize::MAX);
        }
        let mut red = BTreeSet::new();
        for (b, st) in ins.iter().enumerate() {
            let Some(st) = st else { continue };
            self.block(b, &mut st.clone(), Some(&mut red))?;
        }
        Ok(red)
    }

    // TRLC-LINKS: REQ-TC-514, REQ-TC-1621
    /// A loop that is no DO loop may run without end while the word holds a value that the
    /// program has not stored there; `ins` are the states at the block entries.
    fn held_for_ever(&self, ins: &[Option<HState>]) -> bool {
        let ahead = |b: usize| ins[b].as_ref().is_some_and(|st| self.ahead(b, st.clone()));
        let mut left: BTreeSet<usize> = (0..ins.len()).filter(|b| ahead(*b)).collect();
        // What remains when blocks that lead to none of the others go is a loop.
        loop {
            let goes_on = |b: &usize| {
                let mut to = self.v.g.succs[*b].iter();
                to.any(|s| left.contains(s) && !self.v.counted(*b, *s))
            };
            let next: BTreeSet<usize> = left.iter().copied().filter(goes_on).collect();
            if next.len() == left.len() {
                return !left.is_empty();
            }
            left = next;
        }
    }

    // TRLC-LINKS: REQ-TC-514, REQ-TC-1621
    /// From state `st` at the entry of block `b` to its end the word is never the program's.
    fn ahead(&self, b: usize, mut st: HState) -> bool {
        let (s, e) = self.v.g.blocks[b];
        let own = |st: &HState| st.names.contains(&None);
        !own(&st)
            && (s..e).all(|j| step(&mut st, (self.roles[j], &self.v.fin[j])).is_ok() && !own(&st))
    }

    // TRLC-LINKS: REQ-TC-514
    /// The states at the block entries, or the instruction where a requirement fails.
    fn fixpoint(&self) -> Result<Vec<Option<HState>>, usize> {
        let mut ins: Vec<Option<HState>> = vec![None; self.v.g.blocks.len()];
        ins[0] = Some(HState::entry());
        let mut work: Vec<usize> = vec![0];
        while let Some(b) = work.pop() {
            let mut st = ins[b].clone().ok_or(usize::MAX)?;
            self.block(b, &mut st, None)?;
            let succs = self.v.g.succs[b].iter().copied();
            work.extend(succs.filter(|s| merge_into(&mut ins, *s, &st)));
        }
        Ok(ins)
    }
}

// TRLC-LINKS: REQ-TC-514
/// Meets `st` into the entry state of block `s`; whether that changed it.
fn merge_into(ins: &mut [Option<HState>], s: usize, st: &HState) -> bool {
    let new = match &ins[s] {
        None => st.clone(),
        Some(o) => o.meet(st),
    };
    let changed = ins[s].as_ref() != Some(&new);
    ins[s] = Some(new);
    changed
}

/// A group's accepted home: the register naming the root in the final code and the
/// redundant stores.
struct Accepted {
    home: Home,
    base: Reg,
    slots: BTreeSet<u32>,
    redundant: BTreeSet<usize>,
}

// TRLC-LINKS: REQ-TC-514
/// The final register naming `h`'s root at its exact accesses, if one register does and it
/// is live at every slot access of `slots` (so its physical register holds the root there).
fn base_reg(
    v: &View,
    (slots, h): (&BTreeSet<u32>, Home),
    seg: &BTreeMap<Reg, Vec<(usize, usize)>>,
) -> Option<Reg> {
    let mut bases = (0..v.fin.len())
        .filter(|j| v.exact(*j).is_some_and(|e| e.0 == h))
        .map(|j| match &v.fin[j] {
            MI::Ld(_, _, Addr::Off(b, _)) | MI::St(_, _, Addr::Off(b, _)) => Some(*b),
            _ => None,
        });
    let b = bases.next()??;
    if !b.is_virtual() || bases.any(|x| x != Some(b)) {
        return None;
    }
    // Defined once: wherever it is live, it holds the root.
    let defs = v
        .fin
        .iter()
        .filter(|m| m.defs_uses().0.contains(&b))
        .count();
    if defs != 1 {
        return None;
    }
    let live = seg.get(&b)?;
    let covered = |j: usize| live.iter().any(|(a, e)| *a <= 2 * j && 2 * j <= *e);
    (0..v.fin.len())
        .filter(|j| v.slot_ref(*j).is_some_and(|r| slots.contains(&r.0)))
        .all(covered)
        .then_some(b)
}

// TRLC-LINKS: REQ-TC-514, REQ-TC-653
/// Checks whether `slots` may move onto `h` as a whole; returns its base register and
/// redundant stores, or `None` on refusal.
fn try_home(
    v: &View,
    (slots, h): (&BTreeSet<u32>, Home),
    seg: &BTreeMap<Reg, Vec<(usize, usize)>>,
) -> Option<Accepted> {
    let Some(base) = base_reg(v, (slots, h), seg) else {
        trace_refusal(v, (h, usize::MAX), &[]);
        return None;
    };
    let flow = Flow {
        v,
        roles: (0..v.fin.len()).map(|j| role(v, j, (slots, h))).collect(),
        owned: v.oracle.owned(h),
    };
    match flow.solve() {
        Ok(redundant) => Some(Accepted {
            home: h,
            base,
            slots: slots.clone(),
            redundant,
        }),
        Err(j) => {
            trace_refusal(v, (h, j), &flow.roles);
            None
        }
    }
}

// TRLC-LINKS: REQ-TC-514, REQ-TC-653
/// Greedily accepts the maximal union of slot-only components of `comps` that `Flow::solve`
/// proves sound on home `h`: in versioned C loops a slow fallback loop's aliased slot does
/// not disqualify the fast no-alias loop's slot from using the same struct home.
fn accept_components(
    v: &View,
    (comps, h): (&[BTreeSet<u32>], Home),
    seg: &BTreeMap<Reg, Vec<(usize, usize)>>,
) -> Option<Accepted> {
    let mut best: Option<Accepted> = None;
    for c in comps {
        let mut trial = best.as_ref().map(|a| a.slots.clone()).unwrap_or_default();
        trial.extend(c.iter().copied());
        if let Some(acc) = try_home(v, (&trial, h), seg) {
            best = Some(acc);
        }
    }
    best
}

// TRLC-LINKS: REQ-TC-514, REQ-TC-653
/// The first home of group `gr` its slots (or a maximal subset of its slot-only components)
/// may move onto.
fn accept(
    v: &View,
    (gr, links): (&Group, &Links),
    seg: &BTreeMap<Reg, Vec<(usize, usize)>>,
) -> Option<Accepted> {
    for &h in &gr.homes {
        if let Some(acc) = try_home(v, (&gr.slots, h), seg) {
            return Some(acc);
        }
    }
    let comps = (gr.slots.len() > 1).then(|| links.slot_components(&gr.slots))?;
    if comps.len() <= 1 {
        return None;
    }
    gr.homes
        .iter()
        .find_map(|&h| accept_components(v, (&comps, h), seg))
}

// TRLC-LINKS: REQ-TC-514
/// Whether the pass is on (`SHARC_CC_NO_SPILL_HOME` unset, test switch `no_spill_home` off).
pub fn enabled() -> bool {
    std::env::var_os("SHARC_CC_NO_SPILL_HOME").is_none()
        && !crate::hooks::inject::on("no_spill_home")
}

// TRLC-LINKS: REQ-TC-514
/// Moves the spill slots of `a` onto their homes where that is unobservable; returns the
/// homes used (for the checker).
pub fn apply(a: Final) -> Vec<Home> {
    a.mf.spill_homes.clear();
    a.mf.exclusive.clear();
    if !enabled() || a.mf.waits {
        return Vec::new();
    }
    let shadow = shadow_of(a.mf, a.orig);
    let oracle = Oracle::new(&shadow);
    let acc = accepted(&a, &oracle);
    if acc.is_empty() {
        return Vec::new();
    }
    let excl = exclusive(&oracle, &acc, a.assign);
    rewrite(a.mf, a.origin, &acc);
    a.mf.spill_homes = acc.iter().map(|x| x.home).collect();
    trace(&a.mf.name, &acc, &excl);
    a.mf.exclusive = excl;
    a.mf.spill_homes.clone()
}

// TRLC-LINKS: REQ-TC-514, REQ-TC-516
/// A function whose code is `orig` with the facts of `mf` the [`Oracle`] reads.
pub fn shadow_of(mf: &MFunc, orig: &[MI]) -> MFunc {
    MFunc {
        insts: orig.to_vec(),
        noalias: mf.noalias.clone(),
        circ: mf.circ.clone(),
        private: mf.private.clone(),
        ..Default::default()
    }
}

// TRLC-LINKS: REQ-TC-514
/// The groups of `a`'s slots with the home each may move onto.
fn accepted(a: &Final, oracle: &Oracle) -> Vec<Accepted> {
    let simd = simd_flags(&a.mf.insts);
    let mut v = View {
        fin: &a.mf.insts,
        origin: a.origin,
        orig: a.orig,
        oracle,
        slots: plain_slots(a.mf, a.orig, &simd),
        simd,
        g: cfg(a.mf),
        loaded: BTreeMap::new(),
    };
    v.loaded = loaded_once(&v);
    let seg = segments(a.mf, &v.g);
    let (groups, links) = groups(&v);
    groups
        .iter()
        .filter_map(|g| accept(&v, (g, &links), &seg))
        .collect()
}

// TRLC-LINKS: REQ-TC-514
/// With `SHARC_CC_SPILL_HOME_TRACE=2`: why home `h` was refused (at final instruction `j`).
fn trace_refusal(v: &View, (h, j): (Home, usize), roles: &[Role]) {
    if std::env::var("SHARC_CC_SPILL_HOME_TRACE").is_ok_and(|x| x == "2") {
        let at = v
            .fin
            .get(j)
            .map(|m| format!("{:?} {:?}", m, roles.get(j)))
            .unwrap_or_else(|| "no base".into());
        eprintln!("spillhome refused {:?} at {}: {}", h, j, at);
    }
}

// TRLC-LINKS: REQ-TC-517
/// No original instruction of `insts` (all, if `None`) may write `h`, other than an exact
/// store; and whether none may read it either.
fn exclusive_in(oracle: &Oracle, h: Home, insts: Option<&BTreeSet<usize>>) -> Option<bool> {
    let simd = simd_flags(oracle.insts);
    let all: Vec<usize> = match insts {
        Some(s) => s.iter().copied().collect(),
        None => (0..oracle.insts.len()).collect(),
    };
    let mut loads = true;
    for i in all {
        match oracle.touch(i, h, simd[i]) {
            Touch::MayWrite => return None,
            Touch::MayRead => loads = false,
            _ => {}
        }
    }
    Some(loads)
}

// TRLC-LINKS: REQ-TC-517
/// The end label of the DO loop whose body is `body` (instruction indices), if it is one.
fn do_end(insts: &[MI], body: &BTreeSet<usize>) -> Option<u32> {
    let first = *body.first()?;
    match insts.get(first.checked_sub(1)?)? {
        MI::Do(_, end) => Some(*end),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-517
/// The exclusive words ([`Exclusive`]) of the accepted homes `acc`: in the whole function,
/// else in each DO loop that keeps the word to itself.
fn exclusive(oracle: &Oracle, acc: &[Accepted], assign: &BTreeMap<u32, Reg>) -> Vec<Exclusive> {
    let mut out = Vec::new();
    for x in acc {
        let Some(base) = vnum(x.base).and_then(|b| assign.get(&b).copied()) else {
            continue;
        };
        let ex = |(scope, loads)| Exclusive {
            scope,
            base,
            off: x.home.off,
            loads,
        };
        out.extend(exclusive_scopes(oracle, x.home).into_iter().map(ex));
    }
    out
}

// TRLC-LINKS: REQ-TC-517
/// Where only exact accesses touch `h` (`None`: the whole function, else DO loops by end
/// label), with `loads`.
fn exclusive_scopes(oracle: &Oracle, h: Home) -> Vec<(Option<u32>, bool)> {
    if let Some(loads) = exclusive_in(oracle, h, None) {
        return vec![(None, loads)];
    }
    let mut out = Vec::new();
    for (bi, _) in oracle.private.get(&h).into_iter().flatten() {
        let body = &oracle.bodies[*bi];
        let scoped = do_end(oracle.insts, body).zip(exclusive_in(oracle, h, Some(body)));
        out.extend(scoped.map(|(end, loads)| (Some(end), loads)));
    }
    out
}

/// The exclusive words of a function ([`MFunc::exclusive`]) whose base is defined once,
/// with the instruction range of each scoped one's DO loop.
#[derive(Debug)]
pub struct ExclusiveIndex {
    words: Vec<(Exclusive, Option<(usize, usize)>)>,
}

impl ExclusiveIndex {
    // TRLC-LINKS: REQ-TC-517
    pub fn of(mf: &MFunc) -> ExclusiveIndex {
        if std::env::var_os("SHARC_CC_NO_EXCLUSIVE").is_some() {
            return ExclusiveIndex { words: Vec::new() };
        }
        if mf.exclusive.is_empty() {
            return ExclusiveIndex { words: Vec::new() };
        }
        let mut writes: BTreeMap<Reg, usize> = BTreeMap::new();
        for mi in &mf.insts {
            let defs = mi.defs_uses().0;
            let new = |(i, d): &(usize, &Reg)| !defs[..*i].contains(d);
            for (_, d) in defs.iter().enumerate().filter(new) {
                *writes.entry(*d).or_default() += 1;
            }
        }
        let mut loops: BTreeMap<u32, Option<(usize, usize)>> = BTreeMap::new();
        let mut range = |l: u32| *loops.entry(l).or_insert_with(|| do_range(mf, l));
        let words = mf
            .exclusive
            .iter()
            .filter(|e| writes.get(&e.base) == Some(&1))
            .filter_map(|e| match e.scope {
                None => Some((*e, None)),
                Some(l) => range(l).map(|r| (*e, Some(r))),
            })
            .collect();
        ExclusiveIndex { words }
    }

    // TRLC-LINKS: REQ-TC-517
    /// The words that hold at instruction `at` (inside a scoped word's DO loop), as
    /// (base, offset) with `loads`.
    pub fn at(&self, at: usize) -> BTreeMap<(Reg, i32), bool> {
        self.words
            .iter()
            .filter(|(_, r)| covers(*r, at))
            .map(|(e, _)| ((e.base, e.off), e.loads))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-517
    /// The words that hold at instruction `at`, as (base, offset) with (`loads`, scope).
    pub fn scoped_at(&self, at: usize) -> BTreeMap<(Reg, i32), (bool, Option<u32>)> {
        self.words
            .iter()
            .filter(|(_, r)| covers(*r, at))
            .map(|(e, _)| ((e.base, e.off), (e.loads, e.scope)))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-517
    /// Whether access `a` (an exclusive word at `at`) certainly misses access `b`: `b` is
    /// at another address and is a store, or no other access reads the word.
    pub fn apart(&self, at: usize, (a, b): (&Addr, &Addr), b_store: bool) -> bool {
        let Addr::Off(base, off) = a else {
            return false;
        };
        let here = self
            .words
            .iter()
            .filter(|(e, r)| (e.base, e.off) == (*base, *off) && covers(*r, at));
        a != b && here.into_iter().any(|(e, _)| b_store || e.loads)
    }
}

// TRLC-LINKS: REQ-TC-517
/// Instruction `at` lies in `range` (an exclusive word's DO loop; `None`: everywhere).
fn covers(range: Option<(usize, usize)>, at: usize) -> bool {
    range.is_none_or(|(d, e)| d < at && at < e)
}

// TRLC-LINKS: REQ-TC-517
/// The instructions of the DO loop with end label `end`: after its `DO`, up to its end. Before
/// crate::loops finishes the loops the end is the `LoopEnd` marker after the body; after, the
/// label sits on the body's last instruction, which still belongs to the loop.
fn do_range(mf: &MFunc, end: u32) -> Option<(usize, usize)> {
    let d = mf
        .insts
        .iter()
        .position(|m| matches!(m, MI::Do(_, l) if *l == end))?;
    let e = d + mf.insts[d..]
        .iter()
        .position(|m| matches!(m, MI::LoopEnd(l) | MI::Label(l) if *l == end))?;
    if !matches!(mf.insts[e], MI::Label(_)) {
        return Some((d, e));
    }
    let pseudo = |m: &MI| matches!(m, MI::Label(_) | MI::Loc(..) | MI::Use(_) | MI::Def(_));
    let last = mf.insts[e + 1..].iter().position(|m| !pseudo(m))?;
    Some((d, e + 1 + last + 1))
}

// TRLC-LINKS: REQ-TC-514
fn trace(name: &str, acc: &[Accepted], excl: &[Exclusive]) {
    if std::env::var_os("SHARC_CC_SPILL_HOME_TRACE").is_none() {
        return;
    }
    for x in acc {
        let n = x.redundant.len();
        eprintln!(
            "spillhome {}: slots {:?} -> {:?} (base {:?}), {} stores dropped",
            name, x.slots, x.home, x.base, n
        );
    }
    eprintln!("spillhome {}: exclusive {:?}", name, excl);
}

// TRLC-LINKS: REQ-TC-514
/// Rewrites the accepted groups' slot accesses to their homes, drops the redundant stores,
/// then the reloads from a home whose register is not read.
fn rewrite(mf: &mut MFunc, origin: &mut Vec<Option<usize>>, acc: &[Accepted]) {
    let drop: BTreeSet<usize> = acc
        .iter()
        .flat_map(|x| x.redundant.iter().copied())
        .collect();
    let old = std::mem::take(&mut mf.insts);
    let old_origin = std::mem::take(origin);
    let mut reloads: BTreeSet<usize> = BTreeSet::new();
    let kept = old.into_iter().zip(old_origin).enumerate();
    for (_, (mut mi, o)) in kept.filter(|(j, _)| !drop.contains(j)) {
        if to_home(&mut mi, acc) {
            reloads.insert(mf.insts.len());
        }
        mf.insts.push(mi);
        origin.push(o);
    }
    drop_dead_reloads(mf, origin, &reloads);
}

// TRLC-LINKS: REQ-TC-514
/// Points a slot access of `mi` to the home of the accepted group holding the slot; whether
/// that made a reload.
fn to_home(mi: &mut MI, acc: &[Accepted]) -> bool {
    let load = matches!(mi, MI::Ld(..));
    let (MI::Ld(_, false, a) | MI::St(_, false, a)) = mi else {
        return false;
    };
    let Addr::Slot(s, 0) = a else { return false };
    let Some(x) = acc.iter().find(|x| x.slots.contains(s)) else {
        return false;
    };
    *a = Addr::Off(x.base, x.home.off);
    load
}

// TRLC-LINKS: REQ-TC-514
/// Drops the loads among `reloads` whose register is dead after them.
fn drop_dead_reloads(mf: &mut MFunc, origin: &mut Vec<Option<usize>>, reloads: &BTreeSet<usize>) {
    let seg = segments(mf, &cfg(mf));
    let dead = |j: &usize| match &mf.insts[*j] {
        MI::Ld(x, ..) => !seg
            .get(x)
            .is_some_and(|s| s.iter().any(|(a, b)| *a <= 2 * j + 1 && 2 * j + 1 < *b)),
        _ => false,
    };
    let gone: BTreeSet<usize> = reloads.iter().filter(|j| dead(j)).copied().collect();
    let mut k = 0;
    mf.insts.retain(|_| {
        k += 1;
        !gone.contains(&(k - 1))
    });
    let mut k = 0;
    origin.retain(|_| {
        k += 1;
        !gone.contains(&(k - 1))
    });
}

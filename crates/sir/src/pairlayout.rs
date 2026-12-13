// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Lane-paired layout of a module-private state object (ADR-TC-PAIR-LAYOUT).
//!
//! The lane interleaver ([`crate::laneinterleave`]) pairs isomorphic loads and stores of two
//! lanes whose state words can lie far apart in the object a `noalias` parameter points to
//! (Faust's dsp struct: rotary's mic state at words 45 and 337). The backend's SIMD regions
//! then need a SISD access and an `S = R` copy per lane-1 word, where one SIMD access at
//! word `o` would move word `o + 1` to PEy (PGR table 6-4). After the SIR passes this pass
//! permutes the words of that object, consistently in every function of the module, so that
//! lane 1's word of a recorded pair follows lane 0's word.
//!
//! The layout is private to the module: the object is reached only through parameters with
//! the same `noalias` extent, at constant offsets or inside `ring` / `lanes` regions that stay
//! put; any other use of such a pointer (stored, compared, returned, handed to another
//! function at a non-zero offset) leaves the layout unchanged. Words whose address leaves the
//! module (UI zones), words of two-word values and every word of a `ring` or `lanes` region
//! keep their place. Data movement only: every load and store reads and writes the same
//! value as before, at its word's new address.
//!
//! Off by default; `SIR_PAIR_LAYOUT=1` turns it on, `SIR_PAIR_LAYOUT_TRACE=1` prints the moves.

use crate::ir::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

/// A lane pair of words that the interleaver matched: lane 0's word `a`, lane 1's word `b`
/// of the object parameter `param` of function `func`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct WordPair {
    pub(crate) func: String,
    pub(crate) param: u32,
    pub(crate) a: i64,
    pub(crate) b: i64,
}

thread_local! {
    static FOUND: RefCell<Vec<WordPair>> = const { RefCell::new(Vec::new()) };
}

// TRLC-LINKS: REQ-TC-740
/// Whether the pass runs (`SIR_PAIR_LAYOUT=1` turns it on).
pub fn enabled() -> bool {
    std::env::var("SIR_PAIR_LAYOUT").is_ok_and(|v| v == "1")
}

// TRLC-LINKS: REQ-TC-740
fn trace_on() -> bool {
    std::env::var_os("SIR_PAIR_LAYOUT_TRACE").is_some()
}

// TRLC-LINKS: REQ-TC-740
/// Forgets the pairs of an earlier module (called when the SIR passes start).
pub(crate) fn reset() {
    FOUND.with(|f| f.borrow_mut().clear());
}

// TRLC-LINKS: REQ-TC-740
/// Records the matched pairs `pairs` (instruction indices of `insts` in `f`) whose two
/// accesses are one-word loads or stores at constant offsets of a `noalias` parameter, and
/// the pairs of such loads that feed matched operations from outside the block.
pub(crate) fn note_pairs(
    (f, insts): (&Function, &[Inst]),
    key_of: &dyn Fn(Value) -> (crate::opt::Root, i64),
    pairs: &[(usize, usize)],
) {
    if !enabled() {
        return;
    }
    let loads: BTreeMap<Value, &Inst> = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == Opcode::Load)
        .filter_map(|i| Some((i.result?, i)))
        .collect();
    let found: Vec<WordPair> = pairs
        .iter()
        .flat_map(|&(a, b)| access_pairs((&insts[a], &insts[b]), &loads))
        .filter_map(|p| word_pair(f, key_of, p))
        .collect();
    FOUND.with(|v| v.borrow_mut().extend(found));
}

// TRLC-LINKS: REQ-TC-740
/// The pair itself and the pairs of loads defining its operands.
fn access_pairs<'a>(
    (ia, ib): (&'a Inst, &'a Inst),
    loads: &BTreeMap<Value, &'a Inst>,
) -> Vec<(&'a Inst, &'a Inst)> {
    let operands = ia
        .args
        .iter()
        .zip(&ib.args)
        .filter_map(|(x, y)| Some((*loads.get(x)?, *loads.get(y)?)));
    std::iter::once((ia, ib)).chain(operands).collect()
}

// TRLC-LINKS: REQ-TC-740
fn word_pair(
    f: &Function,
    key_of: &dyn Fn(Value) -> (crate::opt::Root, i64),
    (ia, ib): (&Inst, &Inst),
) -> Option<WordPair> {
    let one_word = |i: &Inst| {
        let t = match i.op {
            Opcode::Load => i.ty?,
            Opcode::Store => f.ty(i.args[1]),
            _ => return None,
        };
        (!i.flags.vol && t.words() == 1).then_some(())
    };
    one_word(ia)?;
    one_word(ib)?;
    if ia.op != ib.op {
        return None;
    }
    let (crate::opt::Root::Val(ra), oa) = key_of(ia.args[0]) else {
        return None;
    };
    let (crate::opt::Root::Val(rb), ob) = key_of(ib.args[0]) else {
        return None;
    };
    let param = f.blocks.first()?.params.iter().position(|p| *p == ra)? as u32;
    (ra == rb && oa != ob && f.attrs.noalias_of(param).is_some()).then(|| WordPair {
        func: f.name.clone(),
        param,
        a: oa,
        b: ob,
    })
}

// TRLC-LINKS: REQ-TC-740
/// Lays out the recorded pairs (see the module documentation); returns whether a word moved.
pub fn apply(m: &mut Module) -> bool {
    let pairs = FOUND.with(|v| std::mem::take(&mut *v.borrow_mut()));
    if !enabled() || pairs.is_empty() {
        return false;
    }
    let Some(words) = object_words(m, &pairs) else {
        return false;
    };
    let pairs: Vec<(i64, i64)> = pairs
        .iter()
        .filter(|p| extent(m, p) == Some(words))
        .map(|p| (p.a, p.b))
        .collect();
    let Some(fixed) = fixed_words(m, words) else {
        trace(|| "pair_layout: the object escapes; layout unchanged".to_string());
        return false;
    };
    trace(|| {
        let mut ps = pairs.clone();
        ps.sort_unstable();
        ps.dedup();
        let shown: Vec<String> = ps
            .iter()
            .map(|(a, b)| {
                let mark = |w: &i64| if fixed.contains(w) { "*" } else { "" };
                format!("{}{}/{}{}", a, mark(a), b, mark(b))
            })
            .collect();
        format!("pair_layout: pairs (* fixed) {}", shown.join(" "))
    });
    let perm = Perm::build(words, &fixed, &pairs);
    if perm.is_identity() {
        return false;
    }
    trace(|| format!("pair_layout: {} words, moves {:?}", words, perm.moves()));
    for f in &mut m.funcs {
        remap_function(f, words, &perm);
    }
    true
}

// TRLC-LINKS: REQ-TC-740
fn trace(msg: impl FnOnce() -> String) {
    if trace_on() {
        eprintln!("{}", msg());
    }
}

// TRLC-LINKS: REQ-TC-740
/// The `noalias` extent of a pair's parameter, if its function is still in the module.
fn extent(m: &Module, p: &WordPair) -> Option<u32> {
    m.func(&p.func)?.attrs.noalias_of(p.param)
}

// TRLC-LINKS: REQ-TC-740
/// The extent shared by most recorded pairs: the object whose layout the pass changes.
fn object_words(m: &Module, pairs: &[WordPair]) -> Option<u32> {
    let mut count: BTreeMap<u32, usize> = BTreeMap::new();
    for p in pairs {
        if let Some(w) = extent(m, p) {
            *count.entry(w).or_default() += 1;
        }
    }
    count.into_iter().max_by_key(|(_, n)| *n).map(|(w, _)| w)
}

/// Where a pointer based on an object parameter points: a constant word, or somewhere
/// indexed from a constant word (`Var`, whose region must stay put).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ptr {
    Known(i64),
    Var(i64),
}

impl Ptr {
    // TRLC-LINKS: REQ-TC-740
    fn base(self) -> i64 {
        match self {
            Ptr::Known(c) | Ptr::Var(c) => c,
        }
    }
}

/// What the uses of the object's pointers in the module require.
#[derive(Default)]
struct Uses {
    /// Words that keep their place.
    pinned: BTreeSet<i64>,
    /// Bases of indexed accesses: their regions keep their place.
    indexed: BTreeSet<i64>,
    /// Words accessed at constant offsets.
    words: BTreeSet<i64>,
}

// TRLC-LINKS: REQ-TC-740
/// The words that may not move, or `None` when the object's address escapes the module.
fn fixed_words(m: &Module, words: u32) -> Option<BTreeSet<i64>> {
    let mut u = Uses::default();
    for f in &m.funcs {
        for (k, kind) in object_params(f, words) {
            Walker::new((m, f, kind), words, &mut u).run(k)?;
        }
    }
    let regions = regions_of(m, words);
    let mut fixed = u.pinned;
    for b in &u.indexed {
        let r = regions.iter().find(|(lo, hi)| (*lo..*hi).contains(b))?;
        fixed.extend(r.0..r.1);
    }
    for (lo, hi) in regions {
        fixed.extend(lo..hi);
    }
    Some(fixed)
}

/// How a parameter is treated: the object itself, or a pointer of unknown kind whose
/// constant-offset words stay put.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Object,
    Unknown,
}

// TRLC-LINKS: REQ-TC-740
/// Pointer parameters of `f` that may point to the object: those with its extent, and data
/// pointers without a `noalias` extent.
fn object_params(f: &Function, words: u32) -> Vec<(u32, Kind)> {
    f.sig
        .params
        .iter()
        .enumerate()
        .filter(|(_, t)| matches!(t, Type::Ptr(Space::Dm)))
        .filter_map(|(k, _)| match f.attrs.noalias_of(k as u32) {
            Some(w) if w == words => Some((k as u32, Kind::Object)),
            None => Some((k as u32, Kind::Unknown)),
            Some(_) => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-740
/// The `ring` and `lanes` regions of the object, as word ranges.
fn regions_of(m: &Module, words: u32) -> Vec<(i64, i64)> {
    m.funcs
        .iter()
        .flat_map(|f| func_regions(f, words))
        .collect()
}

// TRLC-LINKS: REQ-TC-740
fn func_regions(f: &Function, words: u32) -> Vec<(i64, i64)> {
    let mine = |o: &ObjRef| matches!(o, ObjRef::Param(k) if f.attrs.noalias_of(*k) == Some(words));
    let rings = f
        .attrs
        .regions
        .iter()
        .filter(|r| mine(&r.obj))
        .filter_map(|r| match r.kind {
            RegionKind::Ring { len, guard } => Some((r.off as i64, (r.off + len + guard) as i64)),
            _ => None,
        });
    let lanes = f
        .attrs
        .lanes
        .iter()
        .filter(|l| mine(&l.obj))
        .flat_map(lane_spans);
    rings.chain(lanes).collect()
}

// TRLC-LINKS: REQ-TC-740
fn lane_spans(l: &Lanes) -> Vec<(i64, i64)> {
    l.offs
        .iter()
        .enumerate()
        .map(|(k, o)| {
            let last = *o as i64 + l.stride(k) as i64 * (l.width as i64 - 1);
            (*o as i64, last + 1)
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-740
fn int_consts(f: &Function) -> BTreeMap<Value, i64> {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| match (i.result, i.op, &i.imm) {
            (Some(r), Opcode::Const, Imm::Int(n)) => Some((r, *n)),
            _ => None,
        })
        .collect()
}

/// Follows the pointers based on one parameter through a function, collecting what their
/// uses require in `u`.
struct Walker<'a> {
    m: &'a Module,
    f: &'a Function,
    kind: Kind,
    words: u32,
    consts: BTreeMap<Value, i64>,
    ptr: BTreeMap<Value, Ptr>,
    u: &'a mut Uses,
}

impl<'a> Walker<'a> {
    // TRLC-LINKS: REQ-TC-740
    fn new((m, f, kind): (&'a Module, &'a Function, Kind), words: u32, u: &'a mut Uses) -> Self {
        Walker {
            m,
            f,
            kind,
            words,
            consts: int_consts(f),
            ptr: BTreeMap::new(),
            u,
        }
    }

    // TRLC-LINKS: REQ-TC-740
    /// Walks parameter `k`; `None` when a pointer is used in a way that lets the layout
    /// escape. Block parameters can receive pointers from later blocks: repeats until stable.
    fn run(&mut self, k: u32) -> Option<()> {
        self.ptr
            .insert(self.f.blocks[0].params[k as usize], Ptr::Known(0));
        loop {
            let before = self.ptr.len();
            for b in &self.f.blocks {
                self.block(b)?;
            }
            if self.ptr.len() == before {
                return Some(());
            }
        }
    }

    // TRLC-LINKS: REQ-TC-740
    fn block(&mut self, b: &BlockData) -> Option<()> {
        for i in &b.insts {
            self.step(i)?;
        }
        self.term(&b.term)
    }

    // TRLC-LINKS: REQ-TC-740
    /// One instruction with tracked arguments.
    fn step(&mut self, i: &Inst) -> Option<()> {
        let tracked: Vec<(usize, Ptr)> = i
            .args
            .iter()
            .enumerate()
            .filter_map(|(n, a)| self.ptr.get(a).map(|p| (n, *p)))
            .collect();
        match (i.op, tracked.as_slice()) {
            (_, []) => Some(()),
            (Opcode::PtrAdd, [(0, p)]) => self.ptradd(i, *p),
            (Opcode::Load | Opcode::Store, [(0, p)]) => self.access(i, *p),
            (Opcode::Call | Opcode::CallInd, _) => self.call(i, &tracked),
            (Opcode::CircNew, [(0, p)]) => {
                self.u.indexed.insert(p.base());
                self.ptr.insert(i.result?, Ptr::Var(p.base()));
                Some(())
            }
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-740
    fn ptradd(&mut self, i: &Inst, p: Ptr) -> Option<()> {
        let q = match (p, self.consts.get(&i.args[1])) {
            (Ptr::Known(c), Some(k)) => Ptr::Known(c + k),
            _ => Ptr::Var(p.base()),
        };
        self.ptr.insert(i.result?, q);
        Some(())
    }

    // TRLC-LINKS: REQ-TC-740
    /// A load or store through a tracked address (a stored pointer is not tracked here: it
    /// reaches [`Walker::step`] with two tracked arguments and escapes).
    fn access(&mut self, i: &Inst, p: Ptr) -> Option<()> {
        let t = match i.op {
            Opcode::Load => i.ty?,
            _ => self.f.ty(i.args[1]),
        };
        match (p, self.kind) {
            (Ptr::Known(c), Kind::Object) if t.words() == 1 && c != 0 => {
                self.u.words.insert(c);
            }
            (Ptr::Known(c), _) => self.u.pinned.extend(c..c + t.words() as i64),
            (Ptr::Var(b), Kind::Object) => {
                self.u.indexed.insert(b);
            }
            (Ptr::Var(_), Kind::Unknown) => return None,
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-740
    /// A call with tracked arguments: the object itself to a module function's object
    /// parameter, or single words (UI zones) to an external or indirect callee, which keep
    /// their place.
    fn call(&mut self, i: &Inst, tracked: &[(usize, Ptr)]) -> Option<()> {
        let callee = match (&i.op, &i.imm) {
            (Opcode::Call, Imm::Sym(s, _)) => self.m.func(s),
            _ => None,
        };
        for &(n, p) in tracked {
            let into_object =
                callee.is_some_and(|g| g.attrs.noalias_of(n as u32) == Some(self.words));
            match (p, callee.is_some()) {
                (Ptr::Known(0), true) if into_object => {}
                (Ptr::Known(c), false) if !(i.op == Opcode::CallInd && n == 0) => {
                    self.u.pinned.insert(c);
                }
                _ => return None,
            }
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-740
    /// Pointers passed to block parameters become indexed (their region stays put); returned
    /// pointers escape.
    fn term(&mut self, t: &Term) -> Option<()> {
        if matches!(t, Term::Ret(Some(v)) if self.ptr.contains_key(v)) {
            return None;
        }
        let args: Vec<(Value, Ptr)> = t
            .targets()
            .into_iter()
            .flat_map(|tg| {
                let params = &self.f.blocks[tg.block.0 as usize].params;
                params.iter().copied().zip(tg.args.iter().copied())
            })
            .filter_map(|(param, a)| Some((param, *self.ptr.get(&a)?)))
            .collect();
        for (param, p) in args {
            self.u.indexed.insert(p.base());
            self.ptr.entry(param).or_insert(Ptr::Var(p.base()));
        }
        Some(())
    }
}

/// A permutation of the object's words: `to[w]` is the new place of word `w`.
struct Perm {
    to: Vec<i64>,
}

impl Perm {
    // TRLC-LINKS: REQ-TC-740
    /// Places lane 1's word of each pair right after lane 0's, moving as few words as
    /// possible: lane 1's word swaps with the word after lane 0's, or lane 0's word with the
    /// word before lane 1's. Fixed words and words already placed never move.
    fn build(words: u32, fixed: &BTreeSet<i64>, pairs: &[(i64, i64)]) -> Perm {
        let n = words as i64;
        let mut b = Builder {
            perm: Perm {
                to: (0..n).collect(),
            },
            at: (0..n).collect(),
            placed: BTreeSet::new(),
            fixed,
        };
        for &(x, y) in pairs {
            b.place(x, y);
        }
        b.perm
    }

    // TRLC-LINKS: REQ-TC-740
    fn is_identity(&self) -> bool {
        self.to.iter().enumerate().all(|(w, t)| w as i64 == *t)
    }

    // TRLC-LINKS: REQ-TC-740
    fn moves(&self) -> Vec<(i64, i64)> {
        (0..self.to.len() as i64)
            .filter(|w| self.to[*w as usize] != *w)
            .map(|w| (w, self.to[w as usize]))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-740
    fn of(&self, w: i64) -> i64 {
        usize::try_from(w)
            .ok()
            .and_then(|k| self.to.get(k).copied())
            .unwrap_or(w)
    }
}

/// State of [`Perm::build`]: the permutation, the word at each place, and the words that
/// may not move.
struct Builder<'a> {
    perm: Perm,
    at: Vec<i64>,
    placed: BTreeSet<i64>,
    fixed: &'a BTreeSet<i64>,
}

impl Builder<'_> {
    // TRLC-LINKS: REQ-TC-740
    fn free(&self, w: i64) -> bool {
        (0..self.at.len() as i64).contains(&w)
            && !self.fixed.contains(&w)
            && !self.placed.contains(&w)
    }

    // TRLC-LINKS: REQ-TC-740
    /// Puts word `b` right after word `a`, if a free word can make room.
    fn place(&mut self, a: i64, b: i64) {
        if a == b || !self.free(a) || !self.free(b) {
            return;
        }
        if let Some(xy) = self.room(a, b) {
            self.swap(xy);
            self.placed.extend([a, b]);
        }
    }

    // TRLC-LINKS: REQ-TC-740
    /// The swap that puts `b` after `a`: `b` with the word after `a`, or `a` with the word
    /// before `b` (`(b, b)`: already adjacent).
    fn room(&self, a: i64, b: i64) -> Option<(i64, i64)> {
        let (pa, pb) = (self.perm.of(a), self.perm.of(b));
        if pb == pa + 1 {
            return Some((b, b));
        }
        let word_at = |p: i64| {
            usize::try_from(p)
                .ok()
                .and_then(|k| self.at.get(k).copied())
        };
        let after = word_at(pa + 1).filter(|w| self.free(*w)).map(|w| (b, w));
        after.or_else(|| word_at(pb - 1).filter(|w| self.free(*w)).map(|w| (a, w)))
    }

    // TRLC-LINKS: REQ-TC-740
    fn swap(&mut self, (x, y): (i64, i64)) {
        let to = &mut self.perm.to;
        let (px, py) = (to[x as usize], to[y as usize]);
        to[x as usize] = py;
        to[y as usize] = px;
        self.at[py as usize] = x;
        self.at[px as usize] = y;
    }
}

// TRLC-LINKS: REQ-TC-740
/// Rewrites the addresses and facts of the object's parameters in `f`.
fn remap_function(f: &mut Function, words: u32, perm: &Perm) {
    let params: Vec<u32> = object_params(f, words)
        .into_iter()
        .filter(|(_, k)| *k == Kind::Object)
        .map(|(k, _)| k)
        .collect();
    for k in params {
        remap_addresses(f, k, perm);
        remap_private(f, k, perm);
    }
    remap_regions(f, words, perm);
}

// TRLC-LINKS: REQ-TC-740
/// Every constant-offset address of parameter `k` whose word moved, or whose base was
/// rewritten, becomes `ptradd %k, new_offset`.
fn remap_addresses(f: &mut Function, k: u32, perm: &Perm) {
    let root = f.blocks[0].params[k as usize];
    let mut r = Remap {
        consts: int_consts(f),
        perm,
        known: BTreeMap::from([(root, (0, false))]),
        edits: BTreeMap::new(),
    };
    // Blocks need not come in dominance order: repeat until stable.
    loop {
        let before = r.known.len();
        for (bi, b) in f.blocks.iter().enumerate() {
            r.block(bi, b);
        }
        if r.known.len() == before {
            break;
        }
    }
    let edits = r.edits.into_iter().map(|((b, i), o)| (b, i, o)).collect();
    apply_edits(f, root, edits);
}

/// State of [`remap_addresses`]: the word of each known address and whether it is
/// rewritten, and the rewrites as (block, instruction) -> new offset.
struct Remap<'a> {
    consts: BTreeMap<Value, i64>,
    perm: &'a Perm,
    known: BTreeMap<Value, (i64, bool)>,
    edits: BTreeMap<(usize, usize), i64>,
}

impl Remap<'_> {
    // TRLC-LINKS: REQ-TC-740
    fn block(&mut self, bi: usize, b: &BlockData) {
        for (ii, i) in b.insts.iter().enumerate() {
            let Some((r, w, rewrite)) = self.known_ptradd(i) else {
                continue;
            };
            self.known.insert(r, (w, rewrite));
            if rewrite {
                self.edits.insert((bi, ii), self.perm.of(w));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-740
    /// A constant-offset `ptradd` of a known address: its result, word and whether it is
    /// rewritten.
    fn known_ptradd(&self, i: &Inst) -> Option<(Value, i64, bool)> {
        if i.op != Opcode::PtrAdd {
            return None;
        }
        let &(c, dirty) = self.known.get(&i.args[0])?;
        let w = c + self.consts.get(&i.args[1])?;
        Some((i.result?, w, dirty || self.perm.of(w) != w))
    }
}

// TRLC-LINKS: REQ-TC-740
/// Applies `(block, inst, offset)` rewrites of [`remap_addresses`], inserting the constants.
fn apply_edits(f: &mut Function, root: Value, mut edits: Vec<(usize, usize, i64)>) {
    edits.sort_by(|x, y| (y.0, y.1).cmp(&(x.0, x.1)));
    for (bi, ii, off) in edits {
        let c = f.new_value(Type::I32);
        let ci = Inst {
            result: Some(c),
            ty: Some(Type::I32),
            op: Opcode::Const,
            flags: Flags::default(),
            imm: Imm::Int(off),
            args: vec![],
        };
        let insts = &mut f.blocks[bi].insts;
        insts[ii].args = vec![root, c];
        insts.insert(ii, ci);
    }
}

// TRLC-LINKS: REQ-TC-740
fn remap_private(f: &mut Function, k: u32, perm: &Perm) {
    let root = f.blocks[0].params[k as usize];
    for b in &mut f.blocks {
        for p in b.private.iter_mut().filter(|p| p.root == root) {
            p.off = perm.of(p.off);
        }
    }
}

// TRLC-LINKS: REQ-TC-740
/// `ronly` and `range` facts of the object follow their words (split into runs of words
/// that stay consecutive); `ring` and `lanes` regions never move.
fn remap_regions(f: &mut Function, words: u32, perm: &Perm) {
    let mine = |o: &ObjRef, a: &FuncAttrs| matches!(o, ObjRef::Param(k) if a.noalias_of(*k) == Some(words));
    let mut out: Vec<Region> = Vec::new();
    for r in &f.attrs.regions {
        if matches!(r.kind, RegionKind::Ring { .. }) || !mine(&r.obj, &f.attrs) {
            out.push(r.clone());
            continue;
        }
        out.extend(split_region(r, perm));
    }
    f.attrs.regions = out;
}

// TRLC-LINKS: REQ-TC-740
fn split_region(r: &Region, perm: &Perm) -> Vec<Region> {
    let mut places: Vec<i64> = (r.off as i64..(r.off + r.words) as i64)
        .map(|w| perm.of(w))
        .collect();
    places.sort_unstable();
    let mut out: Vec<Region> = Vec::new();
    for w in places {
        match out.last_mut() {
            Some(last) if (last.off + last.words) as i64 == w => last.words += 1,
            _ => out.push(Region {
                obj: r.obj.clone(),
                off: w as u32,
                words: 1,
                kind: r.kind,
            }),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::{Interp, Val};
    use crate::text::parse_module;

    /// `@set` writes 1.0 to word 1 and 2.0 to word 5 of the object; `@get` returns
    /// word 1 - word 5 (through a chained `ptradd`) and reads the UI-like zone word 6
    /// through an external call.
    const SRC: &str = r#"
extern func @_zone(ptr.dm)
func @set(ptr.dm noalias 8) export {
bb0(%0: ptr.dm):
  %1: i32 = const 1
  %2: ptr.dm = ptradd %0, %1
  %3: f32 = const 1065353216
  store %2, %3
  %4: i32 = const 5
  %5: ptr.dm = ptradd %0, %4
  %6: f32 = const 1073741824
  store %5, %6
  ret
}
func @get(ptr.dm noalias 8) -> f32 export {
bb0(%0: ptr.dm):
  %1: i32 = const 1
  %2: ptr.dm = ptradd %0, %1
  %3: f32 = load %2
  %4: i32 = const 4
  %5: ptr.dm = ptradd %2, %4
  %6: f32 = load %5
  %7: f32 = sub %3, %6
  %8: i32 = const 6
  %9: ptr.dm = ptradd %0, %8
  call @_zone(%9)
  ret %7
}
"#;

    // TRLC-LINKS: REQ-TC-740
    fn found(pairs: &[(&str, i64, i64)]) {
        reset();
        FOUND.with(|v| {
            v.borrow_mut()
                .extend(pairs.iter().map(|(f, a, b)| WordPair {
                    func: f.to_string(),
                    param: 0,
                    a: *a,
                    b: *b,
                }))
        });
    }

    // TRLC-LINKS: REQ-TC-740
    fn run(m: &Module) -> (u32, Vec<u32>) {
        let mut it = Interp::new(m);
        it.hook("_zone", Box::new(|_, _, _| Ok(None)));
        let obj = 0x1000u32;
        it.call("set", &[Val::W(obj)]).unwrap();
        let r = it.call("get", &[Val::W(obj)]).unwrap();
        let Some(Val::W(r)) = r else {
            panic!("no result")
        };
        (r, (0..8).map(|k| it.dm.read(obj + k)).collect())
    }

    // TRLC-LINKS: REQ-TC-740
    #[test]
    fn apply_moves_lane_one_next_to_lane_zero_in_every_function() {
        std::env::set_var("SIR_PAIR_LAYOUT", "1");
        let orig = parse_module(SRC).unwrap();
        let mut m = orig.clone();
        found(&[("get", 1, 5)]);
        assert!(apply(&mut m));
        let (r0, w0) = run(&orig);
        let (r1, w1) = run(&m);
        assert_eq!(r0, r1);
        // word 5's value now lies at word 2, right after word 1's
        assert_eq!(w1[1], w0[1]);
        assert_eq!(w1[2], w0[5]);
    }

    // TRLC-LINKS: REQ-TC-740
    #[test]
    fn apply_keeps_the_layout_when_the_object_escapes() {
        std::env::set_var("SIR_PAIR_LAYOUT", "1");
        let src = SRC.replace("  call @_zone(%9)\n", "  call @_zone(%9)\n  store %9, %0\n");
        let mut m = parse_module(&src).unwrap();
        found(&[("get", 1, 5)]);
        assert!(!apply(&mut m));
    }

    // TRLC-LINKS: REQ-TC-740
    #[test]
    fn perm_places_lane_one_after_lane_zero() {
        let fixed: BTreeSet<i64> = [3].into_iter().collect();
        let p = Perm::build(12, &fixed, &[(1, 8), (2, 9), (3, 10), (5, 6)]);
        assert_eq!(p.of(8), p.of(1) + 1);
        assert_eq!(p.of(9), p.of(2) + 1);
        // fixed word 3 stays, so its pair is skipped; an adjacent pair stays as it is
        assert_eq!(p.of(3), 3);
        assert_eq!((p.of(5), p.of(6)), (5, 6));
        let mut seen: Vec<i64> = (0..12).map(|w| p.of(w)).collect();
        seen.sort_unstable();
        assert_eq!(seen, (0..12).collect::<Vec<_>>());
    }

    // TRLC-LINKS: REQ-TC-740
    #[test]
    fn split_region_follows_moved_words() {
        let fixed = BTreeSet::new();
        let p = Perm::build(8, &fixed, &[(0, 5)]);
        let r = Region {
            obj: ObjRef::Param(0),
            off: 4,
            words: 2,
            kind: RegionKind::ReadOnly,
        };
        let rs = split_region(&r, &p);
        let mut ws: Vec<i64> = rs
            .iter()
            .flat_map(|r| r.off as i64..(r.off + r.words) as i64)
            .collect();
        ws.sort_unstable();
        let mut want = vec![p.of(4), p.of(5)];
        want.sort_unstable();
        assert_eq!(ws, want);
    }
}

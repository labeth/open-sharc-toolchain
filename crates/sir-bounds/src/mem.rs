// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! The memory model: regions (objects the program owns) and the abstract heap.
//!
//! A region is one object: a global, a stack slot of one call context, an object returned by
//! an allocator at one call site and context, a contract object (the state of a block class,
//! its channel buffers), an object of unknown size reached through an entry's argument, or
//! one of the two absolute address spaces (offsets there are addresses, checked against the
//! owned ranges of the memory map: I/O registers, DDR2 arenas).
//!
//! The heap is flow-insensitive: every word of a region holds the join of every value ever
//! stored there and of its initial value. That is sound for loads in any order of execution,
//! provided the stores themselves stay inside their objects, which is what the analysis
//! proves (a store outside its object is reported, and the heap model is valid once it is
//! fixed).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use sir::{InitWord, Space};

use crate::dom::{AbsVal, Int, Ptr, RegionId, Syms};

#[derive(Clone, Debug, PartialEq)]
pub enum Kind {
    Global {
        readonly: bool,
    },
    Func,
    Stack,
    Alloc,
    Contract,
    /// Reached through an unknown argument: size unknown, contents unknown.
    Unknown,
    Abs,
}

#[derive(Clone, Debug)]
pub enum Init {
    Zero,
    Words(Vec<InitWord>),
    /// Every word holds this value.
    Fill(AbsVal),
    /// Unknown contents; pointers loaded from it point to further unknown regions.
    Unknown,
    /// Written before read (stack slots).
    None,
}

#[derive(Clone, Debug)]
pub struct Region {
    pub kind: Kind,
    pub name: String,
    pub space: Space,
    /// Size in words; `None` when unknown (the accesses then state what they need).
    pub size: Option<Int>,
    pub init: Init,
}

#[derive(Clone, Debug, Default)]
struct Cells {
    exact: BTreeMap<i128, (AbsVal, u32)>,
    /// Range stores: disjoint segments (lo, hi, value, changes), at most MAX_SEGS.
    smash: Vec<Seg>,
    /// Strided range stores (`base + k*i + r`: one field of every element of an array of
    /// structs), disjoint segments for each (k, r), at most MAX_SEGS.
    strided: BTreeMap<(i128, i128), Vec<Seg>>,
    /// Who stored through a range (debugging).
    smash_by: Vec<String>,
}

/// The places of an access in the records of a table: every offset is a multiple of `step` plus one
/// of `at` (each in `0..step`): one field of every record, or a few places of an array in each.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stride {
    pub step: i128,
    pub at: BTreeSet<i128>,
}

impl Stride {
    // TRLC-LINKS: REQ-TC-120
    /// One place in every record.
    pub fn one(step: i128, at: i128) -> Stride {
        Stride {
            step,
            at: [at.rem_euclid(step)].into(),
        }
    }
}

/// A segment of words: (lo, hi, value, changes).
type Seg = (i128, i128, AbsVal, u32);

/// Times a heap word may grow before it is widened.
const CELL_WIDEN: u32 = 4;
/// Most range-store segments one object keeps: a few arrays in each of 16 records (voices).
const MAX_SEGS: usize = 128;

/// A value for the dump, cut to `n` characters.
fn short(v: &AbsVal, n: usize) -> String {
    let mut t = format!("{:?}", v);
    t.truncate(n);
    t
}

impl Cells {
    /// Text dump of the words (debugging).
    fn dump(&self, o: &mut String) {
        for (k, (v, n)) in &self.exact {
            o.push_str(&format!("  [{}] #{} {}\n", k, n, short(v, 200)));
        }
        for ((k, r), (lo, hi, v, n)) in self.strided_segments() {
            o.push_str(&format!(
                "  [{}..{} step {} +{}] #{} {}\n",
                lo,
                hi,
                k,
                r,
                n,
                short(v, 160)
            ));
        }
        for (lo, hi, v, n) in &self.smash {
            o.push_str(&format!(
                "  [{}..{}] #{} {} (from {})\n",
                lo,
                hi,
                n,
                short(v, 200),
                self.smash_by.join(", ")
            ));
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The join of `v` and the stored values of the words of `span` (only those of the
    /// residue of a strided one-word access).
    fn read(&self, v: AbsVal, (span, stride): (&Int, Option<&Stride>), syms: &Syms) -> AbsVal {
        let v = self.read_exact(v, (span, stride), syms);
        let v = self.read_smash(v, span, syms);
        self.read_strided(v, (span, stride), syms)
    }

    // TRLC-LINKS: REQ-TC-120
    fn read_smash(&self, v: AbsVal, span: &Int, syms: &Syms) -> AbsVal {
        self.smash
            .iter()
            .filter(|(lo, hi, _, _)| !span.clamp(*lo, *hi).is_bot())
            .fold(v, |v, (_, _, x, _)| v.join(x, syms))
    }

    // TRLC-LINKS: REQ-TC-120
    /// Every strided segment with its stride and residue.
    fn strided_segments(&self) -> impl Iterator<Item = (&(i128, i128), &Seg)> {
        let of = |(key, segs)| std::iter::repeat(key).zip(segs);
        self.strided.iter().flat_map(of)
    }

    // TRLC-LINKS: REQ-TC-120
    /// The strided segments the span meets (not those of residues its stride has not).
    fn read_strided(
        &self,
        v: AbsVal,
        (span, stride): (&Int, Option<&Stride>),
        syms: &Syms,
    ) -> AbsVal {
        let meets = |((k, r), (lo, hi, _, _)): &(&(i128, i128), &Seg)| {
            let disjoint = stride.is_some_and(|s| s.step == *k && !s.at.contains(r));
            !span.clamp(*lo, *hi).is_bot() && !disjoint
        };
        self.strided_segments()
            .filter(meets)
            .fold(v, |v, (_, (_, _, x, _))| v.join(x, syms))
    }

    // TRLC-LINKS: REQ-TC-120
    fn read_exact(
        &self,
        v: AbsVal,
        (span, stride): (&Int, Option<&Stride>),
        syms: &Syms,
    ) -> AbsVal {
        match span.values() {
            Some(ks) => ks
                .iter()
                .filter_map(|k| self.exact.get(k))
                .fold(v, |v, (x, _)| v.join(x, syms)),
            None => self
                .exact
                .range(span.lo..=span.hi)
                .filter(|(o, _)| on_stride(stride, **o) && span.contains(**o))
                .fold(v, |v, (_, (x, _))| v.join(x, syms)),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn store_exact(&mut self, ks: &[i128], put: &Put) -> bool {
        let mut changed = false;
        for k in ks {
            changed |= put.apply(self.exact.entry(*k).or_insert((AbsVal::Bot, 0)));
        }
        changed
    }

    // TRLC-LINKS: REQ-TC-120
    /// A store at each place of a stride.
    fn store_places(&mut self, s: &Stride, range: (i128, i128), put: &Put) -> bool {
        let mut changed = false;
        for r in &s.at {
            changed |= self.store_strided((s.step, *r), range, put);
        }
        changed
    }

    // TRLC-LINKS: REQ-TC-120
    /// A strided range store: the segments of its stride and residue that it overlaps merge with
    /// it (another array of the same records stays apart).
    fn store_strided(&mut self, key: (i128, i128), range: (i128, i128), put: &Put) -> bool {
        let segs = self.strided.entry(key).or_default();
        let (over, mut s, first) = take_overlapping(segs, range, put.syms);
        let grown = (s.0.min(range.0), s.1.max(range.1));
        let mut changed = first || over > 1 || grown != (s.0, s.1);
        (s.0, s.1) = grown;
        let mut slot = (s.2, s.3);
        changed |= put.apply(&mut slot);
        (s.2, s.3) = slot;
        segs.push(s);
        keep_few(segs, put.syms);
        changed
    }

    // TRLC-LINKS: REQ-TC-120
    /// A range store: the segments this range overlaps merge with it; others stay apart
    /// (fields and arrays of one object keep their own values).
    fn store_range(
        &mut self,
        range: (i128, i128),
        (lim, put): (Option<i128>, &Put),
        who: &String,
    ) -> bool {
        let (over, mut s, first) = take_overlapping(&mut self.smash, range, put.syms);
        let grows = range.0 < s.0 || range.1 > s.1;
        let mut changed = first || grows || over > 1;
        if changed {
            grow_segment(&mut s, range, (lim.is_none() && !first, put.th));
        }
        self.note_writer(who);
        let mut slot = (s.2, s.3);
        changed |= put.apply(&mut slot);
        (s.2, s.3) = slot;
        self.smash.push(s);
        keep_few(&mut self.smash, put.syms);
        changed
    }

    // TRLC-LINKS: REQ-TC-120
    /// Remembers who stores ranges here (the first few), for the debug output.
    fn note_writer(&mut self, who: &String) {
        if self.smash_by.len() < 8 && !self.smash_by.contains(who) {
            self.smash_by.push(who.clone());
        }
    }
}

// TRLC-LINKS: REQ-TC-120
/// Removes the segments `[lo, hi]` overlaps: how many, and what they merge to (or the range
/// itself, and true, when there is none).
fn take_overlapping(
    segs: &mut Vec<Seg>,
    (lo, hi): (i128, i128),
    syms: &Syms,
) -> (usize, Seg, bool) {
    let (over, rest): (Vec<_>, Vec<_>) = segs.drain(..).partition(|g| g.0 <= hi && lo <= g.1);
    *segs = rest;
    let (s, first) = merge_segments(&over, (lo, hi), syms);
    (over.len(), s, first)
}

// TRLC-LINKS: REQ-TC-120
/// Merges the two closest segments when there are more than MAX_SEGS.
fn keep_few(segs: &mut Vec<Seg>, syms: &Syms) {
    if segs.len() <= MAX_SEGS {
        return;
    }
    segs.sort_by_key(|g| g.0);
    let k = (0..segs.len() - 1)
        .min_by_key(|&k| segs[k + 1].0 - segs[k].1)
        .unwrap();
    let b = segs.remove(k + 1);
    let a = &mut segs[k];
    a.1 = a.1.max(b.1);
    a.2 = a.2.join(&b.2, syms);
    a.3 = a.3.max(b.3);
}

// TRLC-LINKS: REQ-TC-120
/// Whether offset `o` is a word of the stride's residues (any word without a stride).
fn on_stride(stride: Option<&Stride>, o: i128) -> bool {
    stride.is_none_or(|s| s.at.contains(&o.rem_euclid(s.step)))
}

// TRLC-LINKS: REQ-TC-120
/// The segments a range store overlaps, merged into one (or the range itself, and true,
/// when it overlaps none).
fn merge_segments(over: &[Seg], (lo, hi): (i128, i128), syms: &Syms) -> (Seg, bool) {
    let Some((g0, rest)) = over.split_first() else {
        return ((lo, hi, AbsVal::Bot, 0u32), true);
    };
    let mut s = g0.clone();
    for g in rest {
        s.0 = s.0.min(g.0);
        s.1 = s.1.max(g.1);
        s.2 = s.2.join(&g.2, syms);
        s.3 = s.3.max(g.3);
    }
    (s, false)
}

// TRLC-LINKS: REQ-TC-120
/// A segment grown to cover `[lo, hi]` (widened to the thresholds after CELL_WIDEN
/// changes when `widen`).
fn grow_segment(s: &mut Seg, (lo, hi): (i128, i128), (widen, th): (bool, &[i128])) {
    s.3 += 1;
    let (nlo, nhi) = (s.0.min(lo), s.1.max(hi));
    if !(s.3 > CELL_WIDEN && widen) {
        s.0 = nlo;
        s.1 = nhi;
        return;
    }
    // widen the range to thresholds
    if nlo < s.0 {
        s.0 = th
            .iter()
            .rev()
            .copied()
            .find(|t| *t <= nlo)
            .unwrap_or(-(1i128 << 32));
    }
    if nhi > s.1 {
        s.1 = th
            .iter()
            .copied()
            .find(|t| *t >= nhi)
            .unwrap_or(1i128 << 33);
    }
}

// TRLC-LINKS: REQ-TC-120
/// The words of a range store, bounded (to the object's last word when known).
fn clip(span: &Int, lim: Option<i128>) -> (i128, i128) {
    let (mut lo, mut hi) = (span.lo.max(-(1i128 << 32)), span.hi.min(1i128 << 33));
    if let Some(l) = lim {
        lo = lo.max(0).min(l.max(0));
        hi = hi.min(l).max(lo);
    }
    (lo, hi)
}

// TRLC-LINKS: REQ-TC-120
/// The words `off .. off + words - 1`.
fn span_of(off: &Int, words: u32, syms: &Syms) -> Int {
    if words > 1 {
        crate::dom::add_int(off, &Int::range(0, words as i128 - 1), syms)
    } else {
        off.clone()
    }
}

/// A weak update of a slot with the stored value.
struct Put<'a> {
    val: &'a AbsVal,
    syms: &'a Syms,
    /// Widening thresholds.
    th: &'a [i128],
}

impl Put<'_> {
    // TRLC-LINKS: REQ-TC-120
    /// Joins the stored value into a slot (widened after CELL_WIDEN changes); true if the
    /// slot changed.
    fn apply(&self, slot: &mut (AbsVal, u32)) -> bool {
        let j = slot.0.join(self.val, self.syms);
        if j == slot.0 {
            return false;
        }
        slot.1 += 1;
        let wide = if slot.1 > 6 * CELL_WIDEN {
            noset(&slot.0).widen(&noset(&j), None, self.syms)
        } else if slot.1 > CELL_WIDEN {
            noset(&slot.0).widen_th(&noset(&j), (None, self.th), self.syms)
        } else {
            j
        };
        // (a pointer that moves in every call ends at the limit of offsets, which stands for all
        // beyond it, `Ptr::add`: nothing is new then)
        let changed = wide != slot.0;
        slot.0 = wide;
        changed
    }
}

impl Regions {
    /// Text dump of the words of the regions whose name contains `pat` (debugging).
    pub fn dump(&self, pat: &str) -> String {
        let mut o = String::new();
        for (id, r) in self.list.iter().enumerate() {
            if !r.name.contains(pat) {
                continue;
            }
            o.push_str(&format!(
                "region {} ({:?}, size {:?})\n",
                r.name,
                r.kind,
                r.size.as_ref().map(|s| s.to_string())
            ));
            if let Some(c) = self.cells.get(&(id as RegionId)) {
                c.dump(&mut o);
            }
        }
        o
    }
}

// TRLC-LINKS: REQ-TC-120
/// The value without exact sets (intervals only), so widening applies.
fn noset(v: &AbsVal) -> AbsVal {
    let strip = |i: &Int| {
        let mut r = i.clone();
        r.set = None;
        r
    };
    match v {
        AbsVal::Int(i) => AbsVal::Int(strip(i)),
        AbsVal::Ptr(p) => {
            let mut q = p.clone();
            for o in q.offsets_mut() {
                *o = strip(o);
            }
            AbsVal::Ptr(q)
        }
        o => o.clone(),
    }
}

#[derive(Debug, Default)]
pub struct Regions {
    pub list: Vec<Region>,
    by_key: HashMap<String, RegionId>,
    cells: HashMap<RegionId, Cells>,
    /// Set when a heap word changed (the fixpoint iterates until it stays clear).
    pub changed: bool,
    /// The pass that runs, and the last change of a heap word: its pass, the object and the words.
    pub pass: u32,
    pub changed_last: Option<(u32, RegionId, Int)>,
    /// Counts heap changes (a function re-runs its loops when it changed the heap).
    pub version: u64,
    pub init_cache: HashMap<RegionId, AbsVal>,
    /// Stores are not applied (functions analysed against the final heap).
    pub frozen: bool,
    /// Trace only regions whose name contains this (debugging).
    pub trace_only: Option<String>,
    /// The stride of the next load or store, when its address is `base + k*i + c` (set by the
    /// analyser for that access only).
    pub stride: Option<Stride>,
    /// The function storing now (debugging: who wrote a range).
    pub who: String,
    /// Widening thresholds of heap words (sorted): those of the function storing now (the
    /// constants it compares against, and 2^k - 1).
    pub thresholds: std::rc::Rc<Vec<i128>>,
    /// With tracing: the words that changed in this pass (region, offset, new value).
    pub trace: Option<Vec<String>>,
}

pub const ABS_DM: RegionId = 0;
pub const ABS_PM: RegionId = 1;

// TRLC-LINKS: REQ-TC-120
/// The initial value of one word of an initialised object.
fn init_word(x: &InitWord, by_key: &HashMap<String, RegionId>) -> AbsVal {
    match x {
        InitWord::Word(v) => AbsVal::Int(Int::konst(*v as i128)),
        InitWord::Wide(_) => AbsVal::Data,
        InitWord::Addr(s, o) => match by_key.get(&format!("g:{}", s)).copied() {
            Some(t) => AbsVal::Ptr(Ptr::to(t, Int::konst(*o as i128))),
            None => AbsVal::Ptr(Ptr::any()),
        },
    }
}

// TRLC-LINKS: REQ-TC-120
fn join_all(vals: impl Iterator<Item = AbsVal>, syms: &Syms) -> AbsVal {
    vals.fold(AbsVal::Bot, |acc, v| acc.join(&v, syms))
}

/// The initial words of one object, read through the region table (with the cache of the
/// join of all its words).
struct InitWords<'a> {
    w: &'a [InitWord],
    by_key: &'a HashMap<String, RegionId>,
    syms: &'a Syms,
}

impl InitWords<'_> {
    // TRLC-LINKS: REQ-TC-120
    fn word(&self, k: i128) -> AbsVal {
        init_word(&self.w[k as usize], self.by_key)
    }

    // TRLC-LINKS: REQ-TC-120
    fn in_range(&self, k: i128) -> bool {
        k >= 0 && k < self.w.len() as i128
    }

    // TRLC-LINKS: REQ-TC-120
    /// The join of the words `off` (the whole object's join cached per region).
    fn at(&self, off: &Int, (id, cache): (RegionId, &mut HashMap<RegionId, AbsVal>)) -> AbsVal {
        let n = self.w.len() as i128;
        if let Some(k) = off.as_const() {
            return if self.in_range(k) {
                self.word(k)
            } else {
                AbsVal::Bot
            };
        }
        if let Some(vals) = off.values() {
            let ks = vals.iter().copied().filter(|k| self.in_range(*k));
            return join_all(ks.map(|k| self.word(k)), self.syms);
        }
        let lo = off.lo.max(0);
        let hi = off.hi.min(n - 1);
        if lo == 0 && hi == n - 1 || hi - lo > 4096 {
            return self.all(id, cache);
        }
        join_all((lo..=hi).map(|k| self.word(k)), self.syms)
    }

    // TRLC-LINKS: REQ-TC-120
    /// The join of the words of `off` that lie on a stride's residue (one field of a table).
    fn on(&self, off: &Int, stride: Option<&Stride>) -> AbsVal {
        let (lo, hi) = (off.lo.max(0), off.hi.min(self.w.len() as i128 - 1));
        let words = (lo..=hi).filter(|k| off.contains(*k) && on_stride(stride, *k));
        join_all(words.map(|k| self.word(k)), self.syms)
    }

    // TRLC-LINKS: REQ-TC-120
    fn all(&self, id: RegionId, cache: &mut HashMap<RegionId, AbsVal>) -> AbsVal {
        if let Some(v) = cache.get(&id) {
            return v.clone();
        }
        let acc = join_all(self.w.iter().map(|x| init_word(x, self.by_key)), self.syms);
        cache.insert(id, acc.clone());
        acc
    }
}

impl Regions {
    // TRLC-LINKS: REQ-TC-120
    pub fn new() -> Regions {
        let mut r = Regions::default();
        for (n, s) in [("absolute dm", Space::Dm), ("absolute pm", Space::Pm)] {
            r.add(
                n,
                Region {
                    kind: Kind::Abs,
                    name: n.into(),
                    space: s,
                    size: None,
                    init: Init::Unknown,
                },
            );
        }
        r
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn get(&self, key: &str) -> Option<RegionId> {
        self.by_key.get(key).copied()
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn add(&mut self, key: &str, r: Region) -> RegionId {
        if let Some(id) = self.by_key.get(key) {
            return *id;
        }
        self.list.push(r);
        let id = self.list.len() as RegionId - 1;
        self.by_key.insert(key.to_string(), id);
        id
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn info(&self, id: RegionId) -> &Region {
        &self.list[id as usize]
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn info_mut(&mut self, id: RegionId) -> &mut Region {
        &mut self.list[id as usize]
    }

    // TRLC-LINKS: REQ-TC-120
    /// The initial value of the words `off` of a region (joined over the range).
    /// Of a strided access only the words of its residue.
    fn init_val(
        &mut self,
        id: RegionId,
        (off, stride): (&Int, Option<&Stride>),
        syms: &Syms,
    ) -> AbsVal {
        match &self.list[id as usize].init {
            Init::Zero => AbsVal::Int(Int::konst(0)),
            Init::Fill(v) => v.clone(),
            Init::Unknown => AbsVal::Top,
            Init::None => AbsVal::Bot,
            Init::Words(w) => {
                let words = InitWords {
                    w,
                    by_key: &self.by_key,
                    syms,
                };
                match stride {
                    Some(_) => words.on(off, stride),
                    None => words.at(off, (id, &mut self.init_cache)),
                }
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The join of the values of the words `off .. off + words - 1`.
    pub fn load(&mut self, (id, off): (RegionId, &Int), words: u32, syms: &Syms) -> AbsVal {
        if off.is_bot() {
            return AbsVal::Bot;
        }
        let span = span_of(off, words, syms);
        // a strided one-word access touches only the words of its residue
        let stride = self.stride_at(&span).filter(|_| words == 1);
        let stride = stride.as_ref();
        let v = self.init_val(id, (&span, stride), syms);
        match self.cells.get(&id) {
            Some(c) => c.read(v, (&span, stride), syms),
            None => v,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Whether a store changes nothing: frozen heap, no words, absolute memory or a
    /// function, or zero into a zero-initialised object (each word already holds the join
    /// of its initial value and its stores; a clearing loop over a whole object would
    /// otherwise merge every range of it into one).
    fn store_skipped(&self, id: RegionId, off: &Int, val: &AbsVal) -> bool {
        if self.frozen || off.is_bot() {
            return true;
        }
        let r = &self.list[id as usize];
        let zero = matches!(val, AbsVal::Int(i) if i.as_const() == Some(0));
        let zero_into_zero = matches!(r.init, Init::Zero) && zero;
        zero_into_zero || matches!(r.kind, Kind::Abs | Kind::Func)
    }

    // TRLC-LINKS: REQ-TC-120
    /// The widening thresholds of a store: the storing function's, and the ends of the
    /// objects a stored pointer points into.
    fn store_thresholds(&self, val: &AbsVal) -> Vec<i128> {
        let mut th: Vec<i128> = self.thresholds.to_vec();
        let AbsVal::Ptr(p) = val else { return th };
        let sizes = p
            .targets
            .keys()
            .filter_map(|r| self.list[*r as usize].size.as_ref());
        th.extend(sizes.flat_map(|z| [z.lo - 1, z.lo]));
        th.sort_unstable();
        th.dedup();
        th
    }

    // TRLC-LINKS: REQ-TC-120
    /// Weak update of the words `off .. off + words - 1` with `val`.
    pub fn store(
        &mut self,
        (id, off): (RegionId, &Int),
        (words, val): (u32, &AbsVal),
        syms: &Syms,
    ) {
        if self.store_skipped(id, off, val) {
            return;
        }
        let span = span_of(off, words, syms);
        // the object's last word: ranges of stores beyond it are reported anyway
        let lim = self.list[id as usize].size.as_ref().map(|z| z.hi - 1);
        let th = self.store_thresholds(val);
        let put = Put { val, syms, th: &th };
        let stride = self.stride_at(&span);
        let c = self.cells.entry(id).or_default();
        let changed = match (span.values(), stride) {
            (Some(ks), _) if ks.len() <= crate::dom::SET_MAX => c.store_exact(ks, &put),
            (_, Some(s)) if words == 1 => c.store_places(&s, clip(&span, lim), &put),
            _ => c.store_range(clip(&span, lim), (lim, &put), &self.who),
        };
        if changed {
            self.note_change(id, &span);
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The stride of an access to the words `span`.
    fn stride_at(&self, span: &Int) -> Option<Stride> {
        let own = || span.stride().map(|(k, r)| Stride::one(k, r));
        self.stride.clone().or_else(own)
    }

    // TRLC-LINKS: REQ-TC-120
    /// A heap word changed (traced when tracing).
    fn note_change(&mut self, id: RegionId, span: &Int) {
        self.changed = true;
        self.changed_last = Some((self.pass, id, span.clone()));
        self.version += 1;
        let pat_ok = self
            .trace_only
            .as_ref()
            .is_none_or(|p| self.list[id as usize].name.contains(p.as_str()));
        let room = self.trace.as_ref().is_some_and(|t| t.len() < 400);
        if !(pat_ok && room) {
            return;
        }
        let line = self.trace_line(id, span);
        if let Some(t) = &mut self.trace {
            t.push(line);
        }
    }

    fn trace_line(&self, id: RegionId, span: &Int) -> String {
        let c = &self.cells[&id];
        let mut v = match span.as_const().and_then(|k| c.exact.get(&k)) {
            Some((v, n)) => format!("{:?} (#{})", v, n),
            None => format!(
                "{:?}",
                c.smash
                    .iter()
                    .chain(c.strided_segments().map(|(_, s)| s))
                    .filter(|s| s.0 <= span.hi && span.lo <= s.1)
                    .map(|s| (s.0, s.1, &s.2, s.3))
                    .collect::<Vec<_>>()
            ),
        };
        v.truncate(400);
        format!(
            "{} @{}: {} by {}",
            self.list[id as usize].name, span, v, self.who
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-120
    /// A stored pointer that starts at word 0 of an object and moves by `n` in each of 60 calls:
    /// whether the 61st changes the word, and the pointer it holds.
    fn moves(n: Int) -> (bool, Ptr) {
        let syms = Syms::default();
        let mut start = Ptr::default();
        start.targets.insert(1, Int::konst(0));
        let mut slot = (AbsVal::Ptr(start), 0);
        let mut changed = true;
        for _ in 0..=60 {
            let AbsVal::Ptr(p) = &slot.0 else {
                panic!("a pointer stays one")
            };
            let put = Put {
                val: &AbsVal::Ptr(p.add(&n, &syms)),
                syms: &syms,
                th: &[0, 255],
            };
            changed = put.apply(&mut slot);
        }
        match slot.0 {
            AbsVal::Ptr(p) => (changed, p),
            _ => panic!("a pointer stays one"),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    #[test]
    fn a_pointer_that_moves_for_ever_comes_to_rest_and_never_comes_back() {
        let syms = Syms::default();
        for n in [224, 3360, -5] {
            let (changed, p) = moves(Int::konst(n));
            assert!(!changed, "by {n}");
            let end = |p: &Ptr| {
                if n > 0 {
                    p.targets[&1].hi
                } else {
                    -p.targets[&1].lo
                }
            };
            assert!(end(&p) > 1 << 30, "by {n}");
            // (what the limit cut off is not lost when the pointer goes the other way)
            let back = p.add(&Int::konst(-n.signum() * (1 << 33)), &syms);
            assert!(end(&back) > 1 << 30, "by {n}");
        }
    }
}

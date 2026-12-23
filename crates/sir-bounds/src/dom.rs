// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! The abstract domain: integers as small exact sets or intervals with symbolic bounds,
//! pointers as a set of (region, offset) pairs, circular-buffer pointers, and opaque data.
//!
//! Integers are mathematical values (`i128`) interpreted by the SSA value's type: an `i32`
//! lies in -2^31..2^31-1, a `u32` in 0..2^32-1. An operation whose exact result leaves the
//! type's range wraps on the SHARC (sir semantics); the domain then gives the whole range of
//! the type, which is sound and keeps the representation simple.
//!
//! Symbolic bounds (`ub`, `lb`) relate a value to one symbol: an unknown but fixed number
//! introduced by an entry contract (for example the length `n` of an event's argument
//! words). They carry the relational fact `i < n` from a loop test to an access `a[i]` into
//! an object of `n` words.

use std::collections::BTreeMap;
use std::fmt;

/// Most distinct constants an [`Int`] keeps before it falls back to its interval, when they are
/// evenly spaced (an interval with a step says the same) or a loop adds to them.
const SET_RUN: usize = 24;
/// Most distinct constants with uneven gaps between them: an array in each of the 16 records of a table,
/// which an interval would not keep apart from the words between.
pub const SET_MAX: usize = 288;

// TRLC-LINKS: REQ-TC-120
fn gcd(a: i128, b: i128) -> i128 {
    if b == 0 {
        a.abs()
    } else {
        gcd(b, a % b)
    }
}

// TRLC-LINKS: REQ-TC-120
/// Whether the sorted values `v`, all multiples of `step` apart, are kept one by one.
fn kept(v: &[i128], step: i128) -> bool {
    let even = v
        .first()
        .zip(v.last())
        .is_some_and(|(a, b)| b - a < step.max(1) * v.len() as i128);
    v.len() <= if even { SET_RUN } else { SET_MAX }
}

/// A symbol: an unknown but fixed integer with a known range (see [`Syms`]).
pub type Sym = u32;

/// Ranges of the symbols, needed to compare a symbolic bound with a constant.
#[derive(Clone, Debug, Default)]
pub struct Syms {
    pub ranges: Vec<(i128, i128)>,
    pub names: Vec<String>,
    /// Local symbols (a value of one function activation): a join keeps a fact about one
    /// only when both sides have it (its range is the whole type, so a bound invented from
    /// an interval would only grow).
    pub local: Vec<bool>,
}

impl Syms {
    // TRLC-LINKS: REQ-TC-120
    pub fn add(&mut self, name: &str, lo: i128, hi: i128) -> Sym {
        self.ranges.push((lo, hi));
        self.names.push(name.to_string());
        self.local.push(false);
        self.ranges.len() as Sym - 1
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn add_local(&mut self, name: &str, lo: i128, hi: i128) -> Sym {
        let s = self.add(name, lo, hi);
        self.local[s as usize] = true;
        s
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn is_local(&self, s: Sym) -> bool {
        self.local.get(s as usize).copied().unwrap_or(false)
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn range(&self, s: Sym) -> (i128, i128) {
        self.ranges[s as usize]
    }
}

/// An integer abstract value. `lo > hi` is bottom (no value).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Int {
    pub lo: i128,
    pub hi: i128,
    /// The exact values when there are few of them (`kept`; sorted, unique, inside
    /// `lo..=hi`, and `lo`/`hi` are the first and last).
    pub set: Option<Vec<i128>>,
    /// Every value is `lo` plus a multiple of this, and so is `hi` (0: one value): a place that
    /// moves by whole blocks stays on their borders.
    pub step: i128,
    /// `v <= sym + c`.
    pub ub: Option<(Sym, i128)>,
    /// `v >= sym + c`.
    pub lb: Option<(Sym, i128)>,
}

impl Int {
    // TRLC-LINKS: REQ-TC-120
    pub fn konst(v: i128) -> Int {
        Int {
            lo: v,
            hi: v,
            set: Some(vec![v]),
            step: 0,
            ub: None,
            lb: None,
        }
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn range(lo: i128, hi: i128) -> Int {
        if lo > hi {
            return Int::bot();
        }
        if hi - lo < SET_MAX as i128 && hi - lo < 4 {
            return Int::from_set((lo..=hi).collect());
        }
        Int::range_noset((lo, hi), 1)
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn bot() -> Int {
        Int {
            lo: 1,
            hi: 0,
            set: None,
            step: 0,
            ub: None,
            lb: None,
        }
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn from_set(mut v: Vec<i128>) -> Int {
        v.sort_unstable();
        v.dedup();
        if v.is_empty() {
            return Int::bot();
        }
        let (lo, hi) = (v[0], *v.last().unwrap());
        let step = v.iter().fold(0, |g, x| gcd(g, x - lo));
        Int {
            lo,
            hi,
            step,
            set: if kept(&v, step) { Some(v) } else { None },
            ub: None,
            lb: None,
        }
    }
    // TRLC-LINKS: REQ-TC-120
    /// The symbol itself.
    pub fn sym(s: Sym, syms: &Syms) -> Int {
        let (lo, hi) = syms.range(s);
        let mut i = Int::range(lo, hi);
        i.ub = Some((s, 0));
        i.lb = Some((s, 0));
        i
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn is_bot(&self) -> bool {
        self.lo > self.hi
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn as_const(&self) -> Option<i128> {
        if self.lo == self.hi {
            Some(self.lo)
        } else {
            None
        }
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn contains(&self, v: i128) -> bool {
        match &self.set {
            Some(s) => s.binary_search(&v).is_ok(),
            None => self.lo <= v && v <= self.hi && (v - self.lo).rem_euclid(self.step.max(1)) == 0,
        }
    }
    // TRLC-LINKS: REQ-TC-120
    /// The step of a value that has one, and the remainder of every value by it.
    pub fn stride(&self) -> Option<(i128, i128)> {
        (self.step > 1).then(|| (self.step, self.lo.rem_euclid(self.step)))
    }
    // TRLC-LINKS: REQ-TC-120
    /// Values as a list when exact.
    pub fn values(&self) -> Option<&[i128]> {
        self.set.as_deref()
    }

    // TRLC-LINKS: REQ-TC-120
    pub fn join(&self, o: &Int, syms: &Syms) -> Int {
        if self.is_bot() {
            return o.clone();
        }
        if o.is_bot() {
            return self.clone();
        }
        let mut r = match (&self.set, &o.set) {
            (Some(a), Some(b)) => {
                let mut v = a.clone();
                v.extend_from_slice(b);
                Int::from_set(v)
            }
            _ => {
                let step = gcd(gcd(self.step, o.step), self.lo - o.lo);
                Int::steps((self.lo.min(o.lo), self.hi.max(o.hi)), step)
            }
        };
        r.ub = join_ub(self, o, syms);
        r.lb = join_lb(self, o, syms);
        r
    }

    // TRLC-LINKS: REQ-TC-120
    /// Widening: bounds that grew go to the type limits (or a threshold).
    pub fn widen(&self, new: &Int, (ty_lo, ty_hi): (i128, i128), syms: &Syms) -> Int {
        if self.is_bot() {
            return new.clone();
        }
        let j = self.join(new, syms);
        if j == *self {
            return j;
        }
        let mut r = if j.set.as_ref().is_some_and(|s| s.len() < SET_RUN) {
            j.clone()
        } else {
            let lo = if j.lo < self.lo { ty_lo } else { j.lo };
            let hi = if j.hi > self.hi { ty_hi } else { j.hi };
            j.on_steps((lo, hi), Int::range_noset)
        };
        // (also of a small set: a bound that moves in every round of a loop never settles)
        r.ub = kept_bound(self.ub, j.ub, |d, c| d <= c);
        r.lb = kept_bound(self.lb, j.lb, |d, c| d >= c);
        r
    }

    // TRLC-LINKS: REQ-TC-120
    /// Widening to thresholds: a bound that grew moves to the nearest threshold beyond it
    /// (`th` sorted), else to the type limit.
    pub fn widen_th(
        &self,
        new: &Int,
        (ty_lo, ty_hi, th): (i128, i128, &[i128]),
        syms: &Syms,
    ) -> Int {
        let w = self.widen(new, (ty_lo, ty_hi), syms);
        if self.is_bot() || w.set.is_some() {
            return w;
        }
        let j = self.join(new, syms);
        let hi = if j.hi > self.hi {
            th_above(th, j.hi, ty_hi)
        } else {
            j.hi
        };
        let lo = if j.lo < self.lo {
            th_below(th, j.lo, ty_lo)
        } else {
            j.lo
        };
        let ends = (lo.max(ty_lo), hi.min(ty_hi));
        let mut r = j.on_steps(ends, Int::range_noset);
        r.ub = w.ub;
        r.lb = w.lb;
        r
    }

    // TRLC-LINKS: REQ-TC-120
    /// Thresholds every widening uses: 0, 2^k - 1 (masks, the last index of a power-of-two
    /// object) and -2^k.
    pub fn pow_thresholds() -> Vec<i128> {
        let mut v = vec![0i128];
        for k in 0..=64 {
            v.push((1i128 << k) - 1);
            v.push(-(1i128 << k));
        }
        v.sort_unstable();
        v.dedup();
        v
    }

    // TRLC-LINKS: REQ-TC-120
    fn range_noset((lo, hi): (i128, i128), step: i128) -> Int {
        Int {
            lo,
            hi,
            set: None,
            step,
            ub: None,
            lb: None,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// `lo`, `lo + step`, .. `hi`.
    fn steps((lo, hi): (i128, i128), step: i128) -> Int {
        if step < 2 || (hi - lo) / step < 4 {
            let all = (lo..=hi).step_by(step.max(1) as usize);
            return if step < 2 {
                Int::range(lo, hi)
            } else {
                Int::from_set(all.collect())
            };
        }
        Int::range_noset((lo, hi), step)
    }

    // TRLC-LINKS: REQ-TC-120
    /// `make` of the outermost of this value's steps (continued both ways) inside `lo..=hi`.
    fn on_steps(&self, (lo, hi): (i128, i128), make: impl Fn((i128, i128), i128) -> Int) -> Int {
        let step = self.step.max(1);
        let first = lo + (self.lo - lo).rem_euclid(step);
        let last = hi - (hi - self.lo).rem_euclid(step);
        if first > last {
            return Int::bot();
        }
        make((first, last), step)
    }

    // TRLC-LINKS: REQ-TC-120
    /// `k` times this value (an interval).
    pub fn times(&self, k: i128) -> Int {
        let (a, b) = (self.lo * k, self.hi * k);
        Int::steps((a.min(b), a.max(b)), self.step * k.abs())
    }

    // TRLC-LINKS: REQ-TC-120
    /// The remainder of this value, which is not negative, by `n`: steps that divide `n` stay.
    pub fn modulo(&self, n: i128) -> Int {
        if self.hi < n {
            return self.clone();
        }
        let step = gcd(self.step, n);
        let first = self.lo.rem_euclid(step);
        Int::steps((first, n - step + first), step)
    }

    // TRLC-LINKS: REQ-TC-120
    /// Meet with an interval (keeps the symbolic bounds).
    pub fn clamp(&self, lo: i128, hi: i128) -> Int {
        if self.is_bot() {
            return self.clone();
        }
        let (nlo, nhi) = (self.lo.max(lo), self.hi.min(hi));
        if nlo > nhi {
            return Int::bot();
        }
        let mut r = match &self.set {
            Some(s) => Int::from_set(s.iter().copied().filter(|v| *v >= lo && *v <= hi).collect()),
            None => self.on_steps((nlo, nhi), Int::steps),
        };
        if !r.is_bot() {
            r.ub = self.ub;
            r.lb = self.lb;
        }
        r
    }

    // TRLC-LINKS: REQ-TC-120
    /// The largest value this can have, using the symbolic bound too.
    pub fn max_with_syms(&self, syms: &Syms) -> i128 {
        let mut m = self.hi;
        if let Some((s, c)) = self.ub {
            m = m.min(syms.range(s).1 + c);
        }
        m
    }

    // TRLC-LINKS: REQ-TC-120
    /// Applies a unary function to every value of a small set, or to the bounds when the
    /// function is monotone.
    pub fn map_set(&self, f: impl Fn(i128) -> i128) -> Option<Int> {
        self.set
            .as_ref()
            .map(|s| Int::from_set(s.iter().map(|v| f(*v)).collect()))
    }
}

// TRLC-LINKS: REQ-TC-120
fn join_ub(a: &Int, b: &Int, syms: &Syms) -> Option<(Sym, i128)> {
    let bound = |x: &Int, s: Sym| -> Option<i128> {
        // the c with x <= s + c
        if let Some((t, c)) = x.ub {
            if t == s {
                return Some(c);
            }
        }
        if syms.is_local(s) {
            return None;
        }
        let (slo, _) = syms.range(s);
        Some(x.hi - slo)
    };
    let s = a.ub.map(|u| u.0).or(b.ub.map(|u| u.0))?;
    Some((s, bound(a, s)?.max(bound(b, s)?)))
}

// TRLC-LINKS: REQ-TC-120
fn join_lb(a: &Int, b: &Int, syms: &Syms) -> Option<(Sym, i128)> {
    let bound = |x: &Int, s: Sym| -> Option<i128> {
        if let Some((t, c)) = x.lb {
            if t == s {
                return Some(c);
            }
        }
        if syms.is_local(s) {
            return None;
        }
        let (_, shi) = syms.range(s);
        Some(x.lo - shi)
    };
    let s = a.lb.map(|u| u.0).or(b.lb.map(|u| u.0))?;
    Some((s, bound(a, s)?.min(bound(b, s)?)))
}

impl fmt::Display for Int {
    // TRLC-LINKS: REQ-TC-120
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.is_bot() {
            return write!(f, "none");
        }
        match &self.set {
            Some(s) if s.len() <= 4 => {
                let v: Vec<String> = s.iter().map(|x| x.to_string()).collect();
                write!(f, "{{{}}}", v.join(","))?
            }
            _ => write!(f, "[{}, {}]", self.lo, self.hi)?,
        }
        if let Some((s, c)) = self.ub {
            write!(f, " <= s{}{:+}", s, c)?;
        }
        if let Some((s, c)) = self.lb {
            write!(f, " >= s{}{:+}", s, c)?;
        }
        Ok(())
    }
}

/// A memory region: an object the program owns (see `mem::Regions`).
pub type RegionId = u32;

/// A pointer: the regions it may point into with the word offset in each, plus null.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct Ptr {
    pub targets: BTreeMap<RegionId, Int>,
    /// May be the null pointer (address 0).
    pub null: bool,
    /// May point anywhere (unknown origin).
    pub any: bool,
    /// The arrays inside an object that the pointer may have come from, with the word offset in
    /// each: it may not leave them although the object goes on.
    pub arrays: BTreeMap<Array, Int>,
    /// Its object has at least `sym + c` words: the size this activation asked for, which the
    /// region (every object of one place) cannot tell.
    pub room: Option<(Sym, i128)>,
}

/// An array inside an object.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Array {
    pub words: u32,
    /// Its first word in the object; `None` for one of many (in a table of records).
    pub at: Option<i128>,
}

impl Array {
    // TRLC-LINKS: REQ-TC-120
    /// Its last word and the one after it, counted in the array and in the object (thresholds).
    pub fn ends(&self) -> [i128; 4] {
        let (n, at) = (self.words as i128, self.at.unwrap_or(0));
        [n - 1, n, at + n - 1, at + n]
    }
}

/// Most arrays at known places a pointer keeps apart.
const ARRAYS_MAX: usize = 8;

// TRLC-LINKS: REQ-TC-120
fn limit_offset(v: &mut Int, (old, lin): (Option<&Int>, Option<&Int>), syms: &Syms) {
    let met = lin.map(|l| v.clamp(l.lo, l.hi)).filter(|m| !m.is_bot());
    if let Some(m) = met {
        *v = old.map_or_else(|| m.clone(), |o| o.join(&m, syms));
    }
}

impl Ptr {
    // TRLC-LINKS: REQ-TC-120
    pub fn to(r: RegionId, off: Int) -> Ptr {
        let mut t = BTreeMap::new();
        t.insert(r, off);
        Ptr {
            targets: t,
            ..Default::default()
        }
    }
    // TRLC-LINKS: REQ-TC-120
    /// The same place as the first word of an array of `words` words.
    pub fn in_array(mut self, words: u32, syms: &Syms) -> Ptr {
        let mut targets = self.targets.values();
        let at = match (targets.next(), targets.next(), self.any) {
            (Some(o), None, false) => o.as_const(),
            _ => None,
        };
        // (the array around it stays: the index of a row may be wrong too)
        let e = self.arrays.entry(Array { words, at });
        let e = e.or_insert_with(Int::bot);
        *e = e.join(&Int::konst(0), syms);
        self.few_arrays(syms)
    }
    // TRLC-LINKS: REQ-TC-120
    /// The offset `o` in array `a`, met with what the offset in the object says.
    pub fn offset_in(&self, a: Array, o: &Int, syms: &Syms) -> Int {
        let mut targets = self.targets.values();
        let (Some(t), None, false, Some(at)) = (targets.next(), targets.next(), self.any, a.at)
        else {
            return o.clone();
        };
        let t = add_int(t, &Int::konst(-at), syms);
        let mut r = o.clamp(t.lo, t.hi);
        r.ub = r.ub.or(t.ub);
        r
    }
    // TRLC-LINKS: REQ-TC-120
    /// Forgets the places of its arrays when there are too many.
    fn few_arrays(mut self, syms: &Syms) -> Ptr {
        if self.arrays.len() <= ARRAYS_MAX {
            return self;
        }
        for (a, o) in std::mem::take(&mut self.arrays) {
            let any = Array { at: None, ..a };
            let e = self.arrays.entry(any).or_insert_with(Int::bot);
            *e = e.join(&o, syms);
        }
        self
    }
    // TRLC-LINKS: REQ-TC-120
    /// Limits its offsets to those of `lin`, where both have the object, but keeps `old`'s.
    pub fn limit(&mut self, old: &Ptr, lin: &Ptr, syms: &Syms) {
        for (k, v) in &mut self.targets {
            limit_offset(v, (old.targets.get(k), lin.targets.get(k)), syms);
        }
        for (k, v) in &mut self.arrays {
            limit_offset(v, (old.arrays.get(k), lin.arrays.get(k)), syms);
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Its offsets: in the regions and in the arrays.
    pub fn offsets_mut(&mut self) -> impl Iterator<Item = &mut Int> {
        self.targets.values_mut().chain(self.arrays.values_mut())
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn null() -> Ptr {
        Ptr {
            null: true,
            ..Default::default()
        }
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn any() -> Ptr {
        Ptr {
            any: true,
            null: true,
            ..Default::default()
        }
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn is_bot(&self) -> bool {
        self.targets.is_empty() && !self.null && !self.any
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn only_null(&self) -> bool {
        self.targets.is_empty() && !self.any
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn join(&self, o: &Ptr, syms: &Syms) -> Ptr {
        let mut r = self.clone();
        r.null |= o.null;
        r.any |= o.any;
        // (null has no object)
        r.room = match (self.only_null(), o.only_null()) {
            (true, _) => o.room,
            (_, true) => self.room,
            _ => self.room.filter(|x| o.room == Some(*x)),
        };
        for (k, v) in &o.targets {
            let e = r.targets.entry(*k).or_insert_with(Int::bot);
            *e = e.join(v, syms);
        }
        for (k, v) in &o.arrays {
            let e = r.arrays.entry(*k).or_insert_with(Int::bot);
            *e = e.join(v, syms);
        }
        r.few_arrays(syms)
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn widen(&self, new: &Ptr, syms: &Syms) -> Ptr {
        self.widen_th(new, &[], syms)
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn widen_th(&self, new: &Ptr, th: &[i128], syms: &Syms) -> Ptr {
        let mut r = self.join(new, syms);
        let limits = (-(1i128 << 31), (1i128 << 32) - 1, th);
        widen_offsets(&self.targets, &mut r.targets, (limits, syms));
        widen_offsets(&self.arrays, &mut r.arrays, (limits, syms));
        r
    }
    // TRLC-LINKS: REQ-TC-120
    /// p + n words.
    pub fn add(&self, n: &Int, syms: &Syms) -> Ptr {
        // null + n stays "may be null": the access through it needs the pointer set first
        // (A-NULL), which is how such an access is reported
        let mut r = self.clone();
        for o in r.offsets_mut() {
            *o = moved(o, n, syms);
        }
        r
    }
}

/// An offset past this, or before its negative, has no end: no object is so long. A widened range
/// ends at the limits of a type, which are beyond it.
const FAR: i128 = 1 << 30;

// TRLC-LINKS: REQ-TC-120
/// The offset `o + n`; an end of a range that is far away stays so, as it stands for all beyond.
fn moved(o: &Int, n: &Int, syms: &Syms) -> Int {
    let r = add_int(o, n, syms);
    if o.set.is_some() || r.is_bot() {
        return r;
    }
    let lo = if o.lo < -FAR { r.lo.min(o.lo) } else { r.lo };
    let hi = if o.hi > FAR { r.hi.max(o.hi) } else { r.hi };
    if (lo, hi) == (r.lo, r.hi) {
        return r;
    }
    let (ub, lb, more) = (r.ub, r.lb, r.step.max(1) - 1);
    Int {
        ub,
        lb,
        ..r.on_steps((lo - more, hi + more), Int::range_noset)
    }
}

// TRLC-LINKS: REQ-TC-120
/// Widens the offsets that a pointer had before.
fn widen_offsets<K: Ord>(
    old: &BTreeMap<K, Int>,
    new: &mut BTreeMap<K, Int>,
    (limits, syms): ((i128, i128, &[i128]), &Syms),
) {
    for (k, v) in new {
        if let Some(o) = old.get(k) {
            *v = o.widen_th(v, limits, syms);
        }
    }
}

// TRLC-LINKS: REQ-TC-120
/// A symbolic bound of a widened value: the old one while the new one is no looser (by
/// `tighter`), the new one where there was none.
fn kept_bound(
    old: Option<(Sym, i128)>,
    new: Option<(Sym, i128)>,
    tighter: fn(i128, i128) -> bool,
) -> Option<(Sym, i128)> {
    match (old, new) {
        (Some((s, c)), Some((t, d))) if s == t && tighter(d, c) => Some((s, c)),
        (None, Some(u)) => Some(u),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-120
/// The threshold at or above `x` (`dflt` beyond the last; `th` sorted).
fn th_above(th: &[i128], x: i128, dflt: i128) -> i128 {
    match th.binary_search(&x) {
        Ok(i) => th[i],
        Err(i) => th.get(i).copied().unwrap_or(dflt),
    }
}

// TRLC-LINKS: REQ-TC-120
/// The threshold at or below `x` (`dflt` before the first; `th` sorted).
fn th_below(th: &[i128], x: i128, dflt: i128) -> i128 {
    match th.binary_search(&x) {
        Ok(i) => th[i],
        Err(0) => dflt,
        Err(i) => th[i - 1],
    }
}

// TRLC-LINKS: REQ-TC-120
/// The sums of two small sets, else of two ranges.
fn sum_values(a: &Int, b: &Int) -> Int {
    match (&a.set, &b.set) {
        (Some(x), Some(y)) if x.len() * y.len() <= SET_MAX * 4 => Int::from_set(
            x.iter()
                .flat_map(|p| y.iter().map(move |q| p + q))
                .collect(),
        ),
        _ => Int::steps((a.lo + b.lo, a.hi + b.hi), gcd(a.step, b.step)),
    }
}

// TRLC-LINKS: REQ-TC-120
/// A symbolic bound moved by `k`.
fn shifted(bound: Option<(Sym, i128)>, k: i128) -> Option<(Sym, i128)> {
    bound.map(|(s, c)| (s, c + k))
}

// TRLC-LINKS: REQ-TC-120
/// Exact sum of two integers (no wrapping; the caller clamps to a type).
pub fn add_int(a: &Int, b: &Int, syms: &Syms) -> Int {
    if a.is_bot() || b.is_bot() {
        return Int::bot();
    }
    let mut r = sum_values(a, b);
    // symbolic bounds: (s + c) + [lo, hi]
    if let Some(u) = shifted(a.ub, b.hi).or_else(|| shifted(b.ub, a.hi)) {
        r.ub = Some(u);
    }
    if let Some(l) = shifted(a.lb, b.lo).or_else(|| shifted(b.lb, a.lo)) {
        r.lb = Some(l);
    }
    let _ = syms;
    r
}

// TRLC-LINKS: REQ-TC-120
/// Exact negation.
pub fn neg_int(a: &Int) -> Int {
    if a.is_bot() {
        return a.clone();
    }
    let mut r = match a.map_set(|v| -v) {
        Some(r) => r,
        None => a.times(-1),
    };
    // -x has no bound of the form `sym + c` from one of x
    r.ub = None;
    r.lb = None;
    r
}

/// A circular-buffer pointer (PGR 6-21): base, length and whether the current pointer is
/// known to stay inside [base, base + len).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Circ {
    pub base: Ptr,
    pub len: Int,
    /// The pointer lies in [base, base + len) (true after `circ.new` with an offset in
    /// 0..len and every `circ.add` with |step| <= len, PGR 6-21).
    pub inside: bool,
    /// The current pointer when not known to be inside.
    pub cur: Ptr,
}

impl Circ {
    // TRLC-LINKS: REQ-TC-120
    pub fn join(&self, o: &Circ, syms: &Syms) -> Circ {
        Circ {
            base: self.base.join(&o.base, syms),
            len: self.len.join(&o.len, syms),
            inside: self.inside && o.inside,
            cur: self.cur.join(&o.cur, syms),
        }
    }
}

/// An abstract value.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum AbsVal {
    Bot,
    Int(Int),
    Ptr(Ptr),
    Circ(Box<Circ>),
    /// Floats, fractions, accumulators, vectors: data the analysis does not track.
    Data,
    /// Anything (an untyped word of unknown content).
    Top,
}

impl AbsVal {
    // TRLC-LINKS: REQ-TC-120
    pub fn join(&self, o: &AbsVal, syms: &Syms) -> AbsVal {
        use AbsVal::*;
        match (self, o) {
            (Bot, x) | (x, Bot) => x.clone(),
            (Int(a), Int(b)) => Int(a.join(b, syms)),
            (Ptr(a), Ptr(b)) => Ptr(a.join(b, syms)),
            (Circ(a), Circ(b)) => Circ(Box::new(a.join(b, syms))),
            (Data, Data) => Data,
            // a pointer and the integer 0 (zero-initialised memory read as a pointer)
            (Ptr(p), Int(i)) | (Int(i), Ptr(p)) if i.as_const() == Some(0) => {
                let mut q = p.clone();
                q.null = true;
                Ptr(q)
            }
            _ => Top,
        }
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn widen(&self, new: &AbsVal, ty: Option<sir::Type>, syms: &Syms) -> AbsVal {
        self.widen_th(new, (ty, &[]), syms)
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn widen_th(
        &self,
        new: &AbsVal,
        (ty, th): (Option<sir::Type>, &[i128]),
        syms: &Syms,
    ) -> AbsVal {
        use AbsVal::*;
        match (self, new) {
            (Int(a), Int(b)) => {
                let (lo, hi) = ty
                    .map(type_range)
                    .unwrap_or((i64::MIN as i128, u64::MAX as i128));
                Int(a.widen_th(b, (lo, hi, th), syms))
            }
            (Ptr(a), Ptr(b)) => Ptr(a.widen_th(b, th, syms)),
            (Circ(a), Circ(b)) => Circ(Box::new(self::Circ {
                base: a.base.widen(&b.base, syms),
                len: a.len.widen(&b.len, (0, u32::MAX as i128), syms),
                inside: a.inside && b.inside,
                cur: a.cur.widen(&b.cur, syms),
            })),
            _ => self.join(new, syms),
        }
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn as_int(&self) -> Option<&Int> {
        match self {
            AbsVal::Int(i) => Some(i),
            _ => None,
        }
    }
}

// TRLC-LINKS: REQ-TC-120
/// The value range of an integer type.
pub fn type_range(t: sir::Type) -> (i128, i128) {
    use sir::Type::*;
    match t {
        I1 => (0, 1),
        I32 => (i32::MIN as i128, i32::MAX as i128),
        U32 | Ptr(_) => (0, u32::MAX as i128),
        I64 => (i64::MIN as i128, i64::MAX as i128),
        U64 => (0, u64::MAX as i128),
        _ => (i64::MIN as i128, u64::MAX as i128),
    }
}

// TRLC-LINKS: REQ-TC-120
/// The top integer of a type.
pub fn int_top(t: sir::Type) -> Int {
    let (lo, hi) = type_range(t);
    Int::range(lo, hi)
}

// TRLC-LINKS: REQ-TC-120
/// Fits an exact result into a type: unchanged if inside its range, else the whole range
/// (the result wrapped).
pub fn fit(i: Int, t: sir::Type) -> Int {
    if i.is_bot() {
        return i;
    }
    let (lo, hi) = type_range(t);
    if i.lo >= lo && i.hi <= hi {
        i
    } else if let Some(s) = &i.set {
        // wrap each value exactly
        let m = hi - lo + 1;
        Int::from_set(
            s.iter()
                .map(|v| {
                    let r = (v - lo).rem_euclid(m);
                    r + lo
                })
                .collect(),
        )
    } else {
        Int::range(lo, hi)
    }
}

// TRLC-LINKS: REQ-TC-120
/// Reinterprets an integer of type `from` as type `to` (same width, two's complement).
pub fn reinterpret(i: &Int, to: sir::Type) -> Int {
    if i.is_bot() {
        return i.clone();
    }
    let (lo, hi) = type_range(to);
    if i.lo >= lo && i.hi <= hi {
        return i.clone();
    }
    fit(
        Int {
            ub: None,
            lb: None,
            ..i.clone()
        },
        to,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-120
    #[test]
    fn sets_and_ranges() {
        let s = Syms::default();
        let a = Int::konst(2).join(&Int::konst(4), &s);
        assert_eq!(a.values(), Some(&[2, 4][..]));
        let w = Int::range(0, 100).widen(&Int::range(0, 101), (0, 1000), &s);
        assert_eq!((w.lo, w.hi), (0, 1000));
        let f = fit(Int::konst(-1), sir::Type::U32);
        assert_eq!(f.as_const(), Some(u32::MAX as i128));
    }

    // TRLC-LINKS: REQ-TC-120
    #[test]
    fn symbolic_join() {
        let mut s = Syms::default();
        let n = s.add("n", 1, 64);
        let i0 = Int::konst(0);
        let mut i1 = Int::range(1, 64);
        i1.ub = Some((n, 0));
        let j = i0.join(&i1, &s);
        // 0 <= n - 1 since n >= 1
        assert_eq!(j.ub, Some((n, 0)));
    }
}

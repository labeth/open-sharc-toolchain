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

/// Most distinct constants an [`Int`] keeps before it falls back to its interval.
pub const SET_MAX: usize = 24;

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
    /// The exact values when there are at most [`SET_MAX`] of them (sorted, unique, inside
    /// `lo..=hi`, and `lo`/`hi` are the first and last).
    pub set: Option<Vec<i128>>,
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
        Int {
            lo,
            hi,
            set: None,
            ub: None,
            lb: None,
        }
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn bot() -> Int {
        Int {
            lo: 1,
            hi: 0,
            set: None,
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
        Int {
            lo,
            hi,
            set: if v.len() <= SET_MAX { Some(v) } else { None },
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
            None => self.lo <= v && v <= self.hi,
        }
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
            _ => Int::range(self.lo.min(o.lo), self.hi.max(o.hi)),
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
        if j == *self || j.set.as_ref().is_some_and(|s| s.len() < SET_MAX) {
            return j;
        }
        let lo = if j.lo < self.lo { ty_lo } else { j.lo };
        let hi = if j.hi > self.hi { ty_hi } else { j.hi };
        let mut r = Int::range_noset(lo, hi);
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
        let mut r = Int::range_noset(lo.max(ty_lo), hi.min(ty_hi));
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
    fn range_noset(lo: i128, hi: i128) -> Int {
        Int {
            lo,
            hi,
            set: None,
            ub: None,
            lb: None,
        }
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
            None => Int::range(nlo, nhi),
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
}

impl Ptr {
    // TRLC-LINKS: REQ-TC-120
    pub fn to(r: RegionId, off: Int) -> Ptr {
        let mut t = BTreeMap::new();
        t.insert(r, off);
        Ptr {
            targets: t,
            null: false,
            any: false,
        }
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
    pub fn join(&self, o: &Ptr, syms: &Syms) -> Ptr {
        let mut r = self.clone();
        r.null |= o.null;
        r.any |= o.any;
        for (k, v) in &o.targets {
            let e = r.targets.entry(*k).or_insert_with(Int::bot);
            *e = e.join(v, syms);
        }
        r
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn widen(&self, new: &Ptr, syms: &Syms) -> Ptr {
        self.widen_th(new, &[], syms)
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn widen_th(&self, new: &Ptr, th: &[i128], syms: &Syms) -> Ptr {
        let mut r = self.join(new, syms);
        for (k, v) in r.targets.iter_mut() {
            if let Some(old) = self.targets.get(k) {
                *v = old.widen_th(v, (-(1i128 << 31), (1i128 << 32) - 1, th), syms);
            }
        }
        r
    }
    // TRLC-LINKS: REQ-TC-120
    /// p + n words.
    pub fn add(&self, n: &Int, syms: &Syms) -> Ptr {
        let mut r = Ptr {
            targets: BTreeMap::new(),
            null: false,
            any: self.any,
        };
        // null + n stays "may be null": the access through it needs the pointer set first
        // (A-NULL), which is how such an access is reported
        r.null = self.null;
        for (k, o) in &self.targets {
            r.targets.insert(*k, add_int(o, n, syms));
        }
        r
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
        _ => Int::range(a.lo + b.lo, a.hi + b.hi),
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
    if r.set.as_ref().is_some_and(|s| s.len() > SET_MAX) {
        r.set = None;
    }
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
        None => Int::range(-a.hi, -a.lo),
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

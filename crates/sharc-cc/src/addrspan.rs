// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Address spans for the memory dependences of straight-line runs ([`crate::blockdeps`]): the
//! words an access can touch, as a root register plus a range of word offsets, so that a
//! delay-line read `DM(M, I)` with `M = base + 66` and `I = x AND 255` (a Faust ring of 256
//! words, the mask from the SIR `ring` facts' lowering) is known to stay in words 66..321 of
//! the DSP state and to miss a state word at offset 633.
//!
//! Only registers defined once in the function have a span (their every value satisfies the
//! claim, wherever it is read): a copy or `MODIFY` of a register with a span, a constant, an
//! `AND` with a non-negative constant (`[0, k]`, the result is never larger than the mask), a
//! sum of a span and a constant span. A register defined once by a copy of an incoming
//! physical register (an argument) is a root: a fixed, unknown address. Everything else is
//! unknown, and accesses through unknown addresses keep their order. A root that is a
//! `noalias N` pointer parameter ([`MFunc::noalias`]) owns its N words: an access inside them
//! touches no word any other pointer reaches.

use crate::mir::{Addr, Comp, Imm, MFunc, Op2, Reg, MI};
use std::collections::BTreeMap;

/// The values a register can hold: `root + [lo, hi]` (`root` `None`: absolute values).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Span {
    root: Option<Reg>,
    lo: i64,
    hi: i64,
}

impl Span {
    // TRLC-LINKS: REQ-TC-352
    fn exact(root: Option<Reg>, v: i64) -> Span {
        Span { root, lo: v, hi: v }
    }

    // TRLC-LINKS: REQ-TC-352
    /// The sum of two spans, at most one of them rooted.
    fn plus(self, o: Span) -> Option<Span> {
        let root = match (self.root, o.root) {
            (Some(_), Some(_)) => return None,
            (a, b) => a.or(b),
        };
        Some(Span {
            root,
            lo: self.lo + o.lo,
            hi: self.hi + o.hi,
        })
    }

    // TRLC-LINKS: REQ-TC-352
    /// Rooted at a register and at least `k` words above it.
    pub(crate) fn rooted_from(&self, k: i64) -> bool {
        self.root.is_some() && self.lo >= k
    }
}

/// Where each register of a function is defined (instruction indices; bundles count as one).
pub(crate) type Defs = std::rc::Rc<BTreeMap<Reg, Vec<usize>>>;

/// The span analysis of one function (cheap to clone: the definitions are shared).
#[derive(Clone, Debug)]
pub(crate) struct Spans<'a> {
    mf: &'a MFunc,
    defs: Defs,
}

/// How deep [`Spans::value`] follows definitions.
const DEPTH: u32 = 8;

impl<'a> Spans<'a> {
    // TRLC-LINKS: REQ-TC-352, REQ-TC-540
    pub(crate) fn new(mf: &'a MFunc) -> Spans<'a> {
        Spans::with_defs(mf, defs_of(mf))
    }

    // TRLC-LINKS: REQ-TC-352, REQ-TC-540
    /// The analysis of `mf` with its definitions `defs` already found ([`defs_of`] of a
    /// function with the same instructions).
    pub(crate) fn with_defs(mf: &'a MFunc, defs: Defs) -> Spans<'a> {
        Spans { mf, defs }
    }

    // TRLC-LINKS: REQ-TC-352
    /// The span of register `r`, if it has one.
    fn value(&self, r: Reg, depth: u32) -> Option<Span> {
        let d = match self.defs.get(&r).map(Vec::as_slice) {
            Some(&[d]) => d,
            _ => return None,
        };
        if depth == 0 {
            return None;
        }
        self.def_span(&self.mf.insts[d], r, depth - 1)
    }

    // TRLC-LINKS: REQ-TC-352
    /// The span the single definition `mi` of `r` gives it.
    fn def_span(&self, mi: &MI, r: Reg, depth: u32) -> Option<Span> {
        match mi {
            MI::Mov(None, _, s) if s.is_virtual() => self.value(*s, depth),
            MI::Mov(None, _, _) => Some(Span::exact(Some(r), 0)),
            MI::Li(_, Imm::Num(n)) => Some(Span::exact(None, i64::from(*n as i32))),
            MI::Modify(_, s, c) => self.modified((r, *s), (*c).into(), depth),
            MI::Comp(None, c) => self.comp_span(c, depth),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-352
    /// The span of the result of computation `c`: a mask or a sum.
    fn comp_span(&self, c: &Comp, depth: u32) -> Option<Span> {
        match c {
            Comp::Op2(Op2::And, _, a, b) => self.mask(*a, *b, depth),
            Comp::Op2(Op2::Add, _, a, b) => self.value(*a, depth)?.plus(self.value(*b, depth)?),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-352
    /// The span of `r = MODIFY(s, c)`; none where either is a circular-buffer index, whose
    /// MODIFY wraps (crate::circ).
    fn modified(&self, (r, s): (Reg, Reg), c: i64, depth: u32) -> Option<Span> {
        if [r, s].iter().any(|x| self.circular(*x)) {
            return None;
        }
        self.value(s, depth)?.plus(Span::exact(None, c))
    }

    // TRLC-LINKS: REQ-TC-352
    /// `r` holds a circular buffer's index ([`MFunc::circ`]).
    fn circular(&self, r: Reg) -> bool {
        matches!(r, Reg::V(n) if self.mf.circ.contains(&n))
    }

    // TRLC-LINKS: REQ-TC-352
    /// `a AND b` with one operand a non-negative constant `k`: `[0, k]`.
    fn mask(&self, a: Reg, b: Reg, depth: u32) -> Option<Span> {
        let k = [a, b]
            .into_iter()
            .filter_map(|r| self.value(r, depth))
            .find(|s| s.root.is_none() && s.lo == s.hi && s.lo >= 0)?;
        Some(Span {
            root: None,
            lo: 0,
            hi: k.lo,
        })
    }

    // TRLC-LINKS: REQ-TC-352
    /// Accesses at spans `a` and `b` certainly touch different words: one root, ranges apart;
    /// or one of them inside the extent of a `noalias` parameter's object, which nothing else
    /// reaches during the call.
    pub(crate) fn apart(&self, a: &Span, b: &Span) -> bool {
        if a.root == b.root {
            return a.hi < b.lo || b.hi < a.lo;
        }
        self.owns(a, b) || self.owns(b, a)
    }

    // TRLC-LINKS: REQ-TC-352
    /// `a` lies in a `noalias` parameter's object that `b`, with another root, cannot reach.
    fn owns(&self, a: &Span, b: &Span) -> bool {
        self.private(a) && self.not_based(b)
    }

    // TRLC-LINKS: REQ-TC-352
    /// `s` lies inside the object of a `noalias` parameter.
    fn private(&self, s: &Span) -> bool {
        let n = s.root.and_then(|r| self.mf.noalias.get(&r));
        n.is_some_and(|n| s.lo >= 0 && s.hi < i64::from(*n))
    }

    // TRLC-LINKS: REQ-TC-352
    /// An address certainly not based on another `noalias` parameter: absolute, or rooted at a
    /// `noalias` parameter itself (a pointer a call returned may be based on one).
    fn not_based(&self, s: &Span) -> bool {
        s.root.is_none_or(|r| self.mf.noalias.contains_key(&r))
    }

    // TRLC-LINKS: REQ-TC-352
    /// The words an access through `a` can touch (one word: MIR accesses are normal words).
    pub(crate) fn of(&self, a: &Addr) -> Option<Span> {
        match a {
            Addr::Off(p, o) => self.value(*p, DEPTH)?.plus(Span::exact(None, (*o).into())),
            Addr::PreM(m, i) => self.value(*m, DEPTH)?.plus(self.value(*i, DEPTH)?),
            _ => None,
        }
    }
}

// TRLC-LINKS: REQ-TC-352, REQ-TC-540
/// Where each register of `mf` is defined.
pub(crate) fn defs_of(mf: &MFunc) -> Defs {
    let mut defs: BTreeMap<Reg, Vec<usize>> = BTreeMap::new();
    for (k, mi) in mf.insts.iter().enumerate() {
        for r in mi.defs_uses().0 {
            defs.entry(r).or_default().push(k);
        }
    }
    std::rc::Rc::new(defs)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `p` (an argument, noalias over 641 words), `ring = p + 66`, `k = 255`, `i = x AND k`.
    fn func() -> MFunc {
        let v = Reg::V;
        let mut mf = MFunc {
            insts: vec![
                MI::Mov(None, v(0), Reg::R(4)),
                MI::Modify(v(1), v(0), 66),
                MI::Li(v(2), Imm::Num(255)),
                MI::Comp(None, Comp::Op2(Op2::And, v(3), v(9), v(2))),
                MI::Mov(None, v(4), Reg::R(8)),
            ],
            ..Default::default()
        };
        mf.noalias.insert(v(0), 641);
        mf
    }

    // TRLC-LINKS: REQ-TC-352
    #[test]
    fn masked_ring_reads_miss_words_outside_the_ring() {
        let mf = func();
        let s = Spans::new(&mf);
        let tap = s.of(&Addr::PreM(Reg::V(1), Reg::V(3))).unwrap();
        assert_eq!((tap.lo, tap.hi), (66, 321));
        assert!(tap.rooted_from(1));
        let state = s.of(&Addr::Off(Reg::V(0), 633)).unwrap();
        let inside = s.of(&Addr::Off(Reg::V(0), 70)).unwrap();
        assert!(s.apart(&tap, &state));
        assert!(!s.apart(&tap, &inside));
        // x itself is unknown (no single definition): no span.
        assert!(s.of(&Addr::Off(Reg::V(9), 0)).is_none());
    }

    // TRLC-LINKS: REQ-TC-352
    #[test]
    fn only_a_noalias_extent_separates_two_roots() {
        let mut mf = func();
        mf.insts.push(MI::Li(Reg::V(5), Imm::Num(0x30000)));
        let s = Spans::new(&mf);
        let a = s.of(&Addr::Off(Reg::V(0), 5)).unwrap();
        let other = s.of(&Addr::Off(Reg::V(4), 5)).unwrap();
        let abs = s.of(&Addr::Off(Reg::V(5), 2)).unwrap();
        let far = s.of(&Addr::Off(Reg::V(0), 700)).unwrap();
        // A pointer that is no noalias parameter may be based on one (a call's result).
        assert!(!s.apart(&a, &other));
        assert!(s.apart(&a, &abs));
        // Outside the extent: another pointer may reach it.
        assert!(!s.apart(&far, &abs));
        mf.noalias.insert(Reg::V(4), 8);
        let s = Spans::new(&mf);
        assert!(s.apart(&a, &other));
        mf.noalias.clear();
        let s = Spans::new(&mf);
        assert!(!s.apart(&a, &abs));
    }

    // TRLC-LINKS: REQ-TC-352
    #[test]
    fn a_circular_index_has_no_span() {
        let mut mf = func();
        mf.circ.insert(1);
        let s = Spans::new(&mf);
        assert!(s.of(&Addr::PreM(Reg::V(1), Reg::V(3))).is_none());
    }
}

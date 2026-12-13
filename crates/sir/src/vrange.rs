// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Value ranges of a function's 32-bit integers (REQ-TC-411): intervals of signed values,
//! seeded by the producer's `range` facts (crate::facts, `RegionKind::Range`) at loads of the
//! words they cover, by constants and by `conv` of an `i1` (0 or 1), and carried through
//! integer arithmetic, bitwise logic, selects and block parameters to a fixed point
//! (docs/faust.md, Value ranges).
//!
//! The arithmetic is SIR's: 32-bit and wrapping, so a result whose interval leaves the
//! signed 32-bit range has no range. A block parameter's range is the union of its incoming
//! arguments'; one still growing after [`WIDEN`] rounds has none (a counter with no bound).
//! A value without a range is any 32-bit word. The facts are promises the interpreter checks
//! (`Interp::enable_fact_checks`), so a range derived here holds whenever the module's
//! facts do.

use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// Rounds of the fixed point before a growing range is dropped.
const WIDEN: u32 = 8;

/// An interval of signed 32-bit values (`lo <= hi`).
pub type Interval = (i64, i64);

/// The ranges of a function's integer values.
#[derive(Clone, Debug, Default)]
pub struct Ranges {
    r: BTreeMap<Value, Interval>,
}

impl Ranges {
    // TRLC-LINKS: REQ-TC-411
    /// The interval of `v`, if it has one.
    pub fn get(&self, v: Value) -> Option<Interval> {
        self.r.get(&v).copied()
    }

    // TRLC-LINKS: REQ-TC-411
    /// Whether `v` is 0 or 1.
    pub fn is_bool(&self, v: Value) -> bool {
        self.get(v).is_some_and(|(lo, hi)| lo >= 0 && hi <= 1)
    }

    // TRLC-LINKS: REQ-TC-411
    /// Whether no value of the function has a range.
    pub fn is_empty(&self) -> bool {
        self.r.is_empty()
    }

    // TRLC-LINKS: REQ-TC-414
    /// Whether every value `v` takes is exact in binary32: |v| <= 2^24.
    pub fn exact_f32(&self, v: Value) -> bool {
        const M: i64 = 1 << 24;
        self.get(v).is_some_and(|(lo, hi)| lo >= -M && hi <= M)
    }
}

// TRLC-LINKS: REQ-TC-411
/// The ranges of `f`'s values (from constants and truth values alone when `f` has no `range`
/// fact or with `SIR_NO_FACTS=range`).
pub fn ranges(f: &Function) -> Ranges {
    let off = crate::facts::fact_off("range");
    let facts: Vec<&Region> = f
        .attrs
        .regions
        .iter()
        .filter(|r| !off && matches!(r.kind, RegionKind::Range { .. }))
        .collect();
    let mut st = Solver {
        f,
        facts,
        defs: f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|i| i.result.map(|r| (r, i)))
            .collect(),
        r: BTreeMap::new(),
        dropped: BTreeSet::new(),
    };
    st.solve();
    let r =
        st.r.into_iter()
            .filter(|&(v, (lo, hi))| f.ty(v).is_int() && (lo > MIN || hi < MAX))
            .collect();
    Ranges { r }
}

const MIN: i64 = i32::MIN as i64;
const MAX: i64 = i32::MAX as i64;

/// The fixed-point state.
struct Solver<'a> {
    f: &'a Function,
    facts: Vec<&'a Region>,
    /// The defining instruction of each result.
    defs: BTreeMap<Value, &'a Inst>,
    /// Ranges so far (absent: nothing known to reach the value yet).
    r: BTreeMap<Value, Interval>,
    /// Block parameters that widened to the full range.
    dropped: BTreeSet<Value>,
}

impl Solver<'_> {
    // TRLC-LINKS: REQ-TC-411
    /// Rounds over the blocks in reverse post-order until nothing changes.
    fn solve(&mut self) {
        let f = self.f;
        let words = f.params().iter().filter(|p| word(f.ty(**p)));
        self.r.extend(words.map(|p| (*p, (MIN, MAX))));
        let order = f.rpo();
        let mut round = 0;
        while order
            .iter()
            .fold(false, |c, b| self.block(*b, round >= WIDEN) | c)
        {
            round += 1;
        }
    }

    // TRLC-LINKS: REQ-TC-411
    /// One block: its instructions, then the arguments it passes to its successors'
    /// parameters. Returns whether a range changed.
    fn block(&mut self, b: Block, widen: bool) -> bool {
        let f = self.f;
        let mut changed = false;
        for i in f.block(b).insts.iter().filter(|i| i.ty.is_some_and(word)) {
            let r = i.result.zip(self.inst(i));
            changed |= r.is_some_and(|(r, x)| self.set(r, x, false));
        }
        for t in f.block(b).term.targets() {
            changed |= self.edge(t, widen);
        }
        changed
    }

    // TRLC-LINKS: REQ-TC-411
    /// The arguments of edge `t` joined into its target's parameters.
    fn edge(&mut self, t: &Target, widen: bool) -> bool {
        let f = self.f;
        let to = &f.block(t.block).params;
        let mut changed = false;
        for (a, p) in t.args.iter().zip(to).filter(|(_, p)| word(f.ty(**p))) {
            let x = self.get(*a);
            changed |= x.is_some_and(|x| self.set(*p, x, widen));
        }
        changed
    }

    // TRLC-LINKS: REQ-TC-411
    /// Joins `x` into the range of `v`; with `widen`, a growing one becomes the full range.
    fn set(&mut self, v: Value, x: Interval, widen: bool) -> bool {
        if self.dropped.contains(&v) {
            return false;
        }
        let old = self.r.get(&v).copied();
        let new = old.map_or(x, |(lo, hi)| (lo.min(x.0), hi.max(x.1)));
        if old == Some(new) {
            return false;
        }
        if widen && old.is_some() {
            self.dropped.insert(v);
            self.r.insert(v, (MIN, MAX));
            return true;
        }
        self.r.insert(v, new);
        true
    }

    // TRLC-LINKS: REQ-TC-411
    /// The range of `v` so far (None: not reached yet; the parameters and every result
    /// reached have one, the full range when nothing narrower is known).
    fn get(&self, v: Value) -> Option<Interval> {
        self.r.get(&v).copied()
    }

    // TRLC-LINKS: REQ-TC-411
    /// The range of an instruction's integer result from its operands' (None: not known yet).
    fn inst(&self, i: &Inst) -> Option<Interval> {
        let arg = |k: usize| self.get(i.args[k]);
        match i.op {
            Opcode::Const => Some(constant(&i.imm)),
            Opcode::Conv => self.conv(i.args[0]),
            Opcode::Load => Some(self.load(i).unwrap_or((MIN, MAX))),
            Opcode::Select => join(arg(1), arg(2)),
            Opcode::Add | Opcode::Sub | Opcode::Mul if !i.flags.sat => {
                Some(arith(i.op, arg(0)?, arg(1)?))
            }
            Opcode::And | Opcode::Or | Opcode::Xor => Some(bitwise(i.op, arg(0)?, arg(1)?)),
            _ => Some((MIN, MAX)),
        }
    }

    // TRLC-LINKS: REQ-TC-411
    /// The range of a `conv` of `x` to a 32-bit integer: 0..=1 from an `i1`, the same bits
    /// from another 32-bit integer, any word otherwise.
    fn conv(&self, x: Value) -> Option<Interval> {
        match self.f.ty(x) {
            Type::I1 => Some((0, 1)),
            t if word(t) => self.get(x),
            _ => Some((MIN, MAX)),
        }
    }

    // TRLC-LINKS: REQ-TC-411
    /// The range a `range` fact gives a one-word integer load at a constant offset from a
    /// parameter (`load (ptradd .. (ptradd %k, c1) .., cn)`).
    fn load(&self, i: &Inst) -> Option<Interval> {
        let (k, off) = param_offset(self.f, &self.defs, i.args[0])?;
        let off = u32::try_from(off).ok()?;
        self.facts.iter().find_map(|r| match r.kind {
            RegionKind::Range { lo, hi }
                if r.obj == ObjRef::Param(k) && r.off <= off && off - r.off < r.words =>
            {
                Some((i64::from(lo), i64::from(hi)))
            }
            _ => None,
        })
    }
}

// TRLC-LINKS: REQ-TC-411
/// The range of an integer constant (its signed 32-bit value).
fn constant(imm: &Imm) -> Interval {
    match imm {
        Imm::Int(n) => (i64::from(*n as i32), i64::from(*n as i32)),
        _ => (MIN, MAX),
    }
}

// TRLC-LINKS: REQ-TC-411
/// A 32-bit integer type.
fn word(t: Type) -> bool {
    matches!(t, Type::I32 | Type::U32)
}

// TRLC-LINKS: REQ-TC-411
/// The union of two ranges (unknown when either is).
fn join(a: Option<Interval>, b: Option<Interval>) -> Option<Interval> {
    let ((a0, a1), (b0, b1)) = (a?, b?);
    Some((a0.min(b0), a1.max(b1)))
}

// TRLC-LINKS: REQ-TC-411
/// `[lo, hi]` when it fits 32 bits, else the full range (wrapping arithmetic).
fn fit(lo: i64, hi: i64) -> Interval {
    if lo < MIN || hi > MAX {
        (MIN, MAX)
    } else {
        (lo, hi)
    }
}

// TRLC-LINKS: REQ-TC-411
/// `add`, `sub`, `mul` of two ranges (the operands fit 32 bits, so the products fit 64).
fn arith(op: Opcode, (a0, a1): Interval, (b0, b1): Interval) -> Interval {
    match op {
        Opcode::Add => fit(a0 + b0, a1 + b1),
        Opcode::Sub => fit(a0 - b1, a1 - b0),
        _ => {
            let c = [a0 * b0, a0 * b1, a1 * b0, a1 * b1];
            fit(
                *c.iter().min().unwrap_or(&MIN),
                *c.iter().max().unwrap_or(&MAX),
            )
        }
    }
}

// TRLC-LINKS: REQ-TC-411
/// `and` with a non-negative range: 0 up to the smaller non-negative maximum; `or`, `xor` of
/// two non-negative ranges: below the next power of two of the larger maximum; otherwise the
/// full range.
fn bitwise(op: Opcode, (a0, a1): Interval, (b0, b1): Interval) -> Interval {
    if op == Opcode::And && (a0 >= 0 || b0 >= 0) {
        let hi = |lo: i64, hi: i64| if lo >= 0 { hi } else { MAX };
        return (0, hi(a0, a1).min(hi(b0, b1)));
    }
    if a0 < 0 || b0 < 0 {
        return (MIN, MAX);
    }
    let m = (a1.max(b1) as u64 + 1).next_power_of_two() as i64;
    (0, m - 1)
}

// TRLC-LINKS: REQ-TC-411
/// The parameter and constant word offset a pointer is (`%k` plus constant `ptradd`s).
fn param_offset(f: &Function, defs: &BTreeMap<Value, &Inst>, p: Value) -> Option<(u32, i64)> {
    let params = f.params();
    let (mut v, mut off) = (p, 0i64);
    for _ in 0..16 {
        if let Some(k) = params.iter().position(|x| *x == v) {
            return Some((k as u32, off));
        }
        let i = defs.get(&v)?;
        if i.op != Opcode::PtrAdd {
            return None;
        }
        let c = defs.get(&i.args[1])?;
        match (c.op, &c.imm) {
            (Opcode::Const, Imm::Int(n)) => off += i64::from(*n as i32),
            _ => return None,
        }
        v = i.args[0];
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_module;

    /// A loop over `%1` samples whose state word 1 is a flag (`range %0 1 1 0 1`) and word 2 a
    /// counter reset by it.
    const LOOP: &str = "func @t(ptr.dm noalias 4, i32) -> i32 FACT {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 1
  %3: ptr.dm = ptradd %0, %2
  %4: i32 = load %3
  %5: i32 = const 0
  br bb1(%4, %5, %5)
bb1(%6: i32, %7: i32, %8: i32):
  %9: i1 = cmp.lt %7, %1
  cbr %9, bb2(), bb3()
bb2():
  %10: i1 = cmp.gt %7, %2
  %11: i32 = select %10, %6, %5
  %12: i32 = sub %2, %11
  %13: i32 = mul %6, %12
  %14: i32 = add %8, %2
  %15: i32 = mul %12, %14
  %16: i32 = add %7, %2
  br bb1(%13, %16, %15)
bb3():
  store %3, %6
  ret %8
}
";

    // TRLC-LINKS: REQ-TC-411
    fn ranges_of(fact: &str) -> Ranges {
        let m = parse_module(&LOOP.replace("FACT", fact)).unwrap();
        ranges(&m.funcs[0])
    }

    // TRLC-LINKS: REQ-TC-411
    #[test]
    fn flags_keep_their_range_through_the_loop() {
        let r = ranges_of("range %0 1 1 0 1");
        for v in [4, 6, 11, 12, 13] {
            assert!(r.is_bool(Value(v)), "%{} {:?}", v, r.get(Value(v)));
        }
        // the counter grows without bound (widened); the loop index too
        assert_eq!(r.get(Value(8)), None);
        assert_eq!(r.get(Value(7)), None);
        assert_eq!(r.get(Value(2)), Some((1, 1)));
    }

    // TRLC-LINKS: REQ-TC-411
    #[test]
    fn no_fact_no_ranges() {
        // without a fact the loaded word, and what it reaches, has no range
        let r = ranges_of("");
        assert!(!r.is_bool(Value(4)));
        assert!(!r.is_bool(Value(13)));
        assert_eq!(r.get(Value(2)), Some((1, 1)));
        // a fact on other words gives this load none
        let r = ranges_of("range %0 2 1 0 1");
        assert!(!r.is_bool(Value(6)));
        assert!(!r.is_bool(Value(13)));
    }

    // TRLC-LINKS: REQ-TC-411
    #[test]
    fn interval_arithmetic_wraps_to_full() {
        assert_eq!(arith(Opcode::Add, (0, MAX), (0, 1)), (MIN, MAX));
        assert_eq!(arith(Opcode::Sub, (0, 1), (0, 1)), (-1, 1));
        assert_eq!(arith(Opcode::Mul, (-2, 3), (-5, 1)), (-15, 10));
    }

    // TRLC-LINKS: REQ-TC-411
    #[test]
    fn bitwise_logic_of_non_negative_ranges() {
        assert_eq!(bitwise(Opcode::Or, (0, 1), (0, 4)), (0, 7));
        assert_eq!(bitwise(Opcode::And, (0, 1), (0, 4)), (0, 1));
        assert_eq!(bitwise(Opcode::Xor, (-1, 1), (0, 4)), (MIN, MAX));
    }

    // TRLC-LINKS: REQ-TC-411
    #[test]
    fn and_with_a_non_negative_range_is_bounded() {
        assert_eq!(bitwise(Opcode::And, (MIN, MAX), (0, 1023)), (0, 1023));
        assert_eq!(bitwise(Opcode::And, (MIN, MAX), (-1, 3)), (MIN, MAX));
    }
}

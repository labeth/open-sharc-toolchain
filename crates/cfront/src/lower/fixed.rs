// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Operations of a `_Fract` with an operand of another type (ISO/IEC TR 18037). The usual
//! arithmetic conversions do not apply to them (4.1.4): the result is computed from the values
//! of both operands with their full precision and then converted to the fixed-point type. An
//! integer therefore must not be converted to `_Fract` first, where all but 0 and -1 are out of
//! range. A result out of range takes the nearest limit, as 4.1.3 asks for `_Sat` types and
//! allows for the others (their overflow is undefined).

use super::{FnLower, R};
use sir::{Cond, Opcode, Type, Value};

// TRLC-LINKS: REQ-TC-051
/// The type that holds the bits of fract type `t` as an integer.
fn bits_type(t: Type) -> Type {
    if t == Type::Q31 {
        Type::I32
    } else {
        Type::U32
    }
}

// TRLC-LINKS: REQ-TC-051
/// The number of fraction bits of fract type `t`.
fn fraction_bits(t: Type) -> i64 {
    if t == Type::Q31 {
        31
    } else {
        32
    }
}

// TRLC-LINKS: REQ-TC-051
/// The smallest and the largest value of fract type `t`, as bits.
fn limits(t: Type) -> (i64, i64) {
    if t == Type::Q31 {
        (i32::MIN as i64, i32::MAX as i64)
    } else {
        (0, u32::MAX as i64)
    }
}

// TRLC-LINKS: REQ-TC-051
/// The smallest and the largest value of integer type `t` that an `I64` can hold.
fn int_range(t: Type) -> (i64, i64) {
    match t {
        Type::I32 => (i32::MIN as i64, i32::MAX as i64),
        Type::U32 => (0, u32::MAX as i64),
        _ => (i64::MIN, i64::MAX),
    }
}

// TRLC-LINKS: REQ-TC-051
/// An integer type whose negative values are values.
fn signed(t: Type) -> bool {
    matches!(t, Type::I32 | Type::I64)
}

impl FnLower<'_, '_> {
    // TRLC-LINKS: REQ-TC-051
    /// `x c y` for two values of which one at least is a fract and which differ in type:
    /// "the values are compared directly" (4.1.6.2.3).
    pub(super) fn compare_fract(&mut self, c: Cond, (x, y): (Value, Value)) -> Value {
        match (self.b.ty(x), self.b.ty(y)) {
            (Type::Q31, Type::UQ32) => self.compare_signs(c, (x, y)),
            (Type::UQ32, Type::Q31) => self.compare_signs(c.swap(), (y, x)),
            (Type::Q31 | Type::UQ32, _) => self.compare_whole(c, (x, y)),
            _ => self.compare_whole(c.swap(), (y, x)),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Fract `x` against integer `n`: 0 and -1 are values of the fract type; any other `n` is
    /// on the same side of every fract as of 0.
    fn compare_whole(&mut self, c: Cond, (x, n): (Value, Value)) -> Value {
        let (t, tn) = (self.b.ty(x), self.b.ty(n));
        let zero = self.zero(tn);
        let mut inside = self.b.cmp(Cond::Eq, n, zero);
        if t == Type::Q31 && signed(tn) {
            let minus_one = self.b.iconst(tn, -1);
            let other = self.b.cmp(Cond::Eq, n, minus_one);
            inside = self.b.bin(Opcode::Or, inside, other);
        }
        let near = self.b.conv(n, Type::I32);
        let near = self.b.conv(near, t);
        let near = self.b.cmp(c, x, near);
        let far = self.b.cmp(c, zero, n);
        self.b.select(inside, near, far)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Signed fract `s` against unsigned fract `u`: a negative `s` is below every `u`, another
    /// one has an exact unsigned value (one more fraction bit).
    fn compare_signs(&mut self, c: Cond, (s, u): (Value, Value)) -> Value {
        let s = self.b.bitcast(s, Type::I32);
        let zero = self.i32c(0);
        let below = self.b.cmp(Cond::Lt, s, zero);
        let one = self.i32c(1);
        let twice = self.b.bin(Opcode::Shl, s, one);
        let twice = self.b.bitcast(twice, Type::U32);
        let u = self.b.bitcast(u, Type::U32);
        let near = self.b.cmp(c, twice, u);
        let far = self.b.cmp(c, s, zero);
        self.b.select(below, far, near)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Fract `x` op integer `n` (`+`, `-`, `*`, `/`), or `None` for another operator.
    pub(super) fn fract_whole(
        &mut self,
        opc: Opcode,
        (x, n): (Value, Value),
        sat: bool,
    ) -> Option<Value> {
        match opc {
            Opcode::Add | Opcode::Sub => Some(self.add_whole(opc, (x, n), false)),
            Opcode::Mul => Some(self.times_whole((x, n), sat)),
            Opcode::Div => Some(self.divided_by_whole((x, n), sat)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Integer `n` op fract `x` (`+`, `-`, `*`), or `None` for another operator.
    pub(super) fn whole_fract(
        &mut self,
        opc: Opcode,
        (n, x): (Value, Value),
        sat: bool,
    ) -> Option<Value> {
        match opc {
            Opcode::Add => Some(self.add_whole(opc, (x, n), false)),
            Opcode::Sub => Some(self.add_whole(opc, (x, n), true)),
            Opcode::Mul => Some(self.times_whole((x, n), sat)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `x + n`, `x - n` or (`reversed`) `n - x`. From 2 on the size of `n` makes no difference:
    /// the result is out of range on the same side.
    fn add_whole(&mut self, opc: Opcode, (x, n): (Value, Value), reversed: bool) -> Value {
        let t = self.b.ty(x);
        let wide = self.fract_wide(x);
        let n = self.clamped(n, (-2, 2));
        let bits = self.i32c(fraction_bits(t));
        let n = self.b.bin(Opcode::Shl, n, bits);
        let (a, b) = if reversed { (n, wide) } else { (wide, n) };
        let r = self.b.bin(opc, a, b);
        self.fract_of_wide(r, t)
    }

    // TRLC-LINKS: REQ-TC-051
    /// `x * n`.
    fn times_whole(&mut self, (x, n): (Value, Value), sat: bool) -> Value {
        let t = self.b.ty(x);
        if !sat {
            let xi = self.b.bitcast(x, Type::I32);
            let n = self.b.conv(n, Type::I32);
            let r = self.b.bin(Opcode::Mul, xi, n);
            return self.b.bitcast(r, t);
        }
        if t == Type::Q31 && self.b.ty(n) == Type::I32 {
            let xi = self.b.bitcast(x, Type::I32);
            let a = self.zero(Type::Acc);
            let a = self.b.mac([a, xi, n], sir::arith::MulFmt::SSI, false);
            let r = self.acc_sat_get(a, (sir::arith::MulFmt::SSI, Type::I32));
            return self.b.bitcast(r, t);
        }
        // The product of a clamped `n` is out of range where that of `n` is, and fits 64 bits.
        let (lo, hi) = if t == Type::Q31 {
            (-(1 << 31), 1 << 31)
        } else {
            (0, u32::MAX as i64)
        };
        let n = self.clamped(n, (lo, hi));
        let wide = self.fract_wide(x);
        if t == Type::Q31 {
            let r = self.b.bin(Opcode::Mul, wide, n);
            return self.fract_of_wide(r, t);
        }
        let (wide, n) = (
            self.b.bitcast(wide, Type::U64),
            self.b.bitcast(n, Type::U64),
        );
        let r = self.b.bin(Opcode::Mul, wide, n);
        self.fract_of_wide(r, t)
    }

    // TRLC-LINKS: REQ-TC-051
    /// `x / n`, rounded toward zero like a constant expression.
    fn divided_by_whole(&mut self, (x, n): (Value, Value), sat: bool) -> Value {
        let (t, tn) = (self.b.ty(x), self.b.ty(n));
        let bits = self.b.bitcast(x, bits_type(t));
        match (t, tn) {
            (Type::Q31, Type::I32) if !sat => {
                let r = self.b.bin(Opcode::Div, bits, n);
                self.b.bitcast(r, t)
            }
            (Type::UQ32, Type::I32 | Type::U32) => {
                let by = self.b.conv(n, Type::U32);
                let r = self.b.bin(Opcode::Div, bits, by);
                let zero = self.zero(tn);
                let below = self.b.cmp(Cond::Lt, n, zero);
                let none = self.zero(Type::U32);
                let r = self.b.select(below, none, r);
                self.b.bitcast(r, t)
            }
            _ => {
                let wide = self.fract_wide(x);
                let n = self.clamped(n, (-(1 << 33), 1 << 33));
                let r = self.b.bin(Opcode::Div, wide, n);
                self.fract_of_wide(r, t)
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `x << n` of a `_Sat` type: a multiplication by a power of two (4.1.6.2.2).
    pub(super) fn sat_shl(&mut self, (x, n): (Value, Value)) -> Value {
        let t = self.b.ty(x);
        let wide = self.fract_wide(x);
        let r = self.b.bin(Opcode::Shl, wide, n);
        self.fract_of_wide(r, t)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The bits of fract `x` as an `I64`.
    fn fract_wide(&mut self, x: Value) -> Value {
        let bits = self.b.bitcast(x, bits_type(self.b.ty(x)));
        self.b.conv(bits, Type::I64)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The fract of type `t` with bits `r` (64 bits), or the limit nearest to it.
    fn fract_of_wide(&mut self, r: Value, t: Type) -> Value {
        let (lo, hi) = limits(t);
        let (tr, ti) = (self.b.ty(r), bits_type(t));
        let mut bits = self.b.conv(r, ti);
        let max = self.b.iconst(tr, hi);
        let above = self.b.cmp(Cond::Gt, r, max);
        let most = self.b.iconst(ti, hi);
        bits = self.b.select(above, most, bits);
        if signed(tr) {
            let min = self.b.iconst(tr, lo);
            let below = self.b.cmp(Cond::Lt, r, min);
            let least = self.b.iconst(ti, lo);
            bits = self.b.select(below, least, bits);
        }
        self.b.bitcast(bits, t)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Integer `n` limited to `lo..=hi`, as an `I64`.
    pub(super) fn clamped(&mut self, n: Value, (lo, hi): (i64, i64)) -> Value {
        let tn = self.b.ty(n);
        let mut r = self.b.conv(n, Type::I64);
        let (min, max) = int_range(tn);
        if hi < max {
            // A 64-bit value is compared in its own type: as an `I64` an unsigned one could wrap.
            let wide = matches!(tn, Type::I64 | Type::U64);
            let whole = if wide { n } else { r };
            let k = self.b.iconst(self.b.ty(whole), hi);
            let above = self.b.cmp(Cond::Gt, whole, k);
            let most = self.b.iconst(Type::I64, hi);
            r = self.b.select(above, most, r);
        }
        if lo > min && signed(tn) {
            let least = self.b.iconst(Type::I64, lo);
            let below = self.b.cmp(Cond::Lt, r, least);
            r = self.b.select(below, least, r);
        }
        r
    }

    // TRLC-LINKS: REQ-TC-051
    /// `v` as a `_Sat _Accum` (or `_Sat unsigned _Accum`): the nearest limit for a value out of
    /// range (4.1.3).
    pub(super) fn sat_acc(&mut self, v: Value, unsigned: bool) -> R<Value> {
        let a = if self.b.ty(v) == Type::Acc {
            v
        } else {
            self.convert_scalar(v, Type::Acc)?
        };
        let slot = self.slot(3);
        self.b.store(slot, a);
        if matches!(self.b.ty(v), Type::I32 | Type::U32) {
            let wide = self.b.conv(v, Type::I64);
            let (least, most) = (
                self.b.iconst(Type::I64, -65536),
                self.b.iconst(Type::I64, 65535),
            );
            let above = self.b.cmp(Cond::Gt, wide, most);
            self.replace_words(slot, above, [-1, -1, 0x7fff]);
            let below = self.b.cmp(Cond::Lt, wide, least);
            self.replace_words(slot, below, [0, 0, -0x8000]);
        }
        if unsigned {
            let top = self.i32c(2);
            let top = self.b.ptradd(slot, top);
            let top = self.b.load(Type::I32, top);
            let zero = self.i32c(0);
            let negative = self.b.cmp(Cond::Lt, top, zero);
            self.replace_words(slot, negative, [0, 0, 0]);
        }
        Ok(self.b.load(Type::Acc, slot))
    }

    // TRLC-LINKS: REQ-TC-051
    /// Stores `words` over the three words at `slot` if `c`.
    fn replace_words(&mut self, slot: Value, c: Value, words: [i64; 3]) {
        for (k, w) in words.into_iter().enumerate() {
            let at = self.i32c(k as i64);
            let p = self.b.ptradd(slot, at);
            let old = self.b.load(Type::I32, p);
            let new = self.i32c(w);
            let v = self.b.select(c, new, old);
            self.b.store(p, v);
        }
    }
}

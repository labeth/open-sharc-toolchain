// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Floating constants rounded once to their format, as the hardware would round them.
//!
//! A floating literal is read exactly (a small big-integer quotient) into a [`FloatValue`]:
//! its nearest binary64 value and its binary64 value rounded to odd. Rounding the second to
//! nearest at 24 (float) or 32 (the 40-bit format) significant bits gives the correctly
//! rounded result, because binary64 keeps at least two bits more than either (rounding to odd
//! first, then to nearest, is one correct rounding: Boldo and Melquiond, IEEE TC 57(4), 2008).
//! Rounding the nearest binary64 value instead rounds twice, and is wrong whenever that value
//! falls on a tie of the narrower format.
//!
//! Constant arithmetic and conversions in the 40-bit format use `sir::arith` in
//! `FMode::EXT` (MODE1 RND32 clear): the bits the SHARC computes ([`f40_op`],
//! [`f40_of_scaled`]).

use crate::types::{f40_bits_to_f64, f64_to_f40_bits};
use sir::arith::{self, FMode};

/// The value of a floating literal, kept so that it can be rounded once to any format.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FloatValue {
    /// The binary64 value nearest to the literal (ties to even): the value of a 64-bit
    /// `double`.
    pub near: f64,
    /// The literal truncated to binary64 with the last significand bit set when that
    /// truncation is inexact (rounding to odd). Equal to `near` when the literal is a binary64
    /// value, and outside the normal binary64 range (where no narrower format has values).
    pub odd: f64,
}

impl FloatValue {
    // TRLC-LINKS: REQ-TC-1462
    /// A value that binary64 holds exactly.
    pub fn exact(v: f64) -> FloatValue {
        FloatValue { near: v, odd: v }
    }

    // TRLC-LINKS: REQ-TC-1462
    /// The literal rounded once to the 40-bit format (ties to even), as an `f64` (which holds
    /// every 40-bit value): beyond the largest finite value infinity, below the smallest
    /// normal zero.
    pub fn to_f40(self) -> f64 {
        f40_bits_to_f64(f64_to_f40_bits(self.odd))
    }

    // TRLC-LINKS: REQ-TC-1462
    /// The literal rounded once to IEEE single.
    pub fn to_f32(self) -> f32 {
        self.odd as f32
    }
}

/// An unsigned big integer, 32-bit limbs, least significant first, no high zero limbs.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Big(Vec<u32>);

impl Big {
    // TRLC-LINKS: REQ-TC-1462
    fn from_u32(v: u32) -> Big {
        let mut b = Big(vec![v]);
        b.trim();
        b
    }

    // TRLC-LINKS: REQ-TC-1462
    fn trim(&mut self) {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    // TRLC-LINKS: REQ-TC-1462
    fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    // TRLC-LINKS: REQ-TC-1462
    /// `self * m + a`.
    fn mul_add_small(&mut self, m: u32, a: u32) {
        let mut carry = a as u64;
        for w in &mut self.0 {
            let t = *w as u64 * m as u64 + carry;
            *w = t as u32;
            carry = t >> 32;
        }
        if carry != 0 {
            self.0.push(carry as u32);
        }
        self.trim();
    }

    // TRLC-LINKS: REQ-TC-1462
    fn bit_len(&self) -> u64 {
        match self.0.last() {
            None => 0,
            Some(&top) => 32 * (self.0.len() as u64 - 1) + (32 - top.leading_zeros()) as u64,
        }
    }

    // TRLC-LINKS: REQ-TC-1462
    /// `self * 2^n`.
    fn shl(&self, n: u64) -> Big {
        if self.is_zero() {
            return Big(Vec::new());
        }
        let (words, bits) = ((n / 32) as usize, (n % 32) as u32);
        let mut v = vec![0u32; words];
        let mut carry = 0u32;
        for &w in &self.0 {
            if bits == 0 {
                v.push(w);
            } else {
                v.push(w << bits | carry);
                carry = w >> (32 - bits);
            }
        }
        if carry != 0 {
            v.push(carry);
        }
        Big(v)
    }

    // TRLC-LINKS: REQ-TC-1462
    fn cmp(&self, o: &Big) -> std::cmp::Ordering {
        self.0
            .len()
            .cmp(&o.0.len())
            .then_with(|| self.0.iter().rev().cmp(o.0.iter().rev()))
    }

    // TRLC-LINKS: REQ-TC-1462
    /// `self - o`, for `o <= self`.
    fn sub(&mut self, o: &Big) {
        let mut borrow = 0i64;
        for (k, w) in self.0.iter_mut().enumerate() {
            let t = *w as i64 - *o.0.get(k).unwrap_or(&0) as i64 - borrow;
            borrow = (t < 0) as i64;
            *w = t.rem_euclid(1 << 32) as u32;
        }
        self.trim();
    }
}

/// A positive exact value truncated to 64 significant bits: `sig * 2^(exp - 63)` with
/// `sig` in `[2^63, 2^64)`, `sticky` when the truncated part is not zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Truncated {
    sig: u64,
    exp: i64,
    sticky: bool,
}

// TRLC-LINKS: REQ-TC-1462
/// `num / den * 2^scale` (both nonzero) truncated to 64 significant bits.
fn quotient(num: &Big, den: &Big, scale: i64) -> Truncated {
    // num * 2^k / den in [2^63, 2^65).
    let k = 64 - (num.bit_len() as i64 - den.bit_len() as i64);
    let mut a = num.shl(k.max(0) as u64);
    let b = den.shl((-k).max(0) as u64);
    let mut q: u128 = 0;
    for i in (0..=64).rev() {
        let bi = b.shl(i);
        if a.cmp(&bi) != std::cmp::Ordering::Less {
            a.sub(&bi);
            q |= 1u128 << i;
        }
    }
    let mut sticky = !a.is_zero();
    let mut exp = scale - k + 63;
    if q >> 64 != 0 {
        sticky |= q & 1 == 1;
        q >>= 1;
        exp += 1;
    }
    Truncated {
        sig: q as u64,
        exp,
        sticky,
    }
}

// TRLC-LINKS: REQ-TC-1462
/// The binary64 of `t` rounded to odd (truncated, last bit set when inexact) and rounded to
/// nearest even; `None` outside the normal binary64 range.
fn binary64(t: Truncated) -> Option<(f64, f64)> {
    let pack = |m: u64, e: i64| f64::from_bits(((e + 1023) as u64) << 52 | (m & ((1 << 52) - 1)));
    if !(-1022..=1023).contains(&t.exp) {
        return None;
    }
    let m = t.sig >> 11;
    let rest = t.sig & 0x7FF;
    let odd = pack(m | (rest != 0 || t.sticky) as u64, t.exp);
    let half = 0x400;
    let up = rest > half || (rest == half && (t.sticky || m & 1 == 1));
    let (m, e) = match m + up as u64 {
        n if n >> 53 != 0 => (n >> 1, t.exp + 1),
        n => (n, t.exp),
    };
    let near = if e > 1023 { f64::INFINITY } else { pack(m, e) };
    Some((near, odd))
}

// TRLC-LINKS: REQ-TC-1462
/// The digits of `s` in `radix` as a big integer and how many there were; `None` for a
/// character that is not a digit.
fn digits(s: &str, radix: u32) -> Option<(Big, i64)> {
    let mut b = Big(Vec::new());
    for c in s.chars() {
        b.mul_add_small(radix, c.to_digit(radix)?);
    }
    Some((b, s.len() as i64))
}

// TRLC-LINKS: REQ-TC-1462
/// `5^n` as a big integer.
fn pow5(n: u64) -> Big {
    let mut b = Big::from_u32(1);
    for _ in 0..n {
        b.mul_add_small(5, 0);
    }
    b
}

/// Decimal exponents beyond which a literal is zero or infinite in every format (binary64
/// spans about 10^-324 to 10^309; the digits of the literal move it by their count).
const DEC_EXP_LIMIT: i64 = 400;

// TRLC-LINKS: REQ-TC-1462
/// A decimal floating literal without suffix (`1.5e-3`, `.5`, `2.`): `near` from the
/// standard library (correctly rounded), `odd` from the exact quotient.
pub fn parse_decimal(t: &str) -> Option<FloatValue> {
    let near: f64 = t.parse().ok()?;
    let (mant, exp) = match t.find(['e', 'E']) {
        Some(i) => (&t[..i], t[i + 1..].parse::<i64>().ok()?),
        None => (t, 0),
    };
    let (ip, fp) = mant.split_once('.').unwrap_or((mant, ""));
    let (num, nd) = digits(&format!("{ip}{fp}"), 10)?;
    if num.is_zero() || !near.is_normal() {
        return Some(FloatValue::exact(near));
    }
    let e10 = exp.saturating_sub(fp.len() as i64);
    if e10 > DEC_EXP_LIMIT || e10.saturating_add(nd) < -DEC_EXP_LIMIT {
        return Some(FloatValue::exact(near));
    }
    // num * 10^e10 = num * 5^e10 * 2^e10.
    let t = if e10 >= 0 {
        let mut n = num;
        let p = pow5(e10 as u64);
        n = mul_big(&n, &p);
        quotient(&n, &Big::from_u32(1), e10)
    } else {
        quotient(&num, &pow5(e10.unsigned_abs()), e10)
    };
    Some(match binary64(t) {
        Some((_, odd)) => FloatValue { near, odd },
        None => FloatValue::exact(near),
    })
}

// TRLC-LINKS: REQ-TC-1462
/// A hexadecimal floating literal after `0x` (`1.8p3`), exact: `near` and `odd` from the
/// exact value; outside the normal binary64 range the value summed in binary64.
pub fn parse_hex(body: &str) -> Option<FloatValue> {
    let (mant, exp) = body.split_once(['p', 'P'])?;
    let exp: i64 = exp.parse().ok()?;
    let (ip, fp) = mant.split_once('.').unwrap_or((mant, ""));
    if ip.is_empty() && fp.is_empty() {
        return None;
    }
    let (num, _) = digits(&format!("{ip}{fp}"), 16)?;
    let scale = exp.saturating_sub(4 * fp.len() as i64);
    if num.is_zero() {
        return Some(FloatValue::exact(0.0));
    }
    let wide = num.bit_len() as i64 + scale;
    let in_range = (-1100..=1100).contains(&wide);
    match in_range.then(|| binary64(quotient(&num, &Big::from_u32(1), scale))) {
        Some(Some((near, odd))) => Some(FloatValue { near, odd }),
        _ => Some(FloatValue::exact(hex_naive(ip, fp, exp)?)),
    }
}

// TRLC-LINKS: REQ-TC-1462
/// A hexadecimal value summed in binary64 (for values far outside the normal range, where it
/// is zero or infinity in every format but binary64's subnormals).
fn hex_naive(ip: &str, fp: &str, exp: i64) -> Option<f64> {
    let mut v = 0f64;
    for c in ip.chars() {
        v = v * 16.0 + c.to_digit(16)? as f64;
    }
    let mut scale = 1.0 / 16.0;
    for c in fp.chars() {
        v += c.to_digit(16)? as f64 * scale;
        scale /= 16.0;
    }
    Some(v * 2f64.powi(exp.clamp(-5000, 5000) as i32))
}

// TRLC-LINKS: REQ-TC-1462
/// `a * b`.
fn mul_big(a: &Big, b: &Big) -> Big {
    let mut r = vec![0u32; a.0.len() + b.0.len()];
    for (i, &x) in a.0.iter().enumerate() {
        let mut carry = 0u64;
        for (j, &y) in b.0.iter().enumerate() {
            let t = r[i + j] as u64 + x as u64 * y as u64 + carry;
            r[i + j] = t as u32;
            carry = t >> 32;
        }
        r[i + b.0.len()] = carry as u32;
    }
    let mut big = Big(r);
    big.trim();
    big
}

// TRLC-LINKS: REQ-TC-1463
/// The 40-bit result of `op` (`+ - * /`) on two 40-bit values (as `f64`), computed as the
/// SHARC does with MODE1 RND32 clear (`sir::arith`, `FMode::EXT`; division as the run-time
/// routine `__sharc_fdiv40`, correctly rounded); `None` for another operator.
pub fn f40_op(op: char, a: f64, b: f64) -> Option<f64> {
    let (x, y) = (f64_to_f40_bits(a), f64_to_f40_bits(b));
    let m = FMode::EXT;
    let r = match op {
        '+' => arith::fadd(x, y, m),
        '-' => arith::fsub(x, y, m),
        '*' => arith::fmul(x, y, m),
        '/' => arith::fdiv(x, y, m),
        _ => return None,
    };
    Some(f40_bits_to_f64(r))
}

// TRLC-LINKS: REQ-TC-1464
/// The 40-bit value nearest to `v * 2^scale` (an integer, or the bits of a fixed-point value
/// with `scale` its negated fraction bits), ties to even, rounded once
/// (`sir::arith::fround_exact`).
pub fn f40_of_scaled(v: i128, scale: i32) -> f64 {
    let bits = arith::fround_exact(v < 0, v.unsigned_abs(), scale, FMode::EXT);
    f40_bits_to_f64(bits)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A xorshift generator (no dependencies).
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    // TRLC-LINKS: REQ-TC-1462
    #[test]
    fn near_matches_the_standard_library_and_odd_brackets_it() {
        let mut r = Rng(0x9E37_79B9_7F4A_7C15);
        for _ in 0..20_000 {
            let x = r.next();
            let digits = format!("{}", x % 10u64.pow(1 + (x >> 60) as u32 % 18));
            let exp = (x >> 40) as i64 % 90 - 45;
            let t = format!("{}.{}e{exp}", &digits[..1], &digits[1..]);
            let v = parse_decimal(&t).unwrap();
            assert_eq!(v.near, t.parse::<f64>().unwrap(), "{t}");
            // odd is within one binary64 unit of near, and odd's last bit is set unless exact.
            let d = v.odd.to_bits() as i64 - v.near.to_bits() as i64;
            assert!(d.abs() <= 1, "{t}");
            assert!(v.odd == v.near || v.odd.to_bits() & 1 == 1, "{t}");
        }
        let h = parse_hex("1.fffffffep+127").unwrap();
        assert_eq!(h.near, (2.0 - 2f64.powi(-31)) * 2f64.powi(127));
        // 2^-1 + 2^-62 + 2^-72: binary64 rounds the tail away, odd keeps it as the last bit.
        let h = parse_hex("8.00000000000000401p-4").unwrap();
        assert_eq!(h.near, 0.5);
        assert_eq!(h.odd.to_bits(), 0.5f64.to_bits() | 1);
    }

    /// The exact decimal spelling of `n * 2^k` (base 10^9 limbs, least significant first).
    fn dyadic_decimal(n: u128, k: i32) -> String {
        let mut limbs: Vec<u64> = Vec::new();
        let mut v = n;
        while v > 0 {
            limbs.push((v % 1_000_000_000) as u64);
            v /= 1_000_000_000;
        }
        let mul = |limbs: &mut Vec<u64>, m: u64| {
            let mut carry = 0;
            for l in limbs.iter_mut() {
                let t = *l * m + carry;
                *l = t % 1_000_000_000;
                carry = t / 1_000_000_000;
            }
            while carry > 0 {
                limbs.push(carry % 1_000_000_000);
                carry /= 1_000_000_000;
            }
        };
        for _ in 0..k.unsigned_abs() {
            mul(&mut limbs, if k >= 0 { 2 } else { 5 });
        }
        let mut s = format!("{}", limbs.last().unwrap());
        for l in limbs.iter().rev().skip(1) {
            s.push_str(&format!("{l:09}"));
        }
        if k >= 0 {
            return format!("{s}.");
        }
        let point = (-k) as usize;
        if s.len() <= point {
            s = format!("{}{s}", "0".repeat(point + 1 - s.len()));
        }
        let (ip, fp) = s.split_at(s.len() - point);
        format!("{ip}.{fp}")
    }

    // TRLC-LINKS: REQ-TC-1462
    /// Literals on, just above and just below a rounding tie of the 40-bit format (32-bit
    /// significand) and of float (24-bit): each rounds once to the neighbour exact integer
    /// arithmetic picks. Rounding the nearest binary64 instead would pick the even neighbour
    /// for the literals just off a tie whenever binary64 cannot hold them apart from it.
    #[test]
    fn literals_round_once_at_ties() {
        let mut r = Rng(0x2545_F491_4F6C_DD1D);
        let mut fixed = 0;
        for (p, n) in [(32u32, 3000), (24, 2000)] {
            for _ in 0..n {
                let m = (1u128 << (p - 1)) | r.below(1 << (p - 1)) as u128;
                let e = r.below(200) as i32 - 100;
                // The tie between m and m + 1 (units of 2^(e - p + 1)): (2m + 1) 2^(e - p).
                let k = e - p as i32;
                let tie = dyadic_decimal(2 * m + 1, k);
                // The tie plus and minus 2^(k - 90): binary64 cannot tell them from it.
                let above = dyadic_decimal(((2 * m + 1) << 90) + 1, k - 90);
                let below = dyadic_decimal(((2 * m + 1) << 90) - 1, k - 90);
                let ulp = 2f64.powi(e - p as i32 + 1);
                let even = if m & 1 == 0 { m } else { m + 1 };
                for (t, want) in [(&tie, even), (&above, m + 1), (&below, m)] {
                    let v = parse_decimal(t).unwrap();
                    let want = want as f64 * ulp;
                    let got = if p == 32 {
                        v.to_f40()
                    } else {
                        v.to_f32() as f64
                    };
                    assert_eq!(got, want, "p {p}: {t}");
                    let twice = if p == 32 {
                        f40_bits_to_f64(f64_to_f40_bits(v.near))
                    } else {
                        v.near as f32 as f64
                    };
                    fixed += (twice != want) as u32;
                }
            }
        }
        assert!(fixed > 0, "some literals round differently twice");
    }

    /// The reference 40-bit rounding (exact integers, independent of `sir::arith`): the value
    /// `(-1)^neg * (mag + sticky/2) * 2^exp` (sticky: a nonzero part below `mag`'s last
    /// bit), to nearest even at 32 significant bits with an unbounded exponent, then zero
    /// below 2^-126 and infinity from 2^128 on.
    fn round40(neg: bool, mag: u128, exp: i32, sticky: bool) -> f64 {
        let s = if neg { -1.0 } else { 1.0 };
        if mag == 0 {
            return 0.0;
        }
        let len = 128 - mag.leading_zeros() as i32;
        let (mut q, mut e) = if len > 32 {
            let sh = (len - 32) as u32;
            let q = mag >> sh;
            let rem = mag & ((1u128 << sh) - 1);
            let half = 1u128 << (sh - 1);
            let up = rem > half || (rem == half && (sticky || q & 1 == 1));
            (q + up as u128, exp + sh as i32)
        } else {
            (mag << (32 - len), exp - (32 - len))
        };
        if q >> 32 != 0 {
            q >>= 1;
            e += 1;
        }
        match e + 31 {
            t if t > 127 => s * f64::INFINITY,
            t if t < -126 => s * 0.0,
            _ => s * q as f64 * 2f64.powi(e),
        }
    }

    /// A random finite nonzero 40-bit value: sign, 32-bit significand, exponent (most of them
    /// near the range ends when `edge`).
    fn rand40(r: &mut Rng, edge: bool) -> (bool, u128, i32) {
        let m = (1u128 << 31) | r.below(1 << 31) as u128;
        let e = if edge {
            [-126, -125, -100, 100, 126, 127][r.below(6) as usize]
        } else {
            r.below(80) as i32 - 40
        };
        (r.next() & 1 == 1, m, e - 31)
    }

    /// The exact reference of `a op b` for 40-bit operands (sign, significand, exponent).
    fn reference(op: char, a: (bool, u128, i32), b: (bool, u128, i32)) -> f64 {
        let (sa, ma, ea) = a;
        let (sb, mb, eb) = b;
        match op {
            '*' => round40(sa != sb, ma * mb, ea + eb, false),
            '/' => {
                let n = ma << 64;
                round40(sa != sb, n / mb, ea - eb - 64, n % mb != 0)
            }
            _ => {
                let sb = if op == '-' { !sb } else { sb };
                let sgn = |n: bool| if n { -1i128 } else { 1 };
                let (hi, lo) = if ea >= eb {
                    ((sa, ma, ea), (sb, mb, eb))
                } else {
                    ((sb, mb, eb), (sa, ma, ea))
                };
                let gap = hi.2 - lo.2;
                if gap > 70 {
                    // The small operand is far below a quarter of hi's last unit: it only
                    // decides the side, as one unit two places below hi's last bit with the
                    // rest sticky.
                    let v = sgn(hi.0) * ((hi.1 << 2) as i128) + sgn(lo.0);
                    return round40(v < 0, v.unsigned_abs(), hi.2 - 2, true);
                }
                let v = sgn(hi.0) * ((hi.1 << gap) as i128) + sgn(lo.0) * lo.1 as i128;
                round40(v < 0, v.unsigned_abs(), lo.2, false)
            }
        }
    }

    // TRLC-LINKS: REQ-TC-1463
    /// Folded 40-bit `+ - * /` against exact integer arithmetic: random operands, operands
    /// near the ends of the range (underflow to zero, overflow to infinity), and sums that
    /// fall on ties.
    #[test]
    fn folding_matches_exact_arithmetic() {
        let mut r = Rng(0xD1B5_4A32_D192_ED03);
        let val =
            |(s, m, e): (bool, u128, i32)| (if s { -1.0 } else { 1.0 }) * m as f64 * 2f64.powi(e);
        for k in 0..40_000 {
            let edge = k % 4 == 3;
            let a = rand40(&mut r, edge);
            let mut b = rand40(&mut r, edge);
            if k % 8 == 5 {
                // a tie: b's significand is a's shifted by 32 or 33 places, or close to it
                b = (
                    r.next() & 1 == 1,
                    a.1 | (r.below(4) as u128),
                    a.2 - 32 - (k % 2) as i32,
                );
            }
            for op in ['+', '-', '*', '/'] {
                let got = f40_op(op, val(a), val(b)).unwrap();
                let want = reference(op, a, b);
                assert_eq!(got.to_bits(), want.to_bits(), "{:?} {op} {:?}", a, b);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-1464
    /// Integer and fixed-point constants to the 40-bit format, rounded once.
    #[test]
    fn wide_integers_round_once() {
        let mut r = Rng(0x0123_4567_89AB_CDEF);
        for _ in 0..20_000 {
            let v = r.next() as i64 >> r.below(40);
            let scale = -(r.below(70) as i32);
            let want = round40(v < 0, v.unsigned_abs() as u128, scale, false);
            assert_eq!(f40_of_scaled(v as i128, scale), want, "{v} 2^{scale}");
        }
        // 2^53 + 1 (not a binary64 value) to 32 bits: through binary64 it would be 2^53, a
        // tie the other way for 2^53 + 2^21 + 1.
        let v = (1i128 << 53) + (1 << 21) + 1;
        assert_eq!(f40_of_scaled(v, 0), ((1u64 << 53) + (1 << 22)) as f64);
    }
}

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
    /// The literal rounded once to the format of `bits` bits (32, 40 or 64), as an `f64`.
    pub fn rounded(self, bits: u32) -> f64 {
        match bits {
            32 => self.to_f32() as f64,
            40 => self.to_f40(),
            _ => self.near,
        }
    }

    // TRLC-LINKS: REQ-TC-1462
    /// The literal rounded once to float as the hardware rounds (PGR 11-24): to 24 bits with
    /// an unbounded exponent, then zero below 2^-126. IEEE's subnormal rounding would give
    /// 2^-126 for values up to a quarter unit further below it, and encodings the hardware
    /// reads as zero.
    pub fn to_f32(self) -> f32 {
        // 2^64 times the value keeps its 24-bit rounding away from the subnormals.
        if ((self.odd * 2f64.powi(64)) as f32) < 2f32.powi(64 - 126) {
            return 0.0;
        }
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
    if !(-1022..=1023).contains(&t.exp) {
        return None;
    }
    let inexact = t.sig & 0x7FF != 0 || t.sticky;
    let odd = pack64(t.sig >> 11 | inexact as u64, t.exp);
    Some((nearest64(&t), odd))
}

// TRLC-LINKS: REQ-TC-1462
/// The normal binary64 of significand `m` (53 bits, the leading one implicit) times `2^e`.
fn pack64(m: u64, e: i64) -> f64 {
    f64::from_bits(((e + 1023) as u64) << 52 | (m & ((1 << 52) - 1)))
}

// TRLC-LINKS: REQ-TC-1462
/// `t` rounded to the nearest binary64, ties to even (infinity past the largest).
fn nearest64(t: &Truncated) -> f64 {
    let (m, rest) = (t.sig >> 11, t.sig & 0x7FF);
    let tie_up = t.sticky || m & 1 == 1;
    let up = rest > 0x400 || (rest == 0x400 && tie_up);
    let (m, e) = match m + up as u64 {
        n if n >> 53 != 0 => (n >> 1, t.exp + 1),
        n => (n, t.exp),
    };
    if e > 1023 {
        f64::INFINITY
    } else {
        pack64(m, e)
    }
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
    let (num, nd, e10) = decimal_parts(t)?;
    let far = e10 > DEC_EXP_LIMIT || e10.saturating_add(nd) < -DEC_EXP_LIMIT;
    if num.is_zero() || !near.is_normal() || far {
        return Some(FloatValue::exact(near));
    }
    Some(match binary64(decimal_quotient(num, e10)) {
        Some((_, odd)) => FloatValue { near, odd },
        None => FloatValue::exact(near),
    })
}

// TRLC-LINKS: REQ-TC-1462
/// A decimal literal `t` as its digits `num`, their count and the power of ten `e10`:
/// the value is `num * 10^e10`.
fn decimal_parts(t: &str) -> Option<(Big, i64, i64)> {
    let (mant, exp) = match t.find(['e', 'E']) {
        Some(i) => (&t[..i], t[i + 1..].parse::<i64>().ok()?),
        None => (t, 0),
    };
    let (ip, fp) = mant.split_once('.').unwrap_or((mant, ""));
    let (num, nd) = digits(&format!("{ip}{fp}"), 10)?;
    Some((num, nd, exp.saturating_sub(fp.len() as i64)))
}

// TRLC-LINKS: REQ-TC-1462
/// `num * 10^e10` (nonzero) truncated to 64 bits: `num * 5^e10 * 2^e10`.
fn decimal_quotient(num: Big, e10: i64) -> Truncated {
    if e10 >= 0 {
        quotient(&mul_big(&num, &pow5(e10 as u64)), &Big::from_u32(1), e10)
    } else {
        quotient(&num, &pow5(e10.unsigned_abs()), e10)
    }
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
/// (`sir::arith::fround_int`).
pub fn f40_of_scaled(v: i128, scale: i32) -> f64 {
    f40_bits_to_f64(arith::fround_int(v, scale, FMode::EXT))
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

    /// A value rounded to `p` significant bits (24: float, 32: the 40-bit format) once, and
    /// through the nearest binary64.
    fn to_precision(v: FloatValue, p: u32) -> (f64, f64) {
        if p == 32 {
            (v.to_f40(), f40_bits_to_f64(f64_to_f40_bits(v.near)))
        } else {
            (v.to_f32() as f64, v.near as f32 as f64)
        }
    }

    /// Checks the literals on, just above and just below the tie between the `p`-bit
    /// significands `m` and `m + 1` (of exponent `e`); returns how many of them rounding
    /// through binary64 gets wrong.
    fn check_tie(p: u32, m: u128, e: i32) -> u32 {
        // The tie (2m + 1) 2^(e - p), and it plus and minus 2^(k - 90), which binary64
        // cannot tell from it.
        let k = e - p as i32;
        let tie = dyadic_decimal(2 * m + 1, k);
        let above = dyadic_decimal(((2 * m + 1) << 90) + 1, k - 90);
        let below = dyadic_decimal(((2 * m + 1) << 90) - 1, k - 90);
        let ulp = 2f64.powi(k + 1);
        let even = m + (m & 1);
        let mut wrong = 0;
        for (t, want) in [(&tie, even), (&above, m + 1), (&below, m)] {
            let (once, twice) = to_precision(parse_decimal(t).unwrap(), p);
            let want = want as f64 * ulp;
            assert_eq!(once, want, "p {p}: {t}");
            wrong += (twice != want) as u32;
        }
        wrong
    }

    // TRLC-LINKS: REQ-TC-1462
    /// Literals on, just above and just below a rounding tie of the 40-bit format (32-bit
    /// significand) and of float (24-bit): each rounds once to the neighbour exact integer
    /// arithmetic picks. Rounding the nearest binary64 instead would pick the even neighbour
    /// for the literals just off a tie whenever binary64 cannot hold them apart from it.
    #[test]
    fn literals_round_once_at_ties() {
        let mut r = Rng(0x2545_F491_4F6C_DD1D);
        let mut wrong = 0;
        for (p, n) in [(32u32, 3000), (24, 2000)] {
            for _ in 0..n {
                let m = (1u128 << (p - 1)) | r.below(1 << (p - 1)) as u128;
                wrong += check_tie(p, m, r.below(200) as i32 - 100);
            }
        }
        assert!(wrong > 0, "some literals round differently twice");
    }

    // TRLC-LINKS: REQ-TC-1462
    /// Below the smallest normal, float and the 40-bit format round with an unbounded
    /// exponent and then flush: a literal is 2^-126 from the tie 2^-126 - 2^-(127 + p) on (a
    /// tie goes to the even 2^-126), and zero below it, never a subnormal encoding.
    #[test]
    fn literals_below_the_smallest_normal_flush() {
        let min = f32::MIN_POSITIVE as f64;
        for p in [24u32, 32] {
            // 2^-126 - 2^-(127 + p) = (2^(p + 1) - 1) 2^-(127 + p)
            let (n, k) = ((1u128 << (p + 1)) - 1, -(127 + p as i32));
            let at = dyadic_decimal(n, k);
            let above = dyadic_decimal((n << 60) + 1, k - 60);
            let below = dyadic_decimal((n << 60) - 1, k - 60);
            for (t, want) in [(&at, min), (&above, min), (&below, 0.0)] {
                assert_eq!(
                    to_precision(parse_decimal(t).unwrap(), p).0,
                    want,
                    "p {p}: {t}"
                );
            }
        }
        for (t, want) in [
            ("1.17549435e-38", f32::MIN_POSITIVE), // the usual FLT_MIN
            ("1.1754943e-38", 0.0),                // 2^-126 under IEEE's subnormal rounding
            ("1.17549428e-38", 0.0),
            ("1.17549421e-38", 0.0), // the largest IEEE subnormal
            ("1e-40", 0.0),
            ("1e-320", 0.0),
            ("0.0", 0.0),
            ("3.40282347e38", f32::MAX),
            ("3.5e38", f32::INFINITY),
            ("1e400", f32::INFINITY),
        ] {
            let f = parse_decimal(t).unwrap().to_f32();
            assert_eq!(f.to_bits(), want.to_bits(), "{t}");
        }
        assert_eq!(parse_hex("1p-149").unwrap().to_f32().to_bits(), 0);
        assert_eq!(parse_hex("1p-126").unwrap().to_f32(), f32::MIN_POSITIVE);
    }

    /// An exact value `(-1)^neg * (mag + sticky/2) * 2^exp` (sticky: a nonzero part below
    /// `mag`'s last bit).
    #[derive(Clone, Copy)]
    struct Exact {
        neg: bool,
        mag: u128,
        exp: i32,
        sticky: bool,
    }

    /// `mag` rounded to nearest even at 32 significant bits (unbounded exponent): the
    /// significand in [2^31, 2^32) and its exponent.
    fn round32(x: Exact) -> (u128, i32) {
        let len = 128 - x.mag.leading_zeros() as i32;
        if len <= 32 {
            return (x.mag << (32 - len), x.exp - (32 - len));
        }
        let sh = (len - 32) as u32;
        let (q, rem, half) = (x.mag >> sh, x.mag & ((1u128 << sh) - 1), 1u128 << (sh - 1));
        let tie_up = x.sticky || q & 1 == 1;
        let up = rem > half || (rem == half && tie_up);
        match q + up as u128 {
            q if q >> 32 != 0 => (q >> 1, x.exp + sh as i32 + 1),
            q => (q, x.exp + sh as i32),
        }
    }

    /// The reference 40-bit rounding (exact integers, independent of `sir::arith`): to
    /// nearest even at 32 significant bits, then zero below 2^-126 and infinity from 2^128 on.
    fn round40(x: Exact) -> f64 {
        let s = if x.neg { -1.0 } else { 1.0 };
        if x.mag == 0 {
            return 0.0;
        }
        let (q, e) = round32(x);
        match e + 31 {
            t if t > 127 => s * f64::INFINITY,
            t if t < -126 => s * 0.0,
            _ => s * q as f64 * 2f64.powi(e),
        }
    }

    /// An operand: sign, 32-bit significand, exponent of its last bit.
    #[derive(Clone, Copy, Debug)]
    struct Op40 {
        neg: bool,
        m: u128,
        e: i32,
    }

    impl Op40 {
        fn value(self) -> f64 {
            (if self.neg { -1.0 } else { 1.0 }) * self.m as f64 * 2f64.powi(self.e)
        }
        fn signed(self) -> i128 {
            if self.neg {
                -(self.m as i128)
            } else {
                self.m as i128
            }
        }
    }

    /// The exact value `v * 2^exp` with a sticky part below `v`'s last bit.
    fn exact_of(v: i128, exp: i32, sticky: bool) -> Exact {
        Exact {
            neg: v < 0,
            mag: v.unsigned_abs(),
            exp,
            sticky,
        }
    }

    /// A random finite nonzero 40-bit value (exponents near the range ends when `edge`).
    fn rand40(r: &mut Rng, edge: bool) -> Op40 {
        let m = (1u128 << 31) | r.below(1 << 31) as u128;
        let e = if edge {
            [-126, -125, -100, 100, 126, 127][r.below(6) as usize]
        } else {
            r.below(80) as i32 - 40
        };
        Op40 {
            neg: r.next() & 1 == 1,
            m,
            e: e - 31,
        }
    }

    /// The exact sum `a + b`, rounded by the reference.
    fn reference_sum(a: Op40, b: Op40) -> f64 {
        let (hi, lo) = if a.e >= b.e { (a, b) } else { (b, a) };
        let gap = hi.e - lo.e;
        if gap > 70 {
            // The small operand is far below a quarter of hi's last unit: it only decides
            // the side, as one unit two places below hi's last bit with the rest sticky.
            let v = (hi.signed() << 2) + lo.signed().signum();
            return round40(exact_of(v, hi.e - 2, true));
        }
        round40(exact_of((hi.signed() << gap) + lo.signed(), lo.e, false))
    }

    /// The exact reference of `a op b`.
    fn reference(op: char, a: Op40, b: Op40) -> f64 {
        let neg = a.neg != b.neg;
        match op {
            '*' => round40(Exact {
                neg,
                mag: a.m * b.m,
                exp: a.e + b.e,
                sticky: false,
            }),
            '/' => {
                let n = a.m << 64;
                round40(Exact {
                    neg,
                    mag: n / b.m,
                    exp: a.e - b.e - 64,
                    sticky: !n.is_multiple_of(b.m),
                })
            }
            '-' => reference_sum(a, Op40 { neg: !b.neg, ..b }),
            _ => reference_sum(a, b),
        }
    }

    /// The operands of case `k`: random, near the range ends, or (every eighth) a tie: b's
    /// significand is a's shifted by 32 or 33 places, or close to it.
    fn operands(r: &mut Rng, k: u32) -> (Op40, Op40) {
        let edge = k % 4 == 3;
        let a = rand40(r, edge);
        let b = if k % 8 == 5 {
            Op40 {
                neg: r.next() & 1 == 1,
                m: a.m | r.below(4) as u128,
                e: a.e - 32 - (k % 2) as i32,
            }
        } else {
            rand40(r, edge)
        };
        (a, b)
    }

    // TRLC-LINKS: REQ-TC-1463
    /// Folded 40-bit `+ - * /` against exact integer arithmetic: random operands, operands
    /// near the ends of the range (underflow to zero, overflow to infinity), and sums that
    /// fall on ties.
    #[test]
    fn folding_matches_exact_arithmetic() {
        let mut r = Rng(0xD1B5_4A32_D192_ED03);
        for k in 0..40_000 {
            let (a, b) = operands(&mut r, k);
            for op in ['+', '-', '*', '/'] {
                let got = f40_op(op, a.value(), b.value()).unwrap();
                let want = reference(op, a, b);
                assert_eq!(got.to_bits(), want.to_bits(), "{a:?} {op} {b:?}");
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
            let want = round40(exact_of(v as i128, scale, false));
            assert_eq!(f40_of_scaled(v as i128, scale), want, "{v} 2^{scale}");
        }
        // 2^53 + 2^21 + 1 (not a binary64 value) to 32 bits: up to 2^53 + 2^22; through
        // binary64 (2^53 + 2^21, a tie) it would be 2^53.
        let v = (1i128 << 53) + (1 << 21) + 1;
        assert_eq!(f40_of_scaled(v, 0), ((1u64 << 53) + (1 << 22)) as f64);
    }
}

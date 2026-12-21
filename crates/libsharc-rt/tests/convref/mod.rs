// ENGMODEL-OWNER-UNIT: FU-TC-RT
//! An exact reference for decimal conversion of the float (p = 24) and 40-bit (p = 32)
//! formats, written apart from the C it checks (docs/stdio.md): values as exact decimal digit
//! strings from big integers, rounding on the digit string, and reading by comparing the exact
//! value with the midpoints next to a candidate (no division). Formats: no subnormals (an
//! encoding with exponent field 0 is zero), unbounded-exponent rounding to nearest even, then
//! exponents above 127 infinite and below -126 zero.
#![allow(dead_code)]

use std::cmp::Ordering;

/// An unsigned big integer, 32-bit limbs, least significant first, no high zero limbs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Big(Vec<u32>);

impl Big {
    pub fn from_u64(v: u64) -> Big {
        let mut b = Big(vec![v as u32, (v >> 32) as u32]);
        b.trim();
        b
    }

    fn trim(&mut self) {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// self = self * m + a
    pub fn mul_add(&mut self, m: u32, a: u32) {
        let mut carry = a as u64;
        for w in &mut self.0 {
            let t = *w as u64 * m as u64 + carry;
            *w = t as u32;
            carry = t >> 32;
        }
        if carry != 0 {
            self.0.push(carry as u32);
        }
    }

    pub fn shl(&self, n: u32) -> Big {
        let (q, r) = ((n / 32) as usize, n % 32);
        let mut v = vec![0u32; q];
        let mut carry = 0u32;
        for &w in &self.0 {
            if r == 0 {
                v.push(w);
            } else {
                v.push((w << r) | carry);
                carry = w >> (32 - r);
            }
        }
        if carry != 0 {
            v.push(carry);
        }
        let mut b = Big(v);
        b.trim();
        b
    }

    pub fn pow10(mut self, mut k: u32) -> Big {
        while k >= 9 {
            self.mul_add(1_000_000_000, 0);
            k -= 9;
        }
        self.mul_add(10u32.pow(k), 0);
        self
    }

    pub fn bits(&self) -> u32 {
        match self.0.last() {
            None => 0,
            Some(&t) => 32 * (self.0.len() as u32 - 1) + 32 - t.leading_zeros(),
        }
    }

    /// Divides by d, returning the remainder.
    fn divmod(&mut self, d: u32) -> u32 {
        let mut r = 0u64;
        for w in self.0.iter_mut().rev() {
            let t = (r << 32) | *w as u64;
            *w = (t / d as u64) as u32;
            r = t % d as u64;
        }
        self.trim();
        r as u32
    }

    /// The decimal digits (at least one).
    pub fn decimal(&self) -> Vec<u8> {
        let mut b = self.clone();
        let mut out = Vec::new();
        while !b.is_zero() {
            let mut r = b.divmod(1_000_000_000);
            for _ in 0..9 {
                out.push((r % 10) as u8);
                r /= 10;
            }
        }
        while out.len() > 1 && *out.last().unwrap() == 0 {
            out.pop();
        }
        if out.is_empty() {
            out.push(0);
        }
        out.reverse();
        out
    }

    /// The low 64 bits.
    pub fn low64(&self) -> u64 {
        self.0.first().copied().unwrap_or(0) as u64
            | (self.0.get(1).copied().unwrap_or(0) as u64) << 32
    }

    /// Bit k.
    pub fn bit(&self, k: u32) -> bool {
        self.0
            .get((k / 32) as usize)
            .is_some_and(|w| (w >> (k % 32)) & 1 == 1)
    }

    /// Whether any of bits 0..k is set.
    pub fn any_below(&self, k: u32) -> bool {
        (0..k).any(|i| self.bit(i))
    }

    /// self >> k
    pub fn shr(&self, k: u32) -> Big {
        let mut out = Big(Vec::new());
        let top = self.bits();
        let mut i = top;
        while i > k {
            i -= 1;
            out = out.shl(1);
            if self.bit(i) {
                out.mul_add(1, 1);
            }
        }
        out
    }
}

impl PartialOrd for Big {
    fn partial_cmp(&self, o: &Big) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Big {
    fn cmp(&self, o: &Big) -> Ordering {
        self.0
            .len()
            .cmp(&o.0.len())
            .then_with(|| self.0.iter().rev().cmp(o.0.iter().rev()))
    }
}

/// A value of one of the formats.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fp {
    Zero(bool),
    Inf(bool),
    Nan,
    /// (-1)^neg * m * 2^e, m with its top bit at p - 1.
    Num {
        neg: bool,
        m: u64,
        e: i32,
    },
}

/// The value of an encoding: float bits (p = 24) or the 40-bit register pattern (p = 32).
pub fn from_bits(p: u32, bits: u64) -> Fp {
    let fb = p - 1;
    let neg = (bits >> (fb + 8)) & 1 == 1;
    let ex = ((bits >> fb) & 0xff) as i32;
    let frac = bits & ((1u64 << fb) - 1);
    match ex {
        0 => Fp::Zero(neg),
        255 if frac == 0 => Fp::Inf(neg),
        255 => Fp::Nan,
        _ => Fp::Num {
            neg,
            m: frac | 1u64 << fb,
            e: ex - 127 - fb as i32,
        },
    }
}

/// The encoding of a value (NaN all ones).
pub fn to_bits(p: u32, v: Fp) -> u64 {
    let fb = p - 1;
    let s = |n: bool| (n as u64) << (fb + 8);
    match v {
        Fp::Zero(n) => s(n),
        Fp::Inf(n) => s(n) | 0xff << fb,
        Fp::Nan => (1u64 << (p + 8)) - 1,
        Fp::Num { neg, m, e } => {
            s(neg) | ((e + fb as i32 + 127) as u64) << fb | (m & ((1u64 << fb) - 1))
        }
    }
}

/// Rounds the exact magnitude `v * 2^e` to p bits.
fn round_big(p: u32, neg: bool, (v, e): (&Big, i64)) -> Fp {
    let len = v.bits();
    if len == 0 {
        return Fp::Zero(neg);
    }
    let (m, ex) = if len <= p {
        (v.low64() << (p - len), e - (p - len) as i64)
    } else {
        let sh = len - p;
        let q = v.shr(sh).low64();
        let up = v.bit(sh - 1) && (v.any_below(sh - 1) || q & 1 == 1);
        (q + up as u64, e + sh as i64)
    };
    if m >> p != 0 {
        pack(p, neg, (m >> 1, ex + 1))
    } else {
        pack(p, neg, (m, ex))
    }
}

/// The value `(-1)^neg * m * 2^e` (m of p bits) with the range ends of the format.
fn pack(p: u32, neg: bool, (m, e): (u64, i64)) -> Fp {
    let top = e + p as i64 - 1;
    if top > 127 {
        Fp::Inf(neg)
    } else if top < -126 {
        Fp::Zero(neg)
    } else {
        Fp::Num {
            neg,
            m,
            e: e as i32,
        }
    }
}

/// An exact decimal: digits (most significant first) times 10^last.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dec {
    pub digits: Vec<u8>,
    pub last: i32,
}

impl Dec {
    /// The exact decimal of m * 2^e.
    pub fn of(m: u64, e: i32) -> Dec {
        let mut d = if e >= 0 {
            Dec {
                digits: Big::from_u64(m).shl(e as u32).decimal(),
                last: 0,
            }
        } else {
            let mut b = Big::from_u64(m);
            let mut k = -e;
            while k >= 13 {
                b.mul_add(1_220_703_125, 0); // 5^13
                k -= 13;
            }
            b.mul_add(5u32.pow(k as u32), 0);
            Dec {
                digits: b.decimal(),
                last: e,
            }
        };
        d.norm();
        d
    }

    fn norm(&mut self) {
        let lead = self.digits.iter().position(|&x| x != 0);
        match lead {
            None => {
                self.digits = vec![0];
                self.last = 0;
            }
            Some(k) => {
                self.digits.drain(..k);
                while self.digits.len() > 1 && *self.digits.last().unwrap() == 0 {
                    self.digits.pop();
                    self.last += 1;
                }
            }
        }
    }

    pub fn is_zero(&self) -> bool {
        self.digits == [0]
    }

    /// The position of the leading digit.
    pub fn lead(&self) -> i32 {
        self.last + self.digits.len() as i32 - 1
    }

    /// The digit at position k.
    pub fn digit(&self, k: i32) -> u8 {
        let i = self.lead() - k;
        if i < 0 || i >= self.digits.len() as i32 {
            0
        } else {
            self.digits[i as usize]
        }
    }

    /// Rounded to keep positions >= k: 0 nearest even, 1 toward zero, 2 away from zero.
    pub fn round(&self, k: i32, mode: u8) -> Dec {
        if self.is_zero() || k <= self.last {
            return self.clone();
        }
        let top = self.lead().max(k);
        let mut digits: Vec<u8> = (k..=top).rev().map(|q| self.digit(q)).collect();
        if self.rounds_up(k, mode) {
            increment(&mut digits);
        }
        let mut d = Dec { digits, last: k };
        d.norm();
        d
    }

    /// Whether dropping the digits below position k (some are not zero) rounds away from zero.
    fn rounds_up(&self, k: i32, mode: u8) -> bool {
        let first = self.digit(k - 1);
        let rest = (self.last..k - 1).any(|q| self.digit(q) != 0);
        let odd = self.digit(k) & 1 == 1;
        match mode {
            1 => false,
            2 => first != 0 || rest,
            _ if first == 5 => rest || odd,
            _ => first > 5,
        }
    }

    /// Digits of positions hi down to lo as text.
    pub fn text(&self, hi: i32, lo: i32) -> String {
        (lo..=hi)
            .rev()
            .map(|k| (b'0' + self.digit(k)) as char)
            .collect()
    }
}

/// Adds one to the last of the decimal digits.
fn increment(digits: &mut Vec<u8>) {
    for d in digits.iter_mut().rev() {
        if *d < 9 {
            *d += 1;
            return;
        }
        *d = 0;
    }
    digits.insert(0, 1);
}

/// `%.<prec>e`
pub fn fmt_e(v: Fp, prec: i32) -> String {
    let (neg, d) = match special(v) {
        Err(s) => return s,
        Ok(x) => x,
    };
    let (d, lead) = if d.is_zero() {
        (d, 0)
    } else {
        let r = d.round(d.lead() - prec, 0);
        let l = r.lead();
        (r, l)
    };
    let mut s = String::from(if neg { "-" } else { "" });
    s += &d.text(lead, lead);
    if prec > 0 {
        s.push('.');
        s += &d.text(lead - 1, lead - prec);
    }
    s + &format!("e{}{:02}", if lead < 0 { '-' } else { '+' }, lead.abs())
}

/// `%.<prec>f`
pub fn fmt_f(v: Fp, prec: i32) -> String {
    let (neg, d) = match special(v) {
        Err(s) => return s,
        Ok(x) => x,
    };
    let r = d.round(-prec, 0);
    let mut s = String::from(if neg { "-" } else { "" });
    s += &r.text(r.lead().max(0), 0);
    if prec > 0 {
        s.push('.');
        s += &r.text(-1, -prec);
    }
    s
}

/// `%.<prec>g` (no flags)
pub fn fmt_g(v: Fp, prec: i32) -> String {
    let (_, d) = match special(v) {
        Err(s) => return s,
        Ok(x) => x,
    };
    let p = if prec == 0 { 1 } else { prec };
    let x = if d.is_zero() {
        0
    } else {
        d.round(d.lead() - (p - 1), 0).lead()
    };
    let s = if x < p && x >= -4 {
        fmt_f(v, p - 1 - x)
    } else {
        fmt_e(v, p - 1)
    };
    strip_zeros(&s)
}

/// Trailing zeros of the fraction (and a bare point) removed, before any exponent.
fn strip_zeros(s: &str) -> String {
    let (m, e) = match s.find('e') {
        Some(i) => (&s[..i], &s[i..]),
        None => (s, ""),
    };
    let m = if m.contains('.') {
        m.trim_end_matches('0').trim_end_matches('.')
    } else {
        m
    };
    format!("{m}{e}")
}

/// The significand of `%a`: a leading digit and nd hexadecimal fraction digits.
struct HexSig {
    lead: u32,
    frac: u64,
    nd: u32,
}

impl HexSig {
    /// The significand m of p bits, its fraction left-aligned in 6 or 8 digits.
    fn of(m: u64, p: u32) -> HexSig {
        let nd = if p == 24 { 6 } else { 8 };
        HexSig {
            lead: (m >> (p - 1)) as u32,
            frac: (m & ((1u64 << (p - 1)) - 1)) << (4 * nd - (p - 1)),
            nd,
        }
    }

    /// The number of fraction digits up to the last nonzero one.
    fn len(&self) -> u32 {
        let zeros = (0..self.nd).take_while(|k| self.frac >> (4 * k) & 15 == 0);
        self.nd - zeros.count() as u32
    }

    /// Rounded to nearest even at `digits` (< nd) fraction digits. A carry into the leading
    /// digit makes it 2 (as glibc prints it).
    fn round(&mut self, digits: u32) {
        let sh = 4 * (self.nd - digits);
        let all = (self.lead as u64) << (4 * self.nd) | self.frac;
        let (kept, rem, half) = (all >> sh, all & ((1u64 << sh) - 1), 1u64 << (sh - 1));
        let up = rem > half || (rem == half && kept & 1 == 1);
        let all = (kept + up as u64) << sh;
        self.lead = (all >> (4 * self.nd)) as u32;
        self.frac = all & ((1u64 << (4 * self.nd)) - 1);
    }

    /// Fraction digit i (0 the first; zeros past the last).
    fn digit(&self, i: u32) -> char {
        let d = match i < self.nd {
            true => (self.frac >> (4 * (self.nd - 1 - i))) & 15,
            false => 0,
        };
        char::from_digit(d as u32, 16).unwrap()
    }
}

/// `%a` (prec < 0: exact)
pub fn fmt_a(v: Fp, p: u32, prec: i32) -> String {
    let (neg, m, ex) = match v {
        Fp::Num { neg, m, e } => (neg, m, e + p as i32 - 1),
        Fp::Zero(n) => (n, 0, 0),
        _ => return special(v).unwrap_err(),
    };
    let mut h = HexSig::of(m, p);
    let digits = if prec < 0 { h.len() } else { prec as u32 };
    if digits < h.nd {
        h.round(digits);
    }
    let point = if digits > 0 { "." } else { "" };
    let frac: String = (0..digits).map(|i| h.digit(i)).collect();
    format!("{}0x{}{point}{frac}p{ex:+}", sign(neg), h.lead)
}

/// The sign of a negative value.
fn sign(neg: bool) -> &'static str {
    if neg {
        "-"
    } else {
        ""
    }
}

fn special(v: Fp) -> Result<(bool, Dec), String> {
    match v {
        Fp::Inf(n) => Err(if n { "-inf".into() } else { "inf".into() }),
        Fp::Nan => Err("nan".into()),
        Fp::Zero(n) => Ok((
            n,
            Dec {
                digits: vec![0],
                last: 0,
            },
        )),
        Fp::Num { neg, m, e } => Ok((neg, Dec::of(m, e))),
    }
}

/// What a string reads as, before rounding.
enum Parsed {
    Inf(bool),
    Nan,
    /// sign, D, decimal exponent
    Dec(bool, Big, i64),
    /// sign, D, binary exponent
    Hex(bool, Big, i64),
}

/// The longest C subject sequence at the start of s and its length (None: no conversion).
fn scan(s: &str) -> Option<(Parsed, usize)> {
    let b = s.as_bytes();
    let space = |c: &&u8| matches!(c, b' ' | b'\t'..=b'\r');
    let i = b.iter().take_while(space).count();
    let (neg, i) = scan_sign(b, i);
    scan_word(b, i, neg)
        .or_else(|| scan_hex(b, i, neg))
        .or_else(|| {
            let m = Mantissa::scan(b, i, 10)?;
            let (j, x) = exponent(b, m.end, b'e');
            Some((Parsed::Dec(neg, m.v, x - m.frac), j))
        })
}

/// An optional sign at i: whether it is a minus, and the index past it.
fn scan_sign(b: &[u8], i: usize) -> (bool, usize) {
    match b.get(i) {
        Some(b'-') => (true, i + 1),
        Some(b'+') => (false, i + 1),
        _ => (false, i),
    }
}

/// INF, INFINITY, NAN or NAN(chars) at i.
fn scan_word(b: &[u8], i: usize, neg: bool) -> Option<(Parsed, usize)> {
    let at = |w: &str| {
        b.get(i..i + w.len())
            .is_some_and(|t| t.eq_ignore_ascii_case(w.as_bytes()))
    };
    if at("infinity") {
        return Some((Parsed::Inf(neg), i + 8));
    }
    if at("inf") {
        return Some((Parsed::Inf(neg), i + 3));
    }
    at("nan").then(|| (Parsed::Nan, i + 3 + nan_chars(&b[i + 3..])))
}

/// The length of `(chars)` at the start of b, 0 when there is none.
fn nan_chars(b: &[u8]) -> usize {
    if b.first() != Some(&b'(') {
        return 0;
    }
    let word = |c: &&u8| c.is_ascii_alphanumeric() || **c == b'_';
    let n = b[1..].iter().take_while(word).count();
    match b.get(1 + n) {
        Some(b')') => n + 2,
        _ => 0,
    }
}

/// A hexadecimal number with at least one digit after 0x at i.
fn scan_hex(b: &[u8], i: usize, neg: bool) -> Option<(Parsed, usize)> {
    if !b.get(i..i + 2)?.eq_ignore_ascii_case(b"0x") {
        return None;
    }
    let m = Mantissa::scan(b, i + 2, 16)?;
    let (j, x) = exponent(b, m.end, b'p');
    Some((Parsed::Hex(neg, m.v, x - 4 * m.frac), j))
}

/// Digits with an optional point: their integer, how many follow the point, the index past them.
struct Mantissa {
    v: Big,
    frac: i64,
    end: usize,
}

impl Mantissa {
    /// The digits in `radix` at i (None when there are none).
    fn scan(b: &[u8], i: usize, radix: u32) -> Option<Mantissa> {
        let digit = |c: &u8| (*c as char).to_digit(radix);
        let run = |i: usize| b[i..].iter().map_while(digit).collect::<Vec<u32>>();
        let mut all = run(i);
        let mut end = i + all.len();
        let mut frac = 0;
        if b.get(end) == Some(&b'.') {
            let f = run(end + 1);
            frac = f.len();
            end += 1 + frac;
            all.extend(f);
        }
        let mut v = Big(Vec::new());
        for &d in &all {
            v.mul_add(radix, d);
        }
        (!all.is_empty()).then_some(Mantissa {
            v,
            frac: frac as i64,
            end,
        })
    }
}

/// An exponent part with `letter` at j: the index past it and its value (j and 0 for none).
fn exponent(b: &[u8], j: usize, letter: u8) -> (usize, i64) {
    if b.get(j).map(|c| c.to_ascii_lowercase()) != Some(letter) {
        return (j, 0);
    }
    let (neg, k) = scan_sign(b, j + 1);
    let digits = b[k..].iter().take_while(|c| c.is_ascii_digit());
    let n = digits.clone().count();
    if n == 0 {
        return (j, 0);
    }
    let x = digits.fold(0i64, |x, c| (x * 10 + (c - b'0') as i64).min(1 << 40));
    (k + n, if neg { -x } else { x })
}

/// The exact value D * 10^e of a decimal string, with 10^|e|.
struct Exact10<'a> {
    d: &'a Big,
    e: i64,
    p10: Big,
}

impl Exact10<'_> {
    /// Compares the value with M * 2^e2.
    fn cmp(&self, m: u64, e2: i64) -> Ordering {
        // bring both to integers
        let mut l = self.d.clone();
        let mut r = Big::from_u64(m);
        if self.e >= 0 {
            l = mul(&l, &self.p10);
        } else {
            r = mul(&r, &self.p10);
        }
        if e2 >= 0 {
            r = r.shl(e2 as u32);
        } else {
            l = l.shl((-e2) as u32);
        }
        l.cmp(&r)
    }
}

/// A candidate q * 2^e, q of p bits.
struct Cand {
    p: u32,
    q: u64,
    e: i64,
}

impl Cand {
    /// The candidate nearest to the binary64 value f (only a starting point).
    fn near(p: u32, f: f64) -> Cand {
        let ex = f.log2().floor() as i64 - (p as i64 - 1);
        let q = (f / 2f64.powi(ex as i32)).round() as u64;
        let (lo, hi) = (1u64 << (p - 1), 1u64 << p);
        if q >= hi {
            Cand {
                p,
                q: q >> 1,
                e: ex + 1,
            }
        } else {
            Cand {
                p,
                q: q.max(lo),
                e: ex,
            }
        }
    }

    /// One step toward x: up when x is past the midpoint with the next candidate (a tie goes
    /// to the even one), down likewise; false when this candidate is the nearest.
    fn step(&mut self, x: &Exact10) -> bool {
        let lo = 1u64 << (self.p - 1);
        let odd = self.q & 1 == 1;
        let past = |o: Ordering, side: Ordering| o == side || (o == Ordering::Equal && odd);
        // the midpoints with the neighbours, as (odd integer, exponent)
        let above = (2 * self.q + 1, self.e - 1);
        let below = if self.q == lo {
            (4 * self.q - 1, self.e - 2)
        } else {
            (2 * self.q - 1, self.e - 1)
        };
        if past(x.cmp(above.0, above.1), Ordering::Greater) {
            self.up();
            true
        } else if past(x.cmp(below.0, below.1), Ordering::Less) {
            self.down();
            true
        } else {
            false
        }
    }

    fn up(&mut self) {
        self.q += 1;
        if self.q >> self.p != 0 {
            self.q >>= 1;
            self.e += 1;
        }
    }

    fn down(&mut self) {
        if self.q == 1u64 << (self.p - 1) {
            self.q = (1u64 << self.p) - 1;
            self.e -= 1;
        } else {
            self.q -= 1;
        }
    }
}

/// Reads s correctly rounded to p bits: the value and the characters read.
pub fn parse(s: &str, p: u32) -> (Fp, usize) {
    let Some((v, used)) = scan(s) else {
        return (Fp::Zero(false), 0);
    };
    let r = match v {
        Parsed::Inf(n) => Fp::Inf(n),
        Parsed::Nan => Fp::Nan,
        Parsed::Hex(n, d, _) | Parsed::Dec(n, d, _) if d.is_zero() => Fp::Zero(n),
        Parsed::Hex(n, d, e) => match e + d.bits() as i64 {
            201.. => Fp::Inf(n),
            ..=-201 => Fp::Zero(n),
            _ => round_big(p, n, (&d, e)),
        },
        Parsed::Dec(n, d, e) => decimal(p, n, (&d, e)),
    };
    (r, used)
}

/// The correctly rounded p-bit value of (-1)^neg * D * 10^e (D not zero).
fn decimal(p: u32, neg: bool, (d, e): (&Big, i64)) -> Fp {
    let digits = d.decimal();
    let lead = digits.len() as i64 - 1 + e;
    if lead > 45 {
        return Fp::Inf(neg);
    }
    if lead < -50 {
        return Fp::Zero(neg);
    }
    let txt: String = digits.iter().map(|x| (b'0' + x) as char).collect();
    let x = Exact10 {
        d,
        e,
        p10: Big::from_u64(1).pow10(e.unsigned_abs() as u32),
    };
    let mut c = Cand::near(p, format!("{txt}e{e}").parse().unwrap());
    while c.step(&x) {}
    pack(p, neg, (c.q, c.e))
}

/// The shortest decimal that reads back as v, as (digits, exponent of the leading digit);
/// among the shortest, the nearest (ties to even).
pub fn shortest(p: u32, v: Fp) -> Option<Dec> {
    let Fp::Num { m, e, .. } = v else {
        return None;
    };
    let x = Dec::of(m, e);
    let back = |c: &Dec| {
        let s = format!("{}e{}", c.text(c.lead(), c.last), c.last);
        matches!(parse(&s, p).0, Fp::Num { m: m2, e: e2, .. } if m2 == m && e2 == e)
    };
    (1..20).find_map(|nd| {
        let k = x.lead() - (nd - 1);
        // the nearest first, then the neighbours below and above
        [0, 1, 2]
            .iter()
            .map(|&mode| x.round(k, mode))
            .find(|c| back(c))
    })
}

/// The text of [`shortest`] as libsharc-rt prints it: %g style with DECIMAL_DIG (9 or 11) as
/// the precision and only the digits needed.
pub fn shortest_text(p: u32, v: Fp) -> String {
    let neg = match v {
        Fp::Num { neg, .. } => neg,
        Fp::Zero(n) => return format!("{}0", sign(n)),
        _ => return special(v).unwrap_err(),
    };
    let d = shortest(p, v).unwrap();
    let x = d.lead();
    let big = if p == 24 { 9 } else { 11 };
    if (-4..big).contains(&x) {
        format!("{}{}", sign(neg), pointed(&d, x.max(0), 0))
    } else {
        let s = if x < 0 { '-' } else { '+' };
        format!("{}{}e{s}{:02}", sign(neg), pointed(&d, x, x), x.abs())
    }
}

/// The digits hi down to unit, then a point and the rest when there are more.
fn pointed(d: &Dec, hi: i32, unit: i32) -> String {
    let whole = d.text(hi, unit);
    if d.last < unit {
        format!("{whole}.{}", d.text(unit - 1, d.last))
    } else {
        whole
    }
}

/// a * b
fn mul(a: &Big, b: &Big) -> Big {
    let mut out = vec![0u32; a.0.len() + b.0.len() + 1];
    for (i, &x) in a.0.iter().enumerate() {
        let mut carry = 0u64;
        for (j, &y) in b.0.iter().enumerate() {
            let t = out[i + j] as u64 + x as u64 * y as u64 + carry;
            out[i + j] = t as u32;
            carry = t >> 32;
        }
        let mut k = i + b.0.len();
        while carry != 0 {
            let t = out[k] as u64 + carry;
            out[k] = t as u32;
            carry = t >> 32;
            k += 1;
        }
    }
    let mut r = Big(out);
    r.trim();
    r
}

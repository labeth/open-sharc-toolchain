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

/// Rounds an exact magnitude `v * 2^e` (plus a sticky part below it) to p bits.
fn round_big(p: u32, neg: bool, v: &Big, e: i64, sticky: bool) -> Fp {
    let len = v.bits();
    if len == 0 {
        return Fp::Zero(neg);
    }
    let (mut m, mut ex) = if len <= p {
        (v.low64() << (p - len), e - (p - len) as i64)
    } else {
        let sh = len - p;
        let q = v.shr(sh).low64();
        let rb = v.bit(sh - 1);
        let rest = sticky || v.any_below(sh - 1);
        let up = rb && (rest || q & 1 == 1);
        (q + up as u64, e + sh as i64)
    };
    if m >> p != 0 {
        m >>= 1;
        ex += 1;
    }
    pack(p, neg, m, ex)
}

fn pack(p: u32, neg: bool, m: u64, e: i64) -> Fp {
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
        let lead = self.lead();
        let kept: Vec<u8> = (k..=lead.max(k)).rev().map(|q| self.digit(q)).collect();
        let first = self.digit(k - 1);
        let rest = (self.last..k - 1).any(|q| self.digit(q) != 0);
        let odd = self.digit(k) & 1 == 1;
        let up = match mode {
            1 => false,
            2 => first != 0 || rest,
            _ => first > 5 || (first == 5 && (rest || odd)),
        };
        let mut digits = kept;
        if up {
            let mut i = digits.len();
            loop {
                if i == 0 {
                    digits.insert(0, 1);
                    break;
                }
                i -= 1;
                if digits[i] == 9 {
                    digits[i] = 0;
                } else {
                    digits[i] += 1;
                    break;
                }
            }
        }
        let mut d = Dec { digits, last: k };
        d.norm();
        d
    }

    /// Digits of positions hi down to lo as text.
    pub fn text(&self, hi: i32, lo: i32) -> String {
        (lo..=hi)
            .rev()
            .map(|k| (b'0' + self.digit(k)) as char)
            .collect()
    }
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

/// `%a` (prec < 0: exact)
pub fn fmt_a(v: Fp, p: u32, prec: i32) -> String {
    let (neg, m, e) = match v {
        Fp::Inf(n) => return if n { "-inf".into() } else { "inf".into() },
        Fp::Nan => return "nan".into(),
        Fp::Zero(n) => (n, 0u64, 0i32),
        Fp::Num { neg, m, e } => (neg, m, e),
    };
    let nd: u32 = if p == 24 { 6 } else { 8 };
    // the fraction left-aligned in nd hex digits, the leading digit apart
    let mut lead = (m >> (p - 1)) as u32;
    let mut f = (m & ((1u64 << (p - 1)) - 1)) << (4 * nd - (p - 1));
    let ex = if m == 0 { 0 } else { e + p as i32 - 1 };
    let digits = if prec < 0 {
        let mut k = nd;
        while k > 0 && (f >> (4 * (nd - k))) & 15 == 0 {
            k -= 1;
        }
        k
    } else {
        prec as u32
    };
    if digits < nd {
        let sh = 4 * (nd - digits);
        let kept = f >> sh;
        let rem = f & ((1u64 << sh) - 1);
        let half = 1u64 << (sh - 1);
        let odd = if digits == 0 {
            lead & 1 == 1
        } else {
            kept & 1 == 1
        };
        let mut k = kept;
        if rem > half || (rem == half && odd) {
            k += 1;
        }
        // a carry into the leading digit makes it 2 (as glibc prints it)
        if k >> (4 * digits) != 0 {
            k = 0;
            lead += 1;
        }
        f = k << sh;
    }
    let mut s = format!("{}0x{}", if neg { "-" } else { "" }, lead);
    if digits > 0 {
        s.push('.');
        for i in 0..digits {
            let d = if i < nd {
                (f >> (4 * (nd - 1 - i))) & 15
            } else {
                0
            };
            s.push(char::from_digit(d as u32, 16).unwrap());
        }
    }
    s + &format!("p{}{}", if ex < 0 { '-' } else { '+' }, ex.abs())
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
    let mut i = 0;
    while i < b.len() && matches!(b[i], b' ' | b'\t'..=b'\r') {
        i += 1;
    }
    let mut neg = false;
    if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
        neg = b[i] == b'-';
        i += 1;
    }
    let rest = s[i..].to_ascii_lowercase();
    if rest.starts_with("infinity") {
        return Some((Parsed::Inf(neg), i + 8));
    }
    if rest.starts_with("inf") {
        return Some((Parsed::Inf(neg), i + 3));
    }
    if rest.starts_with("nan") {
        let mut j = i + 3;
        if b.get(j) == Some(&b'(') {
            let mut k = j + 1;
            while k < b.len() && (b[k].is_ascii_alphanumeric() || b[k] == b'_') {
                k += 1;
            }
            if b.get(k) == Some(&b')') {
                j = k + 1;
            }
        }
        return Some((Parsed::Nan, j));
    }
    let hexd = |c: u8| (c as char).to_digit(16);
    if rest.starts_with("0x")
        && (b.get(i + 2).copied().and_then(hexd).is_some()
            || (b.get(i + 2) == Some(&b'.') && b.get(i + 3).copied().and_then(hexd).is_some()))
    {
        let (mut v, mut e, mut j, mut point) = (Big(Vec::new()), 0i64, i + 2, false);
        while j < b.len() {
            if b[j] == b'.' && !point {
                point = true;
            } else if let Some(d) = hexd(b[j]) {
                v.mul_add(16, d);
                if point {
                    e -= 4;
                }
            } else {
                break;
            }
            j += 1;
        }
        let (j, x) = exponent(b, j, b'p');
        return Some((Parsed::Hex(neg, v, e + x), j));
    }
    let (mut v, mut e, mut j, mut point, mut any) = (Big(Vec::new()), 0i64, i, false, false);
    while j < b.len() {
        if b[j] == b'.' && !point {
            point = true;
        } else if b[j].is_ascii_digit() {
            any = true;
            v.mul_add(10, (b[j] - b'0') as u32);
            if point {
                e -= 1;
            }
        } else {
            break;
        }
        j += 1;
    }
    if !any {
        return None;
    }
    let (j, x) = exponent(b, j, b'e');
    Some((Parsed::Dec(neg, v, e + x), j))
}

fn exponent(b: &[u8], j: usize, letter: u8) -> (usize, i64) {
    if b.get(j).map(|c| c.to_ascii_lowercase()) != Some(letter) {
        return (j, 0);
    }
    let mut k = j + 1;
    let mut neg = false;
    if k < b.len() && (b[k] == b'+' || b[k] == b'-') {
        neg = b[k] == b'-';
        k += 1;
    }
    if k >= b.len() || !b[k].is_ascii_digit() {
        return (j, 0);
    }
    let mut x = 0i64;
    while k < b.len() && b[k].is_ascii_digit() {
        x = (x * 10 + (b[k] - b'0') as i64).min(1 << 40);
        k += 1;
    }
    (k, if neg { -x } else { x })
}

/// Compares D * 10^e10 with M * 2^e2, given p10 = 10^|e10|.
fn cmp_exact(d: &Big, e10: i64, p10: &Big, m: u64, e2: i64) -> Ordering {
    // D * 10^e10 ? M * 2^e2: bring both to integers
    let mut l = d.clone();
    let mut r = Big::from_u64(m);
    if e10 >= 0 {
        l = mul(&l, p10);
    } else {
        r = mul(&r, p10);
    }
    if e2 >= 0 {
        r = r.shl(e2 as u32);
    } else {
        l = l.shl((-e2) as u32);
    }
    l.cmp(&r)
}

/// Reads s correctly rounded to p bits: the value and the characters read.
pub fn parse(s: &str, p: u32) -> (Fp, usize) {
    let Some((v, used)) = scan(s) else {
        return (Fp::Zero(false), 0);
    };
    let r = match v {
        Parsed::Inf(n) => Fp::Inf(n),
        Parsed::Nan => Fp::Nan,
        Parsed::Hex(n, d, e) => {
            if d.is_zero() {
                Fp::Zero(n)
            } else if e + d.bits() as i64 > 200 {
                Fp::Inf(n)
            } else if e + (d.bits() as i64) < -200 {
                Fp::Zero(n)
            } else {
                round_big(p, n, &d, e, false)
            }
        }
        Parsed::Dec(n, d, e) => decimal(p, n, &d, e),
    };
    (r, used)
}

/// The correctly rounded p-bit value of (-1)^neg * D * 10^e.
fn decimal(p: u32, neg: bool, d: &Big, e: i64) -> Fp {
    if d.is_zero() {
        return Fp::Zero(neg);
    }
    let digits = d.decimal();
    let nd = digits.len() as i64;
    let lead = nd - 1 + e;
    if lead > 45 {
        return Fp::Inf(neg);
    }
    if lead < -50 {
        return Fp::Zero(neg);
    }
    // a candidate from binary64 (only a starting point)
    let txt: String = digits.iter().map(|x| (b'0' + x) as char).collect();
    let p10 = Big::from_u64(1).pow10(e.unsigned_abs() as u32);
    let f: f64 = format!("{txt}e{e}").parse().unwrap();
    let ex = f.log2().floor() as i64;
    let mut q = (f / 2f64.powi((ex - (p as i64 - 1)) as i32)).round() as u64;
    let mut e2 = ex - (p as i64 - 1);
    let (lo, hi) = (1u64 << (p - 1), 1u64 << p);
    if q >= hi {
        q >>= 1;
        e2 += 1;
    }
    if q < lo {
        q = lo;
    }
    loop {
        // midpoints with the neighbours, as (odd integer, exponent)
        let up = cmp_exact(d, e, &p10, 2 * q + 1, e2 - 1);
        let below = if q == lo {
            cmp_exact(d, e, &p10, 4 * q - 1, e2 - 2)
        } else {
            cmp_exact(d, e, &p10, 2 * q - 1, e2 - 1)
        };
        let odd = q & 1 == 1;
        if up == Ordering::Greater || (up == Ordering::Equal && odd) {
            q += 1;
            if q == hi {
                q = lo;
                e2 += 1;
            }
        } else if below == Ordering::Less || (below == Ordering::Equal && odd) {
            if q == lo {
                q = hi - 1;
                e2 -= 1;
            } else {
                q -= 1;
            }
        } else {
            break;
        }
    }
    pack(p, neg, q, e2)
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
    for nd in 1..20 {
        let k = x.lead() - (nd - 1);
        let near = x.round(k, 0);
        if back(&near) {
            return Some(near);
        }
        for mode in [1, 2] {
            let c = x.round(k, mode);
            if c != near && back(&c) {
                return Some(c);
            }
        }
    }
    None
}

/// The text of [`shortest`] as libsharc-rt prints it: %g style with DECIMAL_DIG (9 or 11) as
/// the precision and only the digits needed.
pub fn shortest_text(p: u32, v: Fp) -> String {
    match v {
        Fp::Inf(n) => return if n { "-inf".into() } else { "inf".into() },
        Fp::Nan => return "nan".into(),
        Fp::Zero(n) => return if n { "-0".into() } else { "0".into() },
        Fp::Num { .. } => {}
    }
    let Fp::Num { neg, .. } = v else {
        unreachable!()
    };
    let d = shortest(p, v).unwrap();
    let (x, low) = (d.lead(), d.last);
    let big = if p == 24 { 9 } else { 11 };
    let mut s = String::from(if neg { "-" } else { "" });
    if x >= -4 && x < big {
        s += &d.text(x.max(0), 0);
        if low < 0 {
            s.push('.');
            s += &d.text(-1, low);
        }
    } else {
        s += &d.text(x, x);
        if low < x {
            s.push('.');
            s += &d.text(x - 1, low);
        }
        s += &format!("e{}{:02}", if x < 0 { '-' } else { '+' }, x.abs());
    }
    s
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

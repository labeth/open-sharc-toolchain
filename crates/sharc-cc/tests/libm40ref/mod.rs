// ENGMODEL-OWNER-UNIT: FU-TC-RT
//! Exact host maths for the 40-bit libm tests (tests/libm40b.rs): a binary floating type
//! with a 192-bit significand on big integers ([`Bf`]), the references of atan, asin, acos and
//! atan2 to about 180 bits, the error of a 40-bit result in ulps, the rounding of a real value
//! to the 40-bit format, and a Remez exchange that fits the polynomials of libsharc-rt's
//! `libm/f40_atan.c` (docs/libm.md, "40-bit double").
#![allow(dead_code)]

use num_bigint::{BigInt, Sign};
use std::cmp::Ordering;
use std::sync::OnceLock;

/// Significand bits of [`Bf`].
pub const PREC: u64 = 192;

/// `m 2^e`, `m` zero or of exactly [`PREC`] bits. Every operation truncates toward minus
/// infinity at [`PREC`] bits: a relative error below 2^-190 each.
#[derive(Clone, Debug)]
pub struct Bf {
    pub m: BigInt,
    pub e: i64,
}

impl Bf {
    pub fn new(m: BigInt, e: i64) -> Bf {
        if m.sign() == Sign::NoSign {
            return Bf { m, e: 0 };
        }
        let b = m.bits();
        if b > PREC {
            let sh = b - PREC;
            Bf {
                m: m >> sh,
                e: e + sh as i64,
            }
        } else {
            let sh = PREC - b;
            Bf {
                m: m << sh,
                e: e - sh as i64,
            }
        }
    }
    pub fn zero() -> Bf {
        Bf {
            m: BigInt::from(0),
            e: 0,
        }
    }
    pub fn int(n: i64) -> Bf {
        Bf::new(BigInt::from(n), 0)
    }
    /// `n / d` for small integers.
    pub fn ratio(n: i64, d: i64) -> Bf {
        Bf::int(n).div(&Bf::int(d))
    }
    pub fn pow2(k: i64) -> Bf {
        Bf::new(BigInt::from(1), k)
    }
    pub fn is_zero(&self) -> bool {
        self.m.sign() == Sign::NoSign
    }
    pub fn neg(&self) -> Bf {
        Bf {
            m: -self.m.clone(),
            e: self.e,
        }
    }
    pub fn abs(&self) -> Bf {
        if self.m.sign() == Sign::Minus {
            self.neg()
        } else {
            self.clone()
        }
    }
    pub fn is_neg(&self) -> bool {
        self.m.sign() == Sign::Minus
    }
    pub fn scale(&self, k: i64) -> Bf {
        Bf {
            m: self.m.clone(),
            e: if self.is_zero() { 0 } else { self.e + k },
        }
    }
    pub fn add(&self, o: &Bf) -> Bf {
        if self.is_zero() {
            return o.clone();
        }
        if o.is_zero() {
            return self.clone();
        }
        let (hi, lo) = if self.e >= o.e { (self, o) } else { (o, self) };
        let d = (hi.e - lo.e) as u64;
        if d > 2 * PREC + 8 {
            // far below the last bit: keep a sticky trace of its sign
            return Bf::new((hi.m.clone() << 2) + lo.m.sign_i(), hi.e - 2);
        }
        Bf::new((hi.m.clone() << d) + &lo.m, lo.e)
    }
    pub fn sub(&self, o: &Bf) -> Bf {
        self.add(&o.neg())
    }
    pub fn mul(&self, o: &Bf) -> Bf {
        Bf::new(&self.m * &o.m, self.e + o.e)
    }
    pub fn div(&self, o: &Bf) -> Bf {
        assert!(!o.is_zero(), "division by zero");
        let sh = PREC + 4;
        Bf::new((self.m.clone() << sh) / &o.m, self.e - o.e - sh as i64)
    }
    pub fn sqrt(&self) -> Bf {
        assert!(!self.is_neg());
        if self.is_zero() {
            return Bf::zero();
        }
        let mut m = self.m.clone() << (PREC + 4);
        let mut e = self.e - (PREC + 4) as i64;
        if e % 2 != 0 {
            m <<= 1;
            e -= 1;
        }
        Bf::new(m.sqrt(), e / 2)
    }
    pub fn cmp(&self, o: &Bf) -> Ordering {
        let d = self.sub(o);
        match d.m.sign() {
            Sign::Minus => Ordering::Less,
            Sign::NoSign => Ordering::Equal,
            Sign::Plus => Ordering::Greater,
        }
    }
    /// floor(log2 |x|) for nonzero x.
    pub fn ilog2(&self) -> i64 {
        self.e + PREC as i64 - 1
    }
    /// The nearest f64 (truncated; for error figures).
    pub fn to_f64(&self) -> f64 {
        if self.is_zero() {
            return 0.0;
        }
        let top: BigInt = &self.m >> (PREC - 64);
        let (s, d) = top.to_u64_digits();
        let v = d.first().copied().unwrap_or(0) as f64;
        let v = if s == Sign::Minus { -v } else { v };
        v * pow2f(self.e + PREC as i64 - 64)
    }
    /// A finite f64, exactly.
    pub fn from_f64(x: f64) -> Bf {
        if x == 0.0 {
            return Bf::zero();
        }
        let b = x.to_bits();
        let ex = ((b >> 52) & 0x7ff) as i64;
        let fr = b & ((1 << 52) - 1);
        let (m, e) = if ex == 0 {
            (fr, -1074)
        } else {
            (fr | 1 << 52, ex - 1075)
        };
        let m = BigInt::from(m);
        Bf::new(if x < 0.0 { -m } else { m }, e)
    }
}

trait SignI {
    fn sign_i(&self) -> i64;
}
impl SignI for BigInt {
    fn sign_i(&self) -> i64 {
        match self.sign() {
            Sign::Minus => -1,
            Sign::NoSign => 0,
            Sign::Plus => 1,
        }
    }
}

/// 2^k as an f64 (0 or infinity outside its range).
pub fn pow2f(k: i64) -> f64 {
    if k < -1074 {
        0.0
    } else if k > 1023 {
        f64::INFINITY
    } else if k < -1022 {
        f64::from_bits(1u64 << (k + 1074))
    } else {
        f64::from_bits(((k + 1023) as u64) << 52)
    }
}

// ---- the 40-bit format ----

/// The value of a finite 40-bit pattern (a subnormal encoding reads as zero); `None` for an
/// infinity or NaN.
pub fn f40(bits: u64) -> Option<Bf> {
    let neg = bits >> 39 & 1 == 1;
    let be = (bits >> 31 & 0xff) as i64;
    let fr = bits & 0x7fff_ffff;
    if be == 255 {
        return None;
    }
    if be == 0 {
        return Some(Bf::zero());
    }
    let m = BigInt::from(fr | 1 << 31);
    Some(Bf::new(if neg { -m } else { m }, be - 127 - 31))
}

/// A 40-bit value as f64 (exact; every 40-bit value is a binary64 value).
pub fn f40_to_f64(bits: u64) -> f64 {
    let neg = bits >> 39 & 1 == 1;
    let be = (bits >> 31 & 0xff) as i64;
    let fr = bits & 0x7fff_ffff;
    let v = match be {
        0 => 0.0,
        255 if fr == 0 => f64::INFINITY,
        255 => f64::NAN,
        _ => (fr | 1 << 31) as f64 * pow2f(be - 127 - 31),
    };
    if neg {
        -v
    } else {
        v
    }
}

/// An f64 holding a 40-bit value (or a value below 2^-126, flushed to a zero of its sign; or
/// above the 40-bit range, an infinity) as a 40-bit pattern. Panics on a value with more than 32
/// significant bits.
pub fn f64_to_f40(x: f64) -> u64 {
    let s = (x.is_sign_negative() as u64) << 39;
    if x.is_nan() {
        return 0xff_ffff_ffff;
    }
    let a = x.abs();
    if a < pow2f(-126) {
        return s;
    }
    if a >= pow2f(128) {
        return s | 0xff << 31;
    }
    let b = a.to_bits();
    let be = ((b >> 52) & 0x7ff) as i64 - 1023 + 127;
    let fr = b & ((1 << 52) - 1);
    assert_eq!(
        fr & ((1 << 21) - 1),
        0,
        "{x:e} has more than 32 significant bits"
    );
    s | (be as u64) << 31 | fr >> 21
}

/// `x` rounded to nearest (ties to even) in the 40-bit format, with unbounded exponent; then
/// flushed below 2^-126 and infinite above the largest finite value.
pub fn round40(x: &Bf) -> u64 {
    if x.is_zero() {
        return 0;
    }
    let neg = x.is_neg();
    let a = x.abs();
    let sh = PREC - 32;
    let q: BigInt = &a.m >> sh;
    let rem: BigInt = &a.m - (&q << sh);
    let half = BigInt::from(1) << (sh - 1);
    let mut q = q;
    match rem.cmp(&half) {
        Ordering::Greater => q += 1,
        Ordering::Equal if q.bit(0) => q += 1,
        _ => {}
    }
    let mut e = a.e + sh as i64;
    if q.bits() > 32 {
        q >>= 1;
        e += 1;
    }
    let s = (neg as u64) << 39;
    let be = e + 31 + 127;
    if be <= 0 {
        return s;
    }
    if be >= 255 {
        return s | 0xff << 31;
    }
    let (_, d) = q.to_u64_digits();
    s | (be as u64) << 31 | (d[0] & 0x7fff_ffff)
}

/// The error of the 40-bit result `got` against the real `want`, in ulps of `want` (the ulp
/// of the binade of the real value, as docs/libm.md defines it); below 2^-126 the ulp of
/// 2^-126.
pub fn ulp_err(got: u64, want: &Bf) -> f64 {
    let g = f40(got).expect("finite result");
    let d = g.sub(want);
    if d.is_zero() {
        return 0.0;
    }
    let ex = if want.is_zero() {
        -126
    } else {
        want.ilog2().max(-126)
    };
    d.scale(31 - ex).to_f64().abs()
}

/// The 40-bit pattern as C source: `0x1.<8 hex digits>p<e>w` (the fraction's 31 bits and a
/// zero bit), trailing zero digits removed; zero as `0.0w`.
pub fn c_hex(bits: u64) -> String {
    let neg = if bits >> 39 & 1 == 1 { "-" } else { "" };
    let be = (bits >> 31 & 0xff) as i64;
    if be == 0 {
        return format!("{neg}0.0w");
    }
    let fr = (bits & 0x7fff_ffff) << 1;
    let mut h = format!("{fr:08x}");
    while h.ends_with('0') {
        h.pop();
    }
    let dot = if h.is_empty() {
        String::new()
    } else {
        format!(".{h}")
    };
    format!("{neg}0x1{dot}p{:+}w", be - 127)
}

// ---- references ----

/// atan x = x - x^3/3 + x^5/5 - ... for 0 < x < 1/2, to [`PREC`] bits.
fn atan_series(x: &Bf) -> Bf {
    let x2 = x.mul(x);
    let lim = x.ilog2() - PREC as i64 - 8;
    let mut p = x.clone();
    let mut s = Bf::zero();
    let mut j = 0;
    while p.ilog2() >= lim {
        let t = p.div(&Bf::int(2 * j + 1));
        s = if j % 2 == 0 { s.add(&t) } else { s.sub(&t) };
        p = p.mul(&x2);
        j += 1;
    }
    s
}

/// pi (Machin: 16 atan(1/5) - 4 atan(1/239)).
pub fn pi() -> Bf {
    static PI: OnceLock<Bf> = OnceLock::new();
    PI.get_or_init(|| {
        let inv = |n: i64| atan_series(&Bf::ratio(1, n));
        inv(5).scale(4).sub(&inv(239).scale(2))
    })
    .clone()
}

/// atan x for a real x.
pub fn atan(x: &Bf) -> Bf {
    if x.is_zero() {
        return Bf::zero();
    }
    if x.is_neg() {
        return atan(&x.neg()).neg();
    }
    let one = Bf::int(1);
    if x.cmp(&one) == Ordering::Greater {
        return pi().scale(-1).sub(&atan(&one.div(x)));
    }
    // atan x = 2 atan(x / (1 + sqrt(1 + x^2))) until x < 2^-5, then the series
    let mut x = x.clone();
    let mut k = 0;
    while x.ilog2() >= -5 {
        x = x.div(&one.add(&one.add(&x.mul(&x)).sqrt()));
        k += 1;
    }
    atan_series(&x).scale(k)
}

/// asin x for |x| <= 1.
pub fn asin(x: &Bf) -> Bf {
    let one = Bf::int(1);
    let a = x.abs();
    match a.cmp(&one) {
        Ordering::Greater => panic!("asin outside [-1, 1]"),
        Ordering::Equal => {
            let h = pi().scale(-1);
            return if x.is_neg() { h.neg() } else { h };
        }
        Ordering::Less => {}
    }
    atan(&x.div(&one.sub(&x.mul(x)).sqrt()))
}

/// acos x for |x| <= 1.
pub fn acos(x: &Bf) -> Bf {
    pi().scale(-1).sub(&asin(x))
}

/// atan2(y, x) for finite y, x not both zero.
pub fn atan2(y: &Bf, x: &Bf) -> Bf {
    let base = if x.is_zero() {
        pi().scale(-1)
    } else {
        atan(&y.abs().div(&x.abs()))
    };
    let r = if x.is_neg() { pi().sub(&base) } else { base };
    if y.is_neg() {
        r.neg()
    } else {
        r
    }
}

// ---- fits ----

/// The tail polynomial of atan: (atan x - x) / x^3 as a function of z = x^2,
/// -1/3 + z/5 - z^2/7 + ... (the series; |z| < 1).
pub fn atan_tail_fn(z: &Bf) -> Bf {
    let mut s = Bf::zero();
    let mut p = Bf::int(1);
    for k in 1..400i64 {
        let t = p.div(&Bf::int(2 * k + 1));
        s = if k % 2 == 1 { s.sub(&t) } else { s.add(&t) };
        p = p.mul(z);
        if p.is_zero() || p.ilog2() < -(PREC as i64) - 8 {
            break;
        }
    }
    s
}

/// The tail polynomial of asin: (asin x - x) / x^3 as a function of z = x^2,
/// sum a_k z^(k-1), a_k = (2k)! / (4^k (k!)^2 (2k+1)) (the series; |z| < 1).
pub fn asin_tail_fn(z: &Bf) -> Bf {
    let mut s = Bf::zero();
    let mut p = Bf::int(1);
    // c_k = (2k)! / (4^k (k!)^2): c_k = c_{k-1} (2k-1) / (2k); a_k = c_k / (2k + 1)
    let mut c = Bf::int(1);
    for k in 1..1000i64 {
        c = c.mul(&Bf::int(2 * k - 1)).div(&Bf::int(2 * k));
        s = s.add(&c.div(&Bf::int(2 * k + 1)).mul(&p));
        p = p.mul(z);
        if p.is_zero() || p.ilog2() < -(PREC as i64) - 8 {
            break;
        }
    }
    s
}

/// Value of the polynomial sum c_i z^i.
pub fn poly(c: &[Bf], z: &Bf) -> Bf {
    let mut s = Bf::zero();
    for ci in c.iter().rev() {
        s = s.mul(z).add(ci);
    }
    s
}

/// Subtracts from row `r` of the system the multiple of row `col` that clears column `col`.
fn clear_column(a: &mut [Vec<Bf>], col: usize, r: usize) {
    let f = a[r][col].div(&a[col][col]);
    let pivot = a[col].clone();
    for (v, p) in a[r].iter_mut().zip(&pivot).skip(col) {
        *v = v.sub(&f.mul(p));
    }
}

/// Solves a linear system, each row the coefficients and then the right-hand side (Gaussian
/// elimination, partial pivoting).
fn solve(mut a: Vec<Vec<Bf>>) -> Vec<Bf> {
    let n = a.len();
    for col in 0..n {
        let piv = (col..n)
            .max_by(|&i, &j| a[i][col].abs().cmp(&a[j][col].abs()))
            .unwrap();
        a.swap(col, piv);
        for r in col + 1..n {
            clear_column(&mut a, col, r);
        }
    }
    let mut x = vec![Bf::zero(); n];
    for r in (0..n).rev() {
        let known = (r + 1..n).fold(a[r][n].clone(), |s, k| s.sub(&a[r][k].mul(&x[k])));
        x[r] = known.div(&a[r][r]);
    }
    x
}

/// A function on [0, zmax] with its values at the points the Remez exchange searches.
pub struct Grid<'a> {
    f: &'a dyn Fn(&Bf) -> Bf,
    zm: f64,
    z: Vec<f64>,
    bz: Vec<Bf>,
    fz: Vec<Bf>,
}

/// An extremum of the error curve: its grid point and the error there.
type Extremum = (usize, f64);

impl<'a> Grid<'a> {
    pub fn new(f: &'a dyn Fn(&Bf) -> Bf, zmax: &Bf) -> Grid<'a> {
        let zm = zmax.to_f64();
        let z: Vec<f64> = (0..=3000).map(|i| zm * i as f64 / 3000.0).collect();
        let bz: Vec<Bf> = z.iter().map(|&v| Bf::from_f64(v)).collect();
        let fz = bz.iter().map(f).collect();
        Grid { f, zm, z, bz, fz }
    }

    /// Chebyshev nodes of [0, zmax], the first reference (inside the interval: a weighted
    /// error vanishes at 0).
    fn nodes(&self, pts: usize) -> Vec<f64> {
        (0..pts)
            .map(|i| {
                let t = (std::f64::consts::PI * (i as f64 + 0.5) / pts as f64).cos();
                self.zm * (1.0 - t) / 2.0
            })
            .collect()
    }

    /// The polynomial with the `fixed` coefficients and as many free ones as make its error
    /// alternate on `refs`, and the size of that error.
    fn level(&self, refs: &[f64], fixed: &[Bf]) -> (Vec<Bf>, f64) {
        let free = refs.len() - 1;
        let row = |(j, &z): (usize, &f64)| {
            let z = Bf::from_f64(z);
            let first = fixed.iter().fold(Bf::int(1), |p, _| p.mul(&z));
            let mut row: Vec<Bf> = std::iter::successors(Some(first), |p| Some(p.mul(&z)))
                .take(free)
                .collect();
            row.push(Bf::int(if j % 2 == 0 { 1 } else { -1 }));
            row.push((self.f)(&z).sub(&poly(fixed, &z)));
            row
        };
        let x = solve(refs.iter().enumerate().map(row).collect());
        let mut coef = fixed.to_vec();
        coef.extend_from_slice(&x[..free]);
        (coef, x[free].to_f64().abs())
    }

    /// The largest error of `coef` in each run of grid points where the error has one sign.
    fn extrema(&self, coef: &[Bf]) -> Vec<Extremum> {
        let mut runs: Vec<Extremum> = Vec::new();
        let err = |(z, fz): (&Bf, &Bf)| poly(coef, z).sub(fz).to_f64();
        for (i, e) in self.bz.iter().zip(&self.fz).map(err).enumerate() {
            let same_sign = |r: &&mut Extremum| (r.1 >= 0.0) == (e >= 0.0);
            match runs.last_mut().filter(same_sign) {
                _ if e == 0.0 => {} // a zero of the weight
                Some(run) if e.abs() > run.1.abs() => *run = (i, e),
                Some(_) => {}
                None => runs.push((i, e)),
            }
        }
        runs
    }
}

/// `runs` cut to `pts` by dropping the smaller end run each time; `None` with fewer.
fn keep_largest(mut runs: Vec<Extremum>, pts: usize) -> Option<Vec<Extremum>> {
    while runs.len() > pts {
        if runs[0].1.abs() < runs[runs.len() - 1].1.abs() {
            runs.remove(0);
        } else {
            runs.pop();
        }
    }
    (runs.len() == pts).then_some(runs)
}

/// Remez exchange: the polynomial `fixed + sum_{i=k}^{n} c_i z^i` (the `fixed` coefficients
/// are those of z^0 .. z^(k-1)) closest to the grid's function in absolute error, with the
/// coefficients from z^k free. Returns all n + 1 coefficients and the levelled error.
pub fn remez(g: &Grid, fixed: &[Bf], n: usize) -> (Vec<Bf>, f64) {
    let pts = n + 2 - fixed.len();
    let mut refs = g.nodes(pts);
    let mut fit = g.level(&refs, fixed);
    // at most 30 fits: where the exchange does not settle on the grid, the last one counts
    // (the caller measures its error)
    for _ in 1..30 {
        let Some(runs) = keep_largest(g.extrema(&fit.0), pts) else {
            break;
        };
        let size = || runs.iter().map(|r| r.1.abs());
        if size().fold(0.0, f64::max) <= size().fold(f64::MAX, f64::min) * 1.0001 {
            break;
        }
        refs = runs.iter().map(|r| g.z[r.0]).collect();
        fit = g.level(&refs, fixed);
    }
    fit
}

/// The degree-n fit of `f` on [0, zmax] with coefficients in the 40-bit format, in the error
/// weighted by z, |z (p(z) - f(z))| (for p the tail of x + x^3 p(x^2), whose error relative
/// to the result is about z times p's: Remez on z f(z) with the basis z^1 .. z^(n+1)). From the
/// constant term up, each coefficient is rounded to the format and the remaining ones are
/// fitted again, so the later ones absorb the rounding of the earlier. Returns the 40-bit
/// coefficients (constant term first) and the largest weighted error over a dense grid.
pub fn fit40(f: &dyn Fn(&Bf) -> Bf, zmax: &Bf, n: usize) -> (Vec<u64>, f64) {
    let zf = |z: &Bf| z.mul(&f(z));
    let g = Grid::new(&zf, zmax);
    let mut fixed: Vec<Bf> = vec![Bf::zero()];
    let mut bits = Vec::new();
    for _ in 0..=n {
        let (c, _) = remez(&g, &fixed, n + 1);
        let b = round40(&c[fixed.len()]);
        bits.push(b);
        fixed.push(f40(b).unwrap());
    }
    (bits, max_poly_err(&zf, zmax, &fixed))
}

/// The largest |p(z) - f(z)| over 6001 points of [0, zmax].
pub fn max_poly_err(f: &dyn Fn(&Bf) -> Bf, zmax: &Bf, c: &[Bf]) -> f64 {
    let zm = zmax.to_f64();
    (0..=6000)
        .map(|i| {
            let z = Bf::from_f64(zm * i as f64 / 6000.0);
            poly(c, &z).sub(&f(&z)).to_f64().abs()
        })
        .fold(0.0, f64::max)
}

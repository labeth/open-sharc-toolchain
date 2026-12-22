// ENGMODEL-OWNER-UNIT: FU-TC-RT
//! `__sharc_fdiv40` and `__sharc_fsqrt40` (libsharc-rt rt.c, assembly) are correctly rounded
//! (docs/libm.md "Division and square root of the 40-bit format").
//!
//! - The assembly's sequence step for step in `sir::arith` (24-bit float operations with
//!   RND32 set, 32-bit integer and multiplier operations), with the seed as a parameter:
//!   exact for the simulator's RECIPS / RSQRTS tables and for every seed the documented
//!   accuracy allows (the ROM tables are not published), and still exact at twice the
//!   documented RSQRTS error and eight times the RECIPS error. The intermediate bounds of
//!   the derivation are asserted on every case.
//! - The routines themselves in the simulator, on the adsp-2146x and the adsp-2156x, against
//!   `sir::arith` (`FMode::EXT`) bit for bit: special operands, both exponent parities, the
//!   smallest and largest exponents, results next to rounding midpoints (the nearest
//!   representable operands on both sides of a midpoint), exact results and a pseudo-random
//!   set; the model above gives the simulator's bits on the same operands.
//!
//! `cargo test -p sharc-cc --test f40_exact -- --nocapture` prints cycles per call.
//! `SHARC_F40_EXACT_CHUNKS` (default 8) sets the size of the pseudo-random set in the
//! simulator, 1024 divisions and 1024 square roots per chunk and processor.

mod simrun;

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;
use sir::arith::{self, Boundary, FMode, FixMode, MulFmt, Round};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// A 32-bit significand (bit 31 set): any, next to a power of two, few high bits, the
    /// low 8 bits clear or set.
    fn sig(&mut self) -> u32 {
        let r = self.next();
        let m = r as u32;
        let small = ((r >> 40) % 1024) as u32;
        0x8000_0000
            | match (r >> 32) % 8 {
                0 => small,
                1 => 0xFFFF_FFFF - small,
                2 => m & 0xFFFF_FF00,
                3 => m | 0xFF,
                4 => (m & 0xFFFF_0000) | (small & 3),
                _ => m,
            }
    }
}

// ---------------------------------------------------------------- the assembly in sir::arith

const ABI: FMode = FMode::ABI;

fn f(x: f32) -> u64 {
    arith::f32_to_40(x.to_bits())
}

fn mul(x: u64, y: u64) -> u64 {
    arith::fmul(x, y, ABI)
}

fn sub(x: u64, y: u64) -> u64 {
    arith::fsub(x, y, ABI)
}

/// `Rn = FIX Fx BY Ry` with the ABI's MODE1 (to nearest).
fn fix(x: u64, by: i32) -> u32 {
    arith::ffix(x, by, FixMode::new(false, false, ABI))
}

/// `Fn = FLOAT Rx`.
fn float(x: u32) -> u64 {
    arith::ffloat(x as i32, 0, Round::Nearest)
}

/// The high and low words of the unsigned product (`Rn = Rx * Ry (UUF)` and `(UUI)`).
fn mul64(x: u32, y: u32) -> (u32, u32) {
    (
        arith::mul32((x, y), MulFmt::UUF, false),
        arith::mul32((x, y), MulFmt::UUI, false),
    )
}

/// `(hi:lo) + add`, doubled when `double`, as the four ALU instructions compute it (modulo
/// 2^64), and then the sign of `hi - m` taken modulo 2^32: whether the routine rounds up.
fn rounds_up((hi, lo): (u32, u32), add: u32, double: bool, m: u32) -> bool {
    let (lo, carry) = lo.overflowing_add(add);
    let hi = hi.wrapping_add(carry as u32);
    let hi = if double {
        hi.wrapping_add(hi).wrapping_add(lo >> 31)
    } else {
        hi
    };
    (hi.wrapping_sub(m) as i32) < 0
}

/// What `__sharc_fdiv40` and `__sharc_fsqrt40` compute on the way: the 24-bit estimate G, the
/// significand q0 before the rounding step and the result significand q.
#[derive(Clone, Copy, Debug)]
struct Trace {
    g: u32,
    q0: u32,
    q: u32,
}

/// `__sharc_fdiv40` on the significands `ma`, `mb` (bit 31 set) with the reciprocal seed
/// `seed(B)` in place of `RECIPS`.
// TRLC-LINKS: REQ-TC-1580, REQ-TC-1582
fn div_steps(ma: u32, mb: u32, seed: &dyn Fn(u64) -> u64) -> Trace {
    let lt = ma < mb;
    let b = arith::f32_to_40(0x3F80_0000 | ((mb >> 8) & 0x7F_FFFF));
    let one_or_two: u32 = if lt { 0x4000_0000 } else { 0x3F80_0000 };
    let a = arith::f32_to_40(one_or_two | ((ma >> 8) & 0x7F_FFFF));
    let two = f(2.0);
    let r0 = seed(b);
    let r1 = mul(r0, sub(two, mul(b, r0)));
    let c = sub(two, mul(b, r1));
    let (qh, r2) = (mul(mul(a, r1), c), mul(r1, c));
    let g = fix(qh, 23);
    let (hi, lo) = mul64(g, mb);
    let w = (lo >> 8) | (hi << 24);
    let x = ((ma << 15) << lt as u32).wrapping_sub(w);
    let j = fix(mul(float(x), r2), -14) as i32;
    let q0 = (g << 8).wrapping_add((j >> 1) as u32);
    let up = rounds_up(mul64(q0, mb), mb >> 1, !lt, ma);
    Trace {
        g,
        q0,
        q: q0.wrapping_add(up as u32),
    }
}

/// `__sharc_fsqrt40` on the significand `m` (bit 31 set) of an operand whose biased exponent
/// is odd (`odd`: N = m 2^31) or even (N = m 2^32), with the seed `seed(a)` in place of
/// `RSQRTS`.
// TRLC-LINKS: REQ-TC-1581, REQ-TC-1582
fn sqrt_steps(m: u32, odd: bool, seed: &dyn Fn(u64) -> u64) -> Trace {
    let a = arith::f32_to_40(0x5580_0000 + (((m >> 8) & 0x7F_FFFF) | (!odd as u32) << 23));
    let (three, half) = (f(3.0), f(0.5));
    let mut y = seed(a);
    for _ in 0..2 {
        let u = mul(mul(a, y), y);
        y = mul(mul(half, y), sub(three, u));
    }
    let t = mul(a, y);
    let v = sub(three, mul(t, y));
    let (gf, y3) = (mul(t, v), mul(y, v));
    let g = fix(gf, 0);
    let p = arith::mul32((g, g), MulFmt::SSI, false);
    let x = ((m << 15) << !odd as u32).wrapping_sub(p);
    let j = fix(mul(float(x), y3), 6) as i32;
    let q0 = (g << 8).wrapping_add((j >> 1) as u32);
    let up = rounds_up(mul64(q0, q0), q0, odd, m);
    Trace {
        g,
        q0,
        q: q0.wrapping_add(up as u32),
    }
}

// ---------------------------------------------------------------- exact references

/// floor(sqrt(n)).
fn isqrt(n: u128) -> u128 {
    let mut q = (n as f64).sqrt() as u128;
    while q * q > n {
        q -= 1;
    }
    while (q + 1) * (q + 1) <= n {
        q += 1;
    }
    q
}

/// N of a square root: m 2^31 for an odd biased exponent, else m 2^32.
fn radicand(m: u32, odd: bool) -> u128 {
    (m as u128) << (32 - odd as u32)
}

/// The correctly rounded significand of sqrt(N) (never a tie: N is an integer).
fn sqrt_exact(m: u32, odd: bool) -> u32 {
    let n = radicand(m, odd);
    let q = isqrt(n);
    (q + (n - q * q > q) as u128) as u32
}

/// n of a quotient: ma 2^32 when ma < mb, else ma 2^31.
fn dividend(ma: u32, mb: u32) -> u128 {
    (ma as u128) << (31 + (ma < mb) as u32)
}

/// The correctly rounded significand of n / mb, ties to even.
fn div_exact(ma: u32, mb: u32) -> u32 {
    let (n, d) = (dividend(ma, mb), mb as u128);
    let (q, r) = (n / d, n % d);
    (q + (2 * r > d || (2 * r == d && q & 1 == 1)) as u128) as u32
}

/// The bounds of the derivation for a seed of the documented accuracy (`tight`), or only
/// what the rounding step needs: with Q the exact result as a real number, |Q - 2^8 G| at
/// most `far` and Q - q0 in (-0.26, 0.76), or in (-1/2, 3/2). `num / den` is Q (`square`:
/// Q^2).
fn check_trace(t: Trace, (num, den): (u128, u128), square: bool, tight: Option<i128>) -> bool {
    // k < scale * Q, exactly, for an integer k (scale > 0)
    let below = |k: i128, scale: i128| {
        if k <= 0 {
            return true;
        }
        let (k, s) = (k as u128, scale as u128);
        if square {
            k * k * den < s * s * num
        } else {
            k * den < s * num
        }
    };
    let (g, q0) = ((t.g as i128) << 8, t.q0 as i128);
    // q0 is taken modulo 2^32: the value next to Q
    let q0 = if q0 < 1 << 30 { q0 + (1 << 32) } else { q0 };
    match tight {
        Some(far) => {
            below(g - far, 1)
                && !below(g + far, 1)
                && below(100 * q0 - 26, 100)
                && !below(100 * q0 + 76, 100)
        }
        None => below(2 * q0 - 1, 2) && !below(2 * q0 + 3, 2),
    }
}

// ---------------------------------------------------------------- seeds

fn recips(x: u64) -> u64 {
    arith::frecips(x, Boundary::B32)
}

fn rsqrts(x: u64) -> u64 {
    arith::frsqrts(x, Boundary::B32)
}

/// Eight values from `lo` to `hi`, both rounded inwards to f32.
fn spread(lo: f64, hi: f64) -> Vec<u64> {
    assert!(lo < hi, "no seed meets the bound");
    let inward = |x: f64, up: bool| -> f32 {
        let v = x as f32;
        if up && (v as f64) < x {
            f32::from_bits(v.to_bits() + 1)
        } else if !up && (v as f64) > x {
            f32::from_bits(v.to_bits() - 1)
        } else {
            v
        }
    };
    let (a, b) = (inward(lo, true) as f64, inward(hi, false) as f64);
    (0..8)
        .map(|k| f((a + (b - a) * k as f64 / 7.0) as f32))
        .collect()
}

/// Seeds a table of relative accuracy `bound` may hold for reciprocal interval `i` (divisors
/// in [1 + i/128, 1 + (i+1)/128), PGR 11-41): one value s per interval with
/// |s D - 1| <= bound for every D in it. Both ends of that window and six values between.
fn recip_seeds(i: u32, bound: f64) -> Vec<u64> {
    let (d0, d1) = (1.0 + i as f64 / 128.0, 1.0 + (i + 1) as f64 / 128.0);
    spread((1.0 - bound) / d0, (1.0 + bound) / d1)
}

/// The same for the reciprocal square root of the scaled operand of `sqrt_steps`: interval
/// `i` of 64 (the 6 fraction MSBs, PGR 11-43) of [2^44, 2^45) (`odd`) or [2^45, 2^46).
fn rsqrt_seeds(i: u32, odd: bool, bound: f64) -> Vec<u64> {
    let scale = 2f64.powi(if odd { 44 } else { 45 });
    let (a0, a1) = (
        scale * (1.0 + i as f64 / 64.0),
        scale * (1.0 + (i + 1) as f64 / 64.0),
    );
    spread((1.0 - bound) / a0.sqrt(), (1.0 + bound) / a1.sqrt())
}

/// A significand of table interval `i` of `bits` index bits: its ends, their neighbours or
/// a random one.
fn interval_sig(i: u32, bits: u32, r: &mut Rng) -> u32 {
    let span = (1u32 << (31 - bits)) - 1;
    let base = 0x8000_0000 | i << (31 - bits);
    match r.next() % 6 {
        0 => base,
        1 => base + 1,
        2 => base | span,
        3 => (base | span) - 1,
        _ => base | (r.next() as u32 & span),
    }
}

// ---------------------------------------------------------------- hard cases

/// Dividends whose quotient by `mb` is as close to a rounding midpoint as a quotient can
/// be: (2 q + 1) mb = 2 n + d with d = +-1, +-3 (a quotient is never a midpoint: that would
/// need 2^32 to divide mb).
// TRLC-LINKS: REQ-TC-1580
fn near_midpoint_dividends(mb: u32) -> Vec<u32> {
    let mb = mb | 1;
    // the inverse of mb modulo 2^64 (Newton: five steps from an inverse modulo 2^5)
    let mut inv = (mb as u64).wrapping_mul(3) ^ 2;
    for _ in 0..5 {
        inv = inv.wrapping_mul(2u64.wrapping_sub((mb as u64).wrapping_mul(inv)));
    }
    let mut v = Vec::new();
    for d in [1i64, -1, 3, -3] {
        // ma 2^32 (ma < mb): 2 q + 1 = d / mb modulo 2^33; ma 2^31: modulo 2^32, plus 2^32
        for k in [33u32, 32] {
            let t = (d as u64).wrapping_mul(inv) & ((1u64 << k) - 1);
            let t = if k == 32 { t | 1 << 32 } else { t };
            let n2 = t as i128 * mb as i128 - d as i128;
            let ma = n2 >> k;
            let fits = (1 << 31..1i128 << 32).contains(&ma) && n2 == ma << k;
            if fits && ((ma as u32) < mb) == (k == 33) {
                v.push(ma as u32);
            }
        }
    }
    v
}

/// Square-root operands (significand, odd biased exponent) on both sides of a midpoint
/// q + 1/2, for q with many trailing zeros or ones (where (q + 1/2)^2 is close to a
/// multiple of 2^31 or 2^32), and the exact squares with their neighbours.
// TRLC-LINKS: REQ-TC-1581
fn sqrt_hard_cases() -> Vec<(u32, bool)> {
    let mut qs: Vec<u64> = Vec::new();
    for j in 8..32u32 {
        for t in 1..=12u64 {
            let d = t << j;
            qs.extend([(1u64 << 32).saturating_sub(d), (1u64 << 31) + d]);
            qs.extend([(1u64 << 32).saturating_sub(d + 1), (1u64 << 31) + d - 1]);
            qs.push(0xB504_F334 + d);
        }
    }
    qs.extend([(1u64 << 32) - 1, 1 << 31, 0xB504_F333, 0xB504_F334]);
    let mut v = Vec::new();
    for q in qs.into_iter().filter(|q| (1 << 31..1u64 << 32).contains(q)) {
        for odd in [false, true] {
            let k = 32 - odd as u32;
            // the largest N below (q + 1/2)^2, the smallest above, and around q^2
            for n in [(q * q + q) as u128, (q * q) as u128] {
                for m in [(n >> k) as i128 - 1, (n >> k) as i128, (n >> k) as i128 + 1] {
                    if (1 << 31..1i128 << 32).contains(&m) {
                        v.push((m as u32, odd));
                    }
                }
            }
        }
    }
    v.sort_unstable();
    v.dedup();
    v
}

/// Significand pairs: random ones, equal and neighbouring ones, and the dividends next to
/// a midpoint for random and structured divisors.
fn div_cases(r: &mut Rng, n: usize) -> Vec<(u32, u32)> {
    let mut v = Vec::new();
    while v.len() < n {
        let mb = r.sig();
        match r.next() % 8 {
            0 => v.push((mb, mb)),
            1 => v.push(((mb - 1 - (r.next() % 4) as u32) | 0x8000_0000, mb)),
            2 => v.push((
                (mb.wrapping_add(1 + (r.next() % 4) as u32)) | 0x8000_0000,
                mb,
            )),
            3 | 4 => v.extend(
                near_midpoint_dividends(mb)
                    .into_iter()
                    .map(|ma| (ma, mb | 1)),
            ),
            _ => v.push((r.sig(), mb)),
        }
    }
    v.truncate(n);
    v
}

// ---------------------------------------------------------------- model tests

/// The model with the simulator's seed tables: exact, and inside the bounds of the
/// derivation, on the hard cases and 2 000 000 pseudo-random operands of each routine.
// TRLC-LINKS: REQ-TC-1580, REQ-TC-1581, REQ-TC-1582
#[test]
fn sequence_is_exact_with_the_model_seeds() {
    let mut r = Rng(0x40F4_0E8A_C700_0001);
    let n = 2_000_000;
    for (ma, mb) in div_cases(&mut r, n) {
        let t = div_steps(ma, mb, &recips);
        assert_eq!(t.q, div_exact(ma, mb), "{ma:08X} / {mb:08X}: {t:X?}");
        let q = (dividend(ma, mb), mb as u128);
        assert!(
            check_trace(t, q, false, Some(1690)),
            "{ma:08X} / {mb:08X}: {t:X?}"
        );
    }
    let mut roots = sqrt_hard_cases();
    eprintln!("{} hard square roots", roots.len());
    roots.extend((0..n).map(|k| (r.sig(), k & 1 == 1)));
    for (m, odd) in roots {
        let t = sqrt_steps(m, odd, &rsqrts);
        assert_eq!(t.q, sqrt_exact(m, odd), "sqrt {m:08X} odd {odd}: {t:X?}");
        let q = (radicand(m, odd), 1);
        assert!(
            check_trace(t, q, true, Some(1434)),
            "sqrt {m:08X} odd {odd}: {t:X?}"
        );
    }
}

/// The division of every table interval with seeds of relative error up to `bound`:
/// `tight` asserts the derivation's bounds (the documented accuracy).
fn div_with_seeds(bound: f64, tight: Option<i128>, r: &mut Rng) -> usize {
    let mut cases = 0;
    for i in 0..128u32 {
        let seeds = recip_seeds(i, bound);
        for _ in 0..60 {
            let mb = interval_sig(i, 7, r);
            let mut az = vec![r.sig(), r.sig(), mb, (mb - 1) | 0x8000_0000, 0xFFFF_FFFF];
            az.extend(near_midpoint_dividends(mb).into_iter().take(2));
            // the midpoint dividends belong to the odd divisor mb | 1 of the same interval
            for (k, &ma) in az.iter().enumerate() {
                let mb = if k >= 5 { mb | 1 } else { mb };
                for s in &seeds {
                    let t = div_steps(ma, mb, &|_| *s);
                    assert_eq!(t.q, div_exact(ma, mb), "{ma:08X} / {mb:08X} seed {s:X}");
                    let q = (dividend(ma, mb), mb as u128);
                    assert!(
                        check_trace(t, q, false, tight),
                        "{ma:08X} / {mb:08X} seed {s:X}"
                    );
                    cases += 1;
                }
            }
        }
    }
    cases
}

/// The square root likewise, over the 64 intervals of both exponent parities.
fn sqrt_with_seeds(bound: f64, tight: Option<i128>, r: &mut Rng) -> usize {
    let hard = sqrt_hard_cases();
    let mut cases = 0;
    for odd in [false, true] {
        for i in 0..64u32 {
            let seeds = rsqrt_seeds(i, odd, bound);
            let mut ms: Vec<u32> = (0..120).map(|_| interval_sig(i, 6, r)).collect();
            let inside = |&&(m, o): &&(u32, bool)| o == odd && (m >> 25) & 63 == i;
            ms.extend(hard.iter().filter(inside).map(|c| c.0));
            for m in ms {
                for s in &seeds {
                    let t = sqrt_steps(m, odd, &|_| *s);
                    assert_eq!(t.q, sqrt_exact(m, odd), "sqrt {m:08X} odd {odd} seed {s:X}");
                    let q = (radicand(m, odd), 1);
                    assert!(
                        check_trace(t, q, true, tight),
                        "sqrt {m:08X} odd {odd} seed {s:X}"
                    );
                    cases += 1;
                }
            }
        }
    }
    cases
}

/// Both routines are exact for every seed table that meets the documented accuracy
/// (RECIPS 2^-8, PGR 11-41; RSQRTS 2^-4, PGR 11-43), with the bounds of the derivation, and
/// for seeds with eight times (RECIPS) and twice (RSQRTS) the documented error.
// TRLC-LINKS: REQ-TC-1582
#[test]
fn sequence_is_exact_for_any_seed_of_the_documented_accuracy() {
    let mut r = Rng(0x5EED_40F4_0000_0003);
    let d = div_with_seeds(1.0 / 256.0, Some(1690), &mut r);
    let s = sqrt_with_seeds(1.0 / 16.0, Some(1434), &mut r);
    let d8 = div_with_seeds(1.0 / 32.0, None, &mut r);
    let s2 = sqrt_with_seeds(1.0 / 8.0, None, &mut r);
    eprintln!("any seed: {d} + {d8} divisions, {s} + {s2} square roots");
}

/// Every 24-bit operand of the square root's estimate (both parities, the low 8 bits of the
/// significand clear and set) and every 24-bit divisor with five dividends: exact, inside
/// the bounds (`cargo test --release -p sharc-cc --test f40_exact -- --ignored`).
// TRLC-LINKS: REQ-TC-1582
#[test]
#[ignore]
fn sequence_is_exact_on_every_estimate_operand() {
    let mut r = Rng(0xE8A0_57ED_0000_0005);
    for m in (0x80_0000u32..0x100_0000).flat_map(|h| [h << 8, h << 8 | 0xFF]) {
        for odd in [false, true] {
            let t = sqrt_steps(m, odd, &rsqrts);
            assert_eq!(t.q, sqrt_exact(m, odd), "sqrt {m:08X} odd {odd}");
            assert!(check_trace(t, (radicand(m, odd), 1), true, Some(1434)));
        }
    }
    for h in 0x80_0000u32..0x100_0000 {
        let mb = h << 8 | (r.next() as u32 & 0xFF);
        for ma in [
            0x8000_0000,
            0xFFFF_FFFF,
            mb,
            (mb - 1) | 0x8000_0000,
            r.sig(),
        ] {
            let t = div_steps(ma, mb, &recips);
            assert_eq!(t.q, div_exact(ma, mb), "{ma:08X} / {mb:08X}");
            assert!(check_trace(
                t,
                (dividend(ma, mb), mb as u128),
                false,
                Some(1690)
            ));
        }
    }
}

// ---------------------------------------------------------------- the routines in the simulator

/// Operands of one run.
const CHUNK: usize = 1024;

/// The test writes `sel` (0: divide, 1: square root, 2: copy, the base of the cycle count),
/// `count` and the operands (two words per 40-bit value, docs/abi.md) into the loaded
/// image; the program stores the results in `out`.
const PROG: &str = r#"
#define N 1024
typedef union { __f40 f; unsigned w[2]; } u40;
volatile int sel = 1, count = 1;
unsigned in0[2 * N] = { 1 };
unsigned in1[2 * N] = { 1 };
u40 out[N];
int main(void)
{
    int f = sel, n = count;
    for (int i = 0; i < n; i++) {
        u40 x, y;
        x.w[0] = in0[2 * i]; x.w[1] = in0[2 * i + 1];
        y.w[0] = in1[2 * i]; y.w[1] = in1[2 * i + 1];
        if (f == 0)
            out[i].f = x.f / y.f;
        else if (f == 1)
            out[i].f = __builtin_sqrtf40(x.f);
        else
            out[i].f = x.f;
    }
    return 7;
}
"#;

const CPUS: [(Cpu, &str); 2] = [
    (Cpu::Adsp2146x, "adsp-2146x"),
    (Cpu::Adsp2156x, "adsp-2156x"),
];

/// The executable of [`PROG`] for a processor, linked once per process.
fn linked(cpu: Cpu) -> Result<&'static sharc_obj::Object, String> {
    static EXE: [std::sync::OnceLock<Result<sharc_obj::Object, String>>; 2] =
        [std::sync::OnceLock::new(), std::sync::OnceLock::new()];
    EXE[cpu.has_dp() as usize]
        .get_or_init(|| {
            let o = Opts {
                cpu,
                ..Default::default()
            };
            let asm = sharc_cc::driver::to_asm(PROG, "t.c", &o)?;
            let obj = sharc_cc::driver::assemble(&asm, "t.c", &o)?;
            Ok(sharc_cc::driver::link(vec![("t.c".into(), obj)], &o)?.exe)
        })
        .as_ref()
        .map_err(|e| e.clone())
}

/// One run of [`PROG`] on at most [`CHUNK`] operand pairs: the results and the cycles.
fn simulate(sel: u32, args: &[(u64, u64)], cpu: Cpu) -> Result<(Vec<u64>, u64), String> {
    assert!(args.len() <= CHUNK);
    let exe = linked(cpu)?;
    let mut s = simrun::load(exe)?;
    let sym = |name: &str| {
        let x = exe.symbols.iter().find(|x| x.name == name);
        x.map(|x| x.value).ok_or(format!("no symbol {name}"))
    };
    let poke = |s: &mut sharc::Sharc, addr: u32, v: u32| {
        assert!(s.side.dma_write(addr, sharc::Width::W32, v as u64));
    };
    poke(&mut s, sym("_sel")?, sel);
    poke(&mut s, sym("_count")?, args.len() as u32);
    let (in0, in1, out) = (sym("_in0")?, sym("_in1")?, sym("_out")?);
    for (k, &(a, b)) in (0u32..).zip(args) {
        let (wa, wb) = (arith::f40_words(a), arith::f40_words(b));
        for (i, (x, y)) in (0u32..).zip(wa.into_iter().zip(wb)) {
            poke(&mut s, in0 + 2 * k + i, x);
            poke(&mut s, in1 + 2 * k + i, y);
        }
    }
    s.core.pc = sym("_start")?;
    let mut bus = sharc::NullBus;
    let (mut steps, mut cycles) = (0u64, 0u64);
    while !s.core.idle {
        steps += 1;
        let step = s.step(&mut bus);
        cycles += step.map_err(|e| format!("stopped: {:?} at {:#x}", e, s.core.pc))? as u64;
        if steps > 50_000_000 {
            return Err(format!("timeout at pc {:#x}", s.core.pc));
        }
    }
    if simrun::read_dm32(&mut s, sym("__sharc_exit_code")?) != Some(7) {
        return Err("exit code".into());
    }
    let mut word = |k: u32| simrun::read_dm32(&mut s, out + k).unwrap();
    let mut value = |k: u32| arith::f40_from_words(word(2 * k), word(2 * k + 1));
    Ok(((0..args.len() as u32).map(&mut value).collect(), cycles))
}

/// A 40-bit value from its sign, biased exponent and 32-bit significand.
fn pack(neg: bool, e: u64, m: u32) -> u64 {
    (neg as u64) << 39 | e << 31 | (m & 0x7FFF_FFFF) as u64
}

/// Special and boundary operands: zeros, infinities, NaNs, a denormal encoding, the
/// smallest and largest normal numbers, one and its neighbours.
const SPECIALS: [u64; 16] = [
    0,
    1 << 39,
    0x7F_8000_0000,
    0xFF_8000_0000,
    0x7F_C000_0000,
    0x7F_8000_0001,
    0xFF_FFFF_FFFF,
    0x00_0000_0001,
    0x80_7FFF_FFFF,
    0x00_8000_0000,
    0x00_8000_0001,
    0x7F_7FFF_FFFF,
    0xFF_7FFF_FFFF,
    0x3F_8000_0000,
    0x3F_8000_0001,
    0xBF_FFFF_FFFF,
];

/// A biased exponent: any, or next to either end.
fn exponent(r: &mut Rng) -> u64 {
    let x = r.next();
    match x % 4 {
        0 => 1 + (x >> 8) % 4,
        1 => 254 - (x >> 8) % 4,
        _ => 1 + (x >> 8) % 254,
    }
}

/// Division operands of a significand pair: exponents over the whole range (so quotients
/// overflow, flush and land on both limits), any signs.
fn div_operands(r: &mut Rng, (ma, mb): (u32, u32)) -> (u64, u64) {
    let (ea, x) = (exponent(r), r.next());
    let eb = match x % 4 {
        // the quotient's exponent next to the flush limit, next to overflow, or any
        0 => (ea + 125 + (x >> 8) % 4).clamp(1, 254),
        1 => (ea + 127).saturating_sub(254 + (x >> 8) % 4).clamp(1, 254),
        _ => exponent(r),
    };
    (
        pack(x >> 20 & 1 == 1, ea, ma),
        pack(x >> 21 & 1 == 1, eb, mb),
    )
}

/// The simulator's results of operation `sel` on `args` against `want`, chunk by chunk.
fn check_sim(sel: u32, args: &[(u64, u64)], cpu: Cpu, want: &dyn Fn(u64, u64) -> u64) {
    for chunk in args.chunks(CHUNK) {
        let (got, _) = simulate(sel, chunk, cpu).unwrap();
        for (&(a, b), g) in chunk.iter().zip(got) {
            assert_eq!(g, want(a, b), "{cpu:?} op {sel}: {a:010X}, {b:010X}");
        }
    }
}

fn chunks() -> usize {
    let v = std::env::var("SHARC_F40_EXACT_CHUNKS").ok();
    v.and_then(|v| v.parse().ok()).unwrap_or(8)
}

/// The quotient the model's significand gives for two normal operands, packed as the
/// routine packs it (overflow to infinity, flush to zero).
fn model_div(a: u64, b: u64) -> Option<u64> {
    let (ea, eb) = ((a >> 31) & 0xFF, (b >> 31) & 0xFF);
    if [ea, eb].iter().any(|e| *e == 0 || *e == 255) {
        return None;
    }
    let (ma, mb) = (a as u32 | 0x8000_0000, b as u32 | 0x8000_0000);
    let neg = (a ^ b) >> 39 & 1 == 1;
    let e = ea as i64 - eb as i64 + 127 - (ma < mb) as i64;
    Some(match e {
        ..=0 => pack(neg, 0, 0),
        255.. => pack(neg, 255, 0),
        _ => pack(neg, e as u64, div_steps(ma, mb, &recips).q),
    })
}

/// The same for the square root of a positive normal operand.
fn model_sqrt(a: u64) -> Option<u64> {
    let e = (a >> 31) & 0xFF;
    if a >> 39 != 0 || e == 0 || e == 255 {
        return None;
    }
    let q = sqrt_steps(a as u32 | 0x8000_0000, e & 1 == 1, &rsqrts).q;
    Some(pack(false, (e + 127) >> 1, q))
}

/// Both routines on a processor: every pair of specials, the hard cases at exponents of
/// both parities and both ends of the range, and the pseudo-random set.
fn routines_are_exact(cpu: Cpu) {
    let ext = FMode::EXT;
    let mut r = Rng(0x40F4_0E8A_0000_0007 + cpu.has_dp() as u64);
    let mut pairs: Vec<(u64, u64)> = SPECIALS
        .iter()
        .flat_map(|&a| SPECIALS.iter().map(move |&b| (a, b)))
        .collect();
    let random = chunks() * CHUNK;
    for c in div_cases(&mut r, random) {
        pairs.push(div_operands(&mut r, c));
    }
    for &(a, b) in &pairs {
        if let Some(m) = model_div(a, b) {
            assert_eq!(m, arith::fdiv(a, b, ext), "model {a:010X} / {b:010X}");
        }
    }
    check_sim(0, &pairs, cpu, &|a, b| arith::fdiv(a, b, ext));

    let mut roots: Vec<u64> = SPECIALS.to_vec();
    for (k, (m, odd)) in (0u64..).zip(sqrt_hard_cases()) {
        // an exponent of the wanted parity: next to either end of the range, or any
        let e = [2, 252, 2 * (1 + r.next() % 126)][(k % 3) as usize] - odd as u64;
        roots.push(pack(false, e, m));
    }
    for k in 0..random {
        roots.push(pack(k % 64 == 0, exponent(&mut r), r.sig()));
    }
    for e in 1..255 {
        roots.extend([pack(false, e, 1 << 31), pack(false, e, u32::MAX)]);
    }
    for &a in &roots {
        if let Some(m) = model_sqrt(a) {
            assert_eq!(m, arith::fsqrt(a, ext), "model sqrt {a:010X}");
        }
    }
    let args: Vec<(u64, u64)> = roots.iter().map(|&a| (a, 0)).collect();
    check_sim(1, &args, cpu, &|a, _| arith::fsqrt(a, ext));
    eprintln!(
        "{cpu:?}: {} divisions, {} square roots",
        pairs.len(),
        roots.len()
    );
}

/// `__sharc_fdiv40` and `__sharc_fsqrt40` on the adsp-2146x give `sir::arith`'s correctly
/// rounded bits.
// TRLC-LINKS: REQ-TC-1580, REQ-TC-1581
#[test]
fn routines_are_exact_adsp2146x() {
    routines_are_exact(CPUS[0].0);
}

/// The same on the adsp-2156x.
// TRLC-LINKS: REQ-TC-1580, REQ-TC-1581
#[test]
fn routines_are_exact_adsp2156x() {
    routines_are_exact(CPUS[1].0);
}

/// Cycles per call, the call and return included: a run over 512 typical operands against
/// the run that copies them.
fn cycles_per_call(sel: u32, cpu: Cpu) -> f64 {
    let mut r = Rng(0xC1C1_E5E5_0000_0009);
    let args: Vec<(u64, u64)> = (0..512)
        .map(|_| {
            let (ea, eb) = (120 + r.next() % 16, 120 + r.next() % 16);
            (
                pack(false, ea, r.next() as u32),
                pack(false, eb, r.next() as u32),
            )
        })
        .collect();
    let base = simulate(2, &args, cpu).unwrap().1;
    let with = simulate(sel, &args, cpu).unwrap().1;
    (with as f64 - base as f64) / args.len() as f64
}

/// The routines stay within their cycle budgets (the C versions took about 350 and 450
/// cycles): 100 for a division and 82 for a square root on the adsp-2146x, 108 and 98 on
/// the adsp-2156x.
// TRLC-LINKS: REQ-TC-1583
#[test]
fn routines_stay_within_their_cycle_budgets() {
    for ((cpu, name), budget) in CPUS.into_iter().zip([(100.0, 82.0), (108.0, 98.0)]) {
        let (d, s) = (cycles_per_call(0, cpu), cycles_per_call(1, cpu));
        eprintln!("{name}: __sharc_fdiv40 {d:.1}, __sharc_fsqrt40 {s:.1} cycles per call");
        assert!(d <= budget.0, "{name}: division {d:.1} cycles");
        assert!(s <= budget.1, "{name}: square root {s:.1} cycles");
    }
}

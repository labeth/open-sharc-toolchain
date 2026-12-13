// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Loop bounds of the correction loops of `__sharc_fdiv` (at most 7) and `_sharc_fsqrt` (at
//! most 3). `__sharc_fdiv`: the loops (`.L__sharc_fdiv_lo` / `_hi`, only one
//! runs per call): the quotient estimate q0 is within 7 of the exact q = floor(ma 2^23 / mb),
//! so each loop's header runs at most 7 times (the bound sharc-wcet annotates; fv-wcet's
//! derivation: Goldschmidt with RND32 roundings, |eps| <= 6 2^-24 + 2^-28, q < 2^24, plus
//! the FIX rounding and the floor). The estimate is the assembly's sequence step for step
//! in `sir::arith` (FLOAT of ma, RECIPS of D = 1.mb, the PGR 11-41 sequence with two
//! Newton-Raphson steps rounded at the 32-bit boundary, FIX to nearest); rt_sim's
//! `float_division_many_cases` checks the final bits against the simulator.

use sir::arith::{self, FMode, FixMode, Round};

/// (q0 - q, the number of loop-header executions) for 24-bit significands with bit 23 set.
fn corrections(ma: u32, mb: u32) -> (i64, u32) {
    let ma = if ma < mb { ma << 1 } else { ma };
    let d = arith::f32_to_40(0x3F80_0000 | (mb & 0x7F_FFFF));
    let n = arith::ffloat(ma as i32, 0, Round::Nearest);
    let q0 = arith::fdiv_fast(n, d, FMode::ABI);
    let q0 = arith::ffix(q0, 0, FixMode::new(false, false, FMode::ABI)) as i32 as i64;
    let q = ((ma as u64) << 23) / mb as u64;
    let diff = q0 - q as i64;
    (diff, diff.unsigned_abs() as u32)
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn sig(&mut self) -> u32 {
        0x80_0000 | (self.next() as u32 & 0x7F_FFFF)
    }
}

fn worst(pairs: impl Iterator<Item = (u32, u32)>) -> (u32, (u32, u32)) {
    let mut w = (0, (0, 0));
    for (a, b) in pairs {
        let (_, c) = corrections(a, b);
        if c > w.0 {
            w = (c, (a, b));
        }
    }
    w
}

/// A random significand pair: the divisor random, the dividend equal to it, just below it
/// or random.
// TRLC-LINKS: REQ-TC-052
fn random_div_pair(r: &mut Rng) -> (u32, u32) {
    let b = r.sig();
    let a = match r.next() % 4 {
        0 => b,
        1 => (b.wrapping_sub((r.next() % 8) as u32)) | 0x80_0000,
        _ => r.sig(),
    };
    (a & 0xFF_FFFF, b)
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn fdiv_correction_loops_run_at_most_7_times() {
    let mut r = Rng(0xF00D_D1F1_0000_0007);
    let edges = [
        0x80_0000u32,
        0x80_0001,
        0xFF_FFFF,
        0xFF_FFFE,
        0xC0_0000,
        0xAA_AAAB,
        0xB5_04F3,
    ];
    let mut pairs: Vec<(u32, u32)> = edges
        .iter()
        .flat_map(|&a| edges.iter().map(move |&b| (a, b)))
        .collect();
    for _ in 0..200_000 {
        pairs.push(random_div_pair(&mut r));
    }
    let (c, at) = worst(pairs.into_iter());
    eprintln!(
        "worst correction count {} at {:06X} / {:06X}",
        c, at.0, at.1
    );
    assert!(c <= 7, "{} corrections for {:06X} / {:06X}", c, at.0, at.1);
}

/// Every divisor significand, with the dividend at both ends of its range and one random
/// value (about 25 million estimates; `cargo test --release -- --ignored`).
// TRLC-LINKS: REQ-TC-052
#[test]
#[ignore]
fn fdiv_correction_loops_every_divisor() {
    let mut r = Rng(0x5EED_0000_D1F1_0001);
    let w =
        worst((0x80_0000u32..0x100_0000).flat_map(|b| {
            [0x80_0000u32, 0xFF_FFFF, b, (b - 1) | 0x80_0000, r.sig()].map(|a| (a, b))
        }));
    eprintln!(
        "worst correction count {} at {:06X} / {:06X}",
        w.0, w.1 .0, w.1 .1
    );
    assert!(w.0 <= 7);
}

/// `_sharc_fsqrt`'s estimate q0 (rt.c, C compiled without fast-math, so every operation
/// rounds at the 32-bit boundary in source order) minus the exact q = floor(sqrt(m 2^j)),
/// for the 24-bit significand m (bit 23 set) and j in {23, 24}.
fn sqrt_corrections(m: u32, j: u32) -> i64 {
    let a = FMode::ABI;
    let c = |x: f32| arith::f32_to_40(x.to_bits());
    let mul = |x, y| arith::fmul(x, y, a);
    let y = arith::f32_to_40(0x3F80_0000 | (m & 0x7F_FFFF));
    let mut rs = arith::fsub(c(1.292_893_2), mul(c(0.292_893_22), y), a);
    for _ in 0..3 {
        let t = mul(mul(mul(c(0.5), y), rs), rs);
        rs = mul(rs, arith::fsub(c(1.5), t, a));
    }
    let mut sq = mul(y, rs);
    if j == 24 {
        // rt.c: 1.4142135f, the same f32 as SQRT_2 (0x3FB504F3)
        sq = mul(sq, c(std::f32::consts::SQRT_2));
    }
    let q0 = arith::ffix(mul(sq, c(8_388_608.0)), 0, FixMode::new(true, false, a)) as i32 as i64;
    let n = (m as u64) << j;
    let mut q = (n as f64).sqrt() as u64;
    while q * q > n {
        q -= 1;
    }
    while (q + 1) * (q + 1) <= n {
        q += 1;
    }
    q0 - q as i64
}

/// The largest |q0 - q| of `_sharc_fsqrt` over `cases` (m, j) and the first case reaching it.
// TRLC-LINKS: REQ-TC-052
fn worst_sqrt(cases: impl Iterator<Item = (u32, u32)>) -> (u64, (u32, u32)) {
    let mut w = (0, (0, 0));
    for (m, j) in cases {
        let d = sqrt_corrections(m, j).unsigned_abs();
        if d > w.0 {
            w = (d, (m, j));
        }
    }
    w
}

/// `_sharc_fsqrt`'s correction loops (`while (rem < 0)` / `while (rem >= 2q + 1)`, only one
/// iterates per call) run at most 3 times: |q0 - q| <= 3 (exhaustively, the ignored test
/// below; worst 3, first at m 85B761 with j 24).
#[test]
fn fsqrt_correction_loops_run_at_most_3_times() {
    let mut r = Rng(0x5097_0000_0000_0002);
    let ms = [
        0x80_0000u32,
        0x80_0001,
        0xFF_FFFF,
        0xFF_FFFE,
        0xB5_04F3,
        0xC0_0000,
    ];
    let cases = ms
        .iter()
        .copied()
        .chain((0..200_000).map(|_| r.sig()))
        .flat_map(|m| [(m, 23), (m, 24)]);
    let w = worst_sqrt(cases);
    eprintln!(
        "worst correction count {} at m {:06X} j {}",
        w.0, w.1 .0, w.1 .1
    );
    assert!(
        w.0 <= 3,
        "{} corrections at m {:06X} j {}",
        w.0,
        w.1 .0,
        w.1 .1
    );
}

/// Every input significand and both exponent parities: exhaustive over normal inputs
/// (`cargo test --release -- --ignored`).
// TRLC-LINKS: REQ-TC-052
#[test]
#[ignore]
fn fsqrt_correction_loops_every_input() {
    let w = worst_sqrt((0x80_0000u32..0x100_0000).flat_map(|m| [(m, 23), (m, 24)]));
    eprintln!(
        "worst correction count {} at m {:06X} j {}",
        w.0, w.1 .0, w.1 .1
    );
    assert!(w.0 <= 3);
}

/// The PGR 11-41 sequence (two Newton-Raphson steps, rounded at the 32-bit boundary) from a
/// given seed `s` instead of the RECIPS table: `sir::arith::fdiv_fast` step for step.
fn fast_with_seed(n: u64, d: u64, s: u64) -> u64 {
    let m = FMode::ABI;
    let two = arith::f32_to_40(2.0f32.to_bits());
    let d1 = arith::fmul(s, d, m);
    let n1 = arith::fmul(s, n, m);
    let r1 = arith::fsub(two, d1, m);
    let d2 = arith::fmul(r1, d1, m);
    let n2 = arith::fmul(r1, n1, m);
    let r2 = arith::fsub(two, d2, m);
    arith::fmul(r2, n2, m)
}

/// Seeds the documented accuracy allows for table interval `i` (divisors D in [d0, d1) =
/// [1 + i/128, 1 + (i+1)/128): the 7 fraction MSBs index the table, PGR 11-41): one value s
/// per interval with |s D - 1| <= 2^-8 for every D in it, i.e. s in [(1 - 2^-8)/d0,
/// (1 + 2^-8)/d1] (|s D - 1| is convex in D). Both ends of that window (rounded inwards to
/// f32) and six values between them; the simulator's table (the reciprocal of the interval's
/// midpoint) lies inside.
fn admissible_seeds(i: u32) -> Vec<u64> {
    let (d0, d1) = (1.0 + i as f64 / 128.0, 1.0 + (i + 1) as f64 / 128.0);
    let (lo, hi) = ((1.0 - 1.0 / 256.0) / d0, (1.0 + 1.0 / 256.0) / d1);
    assert!(lo < hi, "interval {i}: no seed meets the bound");
    let inward = |x: f64, up: bool| -> f32 {
        let f = x as f32;
        if up && (f as f64) < x {
            f32::from_bits(f.to_bits() + 1)
        } else if !up && (f as f64) > x {
            f32::from_bits(f.to_bits() - 1)
        } else {
            f
        }
    };
    let (a, b) = (inward(lo, true), inward(hi, false));
    let mut v: Vec<f32> = vec![a, b];
    v.extend((1..7).map(|k| (a as f64 + (b as f64 - a as f64) * k as f64 / 7.0) as f32));
    v.into_iter()
        .map(|f| arith::f32_to_40(f.to_bits()))
        .collect()
}

/// `__sharc_fdiv`'s q0 - q with seed `s`.
fn corrections_with_seed(ma: u32, mb: u32, s: u64) -> i64 {
    let ma = if ma < mb { ma << 1 } else { ma };
    let d = arith::f32_to_40(0x3F80_0000 | (mb & 0x7F_FFFF));
    let n = arith::ffloat(ma as i32, 0, Round::Nearest);
    let q = (((ma as u64) << 23) / mb as u64) as i64;
    let q0 = fast_with_seed(n, d, s);
    arith::ffix(q0, 0, FixMode::new(false, false, FMode::ABI)) as i32 as i64 - q
}

/// Divisor significands of table interval `i`: both ends, their neighbours and random ones.
fn interval_divisors(i: u32, r: &mut Rng, k: usize) -> Vec<u32> {
    let b0 = 0x80_0000 | (i << 16);
    let mut v = vec![b0, b0 + 1, b0 | 0xFFFF, (b0 | 0xFFFF) - 1];
    v.extend((0..k).map(|_| b0 | (r.next() as u32 & 0xFFFF)));
    v
}

/// The largest correction count of `__sharc_fdiv` for divisor `b`, every dividend of `az`
/// and every seed of `ss`, with the first (a, b, s) reaching it; the remainder must stay
/// exact (count below 2^7).
// TRLC-LINKS: REQ-TC-052
fn seed_worst(az: &[u32], b: u32, ss: &[u64]) -> (u32, (u32, u32, u64)) {
    let mut worst = (0u32, (0, 0, 0));
    for (a, s) in az.iter().flat_map(|&a| ss.iter().map(move |&s| (a, s))) {
        let c = corrections_with_seed(a, b, s).unsigned_abs() as u32;
        assert!(c < 128, "remainder not exact: {c} for {a:06X} / {b:06X}");
        if c > worst.0 {
            worst = (c, (a, b, s));
        }
    }
    worst
}

/// Table interval `i` for [`fdiv_exact_for_any_seed_within_8_bits`]: the number of its
/// admissible seeds and its worst correction count over its divisors (ends, neighbours,
/// 300 random) and their dividends (ends, the divisor, just below it, 8 random).
// TRLC-LINKS: REQ-TC-052
fn interval_worst(i: u32, r: &mut Rng) -> (usize, (u32, (u32, u32, u64))) {
    let ss = admissible_seeds(i);
    assert!(
        !ss.is_empty(),
        "interval {i}: no 8-bit seed meets the bound"
    );
    let mut worst = (0u32, (0, 0, 0));
    for b in interval_divisors(i, r, 300) {
        let mut az = vec![0x80_0000u32, 0xFF_FFFF, b, (b - 1) | 0x80_0000];
        az.extend((0..8).map(|_| r.sig()));
        let w = seed_worst(&az, b, &ss);
        if w.0 > worst.0 {
            worst = w;
        }
    }
    (ss.len(), worst)
}

/// `__sharc_fdiv` is exact for every seed table that meets the documented 8-bit accuracy,
/// not only the simulator's: its remainder `ma 2^23 - q0 mb` is exact in 32 bits while
/// |q0 - q| < 2^7 (mb < 2^24, so |r| < 2^31), and the correction loops then make q exact.
/// Checked for every admissible seed of every table interval; the loop count stays within
/// the sharc-wcet bound (7).
// TRLC-LINKS: REQ-TC-052
#[test]
fn fdiv_exact_for_any_seed_within_8_bits() {
    let mut r = Rng(0x5EED_A11F_0000_0008);
    let mut worst = (0u32, (0, 0, 0));
    let mut seeds = 0;
    for i in 0..128u32 {
        let (n, w) = interval_worst(i, &mut r);
        seeds += n;
        if w.0 > worst.0 {
            worst = w;
        }
    }
    eprintln!(
        "any seed ({seeds} seeds over 128 intervals): worst correction count {} at {:06X} / {:06X}",
        worst.0, worst.1 .0, worst.1 .1
    );
    assert!(worst.0 <= 7, "{} corrections", worst.0);
}

/// The largest error in ulp of `div.fast` over the dividends `az` divided by `bf` with
/// every seed of `ss` (each at most 4).
// TRLC-LINKS: REQ-TC-052
fn fast_ulps(bf: f32, az: &[f32], ss: &[u64]) -> u32 {
    let m = FMode::ABI;
    let mut worst = 0u32;
    for &a in az {
        let (n, d) = (
            arith::f32_to_40(a.to_bits()),
            arith::f32_to_40(bf.to_bits()),
        );
        let exact = arith::f40_to_32(arith::fdiv(n, d, m)) as i64;
        for &s in ss {
            let q = arith::f40_to_32(fast_with_seed(n, d, s)) as i64;
            let e = (q - exact).unsigned_abs() as u32;
            assert!(e <= 4, "{a} / {bf}: {e} ulp");
            worst = worst.max(e);
        }
    }
    worst
}

/// `div.fast` (-ffast-math) with any seed table that meets the documented accuracy stays
/// within 4 ulp of the correctly rounded quotient (3 with the simulator's table, sir::arith
/// fast_division_within_three_ulp; a seed at the edge of the 2^-8 bound reaches 4, e.g.
/// 1.305674 / 1.342775). Its exact bits depend on the silicon's table, which is not
/// published: code that needs reproducible bits must not use -ffast-math division.
// TRLC-LINKS: REQ-TC-052
#[test]
fn div_fast_within_four_ulp_for_any_seed() {
    let mut r = Rng(0xFA57_0000_0000_0003);
    let mut worst = 0u32;
    for i in 0..128u32 {
        let ss = admissible_seeds(i);
        for b in interval_divisors(i, &mut r, 300) {
            let bf = f32::from_bits(0x3F80_0000 | (b & 0x7F_FFFF));
            let mut az = vec![1.0f32, f32::from_bits(0x3FFF_FFFF), bf];
            az.extend((0..8).map(|_| f32::from_bits(0x3F80_0000 | (r.next() as u32 & 0x7F_FFFF))));
            worst = worst.max(fast_ulps(bf, &az, &ss));
        }
    }
    eprintln!("div.fast, any seed: worst {worst} ulp");
}

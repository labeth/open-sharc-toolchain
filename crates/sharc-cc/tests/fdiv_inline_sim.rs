// ENGMODEL-OWNER-UNIT: FU-TC-CC
// SPDX-License-Identifier: GPL-3.0-or-later
//! The exact inline `f32` division and square root (crate::isel's fdiv module), compiled at
//! -O2 and run in the `sharc` simulator, against `sir::arith::fdiv` / `fsqrt` (the run-time
//! routines' definition) bit for bit. Cases (design study research/compiler-ideas/fdiv):
//! the study's 20000-case simulator comparison (same generator), every special class
//! against every class, dividends next to a rounding midpoint (|A 2^(k+1) - (2q+1) B| <= 3,
//! the host model's `div-mid`) for divisors spread over the significand range, every
//! exponent against the edge exponents, and square roots of significands spread over both
//! exponent parities at the range ends. Each division runs inside a hardware loop (the
//! special-operand stub is called from the loop body) and in a function of its own in
//! external memory.

mod simrun;
use sir::arith::{f32_to_40, f40_to_32, fdiv, fsqrt, FMode};

fn want_div(a: u32, b: u32) -> u32 {
    f40_to_32(fdiv(f32_to_40(a), f32_to_40(b), FMode::ABI))
}

fn want_sqrt(x: u32) -> u32 {
    f40_to_32(fsqrt(f32_to_40(x), FMode::ABI))
}

fn words(v: impl Iterator<Item = u32>) -> String {
    v.map(|x| format!("0x{:X}u", x))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Runs `a / b` for every pair at -O2, in a hardware loop (`q`) and through a function that
/// is not inlined and runs from external memory (`r`: two instructions of MODE1 effect
/// latency), and compares both with sir::arith::fdiv.
fn check_div(pairs: &[(u32, u32)]) {
    for chunk in pairs.chunks(4000) {
        let n = chunk.len();
        let src = format!(
            "union u {{ unsigned w; float f; }};\n\
             union u xa[{n}] = {{ {} }};\nunion u xb[{n}] = {{ {} }};\n\
             union u q[{n}], r[{n}];\n\
             __attribute__((noinline, section(\".exttext\"))) float div1(float a, float b) {{ return a / b; }}\n\
             int main(void) {{\n\
               for (int k = 0; k < {n}; k++) q[k].f = xa[k].f / xb[k].f;\n\
               for (int k = 0; k < {n}; k++) r[k].f = div1(xa[k].f, xb[k].f);\n\
               return 0; }}\n",
            words(chunk.iter().map(|p| p.0)),
            words(chunk.iter().map(|p| p.1))
        );
        let (_, cycles, mut s, exe) = simrun::run_c_program(&[("d.c", &src)]).unwrap();
        eprintln!("{} divisions (twice): {} cycles", n, cycles);
        let sym = |x: &str| exe.symbols.iter().find(|y| y.name == x).unwrap().value;
        let (q, r) = (sym("_q"), sym("_r"));
        for (k, (a, b)) in chunk.iter().enumerate() {
            let w = want_div(*a, *b);
            let got_q = simrun::read_dm32(&mut s, q + k as u32).unwrap();
            let got_r = simrun::read_dm32(&mut s, r + k as u32).unwrap();
            assert_eq!(got_q, w, "loop: {:08X} / {:08X}", a, b);
            assert_eq!(got_r, w, "call: {:08X} / {:08X}", a, b);
        }
    }
}

fn check_sqrt(xs: &[u32]) {
    for chunk in xs.chunks(6000) {
        let n = chunk.len();
        let src = format!(
            "#include <math.h>\nunion u {{ unsigned w; float f; }};\n\
             union u xa[{n}] = {{ {} }};\nunion u q[{n}], r[{n}];\n\
             __attribute__((noinline, section(\".exttext\"))) float sq1(float x) {{ return sqrtf(x); }}\n\
             int main(void) {{\n\
               for (int k = 0; k < {n}; k++) q[k].f = sqrtf(xa[k].f);\n\
               for (int k = 0; k < {n}; k++) r[k].f = sq1(xa[k].f);\n\
               return 0; }}\n",
            words(chunk.iter().copied())
        );
        let (_, cycles, mut s, exe) = simrun::run_c_program(&[("s.c", &src)]).unwrap();
        eprintln!("{} square roots (twice): {} cycles", n, cycles);
        let sym = |x: &str| exe.symbols.iter().find(|y| y.name == x).unwrap().value;
        let (q, r) = (sym("_q"), sym("_r"));
        for (k, x) in chunk.iter().enumerate() {
            let w = want_sqrt(*x);
            let got_q = simrun::read_dm32(&mut s, q + k as u32).unwrap();
            let got_r = simrun::read_dm32(&mut s, r + k as u32).unwrap();
            assert_eq!(got_q, w, "loop: sqrt {:08X}", x);
            assert_eq!(got_r, w, "call: sqrt {:08X}", x);
        }
    }
}

/// The study's generator (repro/fdiv_inline_asm.c): LCG 1664525 / 1013904223.
struct Lcg(u32);
impl Lcg {
    fn next(&mut self) -> u32 {
        self.0 = self.0.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        self.0
    }
}

const SPECIALS: [u32; 10] = [
    0,
    0x8000_0000,
    1,
    0x8000_0001,
    0x7F80_0000,
    0xFF80_0000,
    0x7FC0_0000,
    0x7F7F_FFFF,
    0x0080_0000,
    0x7F00_0000,
];

/// One value of each class and sign: zeros, denormals, normals (small, 1, large), the
/// extremes, infinities, NaNs.
const CLASSES: [u32; 20] = [
    0,
    0x8000_0000,
    1,
    0x807F_FFFF,
    0x0080_0000,
    0x8080_0001,
    0x3F80_0000,
    0xBFC0_0000,
    0x0100_0000,
    0x7E80_0000,
    0x7F7F_FFFF,
    0xFF7F_FFFF,
    0x3EAA_AAAB,
    0x4049_0FDB,
    0x7F80_0000,
    0xFF80_0000,
    0x7FC0_0000,
    0xFFFF_FFFF,
    0x7F80_0001,
    0x0000_0100,
];

// TRLC-LINKS: REQ-TC-056, REQ-TC-070
#[test]
fn inline_division_study_cases() {
    let mut g = Lcg(12345);
    let mut pairs = Vec::new();
    for i in 0..20000u32 {
        let mut a = g.next();
        let x = g.next();
        let y = g.next();
        let mut b = x ^ (y >> 7);
        if i & 3 == 1 {
            a = (a & 0x807F_FFFF) | ((100 + (g.next() >> 26)) << 23);
            b = (b & 0x807F_FFFF) | ((100 + (g.next() >> 26)) << 23);
        }
        if i & 15 == 2 {
            a = SPECIALS[((g.next() >> 8) % 10) as usize];
        }
        if i & 15 == 3 {
            b = SPECIALS[((g.next() >> 8) % 10) as usize];
        }
        if i & 31 == 4 {
            a = SPECIALS[((g.next() >> 8) % 10) as usize];
            b = SPECIALS[((g.next() >> 8) % 10) as usize];
        }
        pairs.push((a, b));
    }
    check_div(&pairs);
}

// TRLC-LINKS: REQ-TC-056, REQ-TC-070
#[test]
fn inline_division_every_class_pair() {
    let mut pairs = Vec::new();
    for a in CLASSES {
        for b in CLASSES {
            pairs.push((a, b));
        }
    }
    check_div(&pairs);
}

/// x with x * b = 1 modulo 2^bits, b odd (Newton's iteration for the 2-adic inverse).
fn inv_mod(b: u64, bits: u32) -> u64 {
    let mut x = b;
    for _ in 0..6 {
        x = x.wrapping_mul(2u64.wrapping_sub(b.wrapping_mul(x)));
    }
    x & ((1u64 << bits) - 1)
}

/// Significand pairs (A, B) in [2^23, 2^24) with A 2^(k+1) - (2q+1) B = d for |d| <= 3,
/// k = 24 if A < B else 23: the quotients next to a rounding midpoint.
fn near_midpoint(b: u64) -> Vec<(u32, u32)> {
    let g = b.trailing_zeros();
    let ds = [-3i64, -2, -1, 1, 2, 3];
    let ds = ds
        .into_iter()
        .filter(|d| d.unsigned_abs().trailing_zeros() == g);
    ds.flat_map(|d| [23u32, 24].map(|k| midpoint_dividends(b, d, k)))
        .flatten()
        .map(|a| (a as u32, b as u32))
        .collect()
}

/// The significands A for divisor `b`, offset `d` and scale `k` (see [`near_midpoint`]):
/// x B = A 2^(k+1) - d with x = 2q + 1 odd, so x = -d / B modulo 2^(k+1-g) (g = v2(B) = v2(d)).
fn midpoint_dividends(b: u64, d: i64, k: u32) -> Vec<u64> {
    let g = b.trailing_zeros();
    let m = 1u64 << (k + 1);
    let mb = m >> g;
    let x0 = ((d >> g).rem_euclid(mb as i64) as u64)
        .wrapping_neg()
        .wrapping_mul(inv_mod(b >> g, k + 1 - g))
        & (mb - 1);
    let xs = (0..).map(|j| x0 + j * mb).take_while(|x| *x < 1 << 25);
    xs.filter(|x| *x > 1 << 24)
        .map(|x| x as i128 * b as i128 + d as i128)
        .filter(|num| num % m as i128 == 0)
        .map(|num| (num / m as i128) as u64)
        .filter(|a| (1 << 23..1 << 24).contains(a) && (*a < b) == (k == 24))
        .collect()
}

// TRLC-LINKS: REQ-TC-056, REQ-TC-070
#[test]
fn inline_division_near_midpoints() {
    let mut g = Lcg(0x5EED);
    let mut pairs = Vec::new();
    // (exponent of a, exponent of b): mid range, the underflow and the overflow edges
    let exps = [(127u32, 127u32), (3, 129), (254, 128), (1, 127), (130, 3)];
    let mut n = 0u32;
    for j in 0..2048u64 {
        let b = (1 << 23) + j * 4095 + (g.next() as u64 & 7);
        for (a, bs) in near_midpoint(b) {
            let (ea, eb) = exps[n as usize % exps.len()];
            let sa = (g.next() & 0x8000_0000) | (ea << 23) | (a & 0x7F_FFFF);
            let sb = (g.next() & 0x8000_0000) | (eb << 23) | (bs & 0x7F_FFFF);
            pairs.push((sa, sb));
            n += 1;
        }
    }
    assert!(pairs.len() > 3000, "{} midpoint cases", pairs.len());
    check_div(&pairs);
}

// TRLC-LINKS: REQ-TC-056, REQ-TC-070
#[test]
fn compact_speed_division_21371() {
    let mut pairs: Vec<_> = CLASSES
        .into_iter()
        .flat_map(|a| CLASSES.map(|b| (a, b)))
        .collect();
    pairs.extend(
        (0..128)
            .flat_map(|j| near_midpoint(0x800001 + j * 65536))
            .map(|(a, b)| (0xbf00_0000 | a, 0x3f00_0000 | b)),
    );
    let n = pairs.len();
    let src = format!(
        "union u {{ unsigned w; float f; }};\n\
         union u a[{n}] = {{ {} }}, b[{n}] = {{ {} }}, q[{n}];\n\
         #pragma optimize_for_speed\n\
         int main(void) {{\n\
           for (int i = 0; i < {n}; ++i) q[i].f = a[i].f / b[i].f;\n\
           return 0; }}",
        words(pairs.iter().map(|p| p.0)),
        words(pairs.iter().map(|p| p.1)),
    );
    let opts = sharc_cc::driver::parse_args(&["-mcpu=adsp-21371".into(), "-Os".into()]).unwrap();
    // Exercise the same midpoint and special operands through the -Os helper.
    let callable = src.replace("#pragma optimize_for_speed", "");
    for program in [&src, &callable] {
        let (_, _, mut s, exe) = simrun::run_c_program_opts(&[("d.c", program)], &opts).unwrap();
        let q = exe.symbols.iter().find(|s| s.name == "_q").unwrap().value;
        for (i, &(a, b)) in pairs.iter().enumerate() {
            let got = simrun::read_dm32(&mut s, q + i as u32).unwrap();
            assert_eq!(got, want_div(a, b), "{a:08X} / {b:08X}");
        }
    }
}

// TRLC-LINKS: REQ-TC-056, REQ-TC-070
#[test]
fn inline_division_exponent_edges() {
    let mut g = Lcg(0xE0E0);
    let edges = [
        0u32, 1, 2, 3, 24, 63, 64, 125, 126, 127, 128, 129, 130, 190, 252, 253, 254, 255,
    ];
    let mut pairs = Vec::new();
    for e in 0..256u32 {
        for f in edges {
            let a = (g.next() & 0x807F_FFFF) | (e << 23);
            let b = (g.next() & 0x807F_FFFF) | (f << 23);
            pairs.push((a, b));
            pairs.push((b, a));
        }
    }
    check_div(&pairs);
}

// TRLC-LINKS: REQ-TC-056, REQ-TC-070
#[test]
fn inline_sqrt_cases() {
    let mut g = Lcg(12345);
    let mut xs: Vec<u32> = CLASSES.to_vec();
    xs.extend(SPECIALS);
    xs.extend(sqrt_random(&mut g));
    xs.extend(sqrt_range_ends(&mut g));
    // exact squares and their neighbours
    for k in 0..1000u32 {
        let s = (4096 + k * 3) as f32;
        let b = (s * s).to_bits();
        xs.extend([b - 1, b, b + 1]);
    }
    check_sqrt(&xs);
}

/// The study's generator (repro/fsqrt_inline_asm.c style): random bits, half of them with
/// mid-range exponents.
fn sqrt_random(g: &mut Lcg) -> Vec<u32> {
    (0..8000u32)
        .map(|i| {
            let x = g.next();
            if i & 1 == 1 {
                (x & 0x807F_FFFF) | ((64 + (g.next() >> 25)) << 23)
            } else {
                x
            }
        })
        .collect()
}

/// Significands spread over both exponent parities at both ends of the range.
fn sqrt_range_ends(g: &mut Lcg) -> Vec<u32> {
    let mut v = Vec::new();
    for e in [1u32, 2, 127, 128, 253, 254] {
        v.extend((0..2048u32).map(|k| (e << 23) | (k * 4096 + (g.next() & 4095))));
    }
    v
}

/// Where a division is inline: at -O2 in a loop and on every path of a function; a call of
/// the run-time routine at -Os and on a conditional path outside loops.
// TRLC-LINKS: REQ-TC-056
#[test]
fn inline_or_call() {
    let asm = |src: &str, size: bool| {
        let o = sharc_cc::driver::Opts {
            opt_size: size,
            ..Default::default()
        };
        sharc_cc::driver::to_asm(src, "d.c", &o).unwrap()
    };
    let straight = "float f(float a, float b) { return a / b; }\n";
    let looped =
        "float q[64];\nvoid f(float d) { for (int k = 0; k < 64; k++) q[k] = q[k] / d; }\n";
    let cond = "float f(float a, float b) { if (a > 1.0f) return a / b; return a; }\n";
    for (src, inline) in [(straight, true), (looped, true), (cond, false)] {
        let o2 = asm(src, false);
        assert_eq!(!o2.contains("__sharc_fdiv"), inline, "{}", o2);
        assert_eq!(o2.contains("RECIPS"), inline, "{}", o2);
        assert!(asm(src, true).contains("__sharc_fdiv"), "-Os: {}", src);
    }
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Exact square root and unsigned conversion on the two classic audio DSPs.

use sharc_cc::driver::parse_args;
use sir::arith::{self, FMode};

// TRLC-LINKS: REQ-TC-056
#[test]
fn approximate_sqrt_is_a_separate_opt_in() {
    let src = "#include <math.h>\nfloat root(float x) { return sqrtf(x); }";
    for (flags, relaxed) in [
        (vec![], false),
        (vec!["-ffast-math"], false),
        (vec!["-fapprox-sqrt"], true),
        (vec!["-fapprox-sqrt", "-fno-approx-sqrt"], false),
    ] {
        let args = flags.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let opts = parse_args(&args).unwrap();
        let sir = sharc_cc::driver::to_sir(src, "root.c", &opts).unwrap();
        assert_eq!(sir.to_string().contains("sqrt.fast"), relaxed, "{flags:?}");
        let asm = sharc_cc::driver::to_asm(src, "root.c", &opts).unwrap();
        assert_eq!(!asm.contains("BIT CLR MODE1"), relaxed, "{flags:?}\n{asm}");
        for src in [
            "func @_root(f32) -> f32 export {\nbb0(%0: f32):\n%1: f32 = sqrt %0\nret %1\n}\n",
            "extern func @_sqrtf(f32) -> f32\nfunc @_root(f32) -> f32 export {\nbb0(%0: f32):\n%1: f32 = call @_sqrtf(%0)\nret %1\n}\n",
        ] {
            let mut args = args.clone();
            args.push("root.sir".into());
            let opts = parse_args(&args).unwrap();
            let module = sharc_cc::driver::to_sir(src, "root.sir", &opts).unwrap();
            assert_eq!(module.to_string().contains("sqrt.fast"), relaxed, "{flags:?}\n{module}");
        }
    }
}

// TRLC-LINKS: REQ-TC-052
/// Both sides of integer-to-float rounding midpoints, including the carry to 2^32.
fn conversion_midpoints() -> impl Iterator<Item = u32> {
    (24..32).flat_map(|shift| {
        (0..=258).flat_map(move |delta| {
            let power = 1u32 << shift;
            [power.wrapping_add(delta), power.wrapping_sub(delta)]
        })
    })
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-056
/// Every exponent, positive and negative, plus NaNs and signed subnormals.
fn float_classes() -> impl Iterator<Item = u32> {
    (0..256).flat_map(|exp| {
        [0, 1, 0x3f_ffff, 0x7f_fffe, 0x7f_ffff]
            .into_iter()
            .flat_map(move |mant| [(exp << 23) | mant, 0x8000_0000 | (exp << 23) | mant])
    })
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-056
/// The elements of a C initializer for `words`.
fn initializer(words: &[u32]) -> String {
    words
        .iter()
        .map(|w| format!("{w}u"))
        .collect::<Vec<_>>()
        .join(",")
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-056
fn address(exe: &sharc_obj::Object, name: &str) -> u32 {
    exe.symbols.iter().find(|s| s.name == name).unwrap().value
}

// TRLC-LINKS: REQ-TC-056
/// The exact root of a binary32 encoding, as the ABI defines it.
fn exact_root(w: u32) -> u32 {
    arith::f40_to_32(arith::fsqrt(arith::f32_to_40(w), FMode::ABI))
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-056
#[test]
fn sqrt_and_unsigned_conversion_bits_and_cycles() {
    let mut words = vec![0, 1, u32::MAX, 0x8000_0000, 0x7fff_ffff];
    words.extend(conversion_midpoints());
    words.extend(float_classes());
    let n = words.len();
    let data = initializer(&words);
    let main = format!(
        "unsigned input[{n}] __attribute__((section(\".ext\"))) = {{{data}}};
         unsigned converted[{n}] __attribute__((section(\".extbss\")));
         unsigned rooted[{n}] __attribute__((section(\".extbss\")));
         void process(void);
         int main(void) {{ int a,b;
           __asm volatile (\"%0 = emuclk;\" : \"=r\" (a));
           process();
           __asm volatile (\"%0 = emuclk;\" : \"=r\" (b));
           return b-a;
         }}"
    );
    let kernel = format!(
        "#include <math.h>
         extern unsigned input[{n}], converted[{n}], rooted[{n}];
         void process(void) {{
           for (int i=0; i<{n}; ++i) {{
             union {{ unsigned u; float f; }} x, y, z;
             x.u=input[i]; y.f=(float)x.u; z.f=sqrtf(x.f);
             converted[i]=y.u; rooted[i]=z.u;
           }}
         }}"
    );
    for cpu in ["21371", "21489"] {
        let opts = parse_args(&[format!("-mcpu=adsp-{cpu}"), "-O2".into()]).unwrap();
        let (cycles, _, mut sim, exe) = sharc_bench::simrun::run_c_program_opts(
            &[("main.c", &main), ("kernel.c", &kernel)],
            &opts,
        )
        .unwrap();
        eprintln!("{cpu}: {n} sqrt/conversion pairs: {cycles} cycles");
        // The budget includes external-memory accesses and exceptional-operand fixups,
        // while rejecting extra conversion setup or another reciprocal-root multiply.
        assert!(cycles <= n as u32 * 51 + 128, "{cpu}: {cycles}");
        let (converted, rooted) = (address(&exe, "_converted"), address(&exe, "_rooted"));
        for (i, &w) in words.iter().enumerate() {
            let mut word = |base| sharc_bench::simrun::read_dm32(&mut sim, base + i as u32);
            let results = [word(converted), word(rooted)];
            let expected = [(w as f32).to_bits(), exact_root(w)].map(Some);
            assert_eq!(results, expected, "{cpu}: conversion and sqrt of {w:08x}");
        }
    }
}

/// The values of [`clamped_indices_keep_nan_and_unsigned_boundaries`]: seven inputs clamped to
/// 8190, to 2^31 and not at all.
const CLAMPED: [[u32; 7]; 3] = [
    [0, 3, 8190, 8190, u32::MAX, 8190, 8190],
    [
        0,
        3,
        0x7fff_ff80,
        0x8000_0000,
        u32::MAX,
        0x8000_0000,
        0x8000_0000,
    ],
    [
        0xffff_fffc,
        3,
        0x7fff_ff80,
        0x8000_0000,
        u32::MAX,
        0xffff_ff00,
        0x7fff_ffff,
    ],
];

// TRLC-LINKS: REQ-TC-052
#[test]
fn clamped_indices_keep_nan_and_unsigned_boundaries() {
    let src = r#"
        #include <math.h>
        volatile unsigned bits[] = {0xc0800000u, 0x40700000u, 0x4effffffu, 0x4f000000u,
                                    0x7fc00000u, 0x4f7fffffu, 0x4f800000u};
        float output[21];
        int main(void) {
            for (int i = 0; i < 7; ++i) {
                union { float f; unsigned u; } x;
                x.u = bits[i];
                float lo = __builtin_fmax(x.f, 0.f);
                output[i] = (float)(unsigned)__builtin_fmin(lo, 8190.f);
                output[i+7] = (float)(unsigned)__builtin_fmin(lo, 0x1p31f);
                output[i+14] = (float)(unsigned)x.f;
            }
            return 0;
        }"#;
    for cpu in ["21371", "21489"] {
        let opts = parse_args(&[format!("-mcpu=adsp-{cpu}"), "-O2".into()]).unwrap();
        let (_, _, mut sim, exe) =
            sharc_bench::simrun::run_c_program_opts(&[("main.c", src)], &opts).unwrap();
        let base = address(&exe, "_output");
        for (i, n) in CLAMPED.into_iter().flatten().enumerate() {
            assert_eq!(
                sharc_bench::simrun::read_dm32(&mut sim, base + i as u32),
                Some((n as f32).to_bits()),
                "{cpu}: {i}"
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-621
#[test]
fn scaled_root_bits_keep_the_unsigned_sign_bit() {
    let src = r#"
        #include <math.h>
        volatile float input[] = {0.0f, -0.0f, -1.0f, 2.0f, 1.0f};
        float output[5];
        int main(void) {
            for (int i = 0; i < 5; ++i) {
                union { float f; unsigned u; } x;
                x.f = sqrtf(input[i]);
                output[i] = (float)x.u * 0x1p-23f;
            }
            return 0;
        }"#;
    for cpu in ["21371", "21489"] {
        let opts = parse_args(&[format!("-mcpu=adsp-{cpu}"), "-O2".into()]).unwrap();
        let (_, _, mut sim, exe) =
            sharc_bench::simrun::run_c_program_opts(&[("main.c", src)], &opts).unwrap();
        let at = exe
            .symbols
            .iter()
            .find(|s| s.name == "_output")
            .unwrap()
            .value;
        for (i, bits) in [
            0u32,
            0x8000_0000,
            u32::MAX,
            2f32.sqrt().to_bits(),
            1f32.to_bits(),
        ]
        .into_iter()
        .enumerate()
        {
            assert_eq!(
                sharc_bench::simrun::read_dm32(&mut sim, at + i as u32),
                Some((bits as f32 / 8388608.0).to_bits()),
                "{cpu}: {bits:08x}"
            );
        }
    }
}

/// The emitted normal-path sequence, including the exact integer rounding correction.
/// Power-of-two scaling leaves its rounding decisions unchanged; both exponent parities
/// therefore cover every normal significand. The simulator test also checks exponent ends.
fn check_sqrt_estimate(bits: u32) {
    use arith::{Boundary, Round};
    let x = arith::f32_to_40(bits);
    let half = arith::f32_to_40(0x3f00_0000);
    let three = arith::f32_to_40(0x4040_0000);
    let mul = |a, b| arith::fmul(a, b, FMode::EXT);
    let mut y = arith::frsqrts(x, Boundary::B40);
    for _ in 0..2 {
        let g = mul(x, y);
        let t = mul(g, y);
        y = mul(mul(half, y), arith::fsub(three, t, FMode::EXT));
    }
    let g = mul(x, y);
    let t = mul(g, y);
    let est = mul(mul(half, g), arith::fsub(three, t, FMode::EXT));
    let rounded = arith::frnd(est, Round::Nearest);
    let q = arith::fmant(rounded, Boundary::B32) >> 8;
    let n = bits << (24 - ((bits >> 23) & 1));
    let t = n.wrapping_sub(q.wrapping_mul(q)) as i32;
    let mut result = arith::f40_to_32(rounded);
    result += u32::from(t > q as i32);
    result -= u32::from(t + q as i32 <= 0);
    assert_eq!(result, f32::from_bits(bits).sqrt().to_bits(), "{bits:08x}");
}

// TRLC-LINKS: REQ-TC-056
#[test]
fn sqrt_estimate_both_parities() {
    for mant in (0..0x80_0000).step_by(509) {
        for exp in [1, 2, 127, 128, 253, 254] {
            check_sqrt_estimate((exp << 23) | mant);
        }
    }
}

// TRLC-LINKS: REQ-TC-056
#[test]
#[ignore = "exhaustive normal significands; run explicitly"]
fn sqrt_estimate_every_significand() {
    for mant in 0..0x80_0000 {
        for exp in [127, 128] {
            check_sqrt_estimate((exp << 23) | mant);
        }
    }
}

// TRLC-LINKS: REQ-TC-056
#[test]
fn sqrt_scalar_latency() {
    scalar_latency(false);
}

// TRLC-LINKS: REQ-TC-056
#[test]
fn approximate_sqrt_scalar_latency() {
    scalar_latency(true);
}

fn scalar_latency(relaxed: bool) {
    let main = r#"
        float input = 2.0f, output;
        float root(float); float identity(float);
        unsigned timing[4];
        #define CLOCK(t) __asm volatile ("%0 = emuclk;" : "=r" (t))
        int main(void) {
            unsigned a,b,c,d;
            CLOCK(a); output = identity(input); CLOCK(b);
            CLOCK(c); output = root(input); CLOCK(d);
            timing[0]=a; timing[1]=b; timing[2]=c; timing[3]=d;
            return (d-c)-(b-a);
        }
    "#;
    let kernel = "#include <math.h>\nfloat root(float x) { return sqrtf(x); }\nfloat identity(float x) { return x; }";
    for cpu in ["21371", "21489"] {
        let mut args = vec![format!("-mcpu=adsp-{cpu}"), "-O2".into()];
        if relaxed {
            args.push("-fapprox-sqrt".into());
        }
        let opts = parse_args(&args).unwrap();
        let (cycles, _, sim, exe) =
            sharc_bench::simrun::run_c_program_opts(&[("main.c", main), ("root.c", kernel)], &opts)
                .unwrap();
        let addr = |name: &str| exe.symbols.iter().find(|s| s.name == name).unwrap().value;
        assert_eq!(
            sim.read_dm32(addr("_output")),
            Some(if relaxed {
                arith::f40_to_32(arith::fsqrt_fast(arith::f32_to_40(2.0f32.to_bits())))
            } else {
                2.0f32.sqrt().to_bits()
            })
        );
        // This measures the scalar arithmetic and its register saves/restores, net of
        // the same ABI call and measurement overhead for a float identity function.
        assert!(cycles <= if relaxed { 27 } else { 40 }, "{cpu}: {cycles}");
        let t: Vec<_> = (0..4)
            .map(|i| sim.read_dm32(addr("_timing") + i).unwrap())
            .collect();
        eprintln!(
            "{cpu}: scalar sqrt relaxed={relaxed}: {cycles} net cycles; {} root / {} identity raw",
            t[3] - t[2],
            t[1] - t[0]
        );
    }
}

// TRLC-LINKS: REQ-TC-056
/// The approximate root of `w`: within the error bound for positive normal numbers, exact
/// otherwise.
fn approximate_root(w: u32) -> u32 {
    let root = arith::f40_to_32(arith::fsqrt_fast(arith::f32_to_40(w)));
    if w.wrapping_sub(0x0080_0000) <= 0x7eff_ffff {
        let exact = f64::from(f32::from_bits(w)).sqrt();
        let error = (f64::from(f32::from_bits(root)) / exact - 1.0).abs();
        assert!(error < 2f64.powi(-21), "{w:08x}: {error}");
    } else {
        assert_eq!(root, exact_root(w));
    }
    root
}

// TRLC-LINKS: REQ-TC-056
#[test]
fn approximate_sqrt_simulator_classes() {
    let words: Vec<u32> = float_classes().collect();
    let expected: Vec<u32> = words.iter().map(|&w| approximate_root(w)).collect();
    let n = words.len();
    let data = initializer(&words);
    let main = format!(
        "unsigned input[{n}] __attribute__((section(\".ext\"))) = {{{data}}};
         unsigned output[{n}] __attribute__((section(\".extbss\")));
         void process(void); int main(void) {{ process(); return 0; }}"
    );
    let kernel = format!(
        "#include <math.h>
         extern unsigned input[{n}], output[{n}];
         void process(void) {{ for (int i=0;i<{n};++i) {{
           union {{ unsigned u; float f; }} x,y; x.u=input[i];
           y.f=sqrtf(x.f); output[i]=y.u;
         }} }}"
    );
    for cpu in ["21371", "21489"] {
        for mode in ["-O2", "-Os"] {
            let opts = parse_args(&[
                format!("-mcpu=adsp-{cpu}"),
                mode.into(),
                "-fapprox-sqrt".into(),
            ])
            .unwrap();
            let (_, _, mut sim, exe) = sharc_bench::simrun::run_c_program_opts(
                &[("main.c", &main), ("root.c", &kernel)],
                &opts,
            )
            .unwrap();
            let out = address(&exe, "_output");
            let got: Vec<u32> = (out..out + n as u32)
                .map(|a| sharc_bench::simrun::read_dm32(&mut sim, a).unwrap())
                .collect();
            assert_eq!(got, expected, "{cpu} {mode}");
        }
    }
}

// TRLC-LINKS: REQ-TC-056
/// The root of `x` by the ordered binary32 operations from an estimate `y` of its reciprocal.
fn refined_root(x: f32, mut y: f32) -> f32 {
    for _ in 0..2 {
        let g = x * y;
        let t = g * y;
        let hy = 0.5 * y;
        let r = 3.0 - t;
        assert!([g, t, hy, r].iter().all(|v| v.is_normal()));
        y = hy * r;
    }
    let g = x * y;
    (0.5 * g) * (3.0 - g * y)
}

// TRLC-LINKS: REQ-TC-056
#[test]
fn approximate_sqrt_four_bit_error_bound() {
    // Bound each two-rounded product by B, the ideal Newton error by D, and the
    // rounded subtraction's additive error by E. The final root reuses rounded g.
    let u = 2f64.powi(-24);
    let b = 2.0 * u + u * u;
    let mut d: f64 = 1.0 / 16.0;
    for _ in 0..3 {
        let ideal = 1.5 * d * d + 0.5 * d * d * d;
        let e = 0.5 * (1.0 + d).powi(3) * b;
        d = ideal + (1.0 + ideal) * b + e * (1.0 + b);
    }
    d = d * (1.0 + u) + u;
    assert!(d < 2f64.powi(-21), "four-bit seed bound: {d}");
    // Independently stress the ordered binary32 arithmetic with seeds throughout the
    // full documented error interval, rather than only the simulator's ROM entries.
    for exp in [1, 2, 127, 128, 253, 254] {
        for mant in (0..0x80_0000).step_by(8191) {
            let x = f32::from_bits((exp << 23) | mant);
            let exact = f64::from(x).sqrt();
            (-16..=16).for_each(|offset| {
                let seed = ((1.0 + f64::from(offset) / 256.0) / exact) as f32;
                let error = (f64::from(refined_root(x, seed)) / exact - 1.0).abs();
                assert!(error < 2f64.powi(-21), "{exp} {mant} {offset}: {error}");
            });
        }
    }
}

// TRLC-LINKS: REQ-TC-056
#[test]
#[ignore = "exhaustive normal significands; run explicitly"]
fn approximate_sqrt_every_significand() {
    let mut max_ulp = 0;
    let mut max_relative = 0.0f64;
    for mant in 0..0x80_0000 {
        for exp in [127, 128] {
            let bits = (exp << 23) | mant;
            let x = f32::from_bits(bits);
            let y = f32::from_bits(arith::f40_to_32(arith::frsqrts(
                arith::f32_to_40(bits),
                arith::Boundary::B32,
            )));
            // Host operations are separate binary32 roundings, with no FMA.
            let step = |y: f32| (0.5 * y) * (3.0 - (x * y) * y);
            let y = step(step(y));
            let g = x * y;
            let root = (0.5 * g) * (3.0 - g * y);
            let exact = f64::from(x).sqrt();
            let relative = (f64::from(root) / exact - 1.0).abs();
            max_relative = max_relative.max(relative);
            max_ulp = max_ulp.max(root.to_bits().abs_diff(x.sqrt().to_bits()));
            assert!(relative < 2f64.powi(-21), "{bits:08x}: {relative}");
        }
    }
    eprintln!("approximate sqrt all significands: max {max_ulp} ULP, relative {max_relative:e}");
}

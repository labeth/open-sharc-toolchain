// ENGMODEL-OWNER-UNIT: FU-TC-RT
//! libm in the simulator (docs/libm.md): each function compiled by sharc-cc (the driver's libm
//! build) and run in the `sharc` simulator must give the bits of the host build
//! (tests/libmhost, the model the exhaustive tests check) on inputs from every class (each
//! reduction branch, specials, flush and overflow edges); and its cycles per call on typical
//! arguments must stay within the budget below (measured + 5 %, like tests/code_size.rs).
//! Cycles per call include the call, the return and the loop around it. Print the table with
//! `cargo test -p sharc-cc --test libm_sim -- --nocapture`.

mod libmhost;
mod simrun;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn unit(&mut self) -> f32 {
        (self.next() >> 40) as f32 / (1u64 << 24) as f32
    }
    fn range(&mut self, lo: f32, hi: f32) -> u32 {
        (lo + (hi - lo) * self.unit()).to_bits()
    }
}

/// A function under test: its harness name, the C expression of one call (`a`, `b` the float
/// arguments), the typical argument range (for the cycle figures; binary functions take the
/// same range for both) and the cycle budget per call.
struct Fn {
    name: &'static str,
    call: &'static str,
    binary: bool,
    typical: (f32, f32),
    budget: u64,
}

const FNS: &[Fn] = &[
    Fn {
        name: "fabsf",
        call: "(fabsf)(a)",
        binary: false,
        typical: (-10.0, 10.0),
        budget: 23,
    },
    Fn {
        name: "copysignf",
        call: "copysignf(a, b)",
        binary: true,
        typical: (-10.0, 10.0),
        budget: 3,
    },
    Fn {
        name: "truncf",
        call: "truncf(a)",
        binary: false,
        typical: (-100.0, 100.0),
        budget: 26,
    },
    Fn {
        name: "floorf",
        call: "(floorf)(a)",
        binary: false,
        typical: (-100.0, 100.0),
        budget: 28,
    },
    Fn {
        name: "ceilf",
        call: "ceilf(a)",
        binary: false,
        typical: (-100.0, 100.0),
        budget: 28,
    },
    Fn {
        name: "roundf",
        call: "roundf(a)",
        binary: false,
        typical: (-100.0, 100.0),
        budget: 31,
    },
    Fn {
        name: "rintf",
        call: "rintf(a)",
        binary: false,
        typical: (-100.0, 100.0),
        budget: 26,
    },
    Fn {
        name: "lrintf",
        call: "(float)(int)lrintf(a)",
        binary: false,
        typical: (-100.0, 100.0),
        budget: 62,
    },
    Fn {
        name: "modff_frac",
        call: "wmodff(a)",
        binary: false,
        typical: (-100.0, 100.0),
        budget: 67,
    },
    Fn {
        name: "frexpf_m",
        call: "wfrexpf(a)",
        binary: false,
        typical: (-100.0, 100.0),
        budget: 47,
    },
    Fn {
        name: "ldexpf",
        call: "ldexpf(a, (int)b)",
        binary: true,
        typical: (-20.0, 20.0),
        budget: 3,
    },
    Fn {
        name: "logbf",
        call: "logbf(a)",
        binary: false,
        typical: (-100.0, 100.0),
        budget: 41,
    },
    Fn {
        name: "sqrtf",
        call: "(sqrtf)(a)",
        binary: false,
        typical: (0.0, 100.0),
        budget: 55,
    },
    Fn {
        name: "fmodf",
        call: "fmodf(a, b)",
        binary: true,
        typical: (-100.0, 100.0),
        budget: 48,
    },
    Fn {
        name: "remainderf",
        call: "remainderf(a, b)",
        binary: true,
        typical: (-100.0, 100.0),
        budget: 172,
    },
    Fn {
        name: "fminf",
        call: "fminf(a, b)",
        binary: true,
        typical: (-100.0, 100.0),
        budget: 41,
    },
    Fn {
        name: "nextafterf",
        call: "nextafterf(a, b)",
        binary: true,
        typical: (-100.0, 100.0),
        budget: 87,
    },
    Fn {
        name: "expf",
        call: "expf(a)",
        binary: false,
        typical: (-10.0, 10.0),
        budget: 62,
    },
    Fn {
        name: "exp2f",
        call: "exp2f(a)",
        binary: false,
        typical: (-10.0, 10.0),
        budget: 77,
    },
    Fn {
        name: "exp10f",
        call: "exp10f(a)",
        binary: false,
        typical: (-5.0, 5.0),
        budget: 103,
    },
    Fn {
        name: "logf",
        call: "logf(a)",
        binary: false,
        typical: (0.001, 1000.0),
        budget: 66,
    },
    Fn {
        name: "log2f",
        call: "log2f(a)",
        binary: false,
        typical: (0.001, 1000.0),
        budget: 91,
    },
    Fn {
        name: "log10f",
        call: "log10f(a)",
        binary: false,
        typical: (0.001, 1000.0),
        budget: 72,
    },
    Fn {
        name: "sinf",
        call: "sinf(a)",
        binary: false,
        typical: (-std::f32::consts::PI, std::f32::consts::PI),
        budget: 93,
    },
    Fn {
        name: "cosf",
        call: "cosf(a)",
        binary: false,
        typical: (-std::f32::consts::PI, std::f32::consts::PI),
        budget: 94,
    },
    Fn {
        name: "tanf",
        call: "tanf(a)",
        binary: false,
        typical: (-1.5, 1.5),
        budget: 134,
    },
    Fn {
        name: "sincosf_sin",
        call: "wsin(a)",
        binary: false,
        typical: (-std::f32::consts::PI, std::f32::consts::PI),
        budget: 126,
    },
    Fn {
        name: "sincosf_cos",
        call: "wcos(a)",
        binary: false,
        typical: (-std::f32::consts::PI, std::f32::consts::PI),
        budget: 126,
    },
    Fn {
        name: "atanf",
        call: "atanf(a)",
        binary: false,
        typical: (-10.0, 10.0),
        budget: 93,
    },
    Fn {
        name: "asinf",
        call: "asinf(a)",
        binary: false,
        typical: (-1.0, 1.0),
        budget: 82,
    },
    Fn {
        name: "acosf",
        call: "acosf(a)",
        binary: false,
        typical: (-1.0, 1.0),
        budget: 98,
    },
    Fn {
        name: "atan2f",
        call: "atan2f(a, b)",
        binary: true,
        typical: (-10.0, 10.0),
        budget: 128,
    },
    Fn {
        name: "sinhf",
        call: "sinhf(a)",
        binary: false,
        typical: (-5.0, 5.0),
        budget: 176,
    },
    Fn {
        name: "coshf",
        call: "coshf(a)",
        binary: false,
        typical: (-5.0, 5.0),
        budget: 188,
    },
    Fn {
        name: "tanhf",
        call: "tanhf(a)",
        binary: false,
        typical: (-3.0, 3.0),
        budget: 178,
    },
    Fn {
        name: "asinhf",
        call: "asinhf(a)",
        binary: false,
        typical: (-5.0, 5.0),
        budget: 289,
    },
    Fn {
        name: "acoshf",
        call: "acoshf(a)",
        binary: false,
        typical: (1.0, 6.0),
        budget: 287,
    },
    Fn {
        name: "atanhf",
        call: "atanhf(a)",
        binary: false,
        typical: (-1.0, 1.0),
        budget: 258,
    },
    Fn {
        name: "powf",
        call: "powf(a, b)",
        binary: true,
        typical: (0.1, 4.0),
        budget: 161,
    },
    Fn {
        name: "hypotf",
        call: "hypotf(a, b)",
        binary: true,
        typical: (-100.0, 100.0),
        budget: 194,
    },
    Fn {
        name: "cbrtf",
        call: "cbrtf(a)",
        binary: false,
        typical: (-100.0, 100.0),
        budget: 171,
    },
    Fn {
        name: "expm1f",
        call: "expm1f(a)",
        binary: false,
        typical: (-1.0, 1.0),
        budget: 94,
    },
    Fn {
        name: "log1pf",
        call: "log1pf(a)",
        binary: false,
        typical: (-0.5, 4.0),
        budget: 174,
    },
    Fn {
        name: "sinpif",
        call: "sinpif(a)",
        binary: false,
        typical: (-2.0, 2.0),
        budget: 181,
    },
    Fn {
        name: "cospif",
        call: "cospif(a)",
        binary: false,
        typical: (-2.0, 2.0),
        budget: 167,
    },
    Fn {
        name: "exp2f_fast",
        call: "exp2f_fast(a)",
        binary: false,
        typical: (-10.0, 10.0),
        budget: 13,
    },
    Fn {
        name: "log2f_fast",
        call: "log2f_fast(a)",
        binary: false,
        typical: (0.001, 1000.0),
        budget: 15,
    },
    Fn {
        name: "sin2pif_fast",
        call: "sin2pif_fast(a)",
        binary: false,
        typical: (-1.0, 1.0),
        budget: 13,
    },
    Fn {
        name: "tanhf_fast",
        call: "tanhf_fast(a)",
        binary: false,
        typical: (-3.0, 3.0),
        budget: 83,
    },
    Fn {
        name: "softclipf_fast",
        call: "softclipf_fast(a)",
        binary: false,
        typical: (-4.0, 4.0),
        budget: 14,
    },
    Fn {
        name: "recipf_fast",
        call: "recipf_fast(a)",
        binary: false,
        typical: (0.01, 100.0),
        budget: 10,
    },
    Fn {
        name: "rsqrtf_fast",
        call: "rsqrtf_fast(a)",
        binary: false,
        typical: (0.01, 100.0),
        budget: 10,
    },
    Fn {
        name: "mtof_fast",
        call: "mtof_fast(a)",
        binary: false,
        typical: (0.0, 127.0),
        budget: 26,
    },
];

/// Arguments from every class: specials, flush and overflow edges, small and huge values,
/// near 1, and arbitrary encodings; for binary functions also close pairs.
fn class_inputs(n: usize, binary: bool, name: &str) -> Vec<(u32, u32)> {
    let mut rng = Rng(0x1234_5678_9abc_def1 ^ name.len() as u64);
    let int_b = name == "ldexpf";
    // outside the fast tier's domain (NaN, infinity) its results are unspecified
    let fast = name.ends_with("_fast");
    let usable = |a: u32| !fast || a & 0x7f80_0000 != 0x7f80_0000;
    let mut v: Vec<(u32, u32)> = special_pairs(int_b)
        .into_iter()
        .filter(|&(a, _)| usable(a))
        .collect();
    if name == "sqrtf" {
        // Adjacent inputs around powers of four exercise exponent changes
        // and roots less than a guard bit from a rounding midpoint.
        for x in [0x0180_0000, 0x3f80_0000, 0x4080_0000, 0x7e80_0000] {
            v.extend([(x - 1, 0), (x, 0), (x + 1, 0)]);
        }
    }
    let missing = n.saturating_sub(v.len());
    let random = std::iter::repeat_with(|| random_pair(&mut rng, (int_b, binary)));
    v.extend(random.filter(|p| usable(p.0)).take(missing));
    v
}

/// A random argument pair (the second 0 for a unary function).
fn random_pair(rng: &mut Rng, (int_b, binary): (bool, bool)) -> (u32, u32) {
    let r = rng.next();
    let a = random_first(rng, r);
    let b = random_second(rng, (r, a), int_b);
    (a, if binary { b.to_bits() } else { 0 })
}

/// Special first arguments, each with a second one (an integer for ldexpf).
fn special_pairs(int_b: bool) -> Vec<(u32, u32)> {
    let sp = SPECIALS;
    sp.iter()
        .enumerate()
        .map(|(k, &a)| {
            let b = if int_b {
                (k as i32 * 13 % 300 - 150) as f32
            } else {
                f32::from_bits(sp[(k * 7 + 3) % sp.len()])
            };
            (a, b.to_bits())
        })
        .collect()
}

/// A random first argument of class `r % 6`.
fn random_first(rng: &mut Rng, r: u64) -> u32 {
    match r % 6 {
        0 => rng.range(-10.0, 10.0),
        1 => rng.range(-300.0, 300.0),
        2 => (rng.next() >> 32) as u32,
        3 => (0x3f00_0000 + (rng.next() >> 40) as u32) ^ ((r as u32 >> 8) & 0x8000_0000),
        4 => rng.range(-1e-3, 1e-3),
        _ => rng.range(-100.0, 100.0),
    }
}

/// A random second argument: an integer for ldexpf, sometimes close to `a`.
fn random_second(rng: &mut Rng, (r, a): (u64, u32), int_b: bool) -> f32 {
    if int_b {
        ((rng.next() % 301) as i32 - 150) as f32
    } else if r.is_multiple_of(5) {
        f32::from_bits(a.wrapping_add((rng.next() % 64) as u32).wrapping_sub(32))
    } else {
        f32::from_bits(rng.range(-50.0, 50.0))
    }
}

const SPECIALS: &[u32] = &[
    0x0000_0000,
    0x8000_0000,
    0x3f80_0000,
    0xbf80_0000,
    0x7f80_0000,
    0xff80_0000,
    0x7fc0_0000,
    0x0080_0000,
    0x8080_0000,
    0x0000_0001,
    0x7f7f_ffff,
    0xff7f_ffff,
    0x3eff_ffff,
    0xbeff_ffff,
    0x3f00_0000,
    0xbf00_0000,
    0x4020_0000,
    0xc020_0000,
    0x4000_0000,
    0x4040_0000,
    0x3fc9_0fdb,
    0x4049_0fdb,
    0x42b1_7218,
    0x42b2_0000,
    0xc2ae_0000,
    0xc2cf_0000,
    0x4300_0000,
    0x4380_0000,
    0x4b00_0000,
    0x4b80_0000,
    0x3380_0000,
    0x3980_0000,
    0x5d2c_f5cb,
    0x6100_0000,
];

fn program(f: &Fn, args: &[(u32, u32)]) -> String {
    let words = |sel: fn(&(u32, u32)) -> u32| {
        args.iter()
            .map(|x| format!("{:#x}u", sel(x)))
            .collect::<Vec<_>>()
            .join(", ")
    };
    format!(
        "#include <math.h>\n#include <sharc_math.h>\n\
         static float wsin(float x) {{ float s, c; sincosf(x, &s, &c); return s; }}\n\
         static float wcos(float x) {{ float s, c; sincosf(x, &s, &c); return c; }}\n\
         static float wmodff(float x) {{ float i; return modff(x, &i); }}\n\
         static float wfrexpf(float x) {{ int e; return frexpf(x, &e); }}\n\
         #define N {n}\n\
         static const unsigned in0[N] = {{ {a} }};\n\
         static const unsigned in1[N] = {{ {b} }};\n\
         float out[N];\n\
         typedef union {{ unsigned u; float f; }} fu;\n\
         void bench_init(void) {{ (void)wmodff; (void)wfrexpf; (void)wsin; (void)wcos; }}\n\
         void bench_run(void)\n{{\n    for (int i = 0; i < N; i++) {{\n\
                 fu x, y;\n        x.u = in0[i];\n        y.u = in1[i];\n\
                 float a = x.f, b = y.f;\n        (void)b;\n        out[i] = {call};\n    }}\n}}\n",
        n = args.len(),
        a = words(|x| x.0),
        b = words(|x| x.1),
        call = f.call
    )
}

const MAIN_INIT: &str = "void bench_init(void);\nint main(void) { bench_init(); return 7; }\n";
const MAIN_RUN: &str = "void bench_init(void);\nvoid bench_run(void);\n\
                        int main(void) { bench_init(); bench_run(); return 7; }\n";

/// (`out`, cycles of bench_run) in the simulator.
fn simulate(src: &str, n: usize) -> Result<(Vec<u32>, u64), String> {
    let (c0, base, _, _) = simrun::run_c_program(&[("t.c", src), ("main.c", MAIN_INIT)])?;
    let (c1, total, s, exe) = simrun::run_c_program(&[("t.c", src), ("main.c", MAIN_RUN)])?;
    if (c0, c1) != (7, 7) {
        return Err(format!("exit codes {c0} {c1}"));
    }
    let a = exe
        .symbols
        .iter()
        .find(|s| s.name == "_out")
        .ok_or("no _out")?
        .value;
    Ok((
        (0..n as u32).map(|i| s.read_dm32(a + i).unwrap()).collect(),
        total - base,
    ))
}

fn is_nan(w: u32) -> bool {
    w & 0x7fff_ffff > 0x7f80_0000
}

// TRLC-LINKS: REQ-TC-062
#[test]
fn trig_reduction() {
    for cpu in ["-mcpu=adsp-21371", "-mcpu=adsp-21469", "-mcpu=adsp-21569"] {
        trig_reduction_on(cpu);
    }
}

/// The values around which the trigonometric functions change their reduction.
const TRIG_EDGES: [f32; 9] = [
    1.0 / 4096.0,
    std::f32::consts::FRAC_PI_4,
    1.0,
    std::f32::consts::FRAC_PI_2,
    2.34375,
    f32::from_bits(0x4016_cbe4),
    std::f32::consts::PI,
    3.875,
    256.0,
];

// TRLC-LINKS: REQ-TC-062
fn trig_reduction_on(cpu: &str) {
    let opts =
        sharc_cc::driver::parse_args(&[cpu.into(), "-O2".into(), "--gc-sections".into()]).unwrap();
    for f in FNS
        .iter()
        .filter(|f| matches!(f.name, "sinf" | "cosf" | "tanf"))
    {
        let mut args = class_inputs(192, false, f.name);
        args.extend(TRIG_EDGES.iter().flat_map(|edge| {
            let bits = edge.to_bits();
            [bits - 1, bits, bits + 1]
                .into_iter()
                .flat_map(|x| [(x, 0), (x | 0x8000_0000, 0)])
        }));
        let src = program(f, &args);
        let (code, _, s, exe) =
            simrun::run_c_program_opts(&[("t.c", &src), ("main.c", MAIN_RUN)], &opts).unwrap();
        assert_eq!(code, 7);
        let out = exe.symbols.iter().find(|s| s.name == "_out").unwrap().value;
        for (i, expected) in libmhost::eval(f.name, &args).into_iter().enumerate() {
            let got = s.read_dm32(out + i as u32).unwrap();
            let same = got == expected || is_nan(got) && is_nan(expected);
            assert!(
                same,
                "{}({:#x}): {got:#x} != {expected:#x}",
                f.name, args[i].0
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn inline_absolute_sum_and_difference() {
    let src = r#"
#include <math.h>
float sum(float a, float b) { return fabsf(a + b); }
float diff(float a, float b) { return fabsf(a - b); }
float shared(float a, float b) { float d = a - b; return fabsf(d) + d; }
volatile float a = -3.5f, b = 1.25f;
int main(void) {
    return sum(a,b) != 2.25f || diff(a,b) != 4.75f || shared(a,b) != 0.0f;
}"#;
    for cpu in ["adsp-2137x", "adsp-2146x", "adsp-2156x"] {
        let opts = sharc_cc::driver::parse_args(&[format!("-mcpu={cpu}"), "-O2".into()]).unwrap();
        let asm = sharc_cc::driver::to_asm(src, "abs.c", &opts).unwrap();
        assert!(asm.matches("ABS (F").count() >= 2, "{cpu}: {asm}");
        let (code, ..) = simrun::run_c_program_opts(&[("abs.c", src)], &opts).unwrap();
        assert_eq!(code, 0, "{cpu}");
    }
}

/// Simulator bits against the host build; returns cycles per call.
fn check(f: &Fn, args: &[(u32, u32)]) -> Result<f64, String> {
    let (got, cycles) = simulate(&program(f, args), args.len())?;
    let want = libmhost::eval(f.name, args);
    let preserve_payload = matches!(f.name, "fabsf" | "copysignf" | "floorf" | "ceilf");
    for (k, (g, w)) in got.iter().zip(&want).enumerate() {
        let same_nan = !preserve_payload && is_nan(*g) && is_nan(*w);
        if g != w && !same_nan {
            return Err(format!(
                "{}({:#010x}, {:#010x}): simulator {g:#010x} ({:e}), host {w:#010x} ({:e})",
                f.name,
                args[k].0,
                args[k].1,
                f32::from_bits(*g),
                f32::from_bits(*w)
            ));
        }
    }
    Ok(cycles as f64 / args.len() as f64)
}

/// 128 arguments from the function's typical range (ldexpf: exponents -20..20).
fn typical_inputs(f: &Fn) -> Vec<(u32, u32)> {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    (0..128)
        .map(|_| {
            let a = rng.range(f.typical.0, f.typical.1);
            let b = if f.name == "ldexpf" {
                ((rng.next() % 41) as f32 - 20.0).to_bits()
            } else {
                rng.range(f.typical.0, f.typical.1)
            };
            (a, if f.binary { b } else { 0 })
        })
        .collect()
}

/// The failure when `c` cycles per call exceed the function's budget (0: none).
fn over_budget(f: &Fn, c: f64) -> Option<String> {
    (f.budget > 0 && c > f.budget as f64)
        .then(|| format!("{}: {:.1} cycles per call, budget {}", f.name, c, f.budget))
}

// TRLC-LINKS: REQ-TC-062, REQ-TC-070, REQ-TC-1584, REQ-TC-1585, REQ-TC-1586
#[test]
fn simulator_equals_host_and_cycles_within_budget() {
    let only = std::env::var("SHARC_LIBM_ONLY").ok();
    let mut fails = Vec::new();
    let mut table = String::from("| function | cycles/call (typical) | budget |\n|---|---|---|\n");
    let selected = |f: &Fn| {
        only.as_ref()
            .is_none_or(|o| o.split(',').any(|n| n == f.name))
    };
    for f in FNS.iter().filter(|f| selected(f)) {
        if let Err(e) = check(f, &class_inputs(192, f.binary, f.name)) {
            fails.push(e);
            continue;
        }
        match check(f, &typical_inputs(f)) {
            Ok(c) => {
                table += &format!("| {} | {:.1} | {} |\n", f.name, c, f.budget);
                fails.extend(over_budget(f, c));
            }
            Err(e) => fails.push(e),
        }
    }
    eprintln!("{table}");
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

/// Functions with a hand-assembly path (M10); each must give the C version's bits.
const ASM: &[&str] = &[
    "fabsf",
    "truncf",
    "roundf",
    "rintf",
    "floorf",
    "ceilf",
    "sqrtf",
    "fmodf",
    "atanf",
    "atan2f",
    "asinf",
    "powf",
    "tanf",
    "expf",
    "exp2f",
    "logf",
    "log2f",
    "log10f",
    "sinf",
    "cosf",
    "sincosf_sin",
    "sincosf_cos",
];

/// The assembly paths against the host build of the C on a dense sample: every 2^16-th
/// encoding (2^16 inputs, both signs, every exponent) in programs of 4096, so every reduction
/// branch, table index and special value is met (`SHARC_LIBM_ASM_STRIDE` for another
/// stride).
// TRLC-LINKS: REQ-TC-062
#[test]
fn assembly_equals_c() {
    let stride: u64 = std::env::var("SHARC_LIBM_ASM_STRIDE")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1 << 16);
    let mut fails = Vec::new();
    for &name in ASM {
        let f = FNS.iter().find(|f| f.name == name).unwrap();
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        let all: Vec<(u32, u32)> = (0..(1u64 << 32))
            .step_by(stride as usize)
            .map(|w| (w as u32, if f.binary { rng.next() as u32 } else { 0 }))
            .collect();
        // The first failing chunk of each function.
        fails.extend(all.chunks(4096).find_map(|chunk| check(f, chunk).err()));
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

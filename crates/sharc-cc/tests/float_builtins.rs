// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `__builtin_copysignf` (COPYSIGN, PGR 11-45), `__builtin_fdiv_fast` (RECIPS and two
//! Newton steps, PGR 11-41; `div.fast` whatever the build flags) and `__builtin_scalbnf`
//! (SCALB, PGR 11-34): the simulator gives the `sir` interpreter's bits, in the default build
//! too; fdiv_fast stays within 4 ulp of the correctly rounded quotient, and scalbnf equals
//! the exact scaling (flushed below 2^-126, infinite above FLT_MAX).

mod simrun;

const SRC: &str = r#"
#define N 64
float a[N], b[N];
int nn[N];
float out[4 * N];
unsigned seed = 2024u;

static float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    float m = (float)((int)((seed >> 8) & 0xFFFF) - 32768) * 3.0517578125e-05f;
    return m * (float)(1 + (int)(seed >> 27));
}

void bench_init(void)
{
    for (int i = 0; i < N; i++) {
        a[i] = rnd();
        b[i] = rnd();
    }
    a[0] = 0.0f;
    b[1] = -0.0f;
    b[2] = 1e-30f;
}

void bench_run(void)
{
    for (int i = 0; i < N; i++) {
        out[i] = __builtin_copysignf(a[i], b[i]);
        out[N + i] = b[i] != 0.0f ? __builtin_fdiv_fast(a[i], b[i]) : 0.0f;
        out[2 * N + i] = b[i] != 0.0f ? a[i] / b[i] : 0.0f;
        nn[i] = (int)((seed >> (i & 15)) % 300u) - 150 + i;
        out[3 * N + i] = __builtin_scalbnf(a[i], nn[i]);
    }
}

int main(void)
{
    bench_init();
    bench_run();
    return 7;
}
"#;

fn interp() -> Vec<u32> {
    let tu = cfront::parse(SRC, "t.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 100_000_000;
    for f in ["_bench_init", "_bench_run"] {
        it.call(f, &[]).unwrap();
    }
    it.read_global("_out", 4 * 64).unwrap()
}

/// a 2^n exactly, flushed to a zero of a's sign below 2^-126, infinite above FLT_MAX.
fn scaled(a: f64, n: i32) -> f32 {
    let exact = a * 2f64.powi(n);
    if exact.abs() >= f32::MIN_POSITIVE as f64 {
        return exact as f32; // exact, or infinite
    }
    if a.is_sign_negative() {
        -0.0
    } else {
        0.0
    }
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn builtins_match_interpreter_and_bound() {
    let want = interp();
    let (code, _, s, exe) = simrun::run_c_program(&[("t.c", SRC)]).unwrap();
    assert_eq!(code, 7);
    let at = exe.symbols.iter().find(|s| s.name == "_out").unwrap().value;
    let got: Vec<u32> = (0..4 * 64).map(|i| s.read_dm32(at + i).unwrap()).collect();
    assert_eq!(got, want, "simulator vs interpreter");
    for i in 0..64 {
        let (fast, exact) = (got[64 + i] as i64, got[128 + i] as i64);
        assert!(
            (fast - exact).abs() <= 4,
            "fdiv_fast word {i}: {fast:#x} vs {exact:#x}"
        );
    }
    // magnitude of a, sign of b
    assert_eq!(got[1] >> 31, 1);
    // scalbnf: the exact scaling, flushed below 2^-126, infinite above FLT_MAX
    let word = |n: &str, k: u32| {
        let at = exe.symbols.iter().find(|s| s.name == n).unwrap().value;
        s.read_dm32(at + k).unwrap()
    };
    for i in 0..64u32 {
        let a = f32::from_bits(word("_a", i)) as f64;
        let n = word("_nn", i) as i32;
        assert_eq!(
            got[3 * 64 + i as usize],
            scaled(a, n).to_bits(),
            "scalbnf({a}, {n})"
        );
    }
}

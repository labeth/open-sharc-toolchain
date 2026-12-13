// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Code shapes of Faust-generated C (research/faust-gap, reproducers r1..r4): the struct
//! state of a Faust `compute()` is promoted and its loop versioned like hand-written C's,
//! and the results stay those of the interpreter, unoptimised and optimised.

mod simrun;

/// r1: a struct field array at a non-zero offset (Faust's `fRecN[k]`), versus the same
/// state with the array first. `d->b[k]` is `ptradd (ptradd d, off(b)), k`.
const R1: &str = r#"
typedef struct { float g; float b[2]; } bad_t;
typedef struct { float b[2]; float g; } good_t;

void compute_bad(bad_t *dsp, int count, float **__restrict__ inputs, float **__restrict__ outputs)
{
    float *in0 = inputs[0], *out0 = outputs[0];
    for (int i = 0; i < count; i++) {
        dsp->b[0] = in0[i] + dsp->g * dsp->b[1];
        out0[i] = dsp->b[0];
        dsp->b[1] = dsp->b[0];
    }
}

void compute_good(good_t *dsp, int count, float **__restrict__ inputs, float **__restrict__ outputs)
{
    float *in0 = inputs[0], *out0 = outputs[0];
    for (int i = 0; i < count; i++) {
        dsp->b[0] = in0[i] + dsp->g * dsp->b[1];
        out0[i] = dsp->b[0];
        dsp->b[1] = dsp->b[0];
    }
}

float out[64];
float in[16];
bad_t st;
/* The output inside the state (the fallback loop of the versioning test). */
float alias[20];

int main(void)
{
    for (int i = 0; i < 16; i++)
        in[i] = (float)(i % 5) * 0.25f - 0.5f;
    st.g = 0.5f;
    float *ip[1] = {in};
    float *op[1] = {out};
    compute_bad(&st, 16, ip, op);
    out[16] = st.b[0];
    out[17] = st.b[1];
    bad_t *a = (bad_t *)alias;
    a->g = 0.25f;
    float *op2[1] = {&a->b[0]};
    compute_bad(a, 8, ip, op2);
    for (int k = 0; k < 3; k++)
        out[20 + k] = alias[k];
    return 7;
}
"#;

/// The bodies (instruction counts) of the hardware loops of `func` in the -O2 assembly.
fn do_loops(asm: &str, func: &str) -> Vec<usize> {
    let start = format!("_{func}:");
    let lines: Vec<&str> = asm
        .lines()
        .skip_while(|l| l.trim() != start)
        .take_while(|l| !l.contains(".size"))
        .collect();
    let mut out = Vec::new();
    for (k, l) in lines.iter().enumerate() {
        if let Some(p) = l.find("DO ") {
            let label = l[p + 3..].split_whitespace().next().unwrap().to_string();
            let end = lines[k + 1..]
                .iter()
                .position(|x| x.trim() == format!("{label}:"))
                .unwrap();
            out.push(end);
        }
    }
    out
}

fn interp(src: &str, opt: bool) -> Vec<u32> {
    let tu = cfront::parse(src, "fg.c", &cfront::Options::default()).unwrap();
    let mut m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    if opt {
        sir::opt::optimize(&mut m);
        sir::verify_module(&m).unwrap_or_else(|e| panic!("after opt: {}\n{}", e, m));
    }
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 10_000_000;
    it.call("_main", &[]).unwrap();
    it.read_global("_out", 64).unwrap()
}

fn sim(src: &str) -> Vec<u32> {
    let (code, _, s, exe) = simrun::run_c_program(&[("fg.c", src)]).unwrap();
    assert_eq!(code, 7);
    let at = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    (0..64).map(|k| s.read_dm32(at + k).unwrap()).collect()
}

// TRLC-LINKS: REQ-TC-053
#[test]
fn r1_struct_field_array_is_promoted() {
    let asm = sharc_cc::driver::to_asm(R1, "r1.c", &sharc_cc::driver::Opts::default()).unwrap();
    let bad = do_loops(&asm, "compute_bad");
    let good = do_loops(&asm, "compute_good");
    let min = |v: &[usize]| v.iter().copied().min().unwrap_or(usize::MAX);
    // The versioned copy keeps b[0], b[1] and g in registers: three instructions per sample,
    // as with the array at offset 0.
    assert!(min(&bad) <= 3, "compute_bad loops {bad:?}:\n{asm}");
    assert_eq!(min(&bad), min(&good), "bad {bad:?} good {good:?}");
    let plain = interp(R1, false);
    assert_eq!(plain, interp(R1, true), "optimised IR differs");
    assert_eq!(sim(R1), plain, "simulator vs interpreter");
}

/// r2: the clamps, envelope follower and phasor wrap of Faust code (`fmaxf`, `fminf`,
/// `floorf`) are inline, so the loop is a hardware loop with its state in registers.
const R2: &str = r#"
#include <math.h>
typedef struct { float env[2]; float ph[2]; float rel, inc; } st_t;

void compute(st_t *dsp, int count, float **__restrict__ inputs, float **__restrict__ outputs)
{
    float *in0 = inputs[0], *out0 = outputs[0];
    for (int i = 0; i < count; i++) {
        dsp->env[0] = fmaxf(fabsf(in0[i]), dsp->rel * dsp->env[1]);
        float t = dsp->ph[1] + dsp->inc;
        dsp->ph[0] = t - floorf(t);
        out0[i] = fminf(1.0f, fmaxf(0.0f, dsp->env[0])) * dsp->ph[0];
        dsp->env[1] = dsp->env[0];
        dsp->ph[1] = dsp->ph[0];
    }
}

float out[64];
float in[32];
st_t st;

int main(void)
{
    for (int i = 0; i < 32; i++)
        in[i] = (float)((i * 7) % 13 - 6) * 0.3f;
    st.rel = 0.75f;
    st.inc = 0.37f;
    st.ph[1] = -2.5f;
    float *ip[1] = {in};
    float *op[1] = {out};
    compute(&st, 32, ip, op);
    out[32] = st.env[0];
    out[33] = st.ph[0];
    return 7;
}
"#;

// TRLC-LINKS: REQ-TC-053
#[test]
fn r2_libm_clamps_are_inline() {
    let asm = sharc_cc::driver::to_asm(R2, "r2.c", &sharc_cc::driver::Opts::default()).unwrap();
    let body = asm
        .split("_compute:")
        .nth(1)
        .unwrap()
        .split(".size")
        .next()
        .unwrap();
    assert!(!body.contains("CALL"), "a call is left:\n{body}");
    // The promoted copy: the exact forms (NaN as missing data, -0 below +0) are selects.
    let loops = do_loops(&asm, "compute");
    let min = loops.iter().copied().min().unwrap_or(usize::MAX);
    assert!(min <= 50, "compute loops {loops:?}:\n{asm}");
    // -ffast-math: MIN and MAX.
    let fast = sharc_cc::driver::Opts {
        fast_math: true,
        ..Default::default()
    };
    let fasm = sharc_cc::driver::to_asm(R2, "r2.c", &fast).unwrap();
    let floops = do_loops(&fasm, "compute");
    let fmin = floops.iter().copied().min().unwrap_or(usize::MAX);
    assert!(fmin <= 20, "-ffast-math compute loops {floops:?}:\n{fasm}");
    let plain = interp(R2, false);
    assert_eq!(plain, interp(R2, true), "optimised IR differs");
    assert_eq!(sim(R2), plain, "simulator vs interpreter");
}

/// The inline fminf, fmaxf and floorf against the library functions (`(f)(x)` calls the
/// library), compiled and run in the simulator: floorf on 2^16 encodings (every exponent and sign, scrambled low bits) and the
/// special values, fminf and fmaxf on all pairs of special and ordinary values.
const LIBM_EQ: &str = r#"
#include <math.h>
static float asf(unsigned u) { union { float f; unsigned u; } v; v.u = u; return v.f; }
static unsigned asu(float f) { union { float f; unsigned u; } v; v.f = f; return v.u; }
static const unsigned special[] = {
    0x00000000u, 0x80000000u, 0x00000001u, 0x807fffffu, 0x00400000u, 0x7f800000u, 0xff800000u,
    0x7fc00000u, 0xffffffffu, 0x7f800001u, 0x3f800000u, 0xbf800000u, 0x3f000000u, 0xbf000000u,
    0x4b000000u, 0xcb000000u, 0x4affffffu, 0xcaffffffu, 0x4b000001u, 0x3effffffu, 0xbeffffffu,
    0x3f7fffffu, 0xbf7fffffu, 0x00800000u, 0x80800000u, 0x7f7fffffu, 0xff7fffffu, 0x40490fdbu,
    0xc0490fdbu, 0x4e800000u, 0xcf000000u, 0x3f800001u, 0xbf800001u,
};
unsigned bad[4];
float out[64];

int main(void)
{
    unsigned n = sizeof special / sizeof special[0];
    for (unsigned k = 0; k < (1u << 16); k++) {
        float x = asf(k << 16 | (k * 2654435761u) >> 16);
        if (asu(floorf(x)) != asu((floorf)(x)))
            bad[0]++;
    }
    for (unsigned i = 0; i < n; i++) {
        float x = asf(special[i]);
        if (asu(floorf(x)) != asu((floorf)(x)))
            bad[0]++;
        for (unsigned j = 0; j < n; j++) {
            float y = asf(special[j]);
            if (asu(fmaxf(x, y)) != asu((fmaxf)(x, y)))
                bad[1]++;
            if (asu(fminf(x, y)) != asu((fminf)(x, y)))
                bad[2]++;
        }
    }
    out[0] = asf(bad[0]);
    out[1] = asf(bad[1]);
    out[2] = asf(bad[2]);
    return 7;
}
"#;

// TRLC-LINKS: REQ-TC-052, REQ-TC-062
#[test]
fn inline_fminf_fmaxf_floorf_equal_the_library() {
    let got = sim(LIBM_EQ);
    assert_eq!(&got[..3], &[0, 0, 0], "mismatches (floorf, fmaxf, fminf)");
}

/// The inline floorf's operations as the SHARC computes them (sir::arith) against the
/// library's floorf (integer operations on the encoding, libm/fround.c), for the encodings
/// `k * stride`.
fn floorf_model_vs_library(stride: u64) {
    use sir::arith::{fabs, fcmp, fcopysign, ffix, ffloat, fsub, Boundary, FMode, FixMode, Round};
    use std::cmp::Ordering;
    let b = Boundary::B32;
    let w = |u: u32| sir::arith::f32_to_40(u);
    let lib = |u: u32| -> u32 {
        let e = ((u >> 23) & 0xff) as i32 - 127;
        if e >= 23 {
            return u;
        }
        if e < 0 {
            if u & 0x7f80_0000 == 0 || u >> 31 == 0 {
                return u & 0x8000_0000;
            }
            return 0xbf80_0000;
        }
        let m = 0x007f_ffffu32 >> e;
        if u & m == 0 {
            return u;
        }
        let u = if u >> 31 != 0 { u.wrapping_add(m) } else { u };
        u & !m
    };
    let inline = |u: u32| -> u32 {
        let x = w(u);
        if fcmp(fabs(x, b), w(0x4b00_0000), b) != Some(Ordering::Less) {
            return u;
        }
        let i = ffix(x, 0, FixMode::new(true, false, FMode::ABI)) as i32;
        let mut t = ffloat(i, 0, Round::Nearest);
        if fcmp(t, x, b) == Some(Ordering::Greater) {
            t = fsub(t, w(0x3f80_0000), FMode::ABI);
        }
        sir::arith::f40_to_32(fcopysign(t, x, b))
    };
    let mut k = 0u64;
    while k < 1 << 32 {
        let u = k as u32;
        assert_eq!(inline(u), lib(u), "floorf({u:#010x})");
        k += stride;
    }
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn floorf_inline_model_every_4099th_encoding() {
    floorf_model_vs_library(4099);
}

/// All 2^32 encodings (about a minute in a release build).
// TRLC-LINKS: REQ-TC-052
#[test]
#[ignore]
fn floorf_inline_model_every_encoding() {
    floorf_model_vs_library(1);
}

/// r3: a Faust DSP struct's pointer (rotary, 228 state accesses per sample, live across the
/// expf and division calls of its loop) keeps a DAG1 register while the input and output
/// pointers, used once per sample, take DAG2 (regalloc::with_steering): its accesses stay
/// on the DM bus. With the struct in DAG2 every one was a PM-bus access that the instruction
/// cache could not hide.
// TRLC-LINKS: REQ-TC-052, REQ-TC-053
#[test]
fn r3_struct_pointer_keeps_dag1() {
    let src = include_str!("faust_gap/rotary.c");
    let asm =
        sharc_cc::driver::to_asm(src, "rotary.c", &sharc_cc::driver::Opts::default()).unwrap();
    let body = asm
        .split("_computerotary:")
        .nth(1)
        .unwrap()
        .split(".size")
        .next()
        .unwrap();
    let pm = body
        .lines()
        .filter(|l| l.contains("PM(") && !l.contains("I12") && !l.contains("I13"))
        .count();
    let dm = body.lines().filter(|l| l.contains("DM(")).count();
    assert!(pm < 16, "{pm} PM-bus data accesses ({dm} DM)");
    assert!(dm > 200, "{dm} DM accesses");
}

/// The PM-bus (DAG2) data accesses and DM-bus accesses of `func` in `asm`.
fn bus_accesses(asm: &str, func: &str) -> (usize, usize) {
    let body = asm
        .split(&format!("_{func}:"))
        .nth(1)
        .unwrap()
        .split(".size")
        .next()
        .unwrap();
    let pm = body.lines().filter(|l| l.contains("PM(")).count();
    let dm = body.lines().filter(|l| l.contains("DM(")).count();
    (pm, dm)
}

/// Shimmer (faust2sharc, research/faust-gap): its loop calls nothing, and before steering its
/// delay-line bases (taps `M4 = R; DM(M4, Ib)`, which could not leave DAG1) filled DAG1, so
/// the struct pointer went to DAG2 and its 280 state accesses per sample were PM-bus
/// accesses. The taps may now move to DAG2 (`M12 = R; PM(M12, Ib)`, regalloc::private_taps)
/// and steering keeps the struct pointer in DAG1.
// TRLC-LINKS: REQ-TC-096
#[test]
fn shimmer_struct_pointer_keeps_dag1() {
    let src = include_str!("faust_gap/shimmer.c");
    let asm =
        sharc_cc::driver::to_asm(src, "shimmer.c", &sharc_cc::driver::Opts::default()).unwrap();
    let (pm, dm) = bus_accesses(&asm, "computeshimmer");
    assert!(pm < 120, "{pm} PM-bus data accesses ({dm} DM)");
    assert!(dm > 300, "{dm} DM accesses");
    assert!(asm.contains("PM(M12, I"), "no delay-line tap in DAG2");
}

/// r4: Faust delay-line taps `(IOTA0 - d) & mask` through a modify register, fixed and
/// modulated; the simulator agrees with the interpreter.
const R4: &str = r#"
typedef struct { int IOTA0; float fVec0[1024]; float g; } dl_t;

void compute(dl_t *dsp, int count, float **__restrict__ inputs, float **__restrict__ outputs)
{
    float *in0 = inputs[0], *out0 = outputs[0];
    for (int i = 0; i < count; i++) {
        float x = in0[i];
        dsp->fVec0[dsp->IOTA0 & 1023] = x;
        int d = (int)(300.0f + 200.0f * x);
        float y = dsp->fVec0[(dsp->IOTA0 - 113) & 1023]
                + dsp->fVec0[(dsp->IOTA0 - 457) & 1023]
                + dsp->g * dsp->fVec0[(dsp->IOTA0 - (d & 1023)) & 1023]
                + dsp->g * dsp->fVec0[(dsp->IOTA0 - ((d + 1) & 1023)) & 1023];
        out0[i] = y;
        dsp->IOTA0 = dsp->IOTA0 + 1;
    }
}

float out[64];
float in[600];
dl_t st;

int main(void)
{
    for (int i = 0; i < 600; i++)
        in[i] = (float)((i * 11) % 17 - 8) * 0.0625f;
    st.g = 0.5f;
    st.IOTA0 = 1000;
    float tmp[600];
    float *ip[1] = {in};
    float *op[1] = {tmp};
    compute(&st, 600, ip, op);
    for (int k = 0; k < 63; k++)
        out[k] = tmp[537 + k];
    out[63] = (float)st.IOTA0;
    return 7;
}
"#;

// TRLC-LINKS: REQ-TC-052, REQ-TC-096
#[test]
fn r4_delay_taps_match_the_interpreter() {
    let plain = interp(R4, false);
    assert_eq!(plain, interp(R4, true), "optimised IR differs");
    assert_eq!(sim(R4), plain, "simulator vs interpreter");
}

/// asm-vs-c class B: an FIR's backward walk `p[-(int32_t)k]` over an unsigned counter is
/// strength-reduced to a pointer stepped by -1 (post-modify), not `M4 = -k` per tap.
const FIR: &str = r#"
typedef unsigned int uint32_t;
typedef int int32_t;
typedef struct { const float *h; float *hist; uint32_t taps; uint32_t n; } fir_f;
__attribute__((noinline)) void fir_f_run(fir_f *f, const float *x, float *y)
{
    float *b = f->hist + 2u;
    uint32_t t, k, taps = f->taps, n = f->n;
    float acc;
    for (t = 0; t < n; t++)
        b[taps - 1u + t] = x[t];
    for (t = 0; t < n; t++) {
        const float *p = b + taps - 1u + t;
        acc = 0.0f;
        for (k = 0; k < taps; k++)
            acc += f->h[k] * p[-(int32_t)k];
        y[t] = acc;
    }
    for (k = 0; k + 1u < taps; k++)
        b[k] = b[k + n];
}

float out[64];
float h[9];
float hist[2 + 8 + 16];
float x[16];

int main(void)
{
    for (int i = 0; i < 9; i++)
        h[i] = (float)(i + 1) * 0.125f;
    for (int i = 0; i < 16; i++)
        x[i] = (float)((i * 5) % 7 - 3) * 0.5f;
    fir_f f = {h, hist, 9, 16};
    fir_f_run(&f, x, out);
    fir_f_run(&f, x, out + 16);
    return 7;
}
"#;

// TRLC-LINKS: REQ-TC-053
#[test]
fn fir_backward_walk_post_modifies() {
    let asm = sharc_cc::driver::to_asm(FIR, "fir.c", &sharc_cc::driver::Opts::default()).unwrap();
    let body = asm.split("_fir_f_run:").nth(1).unwrap();
    assert!(body.contains(", -1);"), "no post-modify by -1:\n{body}");
    let plain = interp(FIR, false);
    assert_eq!(plain, interp(FIR, true), "optimised IR differs");
    assert_eq!(sim(FIR), plain, "simulator vs interpreter");
}

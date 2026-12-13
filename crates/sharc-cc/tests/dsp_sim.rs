// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! DSP kernels of libsharc-rt (FIR, biquad, FFT) compiled and run in the simulator, with
//! numeric checks against host reference models.

mod simrun;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    /// Multiples of 1/1024 in [-1, 1): exact in float.
    fn sample(&mut self) -> f32 {
        ((self.next() % 2048) as i32 - 1024) as f32 / 1024.0
    }
}

fn sym(exe: &sharc_obj::Object, n: &str) -> u32 {
    exe.symbols
        .iter()
        .find(|s| s.name == n)
        .unwrap_or_else(|| panic!("no {}", n))
        .value
}

/// A finished simulator run and its executable.
struct Out<'a> {
    s: &'a sharc::Sharc,
    exe: &'a sharc_obj::Object,
}

impl Out<'_> {
    /// `len` words of the global `n`.
    // TRLC-LINKS: REQ-TC-061
    fn read(&self, n: &str, len: usize) -> Vec<u32> {
        let a = sym(self.exe, n);
        (0..len)
            .map(|k| self.s.read_dm32(a + k as u32).unwrap())
            .collect()
    }
}

fn c_floats(v: &[f32]) -> String {
    v.iter()
        .map(|x| format!("{:?}f", x))
        .collect::<Vec<_>>()
        .join(", ")
}

fn c_words(v: &[u32]) -> String {
    v.iter()
        .map(|x| format!("0x{:08X}u", x))
        .collect::<Vec<_>>()
        .join(", ")
}

const N: usize = 32;
const TAPS: usize = 7;
/// Two stable biquad sections (coefficients exact in binary).
const COEF: [f32; 10] = [
    0.25, 0.5, 0.25, -0.5, 0.125, 0.5, -0.25, 0.125, 0.25, 0.0625,
];

/// The random inputs of the kernels: FIR samples and taps (fract words), biquad samples
/// and FFT data (interleaved complex).
struct Inputs {
    xq: Vec<u32>,
    hq: Vec<u32>,
    xf: Vec<f32>,
    fftin: Vec<f32>,
}

// TRLC-LINKS: REQ-TC-061
fn inputs(r: &mut Rng) -> Inputs {
    let xq: Vec<u32> = (0..N)
        .map(|_| (r.next() as u32) >> (r.next() % 3))
        .collect();
    let hq: Vec<u32> = (0..TAPS).map(|_| (r.next() as u32) >> 1).collect();
    let xf: Vec<f32> = (0..N).map(|_| r.sample()).collect();
    let fftin: Vec<f32> = (0..2 * N).map(|_| r.sample()).collect();
    Inputs { xq, hq, xf, fftin }
}

/// The C program that runs the FIR, the biquad and the FFT on `inp`.
// TRLC-LINKS: REQ-TC-061
fn dsp_main_c(inp: &Inputs) -> String {
    format!(
        r#"
#include <stdfix.h>
void sharc_fir_fr(const fract *x, fract *y, int n, const fract *h, int taps, fract *state);
void sharc_biquad_f(const float *x, float *y, int n, const float *coef, float *state, int sections);
void sharc_fft_twiddles(float *tw, int n);
void sharc_fft_f(float *d, int n, const float *tw);
union {{ unsigned u[{N}]; fract f[{N}]; }} xq = {{ {{ {xq} }} }};
union {{ unsigned u[{TAPS}]; fract f[{TAPS}]; }} hq = {{ {{ {hq} }} }};
fract yq[{N}];
fract st[{TAPS}];
float xf[{N}] = {{ {xf} }};
float yf[{N}];
float coef[10] = {{ {coef} }};
float bst[4];
float d[2 * {N}] = {{ {fftin} }};
float tw[{N}];
int main(void) {{
    sharc_fir_fr(xq.f, yq, {N}, hq.f, {TAPS}, st);
    sharc_biquad_f(xf, yf, {N}, coef, bst, 2);
    sharc_fft_twiddles(tw, {N});
    sharc_fft_f(d, {N}, tw);
    return 1234;
}}
"#,
        xq = c_words(&inp.xq),
        hq = c_words(&inp.hq),
        xf = c_floats(&inp.xf),
        coef = c_floats(&COEF),
        fftin = c_floats(&inp.fftin),
    )
}

/// FIR output `n`: exact model of 80-bit accumulation of (SSF) products, saturation, bits
/// 63..32.
// TRLC-LINKS: REQ-TC-061
fn fir_model(inp: &Inputs, n: usize) -> u32 {
    let mut acc: i128 = 0;
    for k in 0..TAPS {
        if n >= k {
            acc += ((inp.hq[k] as i32 as i128) * (inp.xq[n - k] as i32 as i128)) << 1;
        }
    }
    let sat = acc.clamp(-(1i128 << 63), (1i128 << 63) - 1);
    (sat >> 32) as u32
}

// TRLC-LINKS: REQ-TC-061
fn check_fir(out: &Out, inp: &Inputs) {
    let y = out.read("_yq", N);
    for (n, &yn) in y.iter().enumerate() {
        assert_eq!(yn, fir_model(inp, n), "FIR y[{}]", n);
    }
}

/// Biquad: the same float operations in the same order (no denormals in this data).
// TRLC-LINKS: REQ-TC-061, REQ-TC-070
fn check_biquad(out: &Out, inp: &Inputs) {
    let yf = out.read("_yf", N);
    let mut st = [0f32; 4];
    for (n, (&x, &yn)) in inp.xf.iter().zip(&yf).enumerate() {
        let mut v = x;
        for sct in 0..2 {
            let c = &COEF[5 * sct..5 * sct + 5];
            let out = c[0] * v + st[2 * sct];
            st[2 * sct] = c[1] * v - c[3] * out + st[2 * sct + 1];
            st[2 * sct + 1] = c[2] * v - c[4] * out;
            v = out;
        }
        assert_eq!(f32::from_bits(yn), v, "biquad y[{}]", n);
    }
}

/// FFT: against a double-precision DFT.
// TRLC-LINKS: REQ-TC-061
fn check_fft(out: &Out, inp: &Inputs) {
    let fftin = &inp.fftin;
    let out: Vec<f32> = out
        .read("_d", 2 * N)
        .into_iter()
        .map(f32::from_bits)
        .collect();
    let mut maxerr = 0f64;
    for k in 0..N {
        let (mut re, mut im) = (0f64, 0f64);
        for t in 0..N {
            let a = -2.0 * std::f64::consts::PI * (k * t) as f64 / N as f64;
            let (xr, xi) = (fftin[2 * t] as f64, fftin[2 * t + 1] as f64);
            re += xr * a.cos() - xi * a.sin();
            im += xr * a.sin() + xi * a.cos();
        }
        maxerr = maxerr
            .max((out[2 * k] as f64 - re).abs())
            .max((out[2 * k + 1] as f64 - im).abs());
    }
    assert!(maxerr < 1e-4, "FFT max error {}", maxerr);
}

// TRLC-LINKS: REQ-TC-061, REQ-TC-070
#[test]
fn fir_biquad_fft_in_simulator() {
    let inp = inputs(&mut Rng(0x1234_5678_9ABC_DEF1));
    let main_c = dsp_main_c(&inp);
    let (code, steps, s, exe) =
        simrun::run_c_program(&[("main.c", &main_c), ("dsp.c", libsharc_rt::DSP_C)])
            .unwrap_or_else(|e| panic!("{}", e));
    assert_eq!(code, 1234);
    eprintln!("DSP test: {} instructions", steps);
    let out = Out { s: &s, exe: &exe };
    check_fir(&out, &inp);
    check_biquad(&out, &inp);
    check_fft(&out, &inp);
}

const BENCH_DECLS: &str = r#"
#include <stdfix.h>
void sharc_fir_fr(const fract *x, fract *y, int n, const fract *h, int taps, fract *state);
void sharc_biquad_f(const float *x, float *y, int n, const float *coef, float *state, int sections);
void sharc_fft_twiddles(float *tw, int n);
void sharc_fft_f(float *d, int n, const float *tw);
fract xq[64], yq[64], hq[16], st[16];
float xf[64], yf[64], coef[20], bst[8], d[128], tw[64];
int which;
"#;

/// Dot products with one operand in PM (the 1-cycle-per-tap target: MAC or
/// multiplier/ALU multifunction with a DM and a PM load per instruction).
const DOT_C: &str = r#"
#include <stdfix.h>
float dx[256]; float __pm dh[256];
fract qx[256]; fract __pm qh[256];
float dot_f(const float *x, const float __pm *h, int n) {
    float s = 0;
    for (int k = 0; k < n; k++) s += x[k] * h[k];
    return s;
}
fract dot_q(const fract *x, const fract __pm *h, int n) {
    accum a = 0;
    for (int k = 0; k < n; k++) a = __builtin_mac(a, x[k], h[k]);
    return __builtin_acc_sat_fract(a);
}
volatile float rf; volatile fract rq;
int main(void) { WHICH return 0; }
"#;

/// Cycles of the 256-tap dot products (float and fract MAC) over an empty program.
// TRLC-LINKS: REQ-TC-061
fn dot_rows() -> [(&'static str, u64); 2] {
    let run_dot = |body: &str| -> u64 {
        let src = DOT_C.replace("WHICH", body);
        simrun::run_c_program(&[("d.c", &src)]).unwrap().1
    };
    let dbase = run_dot("");
    [
        (
            "dot product float, 256 taps (x in DM, h in PM)",
            run_dot("rf = dot_f(dx, dh, 256);") - dbase,
        ),
        (
            "dot product fract (MAC), 256 taps (x in DM, h in PM)",
            run_dot("rq = dot_q(qx, qh, 256);") - dbase,
        ),
    ]
}

/// Cycles of the library kernels with the number of taps, sections or butterflies.
// TRLC-LINKS: REQ-TC-061
fn kernel_rows() -> [(&'static str, u64, u64); 3] {
    let run = |body: &str| -> u64 {
        let src = format!("{}\nint main(void) {{ {} return 0; }}\n", BENCH_DECLS, body);
        simrun::run_c_program(&[("b.c", &src), ("dsp.c", libsharc_rt::DSP_C)])
            .unwrap()
            .1
    };
    let base = run("");
    let tw = run("sharc_fft_twiddles(tw, 64);");
    [
        (
            "FIR fract, 64 samples x 16 taps",
            run("sharc_fir_fr(xq, yq, 64, hq, 16, st);") - base,
            64 * 16,
        ),
        (
            "biquad float, 64 samples x 4 sections",
            run("sharc_biquad_f(xf, yf, 64, coef, bst, 4);") - base,
            64 * 4,
        ),
        (
            "FFT float complex, 64 points",
            run("sharc_fft_twiddles(tw, 64); sharc_fft_f(d, 64, tw);") - tw,
            64 * 6 / 2,
        ),
    ]
}

/// Cycle counts of the DSP kernels (printed; recorded in docs/perf.md). Run with
/// `cargo test -p sharc-cc --test dsp_sim bench -- --nocapture`.
// TRLC-LINKS: REQ-TC-061
#[test]
fn bench_kernels() {
    let dots = dot_rows();
    let kernels = kernel_rows();
    for (name, c) in dots {
        eprintln!(
            "| {} | {} cycles | {:.2} per tap |",
            name,
            c,
            c as f64 / 256.0
        );
    }
    for (name, c, units) in kernels {
        eprintln!(
            "| {} | {} cycles | {:.1} per tap/section/butterfly |",
            name,
            c,
            c as f64 / units as f64
        );
    }
}

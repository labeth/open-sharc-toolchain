// ENGMODEL-OWNER-UNIT: FU-TC-RT
//! libsharc-rt accelerator drivers (`accel.c`) compiled with sharc-cc and run on the `sharc`
//! core with the `adsp2146x` peripherals attached (FIR and IIR accelerators modelled there),
//! checked against the software kernels of `dsp.c` run in the same program and against
//! host reference models.

mod simrun;

use adsp2146x::{Adsp2146x, Config, CoreLink, DmaWidth, ResetKind};
use sharc::{CoreSide, Sharc, SharcBus, Width};

/// The peripherals as the core's bus: the minimum of a board (DMA to internal memory,
/// interrupt lines, time) for programs that only use on-chip resources.
struct Link<'a> {
    side: &'a mut CoreSide,
}

fn width(w: DmaWidth) -> Width {
    match w {
        DmaWidth::W16 => Width::W16,
        DmaWidth::W32 => Width::W32,
        DmaWidth::W48 => Width::W48,
        DmaWidth::W64 => Width::W64,
    }
}

impl CoreLink for Link<'_> {
    fn now(&self) -> u64 {
        self.side.now()
    }
    fn dma_read(&mut self, addr: u32, w: DmaWidth) -> Option<u64> {
        self.side.dma_read(addr, width(w))
    }
    fn dma_write(&mut self, addr: u32, w: DmaWidth, v: u64) -> bool {
        self.side.dma_write(addr, width(w), v)
    }
    fn irq_line(&mut self, p: u8, level: bool) {
        self.side.irq_line(p, level)
    }
    fn irq_latch(&mut self, p: u8) {
        self.side.irq_latch(p)
    }
    fn irq_pin(&mut self, irq: u8, level: bool) {
        self.side.irq_pin(irq, level)
    }
    fn sysctl(&self) -> u32 {
        self.side.sysctl
    }
    fn clock_changed(&mut self, hz: u64) {
        self.side.clock_changed(hz)
    }
    fn boot_idle(&mut self) {
        self.side.boot_idle()
    }
}

struct Bus<'a> {
    per: &'a mut Adsp2146x,
}

impl SharcBus for Bus<'_> {
    fn iop_read(&mut self, addr: u32, side: &mut CoreSide) -> u32 {
        self.per.iop_read(addr, &mut Link { side })
    }
    fn iop_write(&mut self, addr: u32, v: u32, side: &mut CoreSide) {
        self.per.iop_write(addr, v, &mut Link { side })
    }
    fn iop_stall(&mut self, addr: u32, write: bool) -> bool {
        self.per.iop_stall(addr, write)
    }
    fn next_event(&mut self) -> Option<u64> {
        self.per.next_event()
    }
    fn run_until(&mut self, t: u64, side: &mut CoreSide) {
        self.per.run_until(t, &mut Link { side })
    }
}

struct Run {
    code: u32,
    s: Sharc,
    exe: sharc_obj::Object,
    log: Vec<String>,
}

impl Run {
    fn words(&self, n: &str, len: usize) -> Vec<u32> {
        let a = self
            .exe
            .symbols
            .iter()
            .find(|s| s.name == n)
            .unwrap_or_else(|| panic!("no symbol {}", n))
            .value;
        (0..len)
            .map(|k| self.s.read_dm32(a + k as u32).unwrap())
            .collect()
    }
    fn floats(&self, n: &str, len: usize) -> Vec<f32> {
        self.words(n, len).into_iter().map(f32::from_bits).collect()
    }
}

/// Compiles `main_c` with `dsp.c` and `accel.c` (include path: libsharc-rt sources and the
/// test register header `tests/include/adsp2146x.h`) and links them with crt0.
// TRLC-LINKS: REQ-TC-061
fn build(main_c: &str) -> Result<sharc_obj::Object, String> {
    let o = sharc_cc::driver::Opts {
        include_dirs: vec![
            concat!(env!("CARGO_MANIFEST_DIR"), "/../libsharc-rt/src").to_string(),
            concat!(env!("CARGO_MANIFEST_DIR"), "/tests/include").to_string(),
        ],
        ..Default::default()
    };
    let mut objs = Vec::new();
    for (name, src) in [
        ("main.c", main_c),
        ("dsp.c", libsharc_rt::DSP_C),
        ("accel.c", libsharc_rt::ACCEL_C),
    ] {
        let asm = sharc_cc::driver::to_asm(src, name, &o)?;
        objs.push((
            name.to_string(),
            sharc_cc::driver::assemble(&asm, name, &o)?,
        ));
    }
    Ok(sharc_cc::driver::link(objs, &o)?.exe)
}

/// Compiles and links `main_c` ([`build`]) and runs it from reset until the core idles.
// TRLC-LINKS: REQ-TC-061
fn run(main_c: &str) -> Result<Run, String> {
    let exe = build(main_c)?;
    let mut s = simrun::load(&exe)?;
    let cfg = Config {
        boot_cfg: 3, // no boot: the program is loaded directly (DS table 8)
        ..Config::default()
    };
    let mut per = Adsp2146x::new(cfg);
    per.reset(ResetKind::PowerOn, &mut Link { side: &mut s.side });
    let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).map(|x| x.value);
    s.core.pc = sym("_start").ok_or("no _start")?;
    let mut steps = 0u64;
    while !s.core.idle {
        steps += 1;
        if steps > 50_000_000 {
            return Err(format!("timeout at pc {:#x}", s.core.pc));
        }
        s.step(&mut Bus { per: &mut per })
            .map_err(|e| format!("stopped: {:?} at {:#x}", e, s.core.pc))?;
    }
    eprintln!("accelerator test: {} instructions", steps);
    let code = s
        .read_dm32(sym("__sharc_exit_code").ok_or("no exit code symbol")?)
        .unwrap();
    let mut log: Vec<String> = per
        .take_log()
        .into_iter()
        .filter(|e| e.unimpl)
        .map(|e| e.msg)
        .collect();
    log.append(&mut s.side.unimpl);
    Ok(Run { code, s, exe, log })
}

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

/// Host model of sharc_fir_fr over a whole stream (zero initial state): exact sum of the
/// doubled products, saturated to 64 bits, top 32 bits.
fn fir_fr_model(x: &[u32], h: &[u32]) -> Vec<u32> {
    (0..x.len())
        .map(|n| {
            let mut acc: i128 = 0;
            for (k, &c) in h.iter().enumerate() {
                if n >= k {
                    acc += ((c as i32 as i128) * (x[n - k] as i32 as i128)) << 1;
                }
            }
            (acc.clamp(-(1i128 << 63), (1i128 << 63) - 1) >> 32) as u32
        })
        .collect()
}

// Fixed-point FIR: two blocks (the first longer than one accelerator window chunk).
const N1: usize = 150;
const N2: usize = 37;
const TQ: usize = 9;
// Float FIR: two blocks.
const F1: usize = 40;
const F2: usize = 13;
const TF: usize = 11;
// Biquads: two blocks, the first longer than one IIR window chunk (64).
const B1: usize = 100;
const B2: usize = 21;
/// Three biquad sections.
const COEF: [f32; 15] = [
    0.25, 0.5, 0.25, -0.5, 0.125, 0.5, -0.25, 0.125, 0.25, 0.0625, 0.375, 0.0, -0.375, -0.75, 0.5,
];

/// The inputs of the FIR and IIR test: fract samples and taps, float samples and taps,
/// biquad samples.
struct FirIir {
    xq: Vec<u32>,
    hq: Vec<u32>,
    xf: Vec<f32>,
    hf: Vec<f32>,
    xb: Vec<f32>,
}

// TRLC-LINKS: REQ-TC-061
fn fir_iir_inputs(r: &mut Rng) -> FirIir {
    let xq: Vec<u32> = (0..N1 + N2)
        .map(|_| (r.next() as u32) >> (r.next() % 3))
        .collect();
    let mut hq: Vec<u32> = (0..TQ).map(|_| (r.next() as u32) >> 1).collect();
    // full-scale taps and inputs so that some outputs saturate
    hq[0] = 0x7FFF_FFFF;
    hq[1] = 0x7FFF_FFFF;
    let xf: Vec<f32> = (0..F1 + F2).map(|_| r.sample()).collect();
    let hf: Vec<f32> = (0..TF).map(|_| r.sample()).collect();
    let xb: Vec<f32> = (0..B1 + B2).map(|_| r.sample()).collect();
    FirIir { xq, hq, xf, hf, xb }
}

/// The data of the FIR and IIR test program.
// TRLC-LINKS: REQ-TC-061
fn fir_iir_data_c(inp: &FirIir) -> String {
    format!(
        r#"
#include <stdfix.h>
#include "accel.h"
void sharc_fir_fr(const fract *x, fract *y, int n, const fract *h, int taps, fract *state);
void sharc_biquad_f(const float *x, float *y, int n, const float *coef, float *state, int sections);
union {{ unsigned u[{NQ}]; fract f[{NQ}]; }} xq = {{ {{ {xq} }} }};
union {{ unsigned u[{TQ}]; fract f[{TQ}]; }} hq = {{ {{ {hq} }} }};
fract yq_sw[{NQ}], yq_hw[{NQ}];
fract stq_sw[{TQ}], stq_hw[{TQ}];
unsigned wq[SHARC_FIR_ACCEL_FR_WORK({N1}, {TQ})];
float xf[{NF}] = {{ {xf} }};
float hf[{TF}] = {{ {hf} }};
float yf[{NF}];
float stf[{TF}];
float wf[SHARC_FIR_ACCEL_F_WORK({F1}, {TF})];
float xb[{NB}] = {{ {xb} }};
float coef[15] = {{ {coef} }};
float yb_sw[{NB}], yb_hw[{NB}];
float stb_sw[6], stb_hw[6];
float wb[SHARC_IIR_ACCEL_F_WORK(3)];
"#,
        NQ = N1 + N2,
        NF = F1 + F2,
        NB = B1 + B2,
        xq = c_words(&inp.xq),
        hq = c_words(&inp.hq),
        xf = c_floats(&inp.xf),
        hf = c_floats(&inp.hf),
        xb = c_floats(&inp.xb),
        coef = c_floats(&COEF),
    )
}

/// The main function of the FIR and IIR test program: each kernel in software and on the
/// accelerator, in two blocks.
// TRLC-LINKS: REQ-TC-061
fn fir_iir_main_c() -> String {
    format!(
        r#"int main(void) {{
    int e = 0;
    sharc_fir_fr(xq.f, yq_sw, {N1}, hq.f, {TQ}, stq_sw);
    sharc_fir_fr(xq.f + {N1}, yq_sw + {N1}, {N2}, hq.f, {TQ}, stq_sw);
    e |= sharc_fir_accel_fr(xq.f, yq_hw, {N1}, hq.f, {TQ}, stq_hw, wq);
    e |= sharc_fir_accel_fr(xq.f + {N1}, yq_hw + {N1}, {N2}, hq.f, {TQ}, stq_hw, wq);
    e |= sharc_fir_accel_f(xf, yf, {F1}, hf, {TF}, stf, wf);
    e |= sharc_fir_accel_f(xf + {F1}, yf + {F1}, {F2}, hf, {TF}, stf, wf);
    sharc_biquad_f(xb, yb_sw, {B1}, coef, stb_sw, 3);
    sharc_biquad_f(xb + {B1}, yb_sw + {B1}, {B2}, coef, stb_sw, 3);
    e |= sharc_biquad_accel_f(xb, yb_hw, {B1}, coef, stb_hw, 3, wb);
    e |= sharc_biquad_accel_f(xb + {B1}, yb_hw + {B1}, {B2}, coef, stb_hw, 3, wb);
    return e ? 1 : 1234;
}}
"#
    )
}

/// FIR fract: bit-identical to sharc_fir_fr, outputs and state, and to the host model.
// TRLC-LINKS: REQ-TC-061
fn check_fir_fract(run: &Run, inp: &FirIir) {
    let sw = run.words("_yq_sw", N1 + N2);
    let hw = run.words("_yq_hw", N1 + N2);
    let model = fir_fr_model(&inp.xq, &inp.hq);
    assert_eq!(sw, model, "software FIR vs model");
    for n in 0..N1 + N2 {
        assert_eq!(hw[n], sw[n], "accelerator FIR fract y[{}]", n);
    }
    assert!(
        model.iter().any(|&v| v == 0x7FFF_FFFF || v == 0x8000_0000),
        "test data should saturate some outputs"
    );
    assert_eq!(run.words("_stq_hw", TQ - 1), run.words("_stq_sw", TQ - 1));
}

/// FIR float: the accelerator's summation order (four MACs, HWR 7-35) is not the direct
/// order, so compare with the exact sum: |error| <= 2 * taps * 2^-24 * sum |h x|.
// TRLC-LINKS: REQ-TC-061
fn check_fir_float(run: &Run, inp: &FirIir) {
    let (xf, hf) = (&inp.xf, &inp.hf);
    let yf = run.floats("_yf", F1 + F2);
    for n in 0..F1 + F2 {
        let (mut exact, mut mag) = (0f64, 0f64);
        for k in 0..TF.min(n + 1) {
            let p = hf[k] as f64 * xf[n - k] as f64;
            exact += p;
            mag += p.abs();
        }
        let tol = 2.0 * TF as f64 * mag * f64::powi(2.0, -24);
        assert!(
            (yf[n] as f64 - exact).abs() <= tol,
            "accelerator FIR float y[{}] = {} vs {} (tol {})",
            n,
            yf[n],
            exact,
            tol
        );
    }
    let stf = run.floats("_stf", TF - 1);
    assert_eq!(&stf[..], &xf[F1 + F2 - (TF - 1)..]);
}

/// Biquads: bit-identical to sharc_biquad_f (same operations, both round to nearest).
// TRLC-LINKS: REQ-TC-061
fn check_biquads(run: &Run) {
    let sw = run.words("_yb_sw", B1 + B2);
    let hw = run.words("_yb_hw", B1 + B2);
    for n in 0..B1 + B2 {
        assert_eq!(
            hw[n],
            sw[n],
            "accelerator biquad y[{}]: {} vs {}",
            n,
            f32::from_bits(hw[n]),
            f32::from_bits(sw[n])
        );
    }
    assert_eq!(run.words("_stb_hw", 6), run.words("_stb_sw", 6));
}

// TRLC-LINKS: REQ-TC-061
#[test]
fn fir_and_iir_accelerators_match_software_kernels() {
    let inp = fir_iir_inputs(&mut Rng(0x0BAD_5EED_1234_5678));
    let main_c = fir_iir_data_c(&inp) + &fir_iir_main_c();
    let run = run(&main_c).unwrap_or_else(|e| panic!("{}", e));
    assert!(run.log.is_empty(), "simulator reports: {:?}", run.log);
    assert_eq!(run.code, 1234);
    check_fir_fract(&run, &inp);
    check_fir_float(&run, &inp);
    check_biquads(&run);
}

/// One channel of the two-channel FIR test: output symbol, coefficients (direct order),
/// input, taps and window.
struct Channel {
    name: &'static str,
    c: Vec<f32>,
    x: Vec<f32>,
    taps: usize,
    w: usize,
}

/// The two-channel program: a TCB per channel, linked into one TDM round, run once; the
/// written-back index registers relative to the buffer starts go to `wb`.
// TRLC-LINKS: REQ-TC-061
fn chain_main_c(ch: &[Channel; 2]) -> String {
    let rev = |c: &[f32]| c.iter().rev().copied().collect::<Vec<_>>();
    format!(
        r#"
#include "accel.h"
#include <adsp2146x.h>
float c0r[{t0}] = {{ {c0r} }};
float c1r[{t1}] = {{ {c1r} }};
float x0[{l0}] = {{ {x0} }};
float x1[{l1}] = {{ {x1} }};
float y0[{w0}], y1[{w1}];
sharc_fir_tcb tcb[2];
unsigned wb[4];
int main(void) {{
    if (sharc_fir_accel_tcb(&tcb[0], c0r, {t0}, x0, {l0}, x0, y0, {w0}, {w0}, 0) ||
        sharc_fir_accel_tcb(&tcb[1], c1r, {t1}, x1, {l1}, x1, y1, {w1}, {w1}, 0))
        return 1;
    sharc_fir_accel_link(&tcb[0], &tcb[1]);
    sharc_fir_accel_link(&tcb[1], &tcb[0]);
    sharc_fir_accel_start(&tcb[0], 2, 0);
    sharc_fir_accel_wait();
    sharc_fir_accel_stop();
    wb[0] = tcb[0].ii - sharc_accel_addr(x0);
    wb[1] = tcb[0].oi - sharc_accel_addr(y0);
    wb[2] = tcb[1].ii - sharc_accel_addr(x1);
    wb[3] = tcb[1].oi - sharc_accel_addr(y1);
    return 1234;
}}
"#,
        t0 = ch[0].taps,
        t1 = ch[1].taps,
        w0 = ch[0].w,
        w1 = ch[1].w,
        l0 = ch[0].x.len(),
        l1 = ch[1].x.len(),
        c0r = c_floats(&rev(&ch[0].c)),
        c1r = c_floats(&rev(&ch[1].c)),
        x0 = c_floats(&ch[0].x),
        x1 = c_floats(&ch[1].x),
    )
}

/// The outputs of one channel against the exact sums within the summation-order bound.
// TRLC-LINKS: REQ-TC-061
fn check_channel(run: &Run, ch: &Channel) {
    let (name, c, x, taps) = (ch.name, &ch.c, &ch.x, ch.taps);
    let y = run.floats(name, ch.w);
    for i in 0..ch.w {
        let (mut exact, mut mag) = (0f64, 0f64);
        for k in 0..taps {
            let p = c[k] as f64 * x[i + taps - 1 - k] as f64;
            exact += p;
            mag += p.abs();
        }
        let tol = 2.0 * taps as f64 * mag * f64::powi(2.0, -24);
        assert!(
            (y[i] as f64 - exact).abs() <= tol,
            "{}[{}] = {} vs {}",
            name,
            i,
            y[i],
            exact
        );
    }
}

// TRLC-LINKS: REQ-TC-061
#[test]
fn fir_accelerator_two_channel_chain_with_write_back() {
    // Low-level API: two channels in one TDM round, different tap counts and windows; the
    // accelerator writes II + W and OI + W back into each TCB (HWR 7-45).
    let mut r = Rng(0x5151_A0A0_7777_0001);
    let (t0, w0, t1, w1) = (6usize, 10usize, 17usize, 5usize);
    let c0: Vec<f32> = (0..t0).map(|_| r.sample()).collect();
    let c1: Vec<f32> = (0..t1).map(|_| r.sample()).collect();
    let x0: Vec<f32> = (0..t0 - 1 + w0).map(|_| r.sample()).collect();
    let x1: Vec<f32> = (0..t1 - 1 + w1).map(|_| r.sample()).collect();
    let ch = [
        Channel {
            name: "_y0",
            c: c0,
            x: x0,
            taps: t0,
            w: w0,
        },
        Channel {
            name: "_y1",
            c: c1,
            x: x1,
            taps: t1,
            w: w1,
        },
    ];
    let run = run(&chain_main_c(&ch)).unwrap_or_else(|e| panic!("{}", e));
    assert!(run.log.is_empty(), "simulator reports: {:?}", run.log);
    assert_eq!(run.code, 1234);
    // Write back: both windows fit their circular buffers, so II + W and OI + W wrap only
    // for the output (OC = W): OI returns to the buffer start.
    assert_eq!(
        run.words("_wb", 4),
        vec![w0 as u32, 0, w1 as u32, 0],
        "TCB write back (II - IB, OI - OB)"
    );
    for c in &ch {
        check_channel(&run, c);
    }
}

const FFT_N: usize = 32;

/// The FFT program: size checks, coefficients forward and inverse, a bounded poll.
// TRLC-LINKS: REQ-TC-061
fn fft_main_c(fin: &[f32]) -> String {
    format!(
        r#"
#include "accel.h"
void sharc_fft_twiddles(float *tw, int n);
float fin[{N2}] = {{ {fin} }};
float fout[{N2}];
float tw[{N}];
float cf[{N2}], cfi[{N2}];
sharc_fft_tcb ftcb[3];
int done;
int main(void) {{
    int k;
    sharc_fft_twiddles(tw, {N});
    sharc_fft_accel_coefs(cf, tw, {N}, 0);
    sharc_fft_accel_coefs(cfi, tw, {N}, 1);
    if (sharc_fft_accel_start(fin, fout, 8, cf, ftcb) != -1 ||
        sharc_fft_accel_start(fin, fout, 512, cf, ftcb) != -1 ||
        sharc_fft_accel_start(fin, fout, 48, cf, ftcb) != -1)
        return 1;
    if (sharc_fft_accel_start(fin, fout, {N}, cf, ftcb) != 0)
        return 2;
    for (k = 0; k < 20000 && !done; k++)
        done = sharc_fft_accel_poll();
    sharc_fft_accel_stop();
    return 1234;
}}
"#,
        N = FFT_N,
        N2 = 2 * FFT_N,
        fin = c_floats(fin),
    )
}

/// Coefficient buffer: cosine, sine, -sine, cosine forward and cosine, -sine, sine,
/// cosine inverse (HWR 7-8, 7-14).
// TRLC-LINKS: REQ-TC-061
fn check_fft_coefs(run: &Run) {
    const N: usize = FFT_N;
    let tw = run.floats("_tw", N);
    let cf = run.floats("_cf", 2 * N);
    let cfi = run.floats("_cfi", 2 * N);
    for k in 0..N / 2 {
        let (c, s) = (tw[2 * k], -tw[2 * k + 1]);
        assert_eq!(&cf[4 * k..4 * k + 4], &[c, s, -s, c], "cf[{}]", k);
        assert_eq!(&cfi[4 * k..4 * k + 4], &[c, -s, s, c], "cfi[{}]", k);
        let a = 2.0 * std::f64::consts::PI * k as f64 / N as f64;
        assert!((c as f64 - a.cos()).abs() < 1e-6 && (s as f64 - a.sin()).abs() < 1e-6);
    }
}

/// Chain set up as documented: coefficient TCB -> data TCB -> end; one output TCB.
// TRLC-LINKS: REQ-TC-061
fn check_fft_chain(run: &Run) {
    let n2 = 2 * FFT_N as u32;
    let t = run.words("_ftcb", 18);
    let addr = |n: &str| run.exe.symbols.iter().find(|s| s.name == n).unwrap().value & 0x7FFFF;
    let tcb = addr("_ftcb");
    let words: [(std::ops::Range<usize>, Vec<u32>, &str); 5] = [
        (
            0..1,
            vec![tcb + 11],
            "coefficient TCB chains to the data TCB's index word",
        ),
        (3..6, vec![n2, 1, addr("_cf")], "coefficient TCB"),
        (6..7, vec![0], "data TCB ends the input chain"),
        (
            7..12,
            vec![addr("_fin"), n2, n2, 1, addr("_fin")],
            "data TCB",
        ),
        (
            13..18,
            vec![addr("_fout"), n2, n2, 1, addr("_fout")],
            "output TCB",
        ),
    ];
    for (range, want, what) in words {
        assert_eq!(&t[range], &want[..], "{what}");
    }
}

/// The transform against a double-precision DFT.
// TRLC-LINKS: REQ-TC-061
fn check_fft_out(run: &Run, fin: &[f32]) {
    const N: usize = FFT_N;
    let out = run.floats("_fout", 2 * N);
    let mut maxerr = 0f64;
    for k in 0..N {
        let (mut re, mut im) = (0f64, 0f64);
        for j in 0..N {
            let a = -2.0 * std::f64::consts::PI * (k * j) as f64 / N as f64;
            let (xr, xi) = (fin[2 * j] as f64, fin[2 * j + 1] as f64);
            re += xr * a.cos() - xi * a.sin();
            im += xr * a.sin() + xi * a.cos();
        }
        maxerr = maxerr
            .max((out[2 * k] as f64 - re).abs())
            .max((out[2 * k + 1] as f64 - im).abs());
    }
    assert!(maxerr < 1e-4, "FFT accelerator max error {}", maxerr);
}

// TRLC-LINKS: REQ-TC-061
#[test]
fn fft_accelerator_matches_dft() {
    // Small FFT through the driver with a bounded poll: size checks, coefficient layout,
    // TCB chain, and the transform against a double-precision DFT.
    let mut r = Rng(0xFF7F_0000_1111_2222);
    let fin: Vec<f32> = (0..2 * FFT_N).map(|_| r.sample()).collect();
    let run = run(&fft_main_c(&fin)).unwrap_or_else(|e| panic!("{}", e));
    assert_eq!(run.code, 1234);
    check_fft_coefs(&run);
    check_fft_chain(&run);
    assert_eq!(
        run.words("_done", 1)[0],
        1,
        "FFT did not complete: {:?}",
        run.log
    );
    assert!(run.log.is_empty(), "simulator reports: {:?}", run.log);
    check_fft_out(&run, &fin);
}

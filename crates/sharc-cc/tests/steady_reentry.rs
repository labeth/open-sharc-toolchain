// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Steady copies entered after the first iterations (`SIR_STEADY_REENTRY=1`, sir `unswitch`
//! and `steadymem` re-entry): a Faust-shaped kernel with the first-sample pulse `iVec0`,
//! called with blocks of 0, 1, 16 and 47 samples and with the pulse reset between calls (the
//! original loop runs again, and goes over to the steady copy after its first sample). The
//! simulator's outputs equal the interpreter's bit for bit on both CPUs, with and without
//! the setting, and the setting changes the adsp-2146x listing (on the adsp-2156x the loop
//! gets no steady copy).

mod simrun;

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;

const SRC: &str = r#"
typedef struct {
    int iVec0[2];
    float fRec0[2], fRec1[2], fRec2[3];
    float fConst0, fConst1;
} dsp_t;

static dsp_t d;
float in[64];
float out[256];

__attribute__((noinline)) void compute(dsp_t *dsp, int count, const float *input, float *output)
{
    for (int i0 = 0; i0 < count; i0 = i0 + 1) {
        dsp->iVec0[0] = 1;
        float fTemp0 = (float)(1 - dsp->iVec0[1]);
        dsp->fRec0[0] = 0.999f * dsp->fRec0[1] + dsp->fConst0 * fTemp0;
        dsp->fRec1[0] = dsp->fRec1[1] * 0.5f + dsp->fConst1 * (float)dsp->iVec0[1] + fTemp0;
        dsp->fRec2[0] = input[i0] - (dsp->fRec0[0] * dsp->fRec2[1] + 0.25f * dsp->fRec2[2]);
        output[i0] = dsp->fRec2[0] * dsp->fRec1[0] + fTemp0;
        dsp->iVec0[1] = dsp->iVec0[0];
        dsp->fRec0[1] = dsp->fRec0[0];
        dsp->fRec1[1] = dsp->fRec1[0];
        dsp->fRec2[2] = dsp->fRec2[1];
        dsp->fRec2[1] = dsp->fRec2[0];
    }
}

int main(void)
{
    for (int k = 0; k < 64; k++)
        in[k] = (float)((k * 37) % 19) * 0.05f - 0.4f;
    d.fConst0 = 0.125f;
    d.fConst1 = 0.0625f;
    compute(&d, 0, in, out);
    compute(&d, 16, in, out);
    compute(&d, 1, in + 16, out + 16);
    compute(&d, 47, in + 17, out + 17);
    d.iVec0[0] = 0;
    d.iVec0[1] = 0;
    compute(&d, 64, in, out + 64);
    d.iVec0[1] = 0;
    compute(&d, 64, in, out + 128);
    d.iVec0[0] = 0;
    compute(&d, 64, in, out + 192);
    return 256;
}
"#;

/// The interpreter's `out` (unoptimised IR).
fn interp() -> Vec<u32> {
    let tu = cfront::parse(SRC, "pulse.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    assert_eq!(it.call("_main", &[]).unwrap(), Some(sir::Val::W(256)));
    it.read_global("_out", 256).unwrap()
}

/// The listing and the simulator's `out`, compiled for `cpu` with the setting `on`.
fn build(cpu: Cpu, on: bool) -> (String, Vec<u32>) {
    std::env::set_var("SIR_STEADY_REENTRY", if on { "1" } else { "0" });
    let o = Opts {
        cpu,
        ..Default::default()
    };
    let asm = sharc_cc::driver::to_asm(SRC, "pulse.c", &o).unwrap();
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("pulse.c", SRC)], &o).unwrap();
    std::env::remove_var("SIR_STEADY_REENTRY");
    assert_eq!(code, 256);
    let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    (asm, (0..256).map(|k| s.read_dm32(a + k).unwrap()).collect())
}

// TRLC-LINKS: REQ-TC-1283
#[test]
fn reentered_steady_copies_agree() {
    let want = interp();
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (plain, got) = build(cpu, false);
        assert_eq!(got, want, "{cpu:?} off");
        let (reentered, got) = build(cpu, true);
        assert_eq!(got, want, "{cpu:?} on");
        if cpu == Cpu::Adsp2146x {
            assert_ne!(plain, reentered);
        }
    }
}

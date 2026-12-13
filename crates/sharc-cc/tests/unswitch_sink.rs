// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Loop unswitching, steady-state versioning, held-state memoisation and late select
//! sinking (sir `unswitch`, `memo`, `sink`) on Faust-shaped kernels: a bypass switch
//! (`iSlow0 ? x : y`), the first-sample pulse (`1 - iVec0[1]`) and a sample-and-hold
//! tracker whose crossing work (a division, a period shift register) only feeds selects.
//! The interpreter (unoptimised IR), mirsim and the `sharc` simulator agree at `-O2` and
//! `-Os`, with the switches flipping between calls.

mod simrun;

use sharc_cc::driver::Opts;
use sir::{Opcode, Term};

const SRC: &str = r#"
#define B 16
typedef struct {
    float fRec0[3], fRec1[2], fRec2[2];
    int iVec0[2];
    float fRec3[2];
    float fRec4[2], fRec5[2], fRec6[2], fRec7[2], fRec8[2], fRec9[2];
    int iRec10[2], iRec11[2];
    float fRec12[2], fRec13[2], fRec14[2], fRec15[2], fRec16[2];
    float fLp[8];
} dsp_t;

static dsp_t d;
volatile float vin[64];
float in[64];
float out[6 * 64];

/* crybaby: a bypass checkbox selects inside the sample loop. */
void bypass(dsp_t *dsp, int count, const float *input, float *output, float chk, float a, float b)
{
    int iSlow0 = (int)chk;
    for (int i0 = 0; i0 < count; i0 = i0 + 1) {
        dsp->fRec1[0] = a + 0.999f * dsp->fRec1[1];
        dsp->fRec2[0] = 0.999f * dsp->fRec2[1] - b;
        float fTemp0 = input[i0];
        dsp->fRec0[0] = ((iSlow0) ? 0.0f : fTemp0) - (dsp->fRec2[0] * dsp->fRec0[1] + dsp->fRec1[0] * dsp->fRec0[2]);
        output[i0] = ((iSlow0) ? fTemp0 : dsp->fRec0[0] - dsp->fRec0[1]);
        dsp->fRec1[1] = dsp->fRec1[0];
        dsp->fRec2[1] = dsp->fRec2[0];
        dsp->fRec0[2] = dsp->fRec0[1];
        dsp->fRec0[1] = dsp->fRec0[0];
    }
}

/* flanger: the first-sample pulse 1 - iVec0[1] (0 after the very first sample). */
void pulse(dsp_t *dsp, int count, const float *input, float *output, float g)
{
    for (int i0 = 0; i0 < count; i0 = i0 + 1) {
        dsp->iVec0[0] = 1;
        int iTemp0 = 1 - dsp->iVec0[1];
        dsp->fRec3[0] = ((iTemp0) ? g : 0.5f * dsp->fRec3[1] + input[i0]);
        output[i0] = dsp->fRec3[0] * (float)(dsp->iVec0[1] + 2);
        dsp->iVec0[1] = dsp->iVec0[0];
        dsp->fRec3[1] = dsp->fRec3[0];
    }
}

#define LP(k) x = dsp->fLp[k] + 0.25f * (x - dsp->fLp[k]); dsp->fLp[k] = x;

/* trk: zero crossings hold a period estimate; the division and the period tests only
   matter at a crossing. The low-pass chain makes the body large. */
void track(dsp_t *dsp, int count, const float *input, float *output, float lo, float hi)
{
    for (int i0 = 0; i0 < count; i0 = i0 + 1) {
        float x = input[i0];
        LP(0) LP(1) LP(2) LP(3) LP(4) LP(5) LP(6) LP(7)
        dsp->fRec4[0] = x;
        int iTemp13 = (dsp->fRec4[0] > 0.0f) * dsp->iRec10[1] * (dsp->fRec4[1] <= 0.0f);
        int iTemp14 = 1 - iTemp13;
        dsp->iRec10[0] = ((dsp->fRec4[0] < -0.1f) ? 1 : dsp->iRec10[1] * iTemp14);
        int iTemp15 = iTemp13 != 0;
        float fTemp16 = dsp->fRec4[1] / (dsp->fRec4[1] + (float)(dsp->fRec4[1] == dsp->fRec4[0]) - dsp->fRec4[0]);
        dsp->fRec5[0] = ((iTemp15) ? fTemp16 : dsp->fRec5[1]);
        int iTemp17 = dsp->iRec11[1] + 1;
        dsp->iRec11[0] = iTemp14 * iTemp17;
        dsp->fRec6[0] = ((iTemp15) ? (float)(iTemp17) + fTemp16 - dsp->fRec5[1] : dsp->fRec6[1]);
        dsp->fRec7[0] = ((iTemp15) ? dsp->fRec6[1] : dsp->fRec7[1]);
        dsp->fRec8[0] = ((iTemp15) ? dsp->fRec7[1] : dsp->fRec8[1]);
        float fTemp18 = dsp->fRec6[0] + dsp->fRec7[0];
        int iTemp19 = (__builtin_fabsf(dsp->fRec6[0] - dsp->fRec7[0]) < (0.025f * dsp->fRec6[0])) * (dsp->fRec6[0] > lo) * (dsp->fRec6[0] < hi);
        int iTemp21 = (__builtin_fabsf(fTemp18 - (dsp->fRec7[0] + dsp->fRec8[0])) < 0.025f * fTemp18) * (1 - iTemp19) * (fTemp18 > lo) * (fTemp18 < hi);
        float fThr = 1.6f * ((iTemp21) ? fTemp18 : dsp->fRec6[0]) + 0.5f * (dsp->fRec7[0] - dsp->fRec8[0]) * dsp->fRec6[0];
        dsp->fRec9[0] = ((iTemp15) ? fThr : dsp->fRec9[1]);
        dsp->fRec12[0] = 0.99f * dsp->fRec12[1] + 0.01f * x;
        dsp->fRec13[0] = 0.98f * dsp->fRec13[1] + 0.02f * dsp->fRec12[0];
        dsp->fRec14[0] = 0.97f * dsp->fRec14[1] + 0.03f * dsp->fRec13[0];
        dsp->fRec15[0] = 0.96f * dsp->fRec15[1] + 0.04f * dsp->fRec14[0];
        dsp->fRec16[0] = 0.95f * dsp->fRec16[1] + 0.05f * dsp->fRec15[0];
        output[i0] = dsp->fRec16[0] + dsp->fRec9[0] * fThr + (float)(iTemp19 + 2 * iTemp21);
        dsp->fRec4[1] = dsp->fRec4[0];
        dsp->iRec10[1] = dsp->iRec10[0];
        dsp->fRec5[1] = dsp->fRec5[0];
        dsp->iRec11[1] = dsp->iRec11[0];
        dsp->fRec6[1] = dsp->fRec6[0];
        dsp->fRec7[1] = dsp->fRec7[0];
        dsp->fRec8[1] = dsp->fRec8[0];
        dsp->fRec9[1] = dsp->fRec9[0];
        dsp->fRec12[1] = dsp->fRec12[0];
        dsp->fRec13[1] = dsp->fRec13[0];
        dsp->fRec14[1] = dsp->fRec14[0];
        dsp->fRec15[1] = dsp->fRec15[0];
        dsp->fRec16[1] = dsp->fRec16[0];
    }
}

int main(void)
{
    for (int k = 0; k < 64; k++)
        in[k] = vin[k];
    for (int blk = 0; blk < 4; blk++) {
        bypass(&d, B, in + B * blk, out + B * blk, (float)(blk & 1), 0.001f, 0.002f);
        pulse(&d, B, in + B * blk, out + 64 + B * blk, 0.75f);
        track(&d, B, in + B * blk, out + 128 + B * blk, 2.0f, 40.0f);
        track(&d, 0, in, out, 2.0f, 40.0f);
        pulse(&d, 1, in + blk, out + 192 + blk, 0.5f);
    }
    return 7;
}
"#;

const NOUT: u32 = 6 * 64;

/// The test input: a sine-like wave with a few NaN-free extremes, written as data so the
/// compiler cannot fold it.
fn src() -> String {
    let vals: Vec<String> = (0..64)
        .map(|k| {
            let x = ((k as f32) * 0.71).sin() * 1.5 + if k % 13 == 0 { -0.75 } else { 0.0 };
            format!("{:e}f", x)
        })
        .collect();
    SRC.replace(
        "volatile float vin[64];",
        &format!("volatile float vin[64] = {{{}}};", vals.join(", ")),
    )
}

/// Unoptimised reference outputs.
fn interp(src: &str) -> Vec<u32> {
    let tu = cfront::parse(src, "us.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    assert_eq!(it.call("_main", &[]).unwrap(), Some(sir::Val::W(7)));
    it.read_global("_out", NOUT).unwrap()
}

/// Optimised SIR of the kernels.
fn optimised(src: &str) -> sir::Module {
    sharc_cc::c_to_sir(src, "us.c", &Opts::default()).unwrap()
}

/// Loop headers of function `name` (blocks with a predecessor they dominate).
fn loops(m: &sir::Module, name: &str) -> usize {
    let f = m.func(name).unwrap();
    let idom = sir::verify::idoms(f);
    let preds = f.preds();
    (0..f.blocks.len())
        .filter(|h| {
            let hb = sir::Block(*h as u32);
            preds[*h]
                .iter()
                .any(|p| idom[p.0 as usize].is_some() && sir::verify::dominates(&idom, hb, *p))
        })
        .count()
}

/// Selects of function `name`.
fn selects(m: &sir::Module, name: &str) -> usize {
    let f = m.func(name).unwrap();
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == Opcode::Select)
        .count()
}

// TRLC-LINKS: REQ-TC-177, REQ-TC-178
#[test]
fn unswitched_and_sunk_kernels_agree() {
    let src = src();
    let want = interp(&src);
    {
        let m = optimised(&src);
        let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
        let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
        s.fuel = 50_000_000;
        s.call("_main", &[], &[]).unwrap();
        assert_eq!(s.read_global("_out", NOUT).unwrap(), want, "mirsim");
    }
    for (name, o) in [
        ("-O2", Opts::default()),
        (
            "-Os",
            Opts {
                opt_size: true,
                ..Default::default()
            },
        ),
    ] {
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("us.c", &src)], &o).unwrap();
        assert_eq!(code, 7, "{}", name);
        let at = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
        let got: Vec<u32> = (0..NOUT).map(|k| s.read_dm32(at + k).unwrap()).collect();
        assert_eq!(got, want, "{}", name);
    }
}

/// The bypass loop runs as copies without selects (twice as many loops as without
/// unswitching: versioning copies them too); the pulse loop gets a steady copy.
// TRLC-LINKS: REQ-TC-177
#[test]
fn invariant_switches_split_the_loop() {
    let m = optimised(&src());
    let o = Opts {
        no_version: true,
        ..Default::default()
    };
    let plain = sharc_cc::c_to_sir(&src(), "us.c", &o).unwrap();
    assert_eq!(selects(&m, "_bypass"), 0);
    assert!(loops(&m, "_bypass") >= 2 * loops(&plain, "_bypass"));
    assert!(loops(&m, "_pulse") > loops(&plain, "_pulse"));
}

/// At -Os nothing is copied.
// TRLC-LINKS: REQ-TC-177
#[test]
fn no_copies_at_os() {
    let o = Opts {
        opt_size: true,
        ..Default::default()
    };
    let m = sharc_cc::c_to_sir(&src(), "us.c", &o).unwrap();
    assert_eq!(loops(&m, "_bypass"), 1);
    assert_eq!(loops(&m, "_pulse"), 1);
}

/// The tracker's crossing work (the division) runs in a region under the trigger: the
/// block holding the division is entered only by a conditional branch and is no loop header.
// TRLC-LINKS: REQ-TC-178
#[test]
fn crossing_work_is_sunk() {
    let m = optimised(&src());
    let f = m.func("_track").unwrap();
    let preds = f.preds();
    let divs: Vec<usize> = (0..f.blocks.len())
        .filter(|b| f.blocks[*b].insts.iter().any(|i| i.op == Opcode::Div))
        .collect();
    assert!(!divs.is_empty());
    for b in divs {
        let from_cbr = preds[b]
            .iter()
            .all(|p| matches!(f.blocks[p.0 as usize].term, Term::CondBr(..)));
        assert!(from_cbr && preds[b].len() == 1, "bb{b}\n{}", f.name);
    }
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! End-to-end SIMD-region slot filling and SIMD multifunction (`MUL + ALU`) pairing
//! simulator tests on both `adsp-2146x` and `adsp-2156x` (`REQ-TC-660`, `REQ-TC-661`).

use sharc_cc::driver::Opts;
use sharc_cc::mir::{Addr, Comp, Imm, MFunc, Op2, Reg, MI};
use sharc_cc::target::with as with_cpu;
use sharc_isa::target::Cpu;

const SRC: &str = r#"
struct svf {
    float ic1[2];
    float ic2[2];
    float g[2];
    float k[2];
    float a1[2];
    float a2[2];
    float a3[2];
    float gain[2];
    float bias[2];
};

struct svf S;
float in_lr[64];
float out_lr[64];

__attribute__((noinline)) void run(struct svf *s, float *o, const float *x, int n)
{
    for (int i = 0; i < n; i++) {
        float x0 = x[2 * i];
        float x1 = x[2 * i + 1];

        float v3_0 = x0 - s->ic2[0];
        float v3_1 = x1 - s->ic2[1];
        float v1_0 = s->a1[0] * s->ic1[0] + s->a2[0] * v3_0;
        float v1_1 = s->a1[1] * s->ic1[1] + s->a2[1] * v3_1;
        float v2_0 = s->ic2[0] + s->a2[0] * s->ic1[0] + s->a3[0] * v3_0;
        float v2_1 = s->ic2[1] + s->a2[1] * s->ic1[1] + s->a3[1] * v3_1;

        s->ic1[0] = 2.0f * v1_0 - s->ic1[0];
        s->ic1[1] = 2.0f * v1_1 - s->ic1[1];
        s->ic2[0] = 2.0f * v2_0 - s->ic2[0];
        s->ic2[1] = 2.0f * v2_1 - s->ic2[1];

        float y0 = v2_0 * s->gain[0] + s->bias[0] + v1_0 * s->k[0];
        float y1 = v2_1 * s->gain[1] + s->bias[1] + v1_1 * s->k[1];
        o[2 * i] = y0 * s->g[0] + v3_0 * 0.25f;
        o[2 * i + 1] = y1 * s->g[1] + v3_1 * 0.25f;
    }
}

int main(void)
{
    for (int c = 0; c < 2; c++) {
        S.ic1[c] = 0.0f;
        S.ic2[c] = 0.0f;
        S.g[c] = 0.31f + 0.07f * (float)c;
        S.k[c] = 0.72f - 0.11f * (float)c;
        S.a1[c] = 0.76f - 0.03f * (float)c;
        S.a2[c] = 0.23f + 0.02f * (float)c;
        S.a3[c] = 0.09f + 0.01f * (float)c;
        S.gain[c] = 0.85f + 0.05f * (float)c;
        S.bias[c] = 0.015f - 0.03f * (float)c;
    }
    for (int i = 0; i < 64; i++) {
        in_lr[i] = (float)(((i * 29 + 7) % 23) - 11) * 0.07f;
    }
    run(&S, out_lr, in_lr, 32);
    return 0;
}
"#;

const BUF_SRC: &str = r#"
float buf[16];
int main(void)
{
    for (int i = 0; i < 8; i++) buf[i] = 0.25f * (float)(i + 1) - 0.5f;
    for (int i = 8; i < 16; i++) buf[i] = 0.0f;
    return 0;
}
"#;

fn is_mf_pair(mi: &MI) -> bool {
    let MI::Multi(parts) = mi else {
        return false;
    };
    parts
        .iter()
        .filter(|p| sharc_cc::bundle::pair_unit(p).is_some())
        .count()
        >= 2
}

/// Counts instructions and multifunction `MUL + ALU` pairs inside `SimdOn..SimdOff` regions.
fn simd_stats(insts: &[MI]) -> (usize, usize) {
    let (mut in_simd, mut count, mut mf_pairs) = (false, 0usize, 0usize);
    for mi in insts {
        match mi {
            MI::SimdOn(..) => in_simd = true,
            MI::SimdOff(_) => in_simd = false,
            _ if in_simd => {
                count += 1;
                mf_pairs += usize::from(is_mf_pair(mi));
            }
            _ => {}
        }
    }
    (count, mf_pairs)
}

fn run_svf_sim(lm: &sir::Module, funcs: &[MFunc]) -> Vec<u32> {
    let mut s = sharc_cc::mirsim::Sim::new(lm, funcs);
    s.fuel = 20_000_000;
    s.call("_main", &[], &[]).unwrap();
    let mut words = s.read_global("_out_lr", 64).unwrap();
    words.extend(s.read_global("_S", 18).unwrap());
    words
}

/// Executable SIMD kernel with wrong-bank `FMul`/`FAdd` pairs, 2-word loads/stores, and
/// a live PEy value (`S10`) read via `FromS` after `SimdOff`.
fn simd_kernel_mfunc() -> MFunc {
    let r = Reg::R;
    let ld = |d: u8, off: i32| MI::Ld(r(d), false, Addr::Off(Reg::I(4), off));
    let st = |s: u8, off: i32| MI::St(r(s), false, Addr::Off(Reg::I(4), off));
    let fmul = |d: u8, a: u8, b: u8| MI::Comp(None, Comp::Op2(Op2::FMul, r(d), r(a), r(b)));
    let fadd = |d: u8, a: u8, b: u8| MI::Comp(None, Comp::Op2(Op2::FAdd, r(d), r(a), r(b)));
    let zero = |d: u8| MI::Li(r(d), Imm::Num(0));
    MFunc {
        name: "_simd_kern".into(),
        insts: vec![
            MI::Li(Reg::I(4), Imm::Sym("_buf".into(), 0)),
            zero(0),
            zero(4),
            zero(8),
            zero(12),
            ld(10, 0),
            MI::SimdOn(vec![(r(10), r(10))], 0),
            ld(8, 0),
            ld(9, 2),
            ld(0, 4),
            ld(1, 6),
            fmul(2, 8, 9),
            fadd(3, 0, 1),
            fmul(6, 8, 1),
            fadd(7, 2, 3),
            st(6, 8),
            st(7, 10),
            MI::SimdOff(0),
            MI::FromS(r(11), r(10)),
            st(11, 12),
            zero(0),
            zero(1),
            zero(2),
            zero(3),
            zero(4),
            zero(6),
            zero(7),
            zero(8),
            zero(9),
            zero(10),
            zero(11),
            zero(12),
            MI::Ld(Reg::I(12), false, Addr::Off(Reg::I(6), -1)),
            MI::JumpInd(Reg::M(14), Reg::I(12), true),
            MI::Nop,
            MI::Rframe,
        ],
        ..Default::default()
    }
}

fn run_kernel_sim(lm: &sir::Module, base: &[MFunc], kern: MFunc) -> Vec<u32> {
    let mut funcs = base.to_vec();
    funcs.push(kern);
    let mut s = sharc_cc::mirsim::Sim::new(lm, &funcs);
    s.fuel = 2_000_000;
    s.call("_main", &[], &[]).unwrap();
    s.call("_simd_kern", &[], &[]).unwrap();
    s.read_global("_buf", 16).unwrap()
}

// TRLC-LINKS: REQ-TC-660, REQ-TC-661
#[test]
fn simd_c_svf_is_bit_identical_on_both_cpus() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        with_cpu(cpu, || {
            let m = sharc_cc::c_to_sir(SRC, "simd_sf.c", &Opts::default()).unwrap();
            let (lm0, f0) =
                sharc_cc::slotfill::with_slotfill(false, || sharc_cc::compile_mir(&m).unwrap());
            let (lm1, f1) =
                sharc_cc::slotfill::with_slotfill(true, || sharc_cc::compile_mir(&m).unwrap());
            assert_eq!(run_svf_sim(&lm0, &f0), run_svf_sim(&lm1, &f1), "{cpu:?}");
            let run = f1.iter().find(|f| f.name == "_run").unwrap();
            let (simd_len, simd_mf) = simd_stats(&run.insts);
            assert!(
                simd_len > 0 && simd_mf > 0,
                "{cpu:?}: expected SIMD MF pairs (len={simd_len}, mf={simd_mf})"
            );
        });
    }
}

// TRLC-LINKS: REQ-TC-660, REQ-TC-661
#[test]
fn simd_slotfill_and_mf_shorten_and_preserve_sim_results_on_both_cpus() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        with_cpu(cpu, || {
            let m = sharc_cc::c_to_sir(BUF_SRC, "buf.c", &Opts::default()).unwrap();
            let (lm, base) = sharc_cc::compile_mir(&m).unwrap();
            let before = simd_kernel_mfunc();
            let (before_len, before_mf) = simd_stats(&before.insts);
            let mut after = before.clone();
            sharc_cc::slotfill::run(&mut after);
            let (after_len, after_mf) = simd_stats(&after.insts);
            let want = run_kernel_sim(&lm, &base, before);
            let got = run_kernel_sim(&lm, &base, after);
            assert_eq!(
                want, got,
                "{cpu:?}: SIMD slotfill/MF changed simulator output"
            );
            assert!(
                after_len < before_len && after_mf > before_mf,
                "{cpu:?}: expected shorter SIMD run + new MF pair ({before_len}->{after_len}, mf {before_mf}->{after_mf})"
            );
        });
    }
}

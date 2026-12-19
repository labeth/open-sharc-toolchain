// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Post-modify folding past other pointer steps (`SHARC_CC_POSTMOD_PAST=1`,
//! `sharc_cc::peep::fold_post_modify`): a loop whose input load cannot fold (a branch lies
//! between it and its step) ends `DM(0, I0) = R; DM(0, I1) = R; MODIFY(I4, 1); MODIFY(I0, 1);
//! MODIFY(I1, 1)`. With the setting the two stores become `DM(I0, 1) = R` and `DM(I1, 1) = R`
//! and their steps go; the simulator's outputs equal the interpreter's bit for bit on both
//! CPUs, with and without it.

mod simrun;

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;

const SRC: &str = r#"
float in[64], out[128], st[4];

__attribute__((noinline)) void run(const float *x, float *a, float *b, float *s, int n)
{
    float z = s[0], w = s[1];
    for (int i = 0; i < n; i++) {
        float v = x[i];
        if (v > s[2])
            z = z / (v + 1.5f) + s[3] * w;
        else
            z = 0.5f * z + v;
        w = 0.25f * w - v * z;
        a[i] = z;
        b[i] = w;
    }
    s[0] = z;
    s[1] = w;
}

int main(void)
{
    for (int i = 0; i < 64; i++)
        in[i] = (float)((i * 37) % 19) * 0.05f - 0.4f;
    st[2] = 0.1f;
    st[3] = 0.3f;
    run(in, out, out + 64, st, 64);
    run(in + 3, out + 7, out + 70, st, 50);
    return 128;
}
"#;

/// The interpreter's `out` (unoptimised IR).
fn interp() -> Vec<u32> {
    let tu = cfront::parse(SRC, "pm.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    assert_eq!(it.call("_main", &[]).unwrap(), Some(sir::Val::W(128)));
    it.read_global("_out", 128).unwrap()
}

/// `run`'s listing and the simulator's `out`, compiled for `cpu` with the setting `on`.
fn build(cpu: Cpu, on: bool) -> (String, Vec<u32>) {
    std::env::set_var("SHARC_CC_POSTMOD_PAST", if on { "1" } else { "0" });
    let o = Opts {
        cpu,
        ..Default::default()
    };
    let asm = sharc_cc::driver::to_asm(SRC, "pm.c", &o).unwrap();
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("pm.c", SRC)], &o).unwrap();
    std::env::remove_var("SHARC_CC_POSTMOD_PAST");
    assert_eq!(code, 128);
    let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    let words = (0..128).map(|k| s.read_dm32(a + k).unwrap()).collect();
    let run = asm
        .split("_run:")
        .nth(1)
        .unwrap()
        .split("_main:")
        .next()
        .unwrap();
    (run.to_string(), words)
}

// TRLC-LINKS: REQ-TC-1281
#[test]
fn stores_fold_past_other_steps_and_agree() {
    let want = interp();
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (plain, got) = build(cpu, false);
        assert_eq!(got, want, "{cpu:?} off");
        let (folded, got) = build(cpu, true);
        assert_eq!(got, want, "{cpu:?} on");
        let steps = |s: &str| s.matches(", 1);").count();
        let post = |s: &str| s.matches(", 1) = R").count();
        assert!(steps(&folded) < steps(&plain), "{cpu:?}\n{folded}");
        assert!(post(&folded) > post(&plain), "{cpu:?}\n{folded}");
    }
}

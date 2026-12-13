// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Conversions of integers whose value range is within 2^24 in magnitude (sir vrange: 0/1
//! values, masks, small sums) to binary32 without the rounding step (REQ-TC-414): the
//! unoptimised interpreter, mirsim and the `sharc` simulator agree at `-O2`, `-Os` and with
//! `-ffast-math` over integer extremes, and only the unbounded conversion keeps its `RND`.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
#define N 8
volatile int vi[N] = {3, -1, 0, 16777217, 7, -2147483647 - 1, 2147483647, -16777217};
int bi[N];
float out[N * N];

float conv(int a, int b, int x)
{
    int t = (a < b) + (a > 0) * 2;
    int m = x & 1023;
    return (float)t * 0.5f + (float)m + (float)x;
}

int main(void)
{
    for (int k = 0; k < N; k++)
        bi[k] = vi[k];
    int o = 0;
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            out[o++] = conv(bi[i], bi[j], bi[(i * 3 + j) % N]);
    return 5;
}
"#;

const NO: u32 = 8 * 8;

// TRLC-LINKS: REQ-TC-414
/// The outputs in the reference interpreter (unoptimised IR).
fn interp() -> Vec<u32> {
    let tu = cfront::parse(SRC, "xf.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 10_000_000;
    it.call("_main", &[]).unwrap();
    it.read_global("_out", NO).unwrap()
}

// TRLC-LINKS: REQ-TC-414
#[test]
fn bounded_conversions_agree_with_the_interpreter() {
    let want = interp();
    let m = sharc_cc::c_to_sir(SRC, "xf.c", &Opts::default()).unwrap();
    let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    s.fuel = 10_000_000;
    s.call("_main", &[], &[]).unwrap();
    assert_eq!(s.read_global("_out", NO).unwrap(), want, "mirsim");
    let fast = Opts {
        fast_math: true,
        ..Default::default()
    };
    let size = Opts {
        opt_size: true,
        ..Default::default()
    };
    for (name, o) in [
        ("-O2", Opts::default()),
        ("-Os", size),
        ("-ffast-math", fast),
    ] {
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("xf.c", SRC)], &o).unwrap();
        assert_eq!(code, 5, "{}", name);
        let at = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
        let got: Vec<u32> = (0..NO).map(|k| s.read_dm32(at + k).unwrap()).collect();
        assert_eq!(got, want, "{}", name);
    }
}

// TRLC-LINKS: REQ-TC-414
#[test]
fn only_the_unbounded_conversion_rounds() {
    let asm = sharc_cc::driver::to_asm(SRC, "xf.c", &Opts::default()).unwrap();
    let start = asm.find("_conv:").unwrap();
    let f = &asm[start..];
    let f = &f[..f[1..].find("\n_").map_or(f.len(), |e| e + 1)];
    assert_eq!(f.matches("FLOAT").count(), 3, "{}", f);
    assert_eq!(f.matches("RND").count(), 1, "{}", f);
}

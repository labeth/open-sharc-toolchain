// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Lane pairing of straight-line code (crate::slpblock, research note
//! compiler-ideas/faustsimd/DESIGN.md): two SVF bands whose state and coefficients lie
//! interleaved (lane 0 at word 2k, lane 1 at 2k + 1, as the Faust SIR backend lays out lane
//! pairs) inside a sample loop that also does cross-lane work (the bands' outputs summed and
//! compared). The bands run in PEx and PEy in a SIMD region of the loop body; every output
//! word equals the interpreter's at -O2 and -Os, and the validator rejects a region that
//! loses its PEy read-back.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
float out[1024];
int nout;
static void put(float v) { out[nout++] = v; }
unsigned seed = 7u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}

/* s: ic1[2], ic2[2], env[2] (state), a1[2], a2[2], a3[2] (coefficients), interleaved. */
void bank(float *s, const float *x, float *y, int n)
{
    for (int i = 0; i < n; i++) {
        float xi = x[i] * 0.5f;
        float c1 = s[0], c2 = s[2];
        float v3 = xi - c2, v1 = s[6] * c1 + s[8] * v3, v2 = c2 + s[8] * c1 + s[10] * v3;
        float d1 = s[1], d2 = s[3];
        float w3 = xi - d2, w1 = s[7] * d1 + s[9] * w3, w2 = d2 + s[9] * d1 + s[11] * w3;
        s[0] = 2.0f * v1 - c1;
        s[2] = 2.0f * v2 - c2;
        float e0 = s[4] * 0.999f + v2 * v2;
        s[1] = 2.0f * w1 - d1;
        s[3] = 2.0f * w2 - d2;
        float e1 = s[5] * 0.999f + w2 * w2;
        s[4] = e0;
        s[5] = e1;
        y[i] = e0 > e1 ? v2 - w2 * 0.25f : w2 + v2 * 0.25f;
    }
}

float st[12], xin[64], buf[64];

int main(void)
{
    int ns[5] = {0, 1, 2, 7, 33};
    for (int i = 0; i < 64; i++) xin[i] = rnd();
    for (int c = 0; c < 5; c++) {
        for (int k = 0; k < 2; k++) {
            float g = 0.05f * (float)(k + 1);
            st[6 + k] = 1.0f / (1.0f + g * (g + 1.4f));
            st[8 + k] = g * st[6 + k];
            st[10 + k] = g * st[8 + k];
        }
        for (int i = 0; i < 64; i++) buf[i] = 0.0f;
        bank(st, xin, buf, ns[c]);
        for (int i = 0; i < ns[c] + 1; i++) put(buf[i]);
        for (int k = 0; k < 6; k++) put(st[k]);
    }
    return nout;
}
"#;

fn interp() -> (u32, Vec<u32>) {
    let tu = cfront::parse(SRC, "slpblock.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    let n = it.read_global("_nout", 1).unwrap()[0];
    (n, it.read_global("_out", 1024).unwrap())
}

/// The first `n` words of `out[]` of the program built with `o`, run in the simulator.
fn sim_out(o: &Opts, n: u32) -> Vec<u32> {
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("slpblock.c", SRC)], o).unwrap();
    assert_eq!(code, n);
    let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    (0..n).map(|i| s.read_dm32(base + i).unwrap()).collect()
}

/// The assembly of `_bank` at -O2.
fn bank_asm() -> String {
    let m = sharc_cc::c_to_sir(SRC, "slpblock.c", &Opts::default()).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    let start = asm.find("_bank:").unwrap();
    asm[start..].split(".size").next().unwrap().to_string()
}

// TRLC-LINKS: REQ-TC-175
#[test]
fn band_pair_runs_in_a_region_of_the_loop_body() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let asm = bank_asm();
    let on = asm.find("BIT SET MODE1").expect("no SIMD region");
    let lcntr = asm.find("LCNTR").expect("no hardware loop");
    // The region is inside the sample loop, not around it.
    assert!(on > lcntr, "{asm}");
    let (n, want) = interp();
    assert!(n > 40, "{n}");
    let small = Opts {
        opt_size: true,
        ..Default::default()
    };
    for (name, o) in [("-O2", Opts::default()), ("-Os", small)] {
        let got = sim_out(&o, n);
        for (i, (g, w)) in got.iter().zip(&want).enumerate() {
            assert_eq!(g, w, "{name}: out[{i}]");
        }
    }
}

// TRLC-LINKS: REQ-TC-175
#[test]
fn validator_rejects_a_region_without_read_back() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let r = std::thread::spawn(|| {
        sharc_cc::hooks::inject::set("slpblock_no_read_back", true);
        bank_asm()
    })
    .join();
    let msg = match r {
        Err(e) => e.downcast_ref::<String>().cloned().unwrap_or_default(),
        Ok(_) => String::new(),
    };
    assert!(msg.contains("not validated"), "{msg}");
}

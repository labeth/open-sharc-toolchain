// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! End-to-end tests for SIR lane interleaving (`REQ-TC-630`) and `slpblock` offset-sorted
//! 2x2 load transpose / post-prune copy splitting / SHARC+ 4-way region merging
//! (`REQ-TC-631`): verifies SIMD + 2x2 transpose emission and bit-exact simulator vs
//! interpreter output on both ADSP-2146x and SHARC+ (`adsp-2156x`) at `-O2` and `-Os`.

mod simrun;

use sharc_cc::driver::Opts;

const STEREO_HERMITE_SRC: &str = r#"
float out[1024];
int nout;
static void put(float v) { out[nout++] = v; }
unsigned seed = 37u;
static float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}

struct stereo_dsp {
    float dl[68];
    float dr[68];
    float st[8];
    int wp;
    float ph;
};

static inline float hermite4(const float *p, float f)
{
    float y0 = p[0], y1 = p[1], y2 = p[2], y3 = p[3];
    float c1 = 0.5f * (y2 - y0);
    float c2 = y0 - 2.5f * y1 + 2.0f * y2 - 0.5f * y3;
    float c3 = 0.5f * (y3 - y0) + 1.5f * (y1 - y2);
    return ((c3 * f + c2) * f + c1) * f + y1;
}

void stereo_hermite(
    struct stereo_dsp *__restrict d,
    const float *__restrict xl,
    const float *__restrict xr,
    float *__restrict y,
    int n)
{
    for (int i = 0; i < n; i++) {
        int wp = d->wp & 63;
        int m = wp < 4 ? wp : 4;
        d->dl[wp] = xl[i];
        d->dl[64 + m] = xl[i];
        d->dr[wp] = xr[i];
        d->dr[64 + m] = xr[i];

        /* Channel L emitted completely before channel R (Faust layout). */
        float dl_f = 5.25f + 2.0f * d->ph;
        int il = (int)dl_f;
        float fl = dl_f - (float)il;
        const float *pl = &d->dl[(wp - il) & 63];
        float ly = hermite4(pl, fl);
        float ls0 = d->st[0] * 0.6f + ly * 0.4f;
        float ls1 = d->st[1] * 0.5f + ls0 * 0.5f;
        d->st[0] = ls0;
        d->st[1] = ls1;

        /* Channel R emitted completely after channel L. */
        float dr_f = 11.75f - 2.0f * d->ph;
        int ir = (int)dr_f;
        float fr = dr_f - (float)ir;
        const float *pr = &d->dr[(wp - ir) & 63];
        float ry = hermite4(pr, fr);
        float rs0 = d->st[2] * 0.6f + ry * 0.4f;
        float rs1 = d->st[3] * 0.5f + rs0 * 0.5f;
        d->st[2] = rs0;
        d->st[3] = rs1;

        y[i] = ls1 + rs1;
        d->wp = d->wp + 1;
        d->ph = d->ph + 0.015f;
        if (d->ph > 1.0f) d->ph = d->ph - 1.0f;
    }
}

struct stereo_dsp D;
float xinl[64], xinr[64], yout[64];

int main(void)
{
    for (int i = 0; i < 64; i++) {
        xinl[i] = rnd();
        xinr[i] = rnd();
    }
    stereo_hermite(&D, xinl, xinr, yout, 48);
    for (int i = 0; i < 48; i++) {
        put(yout[i]);
    }
    return nout;
}
"#;

fn interp(src: &str, name: &str) -> (u32, Vec<u32>) {
    let tu = cfront::parse(src, name, &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    let n = it.read_global("_nout", 1).unwrap()[0];
    (n, it.read_global("_out", 1024).unwrap())
}

fn sim_out((name, src): (&str, &str), o: &Opts, n: u32) -> Vec<u32> {
    let (code, _, s, exe) = simrun::run_c_program_opts(&[(name, src)], o).unwrap();
    assert_eq!(code, n);
    let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    (0..n).map(|i| s.read_dm32(base + i).unwrap()).collect()
}

fn assert_bit_exact_cpu(prog: (&str, &str), cpu: sharc_isa::target::Cpu, (n, want): (u32, &[u32])) {
    let fast = Opts {
        cpu,
        ..Default::default()
    };
    let small = Opts {
        cpu,
        opt_size: true,
        ..Default::default()
    };
    for (tag, o) in [("-O2", fast), ("-Os", small)] {
        let got = sim_out(prog, &o, n);
        assert_eq!(got.as_slice(), &want[..n as usize], "{cpu:?} {tag}");
    }
}

fn assert_bit_exact_both_cpus(prog: (&str, &str), expected: (u32, &[u32])) {
    for cpu in [
        sharc_isa::target::Cpu::Adsp2146x,
        sharc_isa::target::Cpu::Adsp2156x,
    ] {
        assert_bit_exact_cpu(prog, cpu, expected);
    }
}

// TRLC-LINKS: REQ-TC-630, REQ-TC-631
#[test]
fn separated_stereo_hermite_interleaves_and_transposes_both_quads() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let m = sharc_cc::c_to_sir(STEREO_HERMITE_SRC, "slpinterleave.c", &Opts::default()).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    let start = asm.find("_stereo_hermite:").unwrap();
    let body = asm[start..].split(".size").next().unwrap();
    let on = body.find("BIT SET MODE1").expect("no SIMD region");
    let off = body[on..].find("BIT CLR MODE1").unwrap() + on;
    let swaps = body[on..off].matches("<->").count();
    assert!(
        swaps >= 2,
        "expected >= 2 offset-sorted 2x2 load transposes (<->) for 4 consecutive taps, got {swaps}:\n{}",
        &body[on..off]
    );
    let (n, want) = interp(STEREO_HERMITE_SRC, "slpinterleave.c");
    assert_eq!(n, 48);
    assert_bit_exact_both_cpus(("slpinterleave.c", STEREO_HERMITE_SRC), (n, &want));
}

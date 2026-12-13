// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Staged lane pairing with gathers (crate::slpblock stage and gather): two mics of a rotary
//! speaker read one delay line at their own fractional taps (4-point Hermite), after the
//! sample is written into the line, and store to two output arrays. The two mic paths pair
//! from their output values (value seeds); the taps are gather pairs (`r0 = DM(M1, I - 1)`,
//! `u = DM(M0, I - 1)`, `R r0 <-> S u`). Every output word equals the interpreter's at -O2 and
//! -Os, and every region passes translation validation (strict).
//!
//! Each mic also soft-clips its tap value twice: enough paired work that the region is the
//! faster code. Without it (taps and the output shaping only) the shared tap index `w - il`
//! (sir delay_taps, REQ-TC-360) leaves too little lane work, and the code without SIMD, with
//! the index registers hard-wired to M4/M12, is estimated and measured faster (8862 against
//! 9386 cycles for the gather region), so no region is chosen there. With the soft clips the
//! gather region runs 9677 cycles against 10348 without SIMD.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
float out[2048];
int nout;
static void put(float v) { out[nout++] = v; }
unsigned seed = 7u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}

struct st { int w; float dl, dr, gl, gr; float ring[256]; };

/* Two mics (L, R) read one delay line at their own fractional taps (4-point Hermite),
   the input is written into the line first; each mic soft-clips its tap value twice. */
void mics(struct st *s, const float *x, float *yl, float *yr, int n)
{
    for (int i = 0; i < n; i++) {
        int w = s->w;
        s->ring[w & 255] = x[i];
        float dl = s->dl, dr = s->dr;
        int il = (int)dl, ir = (int)dr;
        float fl = dl - (float)il, fr = dr - (float)ir;
        float am = s->ring[(w - il + 1) & 255], a0 = s->ring[(w - il) & 255];
        float a1 = s->ring[(w - il - 1) & 255], a2 = s->ring[(w - il - 2) & 255];
        float bm = s->ring[(w - ir + 1) & 255], b0 = s->ring[(w - ir) & 255];
        float b1 = s->ring[(w - ir - 1) & 255], b2 = s->ring[(w - ir - 2) & 255];
        float ca = 0.5f * (a1 - am), cb = 0.5f * (b1 - bm);
        float da = am - 2.5f * a0 + 2.0f * a1 - 0.5f * a2, db = bm - 2.5f * b0 + 2.0f * b1 - 0.5f * b2;
        float ea = 0.5f * (a2 - am) + 1.5f * (a0 - a1), eb = 0.5f * (b2 - bm) + 1.5f * (b0 - b1);
        float l = ((ea * fl + da) * fl + ca) * fl + a0;
        float r = ((eb * fr + db) * fr + cb) * fr + b0;
        l = l * (1.5f - 0.5f * l * l);
        r = r * (1.5f - 0.5f * r * r);
        l = l * (1.5f - 0.5f * l * l);
        r = r * (1.5f - 0.5f * r * r);
        yl[i] = l * s->gl + 0.25f * (l * l - 0.5f);
        yr[i] = r * s->gr + 0.25f * (r * r - 0.5f);
        s->w = w + 1;
    }
}

struct st S;
float xin[64], bl[64], br[64];

int main(void)
{
    int ns[4] = {0, 1, 7, 50};
    for (int i = 0; i < 64; i++) xin[i] = rnd();
    for (int k = 0; k < 256; k++) S.ring[k] = rnd();
    S.w = 3; S.dl = 10.25f; S.dr = 37.75f; S.gl = 0.75f; S.gr = 0.5f;
    for (int c = 0; c < 4; c++) {
        mics(&S, xin, bl, br, ns[c]);
        for (int i = 0; i < ns[c]; i++) { put(bl[i]); put(br[i]); }
        S.dl += 3.5f; S.dr -= 1.25f;
    }
    return nout;
}
"#;

fn interp() -> (u32, Vec<u32>) {
    let tu = cfront::parse(SRC, "slpstage.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    let n = it.read_global("_nout", 1).unwrap()[0];
    (n, it.read_global("_out", 2048).unwrap())
}

/// The first `n` words of `out[]` of the program built with `o`, run in the simulator.
fn sim_out(o: &Opts, n: u32) -> Vec<u32> {
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("slpstage.c", SRC)], o).unwrap();
    assert_eq!(code, n);
    let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    (0..n).map(|i| s.read_dm32(base + i).unwrap()).collect()
}

// TRLC-LINKS: REQ-TC-350, REQ-TC-351, REQ-TC-353
#[test]
fn mic_pair_gathers_its_taps_in_a_region() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let m = sharc_cc::c_to_sir(SRC, "slpstage.c", &Opts::default()).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    let start = asm.find("_mics:").unwrap();
    let mics = asm[start..].split(".size").next().unwrap();
    let on = mics.find("BIT SET MODE1").expect("no SIMD region");
    let off = mics[on..].find("BIT CLR MODE1").unwrap() + on;
    assert!(mics[on..off].contains("<->"), "no gather pair: {mics}");
    let (n, want) = interp();
    assert!(n > 100, "{n}");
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

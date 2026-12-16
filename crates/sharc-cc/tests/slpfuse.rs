// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Run fusion (crate::slpblock fuse): two SVF band pairs of one sample loop, each followed by
//! crossing bookkeeping with branches and stores (as trk's bands are), become one SIMD region:
//! the second pair's signal work moves above the first pair's bookkeeping. Every output word
//! (band outputs, filter state, crossing counts and periods) equals the interpreter's at -O2
//! and -Os, with strict translation validation of the region.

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

/* One band pair's SVF pass: s holds ic1[2], ic2[2], env[2], a1[2], a2[2], a3[2] interleaved. */
#define PAIR(s, xi, v2, w2, e0, e1)                                                   \
    {                                                                                 \
        float c1 = s[0], c2 = s[2];                                                   \
        float v3 = xi - c2, v1 = s[6] * c1 + s[8] * v3;                               \
        v2 = c2 + s[8] * c1 + s[10] * v3;                                             \
        float d1 = s[1], d2 = s[3];                                                   \
        float w3 = xi - d2, w1 = s[7] * d1 + s[9] * w3;                               \
        w2 = d2 + s[9] * d1 + s[11] * w3;                                             \
        s[0] = 2.0f * v1 - c1;                                                        \
        s[2] = 2.0f * v2 - c2;                                                        \
        e0 = s[4] * 0.999f + v2 * v2;                                                 \
        s[1] = 2.0f * w1 - d1;                                                        \
        s[3] = 2.0f * w2 - d2;                                                        \
        e1 = s[5] * 0.999f + w2 * w2;                                                 \
        s[4] = e0;                                                                    \
        s[5] = e1;                                                                    \
    }

/* Crossing bookkeeping of a band: count samples, on a positive crossing keep the count. */
#define BOOK(k, v)                                                                    \
    if ((v) > 0.0f && t->pv[k] <= 0.0f) {                                             \
        t->per[k] = (float)t->cnt[k];                                                 \
        t->cnt[k] = 0;                                                                \
        t->hits[k] = t->hits[k] + 1;                                                  \
    } else {                                                                          \
        t->cnt[k] = t->cnt[k] + 1;                                                    \
    }                                                                                 \
    t->pv[k] = (v);

struct bank { float sa[12], sb[12], pv[4], per[4]; int cnt[4], hits[4]; };

void bank(struct bank *t, const float *x, float *y, int n)
{
    float *sa = t->sa, *sb = t->sb;
    for (int i = 0; i < n; i++) {
        float xi = x[i] * 0.5f;
        float va, wa, ea, fa, vb, wb, eb, fb;
        PAIR(sa, xi, va, wa, ea, fa)
        BOOK(0, va)
        BOOK(1, wa)
        PAIR(sb, xi, vb, wb, eb, fb)
        BOOK(2, vb)
        BOOK(3, wb)
        y[i] = (ea > fa ? va : wa) + 0.5f * (eb > fb ? vb : wb);
    }
}

struct bank B;
float xin[64], buf[64];

int main(void)
{
    int ns[5] = {0, 1, 2, 7, 60};
    for (int i = 0; i < 64; i++) xin[i] = rnd();
    for (int c = 0; c < 5; c++) {
        for (int k = 0; k < 2; k++) {
            float g = 0.05f * (float)(k + 1), h = 0.11f * (float)(k + 1);
            B.sa[6 + k] = 1.0f / (1.0f + g * (g + 1.4f));
            B.sa[8 + k] = g * B.sa[6 + k];
            B.sa[10 + k] = g * B.sa[8 + k];
            B.sb[6 + k] = 1.0f / (1.0f + h * (h + 0.7f));
            B.sb[8 + k] = h * B.sb[6 + k];
            B.sb[10 + k] = h * B.sb[8 + k];
        }
        for (int i = 0; i < 64; i++) buf[i] = 0.0f;
        bank(&B, xin, buf, ns[c]);
        for (int i = 0; i < ns[c] + 1; i++) put(buf[i]);
        for (int k = 0; k < 6; k++) { put(B.sa[k]); put(B.sb[k]); }
        for (int k = 0; k < 4; k++) { put(B.per[k]); put((float)B.cnt[k]); put((float)B.hits[k]); }
    }
    return nout;
}
"#;

fn interp() -> (u32, Vec<u32>) {
    let tu = cfront::parse(SRC, "slpfuse.c", &cfront::Options::default()).unwrap();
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
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("slpfuse.c", SRC)], o).unwrap();
    assert_eq!(code, n);
    let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    (0..n).map(|i| s.read_dm32(base + i).unwrap()).collect()
}

// TRLC-LINKS: REQ-TC-356
#[test]
fn two_band_pairs_share_one_region_across_their_bookkeeping() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let m = sharc_cc::c_to_sir(SRC, "slpfuse.c", &Opts::default()).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    let start = asm.find("_bank:").unwrap();
    let bank = asm[start..].split(".size").next().unwrap();
    assert_eq!(bank.matches("BIT SET MODE1").count(), 1, "{bank}");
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

/// A band pair, a branch, then a call that changes the second pair's state words before the
/// second pair reads them: the call sits in the later run's block, ahead of the run.
const CALL_SRC: &str = r#"
float out[512];
int nout;
static void put(float v) { out[nout++] = v; }
unsigned seed = 11u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}

#define PAIR(s, xi, v2, w2, e0, e1)                                                   \
    {                                                                                 \
        float c1 = s[0], c2 = s[2];                                                   \
        float v3 = xi - c2, v1 = s[6] * c1 + s[8] * v3;                               \
        v2 = c2 + s[8] * c1 + s[10] * v3;                                             \
        float d1 = s[1], d2 = s[3];                                                   \
        float w3 = xi - d2, w1 = s[7] * d1 + s[9] * w3;                               \
        w2 = d2 + s[9] * d1 + s[11] * w3;                                             \
        s[0] = 2.0f * v1 - c1;                                                        \
        s[2] = 2.0f * v2 - c2;                                                        \
        e0 = s[4] * 0.999f + v2 * v2;                                                 \
        s[1] = 2.0f * w1 - d1;                                                        \
        s[3] = 2.0f * w2 - d2;                                                        \
        e1 = s[5] * 0.999f + w2 * w2;                                                 \
        s[4] = e0;                                                                    \
        s[5] = e1;                                                                    \
    }

struct bank { float sa[12], sb[12]; int hits; };

/* Halves the second pair's integrator words (what the kernel's record copy-back stands for). */
__attribute__((noinline)) void damp(struct bank *t)
{
    for (int k = 0; k < 4; k++) t->sb[k] = 0.5f * t->sb[k];
}

void bank(struct bank *t, const float *x, float *y, int n)
{
    float *sa = t->sa, *sb = t->sb;
    for (int i = 0; i < n; i++) {
        float xi = x[i] * 0.5f;
        float va, wa, ea, fa, vb, wb, eb, fb;
        PAIR(sa, xi, va, wa, ea, fa)
        if (va > 0.0f) t->hits = t->hits + 1;
        damp(t);
        PAIR(sb, xi, vb, wb, eb, fb)
        y[i] = (ea > fa ? va : wa) + 0.5f * (eb > fb ? vb : wb);
    }
}

struct bank B;
float xin[32], buf[32];

int main(void)
{
    for (int i = 0; i < 32; i++) xin[i] = rnd();
    for (int k = 0; k < 2; k++) {
        float g = 0.05f * (float)(k + 1), h = 0.11f * (float)(k + 1);
        B.sa[6 + k] = 1.0f / (1.0f + g * (g + 1.4f));
        B.sa[8 + k] = g * B.sa[6 + k];
        B.sa[10 + k] = g * B.sa[8 + k];
        B.sb[6 + k] = 1.0f / (1.0f + h * (h + 0.7f));
        B.sb[8 + k] = h * B.sb[6 + k];
        B.sb[10 + k] = h * B.sb[8 + k];
    }
    bank(&B, xin, buf, 32);
    for (int i = 0; i < 32; i++) put(buf[i]);
    for (int k = 0; k < 6; k++) { put(B.sa[k]); put(B.sb[k]); }
    put((float)B.hits);
    return nout;
}
"#;

// TRLC-LINKS: REQ-TC-356
/// Run fusion never moves a later run's lane work above a call in the later run's block (nor
/// above anything else in that block before the run or in the earlier run's block after it):
/// the call writes words the run reads. Found with a clocked kernel's record copied back after
/// the kernel's call (`SIR_CLOCK_RECORD=1` with `SIR_CLOCK_LAZY=1`, trk): the copy-back moved
/// above the call. Every output word equals the interpreter's on both processors.
#[test]
fn a_call_before_the_later_run_keeps_its_lane_work_below() {
    let tu = cfront::parse(CALL_SRC, "slpcall.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    let n = it.read_global("_nout", 1).unwrap()[0];
    let want = it.read_global("_out", n).unwrap();
    for cpu in [
        sharc_isa::target::Cpu::Adsp2146x,
        sharc_isa::target::Cpu::Adsp2156x,
    ] {
        let o = Opts {
            cpu,
            ..Default::default()
        };
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("slpcall.c", CALL_SRC)], &o).unwrap();
        assert_eq!(code, n);
        let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
        for (i, w) in want.iter().enumerate() {
            let g = s.read_dm32(base + i as u32).unwrap();
            assert_eq!(g, *w, "{cpu:?}: out[{i}]");
        }
    }
}

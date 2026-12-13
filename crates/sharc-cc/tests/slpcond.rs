// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Conditional select groups (`REQ-TC-597`), 2x2 SIMD load transpose (`REQ-TC-596`), and
//! run-local span / `noalias` disjointness (`REQ-TC-595`, `REQ-TC-598`) in straight-line SIMD
//! regions: verifies SIMD emission and bit-exact simulator vs interpreter output on both
//! ADSP-2146x and SHARC+ (`adsp-2156x`) under strict translation validation.

mod simrun;

use sharc_cc::driver::Opts;

const COND_SRC: &str = r#"
float out[1024];
int nout;
static void put(float v) { out[nout++] = v; }
unsigned seed = 19u;
static float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}

struct pair_trk {
    float s[16];
    float prev[2];
    float env[2];
    int armed[2];
    int cnt[2];
};

static inline float my_fmax(float a, float b)
{
    return a < b ? b : a;
}

void track_pair(struct pair_trk *__restrict t, const float *__restrict x, float *__restrict y, int n)
{
    float *s = t->s;
    for (int i = 0; i < n; i++) {
        float xi = x[i];
        float c1 = s[0], c2 = s[2];
        float v3 = xi - c2;
        float v1 = s[6] * c1 + s[8] * v3;
        float v2 = c2 + s[8] * c1 + s[10] * v3;
        float d1 = s[1], d2 = s[3];
        float w3 = xi - d2;
        float w1 = s[7] * d1 + s[9] * w3;
        float w2 = d2 + s[9] * d1 + s[11] * w3;
        s[0] = 2.0f * v1 - c1;
        s[2] = 2.0f * v2 - c2;
        s[1] = 2.0f * w1 - d1;
        s[3] = 2.0f * w2 - d2;

        float a0 = v2 < 0.0f ? -v2 : v2;
        float ev0 = t->env[0] * 0.995f;
        float e0 = my_fmax(ev0, a0);
        t->env[0] = e0;
        float a1 = w2 < 0.0f ? -w2 : w2;
        float ev1 = t->env[1] * 0.995f;
        float e1 = my_fmax(ev1, a1);
        t->env[1] = e1;

        float p0 = t->prev[0];
        float p1 = t->prev[1];
        int arm0 = t->armed[0];
        int arm1 = t->armed[1];
        int cross0 = (v2 > 0.0f) ? arm0 : 0;
        cross0 = (p0 <= 0.0f) ? cross0 : 0;
        int cross1 = (w2 > 0.0f) ? arm1 : 0;
        cross1 = (p1 <= 0.0f) ? cross1 : 0;
        t->prev[0] = v2;
        t->prev[1] = w2;

        float th0 = 0.25f * e0;
        float th1 = 0.25f * e1;
        int na0 = arm0 - cross0;
        int na1 = arm1 - cross1;
        t->armed[0] = (v2 < th0) ? 1 : na0;
        t->armed[1] = (w2 < th1) ? 1 : na1;
        int nc0 = t->cnt[0] + 1;
        int nc1 = t->cnt[1] + 1;
        t->cnt[0] = cross0 ? 0 : nc0;
        t->cnt[1] = cross1 ? 0 : nc1;
        y[i] = e0 + e1 + (float)(t->cnt[0] + t->cnt[1]);
    }
}

struct pair_trk T;
float xin[64], yout[64];

int main(void)
{
    for (int i = 0; i < 64; i++) xin[i] = rnd();
    for (int k = 0; k < 2; k++) {
        float g = 0.08f * (float)(k + 1);
        T.s[6 + k] = 1.0f / (1.0f + g * (g + 1.2f));
        T.s[8 + k] = g * T.s[6 + k];
        T.s[10 + k] = g * T.s[8 + k];
        T.armed[k] = 1;
    }
    track_pair(&T, xin, yout, 48);
    for (int i = 0; i < 48; i++) put(yout[i]);
    put(T.env[0]); put(T.env[1]);
    put((float)T.cnt[0]); put((float)T.cnt[1]);
    return nout;
}
"#;

const HERMITE_SRC: &str = r#"
float out[1024];
int nout;
static void put(float v) { out[nout++] = v; }
unsigned seed = 31u;
static float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}

struct herm {
    float buf[68];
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

void dual_hermite(struct herm *__restrict h, const float *__restrict x, float *__restrict y, int n)
{
    for (int i = 0; i < n; i++) {
        int w = h->wp & 63;
        h->buf[w] = x[i];
        int m = w < 4 ? w : 4;
        h->buf[64 + m] = x[i];

        float d0 = 5.25f + 2.0f * h->ph;
        float d1 = 11.75f - 2.0f * h->ph;
        int i0 = (int)d0;
        int i1 = (int)d1;
        float f0 = d0 - (float)i0;
        float f1 = d1 - (float)i1;
        const float *p0 = &h->buf[(w - i0) & 63];
        const float *p1 = &h->buf[(w - i1) & 63];
        float a = hermite4(p0, f0);
        float b = hermite4(p1, f1);
        y[i] = a + b;
        h->wp = h->wp + 1;
        h->ph = h->ph + 0.015f;
        if (h->ph > 1.0f) h->ph = h->ph - 1.0f;
    }
}

struct herm H;
float xin[64], yout[64];

int main(void)
{
    for (int i = 0; i < 64; i++) xin[i] = rnd();
    dual_hermite(&H, xin, yout, 48);
    for (int i = 0; i < 48; i++) put(yout[i]);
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

fn assert_bit_exact((name, src): (&str, &str), (n, want): (u32, &[u32])) {
    let small = Opts {
        opt_size: true,
        ..Default::default()
    };
    for (tag, o) in [("-O2", Opts::default()), ("-Os", small)] {
        let got = sim_out((name, src), &o, n);
        for (i, (g, w)) in got.iter().zip(want).enumerate() {
            assert_eq!(g, w, "{tag}: out[{i}]");
        }
    }
}

fn check_cond_simd(m: &sir::Module, cpu: sharc_isa::target::Cpu) {
    let asm = sharc_cc::target::with(cpu, || sharc_cc::compile(m)).unwrap();
    let start = asm.find("_track_pair:").unwrap();
    let body = asm[start..].split(".size").next().unwrap();
    let on = body.find("BIT SET MODE1").expect("no SIMD region");
    let off = body[on..].find("BIT CLR MODE1").unwrap() + on;
    assert!(
        body[on..off].contains("IF "),
        "expected conditional select inside SIMD region ({cpu:?}):\n{}",
        &body[on..off]
    );
}

// TRLC-LINKS: REQ-TC-597, REQ-TC-598
#[test]
fn conditional_selects_pair_in_simd_on_2146x_and_sharc_plus() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let m = sharc_cc::c_to_sir(COND_SRC, "slpcond.c", &Opts::default()).unwrap();
    check_cond_simd(&m, sharc_isa::target::Cpu::Adsp2146x);
    check_cond_simd(&m, sharc_isa::target::Cpu::Adsp2156x);
    let (n, want) = interp(COND_SRC, "slpcond.c");
    assert!(n >= 52, "{n}");
    assert_bit_exact(("slpcond.c", COND_SRC), (n, &want));
}

// TRLC-LINKS: REQ-TC-595, REQ-TC-596, REQ-TC-598
#[test]
fn mirrored_hermite_transposes_loads_in_simd() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let m = sharc_cc::c_to_sir(HERMITE_SRC, "slphermite.c", &Opts::default()).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    let start = asm.find("_dual_hermite:").unwrap();
    let body = asm[start..].split(".size").next().unwrap();
    let on = body.find("BIT SET MODE1").expect("no SIMD region");
    let off = body[on..].find("BIT CLR MODE1").unwrap() + on;
    assert!(
        body[on..off].contains("<->"),
        "expected 2x2 load transpose (<->) inside SIMD region:\n{}",
        &body[on..off]
    );
    let (n, want) = interp(HERMITE_SRC, "slphermite.c");
    assert_eq!(n, 48);
    assert_bit_exact(("slphermite.c", HERMITE_SRC), (n, &want));
}

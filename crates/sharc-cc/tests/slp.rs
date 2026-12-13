// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Lane pairing (`sharc_cc::slp`): loop bodies that compute two independent results run one
//! in PEx and one in PEy, each in its original order. Every kernel is checked bit for bit:
//! interpreter against mirsim (compiled machine IR) and the `sharc` simulator, at `-O2`,
//! `-Os` and `-ffast-math`, with trip counts 0 to 5 and 16, and with overlapping pointers
//! where the C allows them. The validator (`slp_tv`) runs in strict mode, so a pairing it
//! cannot prove fails the test. The kernels that must be paired are checked in the
//! assembly (a SIMD region with a broadcast load).

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
#define C 8
float __pm wp[C * 2 * C];
float z[4 * C];
float b[2 * C];
float y[4 * C];
float __pm zp[4 * C];
float wd[C * 2 * C];
int iz[4 * C];
int iw[C * 2 * C];
int iy[2 * C];
float st[2];
float buf[64];

/* Two output channels per pass, input broadcast from DM, paired weights in PM. */
void mac2(int n)
{
    for (int o = 0; o < 2 * C; o += 2) {
        const float __pm *w = &wp[o * n];
        float s0 = b[o], s1 = b[o + 1];
        for (int i = 0; i < n; i++) {
            float zi = z[i];
            s0 += w[2 * i] * zi;
            s1 += w[2 * i + 1] * zi;
        }
        y[o] = s0;
        y[o + 1] = s1;
    }
}

/* Input broadcast from PM, weights paired in DM. */
void mac2_pm_input(int n)
{
    for (int o = 0; o < 2 * C; o += 2) {
        const float *w = &wd[o * n];
        float s0 = 0.5f, s1 = -0.25f;
        for (int i = 0; i < n; i++) {
            float zi = zp[i];
            s0 += zi * w[2 * i];
            s1 += zi * w[2 * i + 1];
        }
        y[2 * C + o] = s0;
        y[2 * C + o + 1] = s1;
    }
}

/* Integer multiply-accumulate. */
void imac2(int n)
{
    for (int o = 0; o < 2 * C; o += 2) {
        const int *w = &iw[o * n];
        int s0 = o, s1 = -o;
        for (int i = 0; i < n; i++) {
            int zi = iz[i];
            s0 += w[2 * i] * zi;
            s1 += w[2 * i + 1] * zi;
        }
        iy[o] = s0;
        iy[o + 1] = s1;
    }
}

/* Not isomorphic (add and subtract): stays SISD. */
void imac2_mixed(int n)
{
    for (int o = 0; o < 2 * C; o += 2) {
        const int *w = &iw[o * n];
        int s0 = o, s1 = -o;
        for (int i = 0; i < n; i++) {
            int zi = iz[i];
            s0 += w[2 * i] * zi;
            s1 = s1 - w[2 * i + 1] * zi;
        }
        iy[o] += s0;
        iy[o + 1] -= s1;
    }
}

/* Paired stores, different invariants per lane: y[2i] = a x[i] + c, y[2i+1] = d x[i] + e. */
void affine2(float *out, const float *x, int n, float a, float c)
{
    float d = a * 0.5f, e = c - 1.0f;
    for (int i = 0; i < n; i++) {
        float xi = x[i];
        out[2 * i] = a * xi + c;
        out[2 * i + 1] = d * xi + e;
    }
}

/* Stereo one-pole filters on interleaved samples: carried pair, shared coefficient. */
void stereo_pole(float *io, int n, float k)
{
    float l = st[0], r = st[1];
    for (int i = 0; i < n; i++) {
        l = l * k + io[2 * i];
        r = r * k + io[2 * i + 1];
        io[2 * i] = l;
        io[2 * i + 1] = r;
    }
    st[0] = l;
    st[1] = r;
}

/* Input-major 1x1 (neighbouring outputs at neighbouring addresses): sir's unroll-and-jam
   pairs two outer iterations, the backend runs them in PEx and PEy. */
float __pm wt2[C * C + C];
float y1[2 * C + 1];
void io1x1(int no, int ni)
{
    for (int o = 0; o < no; o++) {
        float s = b[o];
        for (int i = 0; i < ni; i++)
            s += wt2[i * C + o] * z[i];
        y1[o] = s;
    }
}

/* FIR, two outputs per pass after the jam: taps broadcast, history at +1 for PEy. */
float hst[64];
float hh[16];
float fo[34];
void fir2(int n, int taps)
{
    for (int t = 0; t < n; t++) {
        const float *p = &hst[taps - 1 + t];
        float acc = 0.0f;
        for (int k = 0; k < taps; k++)
            acc += hh[k] * p[-k];
        fo[t] = acc;
    }
}

/* Each outer iteration reads what the previous one stored: must not be jammed. */
float y2[16];
void chain(int n)
{
    for (int o = 1; o < n; o++) {
        float s = y2[o - 1];
        for (int i = 0; i < 4; i++)
            s = s * 0.5f + z[i];
        y2[o] = s;
    }
}

unsigned seed = 77u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

float out[1024];
int iout[128];
int no;
int nio;

void put(float v) { out[no++ & 1023] = v; }

void init(void)
{
    for (int k = 0; k < C * 2 * C; k++) {
        wp[k] = rnd();
        wd[k] = rnd();
        iw[k] = (int)(seed >> 7) - 3000;
        rnd();
    }
    for (int k = 0; k < 4 * C; k++) {
        z[k] = rnd();
        zp[k] = rnd();
        iz[k] = (int)(seed >> 9) - 99;
        rnd();
    }
    for (int k = 0; k < 2 * C; k++)
        b[k] = rnd();
    for (int k = 0; k < 64; k++) {
        buf[k] = rnd();
        hst[k] = rnd();
    }
    for (int k = 0; k < C * C + C; k++)
        wt2[k] = rnd();
    for (int k = 0; k < 16; k++) {
        hh[k] = rnd();
        y2[k] = rnd();
    }
    st[0] = 0.25f;
    st[1] = -0.5f;
}

int main(void)
{
    init();
    int ns[7] = {0, 1, 2, 3, 5, 8, 4};
    for (int t = 0; t < 7; t++) {
        int n = ns[t];
        mac2(n);
        mac2_pm_input(n);
        imac2(n);
        imac2_mixed(n);
        for (int k = 0; k < 4 * C; k++)
            put(y[k]);
        for (int k = 0; k < 2 * C; k++)
            iout[nio++ & 127] = iy[k];
        io1x1(n + (t & 1), n);
        for (int k = 0; k < 2 * C + 1; k++)
            put(y1[k]);
        fir2(n * 4 + (t & 1), n + 1);
        for (int k = 0; k < 32; k++)
            put(fo[k]);
        chain(n + 2);
        affine2(buf + 32, buf, n, 0.75f, 0.125f);
        stereo_pole(buf + 8, n, 0.9f);
        /* Overlapping in and out: out[2i], out[2i+1] over x[i]. */
        affine2(buf + 1, buf, n, -1.5f, 2.0f);
        affine2(buf, buf, n, 0.5f, 0.0f);
    }
    for (int k = 0; k < 64; k++)
        put(buf[k]);
    for (int k = 0; k < 16; k++)
        put(y2[k]);
    put(st[0]);
    put(st[1]);
    return 9;
}
"#;

type Res = (Vec<u32>, Vec<u32>);

fn interp() -> Res {
    let tu = cfront::parse(SRC, "slp.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    (
        it.read_global("_out", 1024).unwrap(),
        it.read_global("_iout", 128).unwrap(),
    )
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-070, REQ-TC-210
#[test]
fn lane_pairs_bit_exact() {
    // A pairing the validator cannot prove fails the compilation here.
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let want = interp();
    {
        let m = sharc_cc::c_to_sir(SRC, "slp.c", &Opts::default()).unwrap();
        let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
        let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
        s.fuel = 50_000_000;
        s.call("_main", &[], &[]).unwrap();
        let got = (
            s.read_global("_out", 1024).unwrap(),
            s.read_global("_iout", 128).unwrap(),
        );
        assert_eq!(got, want, "mirsim");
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
        (
            "-ffast-math",
            Opts {
                fast_math: true,
                ..Default::default()
            },
        ),
    ] {
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("slp.c", SRC)], &o).unwrap();
        assert_eq!(code, 9, "{}", name);
        let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
        let rd = |n: &str, len: u32| -> Vec<u32> {
            (0..len).map(|k| s.read_dm32(sym(n) + k).unwrap()).collect()
        };
        let got = (rd("_out", 1024), rd("_iout", 128));
        if let Some(i) = (0..1024).find(|i| got.0[*i] != want.0[*i]) {
            panic!(
                "{}: out[{}] = {:#x}, interpreter {:#x}",
                name, i, got.0[i], want.0[i]
            );
        }
        assert_eq!(got.1, want.1, "{} iout", name);
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-420
/// The paired kernels do run in SIMD mode at -O2: a broadcast region per kernel.
#[test]
fn lane_pairs_found() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    let m = sharc_cc::c_to_sir(SRC, "slp.c", &Opts::default()).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    let func = |name: &str| -> String {
        let start = asm.find(&format!("{}:", name)).unwrap();
        let rest = &asm[start..];
        let end = rest.find(".size").unwrap_or(rest.len());
        rest[..end].to_string()
    };
    // PEYEN | BDCST1 (DM broadcast), PEYEN | BDCST9 (PM broadcast). A DM broadcast moves to
    // PM when the lanes load only from DM (slp::pm_broadcast, REQ-TC-420): either is paired.
    let bcast = ["0xA00000", "0x600000"];
    for (f, modes) in [
        ("_mac2", &bcast[..]),
        ("_mac2_pm_input", &["0x600000"][..]),
        ("_imac2", &bcast[..]),
        ("_affine2", &bcast[..]),
        ("_stereo_pole", &["0x200000"][..]),
        ("_io1x1", &bcast[..]),
        ("_fir2", &bcast[..]),
    ] {
        let body = func(f);
        assert!(
            modes
                .iter()
                .any(|m| body.contains(&format!("BIT SET MODE1 {}", m))),
            "{} not paired:\n{}",
            f,
            body
        );
    }
}

/// The validator rejects broken pairings (bugs re-introduced through `hooks::inject`): a
/// lost PEy accumulator and a missing broadcast mode.
#[test]
fn validator_rejects_injected_bugs() {
    std::env::set_var("SHARC_CC_SLP_TV_STRICT", "1");
    for bug in ["slp_no_from_s", "slp_no_broadcast"] {
        let r = std::thread::spawn(move || {
            sharc_cc::hooks::inject::set(bug, true);
            let m = sharc_cc::c_to_sir(SRC, "slp.c", &Opts::default()).unwrap();
            sharc_cc::compile(&m).map(|_| ())
        })
        .join();
        let msg = match r {
            Err(e) => e
                .downcast_ref::<String>()
                .cloned()
                .unwrap_or_else(|| "panic".into()),
            Ok(_) => panic!("{}: not rejected", bug),
        };
        assert!(msg.contains("not validated"), "{}: {}", bug, msg);
    }
}

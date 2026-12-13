// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Section-major interchange of filter cascades (`sir::interchange`): the interchanged nest
//! gives the interpreter's results bit for bit, in the simulator, on the cases its run-time
//! test must tell apart: separate buffers, in-place processing (`in == out`), no sections,
//! no samples, an output buffer that overlaps the section state or the coefficients, and
//! input and output that overlap partly (the last three run the original nest). Both source
//! shapes are covered: pointer induction variables over a struct of pointers (firmware
//! `biquad_process`) and `c[k].b0` indexing of an array of structs. The pass must fire on
//! both. Two bugs re-introduced through `hooks::inject` (the run-time disjointness test left
//! out, every section reading the input) give wrong results here: each would otherwise be a
//! silent miscompile.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
typedef struct { int nsec; const float *coef; float *st; } biquad_state;

void cascade_ptr(biquad_state *s, const float *in, float *out, int n)
{
    for (int i = 0; i < n; i++) {
        float x = in[i];
        const float *c = s->coef;
        float *z = s->st;
        for (int k = 0; k < s->nsec; k++) {
            float y = c[0] * x + z[0];
            z[0] = c[1] * x - c[3] * y + z[1];
            z[1] = c[2] * x - c[4] * y;
            x = y;
            c += 5;
            z += 2;
        }
        out[i] = x;
    }
}

typedef struct { float b0, b1, b2, a1, a2; } bq_coef;
typedef struct { int nsec; const bq_coef *c; float *z; } bq_state;

void cascade_idx(bq_state *s, const float *in, float *o, int n)
{
    for (int i = 0; i < n; i++) {
        float x = in[i];
        const bq_coef *c = s->c;
        float *z = s->z;
        for (int k = 0; k < s->nsec; k++) {
            float y = c[k].b0 * x + z[2 * k];
            z[2 * k] = c[k].b1 * x - c[k].a1 * y + z[2 * k + 1];
            z[2 * k + 1] = c[k].b2 * x - c[k].a2 * y;
            x = y;
        }
        o[i] = x;
    }
}

#define NS 4
#define N 24
float coef[5 * NS];
bq_coef coefs[NS];
float st[2 * NS];
float buf[3 * N + 8];
float out[512];
int at;
unsigned seed = 777u;

float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

void setup(void)
{
    for (int k = 0; k < NS; k++) {
        coef[5 * k + 0] = 0.25f + 0.125f * rnd();
        coef[5 * k + 1] = 0.5f * rnd();
        coef[5 * k + 2] = 0.25f * rnd();
        coef[5 * k + 3] = 0.5f * rnd();
        coef[5 * k + 4] = 0.25f + 0.25f * rnd();
        coefs[k].b0 = coef[5 * k]; coefs[k].b1 = coef[5 * k + 1]; coefs[k].b2 = coef[5 * k + 2];
        coefs[k].a1 = coef[5 * k + 3]; coefs[k].a2 = coef[5 * k + 4];
        st[2 * k] = 0.0f; st[2 * k + 1] = 0.0f;
    }
    for (int i = 0; i < 3 * N + 8; i++) buf[i] = rnd();
}

void keep(const float *p, int n)
{
    for (int i = 0; i < n; i++) out[at++] = p[i];
    for (int k = 0; k < 2 * NS; k++) out[at++] = st[k];
}

int main(void)
{
    biquad_state s = { NS, coef, st };
    bq_state q = { NS, coefs, st };
    /* separate buffers */
    setup(); cascade_ptr(&s, buf, buf + N, N); keep(buf + N, N);
    setup(); cascade_idx(&q, buf, buf + N, N); keep(buf + N, N);
    /* in place */
    setup(); cascade_ptr(&s, buf, buf, N); keep(buf, N);
    setup(); cascade_idx(&q, buf + 3, buf + 3, N - 3); keep(buf, N);
    /* no sections: a copy */
    setup(); s.nsec = 0; cascade_ptr(&s, buf, buf + N, N); keep(buf + N, N); s.nsec = NS;
    /* no samples */
    setup(); cascade_ptr(&s, buf, buf + N, 0); keep(buf + N, N);
    /* the output overlaps the state, or the coefficients */
    setup(); cascade_ptr(&s, buf, st + 3, 2); keep(buf, 4);
    setup(); cascade_idx(&q, buf, (float *)coefs + 7, 3); keep(buf, 4);
    /* input and output overlap partly, both ways */
    setup(); cascade_ptr(&s, buf + 2, buf, N); keep(buf, N + 2);
    setup(); cascade_ptr(&s, buf, buf + 2, N); keep(buf, N + 2);
    /* one section, one sample */
    setup(); s.nsec = 1; cascade_ptr(&s, buf, buf + N, 1); keep(buf + N, 1); s.nsec = NS;
    return at;
}
"#;

fn interp() -> (u32, Vec<u32>) {
    let tu = cfront::parse(SRC, "ic.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    let r = match it.call("_main", &[]).unwrap() {
        Some(sir::interp::Val::W(v)) => v,
        v => panic!("main returned {:?}", v),
    };
    (r, it.read_global("_out", 512).unwrap())
}

/// The functions whose sample loops the pass interchanged.
fn interchanged(o: &Opts) -> Vec<String> {
    let mut m = sharc_cc::c_lower(SRC, "ic.c", o).unwrap();
    let mut hit = Vec::new();
    let mut cb = |e: &sir::opt::OptEvent| {
        if let sir::opt::OptEvent::Function {
            pass: "interchange_cascades",
            before,
            after,
            ..
        } = e
        {
            if before != after {
                hit.push(after.name.clone());
            }
        }
    };
    sir::opt::optimize_observed(&mut m, Some(&mut cb));
    hit
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-211
#[test]
fn interchanged_cascades_are_bit_exact() {
    let (n, want) = interp();
    let o = Opts::default();
    let hit = interchanged(&o);
    for f in ["_cascade_ptr", "_cascade_idx"] {
        assert!(
            hit.iter().any(|h| h == f),
            "{} not interchanged: {:?}",
            f,
            hit
        );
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
            "-fno-simd",
            Opts {
                no_simd: true,
                ..Default::default()
            },
        ),
    ] {
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("ic.c", SRC)], &o).unwrap();
        assert_eq!(code, n, "{}", name);
        let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
        let got: Vec<u32> = (0..512).map(|k| s.read_dm32(a + k).unwrap()).collect();
        if let Some(i) = (0..n as usize).find(|i| got[*i] != want[*i]) {
            panic!(
                "{}: out[{}] = {:#x}, interpreter {:#x}",
                name, i, got[i], want[i]
            );
        }
    }
}

/// The injected bugs change the results (translation validation reaches only one section
/// and one sample on this nest, too few to show them).
#[test]
fn injected_interchange_bugs_are_wrong_results() {
    let (_, want) = interp();
    for bug in ["interchange_src_stays_in", "interchange_no_alias_test"] {
        sharc_cc::hooks::inject::set(bug, true);
        let r = simrun::run_c_program_opts(&[("ic.c", SRC)], &Opts::default());
        sharc_cc::hooks::inject::set(bug, false);
        let (_, _, s, exe) = r.unwrap();
        let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
        let got: Vec<u32> = (0..512).map(|k| s.read_dm32(a + k).unwrap()).collect();
        assert_ne!(got, want, "{} not observable", bug);
    }
}

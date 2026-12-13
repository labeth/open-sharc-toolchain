// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Loop memory optimisations of `sir::opt`: scalar promotion of struct state and invariant
//! fields (`promote_loop_memory`) and loop versioning on a reloaded trip bound
//! (`version_loop_bounds`), including the cases where they must not apply or must take the
//! fallback: a state store that overwrites the bound, a struct passed twice, a pointer
//! parameter that may alias the struct. The unoptimised IR in the interpreter, the
//! optimised IR in the interpreter and the compiled code in the `sharc` simulator agree bit
//! for bit.

mod simrun;

const SRC: &str = r#"
typedef struct { int nsec; const float *coef; float *st; } bq_t;
typedef struct { float g, k, ic1, ic2; } svf_t;

float out[64];
int iout[8];
float st[16];
float coef[40];
bq_t bq;
svf_t sv[2];
/* A cascade whose state array overlaps its own section count (the fallback loop). */
float weird[24];
float zcoef[40];

void cascade(bq_t *s, const float *in, float *o, int n)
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
        o[i] = x;
    }
}

/* State through a struct pointer, another output through an unrelated pointer: the
 * output may alias the state (no promotion of what it may hit). */
void svf_run(svf_t *f, const float *in, float *o, int n)
{
    for (int i = 0; i < n; i++) {
        float v = in[i] - f->ic2;
        float a = f->g * v + f->ic1;
        f->ic1 = 2.0f * a - f->ic1;
        f->ic2 = f->ic2 + f->k * a;
        o[i] = a + f->ic2;
    }
}

int counter(int *p, int n)
{
    /* *p is the bound and also written through p[1..]: no versioning applies (step 0). */
    int s = 0;
    for (int k = 0; k < *p; k++) {
        s += k;
        p[1] = s;
        if (k > n)
            break;
    }
    return s;
}

int main(void)
{
    for (int k = 0; k < 40; k++)
        coef[k] = (float)((k * 7) % 11 - 5) * 0.0625f;
    for (int k = 0; k < 16; k++)
        st[k] = 0.0f;
    bq.nsec = 8;
    bq.coef = coef;
    bq.st = st;
    float in[16];
    for (int i = 0; i < 16; i++)
        in[i] = (float)((i * 5) % 9 - 4) * 0.125f;
    cascade(&bq, in, out, 16);
    for (int k = 0; k < 16; k++)
        out[16 + k] = st[k];
    /* The state overlaps a struct whose nsec field it overwrites (with +0.0f, bits 0, as
     * the coefficients are zero): the first section's store ends the loop, so the
     * versioned loop (3 sections) must not run. */
    bq_t *w = (bq_t *)weird;
    for (int k = 0; k < 24; k++)
        weird[k] = 0.0f;
    w->nsec = 3;
    w->coef = zcoef;
    w->st = weird;
    cascade(w, in, out + 32, 4);
    iout[0] = w->nsec;
    sv[0].g = 0.25f; sv[0].k = 0.5f; sv[0].ic1 = 0.0f; sv[0].ic2 = 0.0f;
    sv[1] = sv[0];
    svf_run(&sv[0], in, out + 40, 8);
    /* Output aliasing the state itself. */
    svf_run(&sv[1], in, &sv[1].ic1, 4);
    out[48] = sv[0].ic1;
    out[49] = sv[0].ic2;
    out[50] = sv[1].ic1;
    out[51] = sv[1].ic2;
    int cnt[4] = {5, 0, 0, 0};
    iout[1] = counter(cnt, 100);
    iout[2] = cnt[1];
    return 9;
}
"#;

fn interp(opt: bool) -> (Vec<u32>, Vec<u32>) {
    let tu = cfront::parse(SRC, "lm.c", &cfront::Options::default()).unwrap();
    let mut m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    sir::verify_module(&m).unwrap();
    if opt {
        sir::opt::optimize(&mut m);
        sir::verify_module(&m).unwrap_or_else(|e| panic!("after opt: {}\n{}", e, m));
    }
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 10_000_000;
    it.call("_main", &[]).unwrap();
    (
        it.read_global("_out", 64).unwrap(),
        it.read_global("_iout", 8).unwrap(),
    )
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-070, REQ-TC-212, REQ-TC-213
#[test]
fn promotion_and_versioning_keep_semantics() {
    let (code, _, s, exe) = simrun::run_c_program(&[("lm.c", SRC)]).unwrap();
    assert_eq!(code, 9);
    let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
    let rd = |n: &str, len: u32| -> Vec<u32> {
        (0..len).map(|k| s.read_dm32(sym(n) + k).unwrap()).collect()
    };
    let got = (rd("_out", 64), rd("_iout", 8));
    let plain = interp(false);
    assert_eq!(plain, interp(true), "optimised IR differs");
    assert_eq!(got, plain, "simulator vs interpreter");
    // The same with -Os (no versioning).
    let os = sharc_cc::driver::Opts {
        opt_size: true,
        ..Default::default()
    };
    let (code, _, s2, exe2) = simrun::run_c_program_opts(&[("lm.c", SRC)], &os).unwrap();
    assert_eq!(code, 9);
    let sym2 = |n: &str| exe2.symbols.iter().find(|x| x.name == n).unwrap().value;
    let rd2 = |n: &str, len: u32| -> Vec<u32> {
        (0..len)
            .map(|k| s2.read_dm32(sym2(n) + k).unwrap())
            .collect()
    };
    assert_eq!(
        (rd2("_out", 64), rd2("_iout", 8)),
        plain,
        "-Os simulator vs interpreter"
    );
    // The overlapping cascade changed its own section count.
    assert_eq!(got.1[0], 0);
    // The optimisations did apply: the copy of the cascade loop has a constant-bound
    // header (no load of the bound inside the copied loop).
    let o = sharc_cc::driver::Opts::default();
    let m = sharc_cc::c_to_sir(SRC, "lm.c", &o).unwrap();
    let f = m.func("_cascade").unwrap();
    let headers_loading = f
        .blocks
        .iter()
        .filter(|b| matches!(b.term, sir::Term::CondBr(..)))
        .filter(|b| b.insts.iter().any(|i| i.op == sir::Opcode::Load))
        .count();
    let cbrs = f
        .blocks
        .iter()
        .filter(|b| matches!(b.term, sir::Term::CondBr(..)))
        .count();
    assert!(cbrs > headers_loading + 1, "no versioned loop:\n{}", f);
}

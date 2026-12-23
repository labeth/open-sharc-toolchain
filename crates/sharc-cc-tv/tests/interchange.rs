// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Translation validation of the section-major interchange of filter cascades
//! (`sir::interchange`, pass `interchange_cascades`): a cascade of an application's shape
//! (state and coefficients through a struct of pointers; one-pole sections keep the solver
//! queries small, the biquad is checked bit for bit by sharc-cc `tests/interchange.rs`) is
//! interchanged and validated: no counterexample and no unknown verdict, for every input and
//! memory layout within the loop bound, aliasing pointers included. The bound is 1: at bound
//! 2 the queries of the guarded nest (test chain, interchanged and wavefront paths, the
//! original as fallback) currently exceed the solvers' time limit. Bugs that need two
//! sections or two samples to show (the injected ones) are caught by the bit-exact
//! differential test, sharc-cc `tests/interchange.rs`.

use repo_policy::needs::{have, SOLVERS};
use sharc_cc::driver::parse_args;
use std::sync::{Arc, OnceLock};

const CASCADE: &str = r#"
typedef struct {
    int nsec;
    const float *coef;
    float *st;
} pole_state;

void cascade(pole_state *s, const float *in, float *out, int n)
{
    for (int i = 0; i < n; i++) {
        float x = in[i];
        const float *c = s->coef;
        float *z = s->st;
        for (int k = 0; k < s->nsec; k++) {
            float y = c[0] * x + c[1] * z[0];
            z[0] = y;
            x = y;
            c += 2;
            z += 1;
        }
        out[i] = x;
    }
}
"#;

fn validator() -> Arc<sharc_cc_tv::Validator> {
    static V: OnceLock<Arc<sharc_cc_tv::Validator>> = OnceLock::new();
    V.get_or_init(|| {
        // The default bound 4 times out and falls back to 1; ask for 1 directly.
        std::env::set_var("SIR_TV_K", "1");
        sharc_cc_tv::install()
    })
    .clone()
}

fn compile(src: &str) -> Result<String, String> {
    validator();
    let args: Vec<String> = ["-fvalidate", "-S", "t.c"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let o = parse_args(&args).unwrap();
    sharc_cc::driver::to_asm(src, "t.c", &o)
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-211
#[test]
fn interchange_validates() {
    if !have(sir_smt::solver::available(), SOLVERS) {
        return;
    }
    compile(CASCADE).unwrap();
    {
        let v = validator();
        let st = v.stats.lock().unwrap();
        let p = st
            .passes
            .get("interchange_cascades")
            .expect("interchange_cascades validated");
        assert!(p.proven + p.proven_up_to >= 1, "{:?}", p);
        assert_eq!((p.cex, p.unknown), (0, 0), "{:?}", p);
    }
}

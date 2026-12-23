// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Whole-program compilation (sharc_cc::wp) under `-fvalidate`: the calls inlined across
//! files are checked like those within a file (`inline_calls` with calls to functions
//! defined in the module, here the imported copies, expanded one level), and proven.

use repo_policy::needs::{have, SOLVERS};
use sharc_cc::wp::{self, Unit};

const LIB_C: &str = r#"
float dm_fabs(float x) { return x < 0.0f ? -x : x; }
float dm_clamp(float x, float lo, float hi) { return x < lo ? lo : (x > hi ? hi : x); }
int dm_finite(float x) { return x * 0.0f == 0.0f; }
"#;

const USER_C: &str = r#"
float dm_fabs(float x);
float dm_clamp(float x, float lo, float hi);
int dm_finite(float x);
float shape(float x, float g) {
    float y = dm_clamp(x * g, -1.0f, 1.0f);
    return dm_finite(x) ? y + 0.25f * dm_fabs(y) : 0.0f;
}
"#;

// TRLC-LINKS: REQ-TC-052
#[test]
fn cross_file_inlining_is_validated() {
    if !have(sir_smt::solver::available(), SOLVERS) {
        return;
    }
    let v = sharc_cc_tv::install();
    let d = std::env::temp_dir().join(format!("sharc-cc-tv-wp-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    let mut units = Vec::new();
    for (n, src) in [("lib.c", LIB_C), ("user.c", USER_C)] {
        let p = d.join(n);
        std::fs::write(&p, src).unwrap();
        let p = p.to_string_lossy().into_owned();
        let opts =
            sharc_cc::driver::parse_args(&["-fvalidate".into(), "-S".into(), p.clone()]).unwrap();
        units.push(Unit {
            input: p,
            output: None,
            opts,
        });
    }
    let asm = wp::to_asm(&units).expect("validated whole-program build");
    assert!(!asm[1].contains("CJUMP _dm_"), "inlined:\n{}", asm[1]);
    let st = v.stats.lock().unwrap();
    assert!(st.cex.is_empty(), "{:?}", st.cex);
    let ic = &st.passes["inline_calls"];
    assert!(
        ic.proven + ic.proven_up_to >= 1,
        "the cross-file inlining was checked: {:?}",
        ic
    );
    let _ = std::fs::remove_dir_all(&d);
}

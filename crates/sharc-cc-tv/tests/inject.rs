// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The two historical miscompiles, re-introduced through the test-only switches of
//! `sharc_cc::hooks::inject`, are caught by validation as counterexamples:
//!
//! * `finish_loops_trailing_label` (docs/open-questions.md, compiler section 23): a DO loop
//!   whose body ends in an if/else gets its end before the emptied latch label, so one arm
//!   leaves the hardware loop and the CRC-32 table loop runs once instead of 8 times.
//! * `promote_f40_store` (section 22): an f40 word promoted out of a loop is written back
//!   although the loop never stored it.

use sharc_cc::driver::parse_args;
use std::sync::OnceLock;

/// One arm stores to a volatile word (never if-converted) and the bit count is a run-time
/// value (never unrolled), so the inner DO loop's body still ends in an if/else whose join
/// is the emptied latch: the shape of the fixed bug.
const CRC: &str = r#"
unsigned tab[16];
volatile unsigned probe;
void crc(unsigned bits)
{
    for (unsigned n = 0; n < 16u; n++) {
        unsigned c = n;
        for (unsigned k = 0; k < bits; k++) {
            if (c & 1u) {
                probe = c;
                c = (c >> 1) ^ 0xEDB88320u;
            } else {
                c = c >> 1;
            }
        }
        tab[n] = c;
    }
}
"#;

const F40: &str = r#"
__f40 acc[4];
int f(int n, float x)
{
    int s = 0;
    for (int k = 0; k < (n & 7); k++)
        acc[2] = acc[2] + (__f40)x;
    for (int k = 0; k < (n & 7); k++)
        s += (int)acc[2];
    return s;
}
"#;

fn install() {
    static V: OnceLock<()> = OnceLock::new();
    V.get_or_init(|| {
        sharc_cc_tv::install();
    });
}

fn compile(src: &str, extra: &[&str]) -> Result<String, String> {
    install();
    let mut args: Vec<String> = vec!["-fvalidate".into(), "-S".into(), "t.c".into()];
    args.extend(extra.iter().map(|s| s.to_string()));
    let o = parse_args(&args).unwrap();
    sharc_cc::driver::to_asm(src, "t.c", &o)
}

fn solvers() -> bool {
    let ok = sir_smt_available();
    if !ok {
        eprintln!("solvers not found; skipped");
    }
    ok
}

fn sir_smt_available() -> bool {
    sir_smt::solver::available()
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn loop_end_bug_is_a_counterexample() {
    sharc_cc::hooks::inject::set("finish_loops_trailing_label", true);
    let r = compile(CRC, &[]);
    sharc_cc::hooks::inject::set("finish_loops_trailing_label", false);
    let e = r.expect_err("validation must reject the injected loop-end bug");
    eprintln!("{}", e);
    assert!(
        e.contains("after pass finish_loops") && e.contains("COUNTEREXAMPLE"),
        "{}",
        e
    );
    // Without the switch the same function validates.
    compile(CRC, &[]).unwrap();
}

// TRLC-LINKS: REQ-TC-101
#[test]
fn f40_store_back_bug_is_a_counterexample() {
    if !solvers() {
        return;
    }
    sharc_cc::hooks::inject::set("promote_f40_store", true);
    let r = compile(F40, &[]);
    sharc_cc::hooks::inject::set("promote_f40_store", false);
    let e = r.expect_err("validation must reject the injected f40 write-back");
    eprintln!("{}", e);
    assert!(
        e.contains("after pass promote_loop_memory") && e.contains("COUNTEREXAMPLE"),
        "{}",
        e
    );
    compile(F40, &[]).unwrap();
}

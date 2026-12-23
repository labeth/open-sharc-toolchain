//! Re-introduced historical bug (docs/open-questions.md, compiler section 22): with the
//! test-only switch `promote_f40_store`, loop promotion writes an f40 word back after a loop
//! that never stored it, which changes the second memory word. Validation must report a
//! counterexample for `promote_loop_memory`, and nothing without the switch.

use repo_policy::needs::{have, SOLVERS};
use sir::opt::{optimize_observed, OptEvent};
use sir_tv::{validate_with, Config, Pair, Side, Verdict};

const SRC: &str = r#"
global @mem: dm 16 = [0x3b, 0x1, 0x501502f9, 0x80000000, 0x0, 0x1, 0x13f05f, 0xbd9510e1, 0x3f000000, 0x4b2c50, 0xb89d4952, 0x7fffffff, 0x135b91b5, 0xd3f, 0x37e05, 0x35db] export
func @entry(i32, f32) -> u32 export {
bb0(%0: i32, %1: f32):
  %2: ptr.dm = addr @mem+10
  %3: i32 = const 0
  %4: i32 = const 7
  %5: i32 = and %0, %4
  %6: f40 = conv %1
  br bb1(%3)
bb1(%7: i32):
  %8: i1 = cmp.lt %7, %5
  cbr %8, bb2(), bb3()
bb2():
  %9: f40 = load %2
  %10: f40 = add %9, %6
  store %2, %10
  %11: i32 = const 1
  %12: i32 = add %7, %11
  br bb1(%12)
bb3():
  %13: ptr.dm = addr @mem+3
  %14: i32 = const 0
  br bb4(%14, %14)
bb4(%15: i32, %16: i32):
  %17: i1 = cmp.lt %15, %5
  cbr %17, bb5(), bb6()
bb5():
  %18: ptr.dm = addr @mem+10
  %19: f40 = load %18
  %20: i32 = conv %19
  %21: i32 = add %16, %20
  %22: i32 = const 1
  %23: i32 = add %15, %22
  br bb4(%23, %21)
bb6():
  %24: u32 = bitcast %16
  ret %24
}
"#;

fn run(inject: bool) -> Vec<(String, Verdict)> {
    let m = sir::parse_module(SRC).unwrap();
    sir::verify_module(&m).unwrap();
    let mut mo = m.clone();
    sir::opt::inject::set("promote_f40_store", inject);
    let mut out = Vec::new();
    let mut obs = |e: &OptEvent| {
        if let OptEvent::Function {
            pass,
            before,
            after,
            module,
            witness,
        } = e
        {
            if before != after {
                let (b, a) = (
                    Side {
                        m: module,
                        f: before,
                    },
                    Side {
                        m: module,
                        f: after,
                    },
                );
                let p = Pair {
                    before: b,
                    after: a,
                };
                // With the pass's witness: a home it names must not hide the bug.
                let v = validate_with(p, Config::default(), *witness);
                eprintln!("{} {}: {}", pass, after.name, v);
                out.push((pass.to_string(), v));
            }
        }
    };
    optimize_observed(&mut mo, Some(&mut obs));
    sir::opt::inject::set("promote_f40_store", false);
    out
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn f40_store_back_is_a_counterexample() {
    if !have(sir_smt::solver::available(), SOLVERS) {
        return;
    }
    let bad = run(true);
    let cex: Vec<&(String, Verdict)> = bad.iter().filter(|x| x.1.is_cex()).collect();
    assert!(
        cex.iter().any(|x| x.0 == "promote_loop_memory"),
        "no counterexample for the injected bug: {:?}",
        bad
    );
    let good = run(false);
    assert!(good.iter().all(|x| !x.1.is_cex()), "{:?}", good);
}

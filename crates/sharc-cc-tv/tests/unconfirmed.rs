// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! A difference that the solver found and the replay did not show is never silent: the
//! compilation warns and names the pass and the function, or fails when strict.

use repo_policy::needs::{have, SOLVERS};
use sharc_cc_tv::{Step, Strict, Validator};
use sir_tv::Config;

/// Reads a word, calls a function that may write it, and returns the word; [`after`] reads it
/// after the call. This callee writes nothing, and none outside the module can reach a private
/// word, so no run shows the difference.
const BEFORE: &str = "global @w: dm 1 private
func @f() -> i32 {
bb0():
  %0: ptr.dm = addr @w
  %1: i32 = load %0
  call @g()
  ret %1
}
func @g() {
bb0():
  ret
}
";

fn after() -> String {
    let (read, call) = ("  %1: i32 = load %0\n", "  call @g()\n");
    BEFORE.replace(&format!("{read}{call}"), &format!("{call}{read}"))
}

/// The result of the step from [`BEFORE`] to [`after`], the warnings said and the report.
fn step(strict: Strict) -> (Result<(), String>, Vec<String>, String) {
    let mut v = Validator::new();
    v.strict = strict;
    let [mb, ma] = [BEFORE.to_string(), after()].map(|t| sir::parse_module(&t).unwrap());
    let s = Step {
        pass: "swap",
        mb: &mb,
        before: mb.func("f").unwrap(),
        ma: &ma,
        after: ma.func("f").unwrap(),
        witness: None,
    };
    let twice = || (0..2).try_for_each(|_| v.check(&s, Config::default()));
    let (r, said) = sharc_cc::driver::hearing(twice);
    (r, said, v.summary())
}

// TRLC-LINKS: REQ-TC-100
#[test]
fn an_unconfirmed_difference_is_said_or_refused() {
    if !have(sir_smt::solver::available(), SOLVERS) {
        return;
    }
    let (r, said, report) = step(Strict::No);
    assert_eq!(r, Ok(()));
    assert_eq!(said.len(), 1, "{said:?}");
    assert!(said[0].starts_with("sharc-cc: warning: swap f: UNCONFIRMED ("));
    assert!(report.contains("\nunconfirmed: swap f: UNCONFIRMED ("));
    for strict in [Strict::Unconfirmed, Strict::Unknown] {
        let (r, said, _) = step(strict);
        assert!(r.unwrap_err().starts_with("swap f: UNCONFIRMED ("));
        assert!(said.is_empty(), "{said:?}");
    }
}

// TRLC-LINKS: REQ-TC-100
#[test]
fn a_misspelt_setting_is_refused() {
    let ok = ["", "0", "unconfirmed", "1"].map(|v| Strict::parse(v).unwrap());
    let want = [Strict::No, Strict::No, Strict::Unconfirmed, Strict::Unknown];
    assert_eq!(ok, want);
    assert!(Strict::parse("unconfirm").is_err());
}

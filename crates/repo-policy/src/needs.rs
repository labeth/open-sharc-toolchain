// ENGMODEL-OWNER-UNIT: FU-TC-POLICY
//! What a test needs from the machine beyond Cargo: a solver, Faust, a library. A test that
//! finds it missing cannot check anything, but still counts as passed. So every such test asks
//! [`have`], which names what is missing and, with [`REQUIRE`]`=1` (CI and every complete run),
//! fails the test instead.

/// The one variable that turns every test that cannot run into a failed one.
pub const REQUIRE: &str = "SHARC_TEST_REQUIRE";

/// The proof tests' solvers, for [`have`].
pub const SOLVERS: &str = "z3 and cvc5";

// TRLC-LINKS: REQ-TC-1603, REQ-TC-1604
/// Whether a test that needs `what` can run: `found`, or a note that it is skipped.
///
/// # Panics
/// If `what` is missing and [`REQUIRE`] is `1`.
#[must_use]
pub fn have(found: bool, what: &str) -> bool {
    let required = std::env::var_os(REQUIRE).is_some_and(|v| v == "1");
    assert!(
        found || !required,
        "{REQUIRE}=1, but this test needs {what}"
    );
    if !found {
        eprintln!("skipped: needs {what}");
    }
    found
}

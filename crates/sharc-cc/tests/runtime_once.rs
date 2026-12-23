// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The run-time library is compiled by the first link of a process only. Alone in its file: another
//! test's link would have compiled it before.

use sharc_cc::driver;
use std::time::{Duration, Instant};

/// The time of one link of `object`.
fn link(object: &sharc_obj::Object, o: &driver::Opts) -> Duration {
    let start = Instant::now();
    driver::link(vec![("main.o".into(), object.clone())], o).unwrap();
    start.elapsed()
}

// TRLC-LINKS: REQ-TC-1578
/// Compiling the library takes many times as long as linking a program with it, so the fastest of
/// a few later links stays far below the first on a busy machine too.
#[test]
fn later_links_do_not_compile_the_library() {
    let o = driver::Opts::default();
    let program = "int main(void) { return 0; }";
    let (asm, _) = driver::to_asm_abi(program, "main.c", &o).unwrap();
    let object = driver::assemble(&asm, "main.c", &o).unwrap();
    let first = link(&object, &o);
    let later = (0..5).map(|_| link(&object, &o)).min().unwrap();
    assert!(later * 4 < first, "first {first:?}, later {later:?}");
}

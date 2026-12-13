// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The register allocation checker (`sharc_cc::racheck`, regalloc `check_assignment`) checks
//! the spill, split and rematerialisation rewriting and the copy coalescing, not only the
//! final register assignment. Each test switch below re-introduces one rewriting bug; the
//! checker must reject the allocation, and the same code must pass without the switch. In
//! release builds (where the checker is off unless asked for) the program built with the bug
//! also runs in the simulator and gives a wrong result: each of these would otherwise be a
//! silent miscompile.

mod simrun;

use sharc_cc::hooks::inject;

/// Values live across a loop nest that uses several constants: slot spills, rematerialised
/// constants, coalesced copies (regalloc tests/remat.rs).
const PRESSURE: &str = r#"
int a[64], b[64];
int f(int n, int m) {
    int v0 = n + 1, v1 = n + 2, v2 = n + 3, v3 = n + 5, v4 = n + 7, v5 = n + 11, v6 = n + 13;
    int v7 = m + 1, v8 = m + 2, v9 = m + 3, v10 = m + 5, v11 = m + 7, v12 = m + 11;
    int v13 = n * m, v14 = n - m, v15 = n ^ m, v16 = n | 3, v17 = m & 12, v18 = n << 2;
    int s = 0;
    for (int o = 0; o < n; o++) {
        for (int i = 0; i < m; i++)
            s += a[(o * 3 + i * 5 + 1) & 63] * 3 + b[(i * 16 + o) & 63] * 16 + 1000;
        s ^= v0 + v1 * o + v2 + v3 + v4 + v5 + v6;
        s += v7 + v8 + v9 + v10 + v11 + v12 + o * 7;
    }
    return s + v13 + v14 + v15 + v16 + v17 + v18;
}
int main(void) {
    for (int k = 0; k < 64; k++) { a[k] = k * 7 - 100; b[k] = 3 * k + 1; }
    return f(9, 13) & 0x7fffffff;
}
"#;

/// PRESSURE with the outer loop not counted (a step read from memory each round): a counted
/// outer loop becomes a DO loop (REQ-TC-425), which frees the registers its counter and bound
/// held, and PRESSURE's constants then stay in registers.
const REMAT: &str = r#"
int a[64], b[64], step[1] = {1};
int f(int n, int m) {
    int v0 = n + 1, v1 = n + 2, v2 = n + 3, v3 = n + 5, v4 = n + 7, v5 = n + 11, v6 = n + 13;
    int v7 = m + 1, v8 = m + 2, v9 = m + 3, v10 = m + 5, v11 = m + 7, v12 = m + 11;
    int v13 = n * m, v14 = n - m, v15 = n ^ m, v16 = n | 3, v17 = m & 12, v18 = n << 2;
    int s = 0;
    for (int o = 0; o < n; o += step[0]) {
        for (int i = 0; i < m; i++)
            s += a[(o * 3 + i * 5 + 1) & 63] * 3 + b[(i * 16 + o) & 63] * 16 + 1000;
        s ^= v0 + v1 * o + v2 + v3 + v4 + v5 + v6;
        s += v7 + v8 + v9 + v10 + v11 + v12 + o * 7;
    }
    return s + v13 + v14 + v15 + v16 + v17 + v18;
}
int main(void) {
    for (int k = 0; k < 64; k++) { a[k] = k * 7 - 100; b[k] = 3 * k + 1; }
    return f(9, 13) & 0x7fffffff;
}
"#;

/// Values loaded before a loop nest and used only after it: split around the loops (they are
/// not constants, so not rematerialised). PRESSURE no longer splits a value whose missing
/// store changes its result since recent regalloc changes.
const SPLIT: &str = r#"
int a[64], b[64];
int f(int n, int m) {
    int v0 = a[n & 63] + 1, v1 = a[m & 63] + 2, v2 = b[n & 63] * 3, v3 = b[m & 63] ^ 5;
    int v4 = n * m, v5 = n - m, v6 = n ^ m, v7 = a[(n + m) & 63];
    int s = 0;
    for (int o = 0; o < n; o++) {
        for (int i = 0; i < m; i++)
            s += a[(o * 3 + i * 5 + 1) & 63] * 3 + b[(i * 16 + o) & 63] * 16 + 1000;
        s ^= o * 7;
    }
    return s + v0 * 3 + v1 * 5 + v2 * 7 + v3 * 11 + v4 * 13 + v5 * 17 + v6 * 19 + v7 * 23;
}
int main(void) {
    for (int k = 0; k < 64; k++) { a[k] = k * 7 - 100; b[k] = 3 * k + 1; }
    return f(9, 13) & 0x7fffffff;
}
"#;

/// More loop-carried accumulators than registers: spilled values read and written by one
/// instruction (`s += x`).
const ACCUMULATORS: &str = r#"
int g[64];
int f(int n) {
    int s0 = 1, s1 = 2, s2 = 3, s3 = 4, s4 = 5, s5 = 6, s6 = 7, s7 = 8, s8 = 9, s9 = 10;
    int s10 = 11, s11 = 12, s12 = 13, s13 = 14, s14 = 15, s15 = 16, s16 = 17, s17 = 18;
    for (int i = 0; i < n; i++) {
        int x = g[i & 63];
        s0 += x; s1 ^= x; s2 += x * 3; s3 -= x; s4 += x << 1; s5 |= x; s6 += x ^ 5;
        s7 += x * 7; s8 ^= x + 1; s9 += x - 9; s10 += x * 11; s11 ^= x * 13; s12 += x & 7;
        s13 -= x * 2; s14 += x | 9; s15 ^= x << 3; s16 += x * 5; s17 -= x ^ 3;
    }
    return s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14 +
           s15 + s16 + s17;
}
int main(void) {
    for (int k = 0; k < 64; k++) g[k] = k * 7 - 100;
    return f(50) & 0x7fffffff;
}
"#;

fn interp(src: &str) -> u32 {
    let tu = cfront::parse(src, "ra.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    sir::verify_module(&m).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 100_000_000;
    match it.call("_main", &[]).unwrap() {
        Some(sir::interp::Val::W(v)) => v,
        v => panic!("main returned {:?}", v),
    }
}

/// With `bug` on, the checker rejects the allocation of `src`; without it, the code passes
/// and runs correctly. In release builds the code built with the bug and the checker off
/// runs wrong (`wrong`: the bug changes the result of this program).
fn caught(bug: &str, src: &str, wrong: bool) {
    let o = sharc_cc::driver::Opts::default();
    inject::set("check_ra", true);
    sharc_cc::driver::to_asm(src, "ra.c", &o).unwrap();
    inject::set(bug, true);
    let r = sharc_cc::driver::to_asm(src, "ra.c", &o);
    inject::set("check_ra", false);
    let e = r.expect_err(bug);
    assert!(e.contains("register allocation check"), "{}: {}", bug, e);
    let want = interp(src);
    // (Only where the checker is off: release builds without SHARC_CC_CHECK_RA.)
    if wrong && !cfg!(debug_assertions) && std::env::var_os("SHARC_CC_CHECK_RA").is_none() {
        let (code, _, _, _) = simrun::run_c_program_opts(&[("ra.c", src)], &o).unwrap();
        assert_ne!(code, want, "{} should miscompile without the checker", bug);
    }
    inject::set(bug, false);
    let (code, _, _, _) = simrun::run_c_program_opts(&[("ra.c", src)], &o).unwrap();
    assert_eq!(code, want);
}

/// A spilled value reloaded from a slot nothing stored to.
// TRLC-LINKS: REQ-TC-052
#[test]
fn checker_catches_reload_from_wrong_slot() {
    caught("spill_reload_wrong_slot", PRESSURE, true);
}

/// A spilled value's definition without its store.
// TRLC-LINKS: REQ-TC-052
#[test]
fn checker_catches_missing_spill_store() {
    caught("spill_no_store", PRESSURE, true);
}

/// The store of a spilled definition placed before the definition.
// TRLC-LINKS: REQ-TC-052
#[test]
fn checker_catches_store_before_definition() {
    caught("spill_store_before_def", ACCUMULATORS, true);
}

/// A rematerialised constant recreated with the wrong value.
// TRLC-LINKS: REQ-TC-052
#[test]
fn checker_catches_wrong_rematerialised_constant() {
    caught("remat_wrong_constant", REMAT, true);
}

/// Copies coalesced although their values interfere: a rotation of four values (a rotation of
/// three gives the same result with the copies merged; `step[0]` keeps the loop unpipelined so
/// the rotation stays as copies).
// TRLC-LINKS: REQ-TC-052
#[test]
fn checker_catches_interfering_coalesce() {
    caught(
        "coalesce_interfering",
        r#"
int g[64], step[1] = {1};
int f(int n) {
    int a = 1, b = 2, c = 3, d = 4;
    for (int i = 0; i < n; i += step[0]) {
        int t = a;
        a = b;
        b = c;
        c = d;
        d = t * 3 + g[i & 63];
    }
    return a * 7 + b * 3 + c * 5 + d;
}
int main(void) {
    for (int k = 0; k < 64; k++) g[k] = k * 5 - 9;
    return f(41) & 0x7fffffff;
}
"#,
        true,
    );
}

/// A value split around a loop without its store: the reload at the loop's exit reads a
/// slot nothing wrote.
// TRLC-LINKS: REQ-TC-052
#[test]
fn checker_catches_split_without_store() {
    caught("split_no_store", SPLIT, true);
}

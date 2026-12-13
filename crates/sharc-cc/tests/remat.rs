// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Constants rematerialised by the register allocator instead of spilled (regalloc.rs
//! `remat`): programs with more live values than registers, constants used inside and
//! outside loops (loops entered from several places, nested loops, loops after calls), and
//! symbol addresses as constants. Each runs in the simulator and must give the `sir`
//! interpreter's result, at -O2 and -Os.

mod simrun;

fn interp(src: &str) -> u32 {
    let tu = cfront::parse(src, "remat.c", &cfront::Options::default()).unwrap();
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

fn check(src: &str) {
    let want = interp(src);
    for opt_size in [false, true] {
        let o = sharc_cc::driver::Opts {
            opt_size,
            ..Default::default()
        };
        let (code, _, _, _) = simrun::run_c_program_opts(&[("remat.c", src)], &o).unwrap();
        assert_eq!(code, want, "opt_size {}", opt_size);
    }
}

/// Twenty values live across a loop nest whose inner loop uses several constants.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070, REQ-TC-219, REQ-TC-253
#[test]
fn constants_under_pressure() {
    check(
        r#"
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
"#,
    );
}

/// A loop entered from two places (a `goto` into its header) and loops on both sides of a
/// call, with the same constants everywhere; pointer constants (symbol addresses) under DAG
/// register pressure.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn constants_with_several_entries_and_calls() {
    check(
        r#"
int g0[16], g1[16], g2[16], g3[16], g4[16], g5[16], g6[16], g7[16];
int h(int x) { return x * 5 - 3; }
int f(int n, int sel) {
    int *p0 = g0, *p1 = g1, *p2 = g2, *p3 = g3, *p4 = g4, *p5 = g5, *p6 = g6, *p7 = g7;
    int w0 = n * 3, w1 = n * 5, w2 = n * 7, w3 = n * 9, w4 = n * 11, w5 = n * 13, w6 = n * 15;
    int w7 = n * 17, w8 = n * 19, w9 = n * 21, w10 = n * 23, w11 = n * 25;
    int s = 1, i = 0;
    if (sel) goto mid;
    for (; i < n; i++) {
mid:
        s += p0[i & 15] * 77 + p1[(i + 3) & 15] * 1001 + p2[(i * 3) & 15] + 123456;
        s ^= p3[i & 15] + p4[i & 15] * 77 + p5[(i + 1) & 15] + p6[(i + 2) & 15] + p7[i & 15];
    }
    s += h(s) + 1001;
    for (int j = 0; j < n; j++)
        s += p0[j & 15] * 77 + p7[j & 15] * 1001 + 123456;
    return s + w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7 + w8 + w9 + w10 + w11;
}
int main(void) {
    for (int k = 0; k < 16; k++) {
        g0[k] = k; g1[k] = k * 2; g2[k] = k * 3; g3[k] = k ^ 5; g4[k] = 16 - k; g5[k] = k * k;
        g6[k] = k + 9; g7[k] = 3 * k - 8;
    }
    return (f(11, 0) ^ f(7, 1)) & 0x7fffffff;
}
"#,
    );
}

/// The allocation checker (regalloc `check_assignment`) rejects allocations with injected
/// bugs, which would otherwise be silent miscompiles; without them the same code passes.
// TRLC-LINKS: REQ-TC-052, REQ-TC-219, REQ-TC-253
#[test]
fn checker_catches_injected_allocation_bugs() {
    use sharc_cc::hooks::inject;
    let calls = r#"
int h(int x);
int f(int a, int b, int c) {
    int x = a * b, y = b * c, z = a + c;
    int r = h(x);
    return r + x + y + z;
}
"#;
    let o = sharc_cc::driver::Opts::default();
    inject::set("check_ra", true);
    sharc_cc::driver::to_asm(calls, "calls.c", &o).unwrap();
    inject::set("regalloc_ignore_calls", true);
    let r = sharc_cc::driver::to_asm(calls, "calls.c", &o);
    inject::set("regalloc_ignore_calls", false);
    let e = r.expect_err("the checker must reject values kept in R0-R12 across a call");
    assert!(e.contains("register allocation check"), "{}", e);

    // Spilled constants hoisted out of the WaveNet kernel's loops.
    let wavenet = include_str!("bench/wavenet_layers.c");
    sharc_cc::driver::to_asm(wavenet, "wavenet_layers.c", &o).unwrap();
    inject::set("spill_hoist_no_reload", true);
    let r = sharc_cc::driver::to_asm(wavenet, "wavenet_layers.c", &o);
    inject::set("spill_hoist_no_reload", false);
    inject::set("check_ra", false);
    let e = r.expect_err("the checker must reject a hoisted value that is never loaded");
    assert!(e.contains("register allocation check"), "{}", e);
}

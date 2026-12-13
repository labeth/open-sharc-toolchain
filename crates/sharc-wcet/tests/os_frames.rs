//! Soundness of the bound for sharc-cc's entry and exit code (docs/abi.md):
//! - compiled for size (`-Os`): callee-saved registers saved through libsharc-rt's shared
//!   routines (`CALL __sharc_save_r<n>`, `__sharc_save_i<m>` through I4) and the return
//!   through `JUMP __sharc_restore_r<n>` ("Shared save and restore");
//! - compiled for speed (`-O2`): inline saves, DAG1 registers through R2 (same-DAG rule),
//!   and the return's first delay slot filled with the instruction before the return-address
//!   load.
//!
//! The program calls through a function pointer, annotated `icall _bench_run.* = ...`: the
//! annotation covers only that indirect call, not the direct calls to the save routines.
//! Every call's measured cycles must stay within the static bound of `bench_run`.

mod common;

use sharc_wcet::Config;

const MAIN: &str = "void bench_init(void);\nvoid bench_run(void);\n\
                    int main(void) { bench_init(); bench_run(); return 7; }\n";
const RT: &str = include_str!("../annot/libsharc-rt.wcet");

/// Many live values across calls (data registers saved), pointer walks kept across calls
/// (index registers saved), a leaf that saves nothing, and an indirect call.
const SRC: &str = r#"
float buf[64];
float out[64];
int acc[16];
typedef int (*kern_t)(int, int);
kern_t kern;

static int leaf(int x) { return x * 3 + 1; }

int kern_a(int a, int b) { return a * b + leaf(a - b); }

int mix(int a, int b, int c, int n) {
    int s0 = a, s1 = b, s2 = c, s3 = a ^ b, s4 = b ^ c, s5 = a + c;
    for (int i = 0; i < n; i++) {
        s0 += leaf(s1 + i);
        s1 ^= leaf(s2);
        s2 += leaf(s3) - s4;
        s3 = s3 * 5 + s5;
        s4 -= s0 >> 3;
        s5 += s2;
    }
    return s0 + s1 + s2 + s3 + s4 + s5;
}

void walk(const float *p, float *q, const float *r, float *t, const float *u, int n) {
    for (int k = 0; k < 4; k++) {
        for (int i = 0; i < n; i++) {
            q[i] = p[i] * 0.5f + r[i] - u[i];
            t[i] += q[i];
        }
        acc[k] = leaf(k);
    }
}

void bench_init(void) {
    for (int i = 0; i < 64; i++) {
        buf[i] = (float)i;
        out[i] = 0.0f;
    }
    kern = kern_a;
}

void bench_run(void) {
    int s = 1, t = 2, v = 3;
    for (int j = 0; j < 4; j++) {
        acc[j + 4] = mix(j, j + 1, j + 2, 8);
        walk(buf, out, buf + 16, out + 32, buf + 48, 16);
        s = kern(s + j, t);
        t = kern(t, v) ^ s;
        v += s - t;
    }
    acc[15] = s + t + v;
}
"#;

/// The test is only meaningful if the code uses the idioms it is about.
fn assert_features(asm: &str, features: &[&str]) {
    for f in features {
        assert!(asm.contains(f), "no `{f}` in\n{asm}");
    }
}

fn run(opt_size: bool, features: &[&str]) {
    let o = sharc_cc::driver::Opts {
        opt_size,
        ..Default::default()
    };
    let mut objs = vec![];
    for (n, s) in [("os_frames.c", SRC), ("main.c", MAIN)] {
        let asm = sharc_cc::driver::to_asm(s, n, &o).unwrap();
        if n == "os_frames.c" {
            assert_features(&asm, features);
        }
        objs.push((
            n.to_string(),
            sharc_cc::driver::assemble(&asm, n, &o).unwrap(),
        ));
    }
    let exe = sharc_cc::driver::link(objs, &o).unwrap().exe;
    let mut s = common::load(&exe);
    let f = common::sym(&exe, "_bench_run");
    let calls = common::measure_calls(&mut s, (common::sym(&exe, "_start"), f), 50_000_000);
    let ann = format!("{RT}\nicall _bench_run.* = _kern_a\n");
    let r = common::bound(&exe, ("_bench_run", &ann), &Config::default());
    let name = if opt_size { "-Os" } else { "-O2" };
    common::check(name, &r, &calls);
}

// TRLC-LINKS: REQ-TC-110
#[test]
fn os_shared_save_restore() {
    run(
        true,
        &[
            "CALL __sharc_save_r",
            "JUMP __sharc_restore_r",
            "CALL __sharc_save_i",
            "CALL __sharc_restore_i",
            "JUMP __sharc_restore_r0",
        ],
    );
}

// TRLC-LINKS: REQ-TC-110
#[test]
fn o2_inline_saves_dag_split_and_filled_return_slot() {
    // `R2 = I0` is a DAG1 register saved through R2; the filled slot is any instruction
    // other than NOP between the return jump and RFRAME (checked by sharc-cc's own tests)
    run(false, &["R2 = I", "JUMP (M14, I12) (DB);"]);
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-REGALLOC
//! Loop-carried values under register pressure (crate::carried): the old value of a state
//! read after its new value is computed (split at the new value's definition, one location
//! per state), store-only promoted words copied once after a hardware loop (including the
//! zero-trip path), and copies in a branch of the body (never moved). Each program runs in the
//! simulator and must give the `sir` interpreter's result at -O2 and -Os; debug builds also run
//! the allocation checker (crate::racheck) on every allocation.

mod simrun;

fn interp(src: &str) -> u32 {
    let tu = cfront::parse(src, "carried.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    sir::verify_module(&m).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 200_000_000;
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
        let (code, _, _, _) = simrun::run_c_program_opts(&[("carried.c", src)], &o).unwrap();
        assert_eq!(code, want, "opt_size {}", opt_size);
    }
}

/// Copies from one stack slot to another: `Rn = DM(a, I6); DM(b, I6) = Rn;` with a != b.
fn slot_copies(asm: &str) -> usize {
    let lines: Vec<&str> = asm.lines().map(str::trim).collect();
    let load = |l: &str| -> Option<(String, String)> {
        let (r, rest) = l.split_once(" = DM(")?;
        let slot = rest.strip_suffix(", I6);")?;
        Some((
            r.trim_start_matches(['R', 'F']).to_string(),
            slot.to_string(),
        ))
    };
    let store = |l: &str| -> Option<(String, String)> {
        let rest = l.strip_prefix("DM(")?;
        let (slot, r) = rest.split_once(", I6) = ")?;
        let r = r.strip_suffix(';')?;
        Some((
            r.trim_start_matches(['R', 'F']).to_string(),
            slot.to_string(),
        ))
    };
    lines
        .windows(2)
        .filter(|w| match (load(w[0]), store(w[1])) {
            (Some((r1, a)), Some((r2, b))) => r1 == r2 && a != b,
            _ => false,
        })
        .count()
}

/// The bodies of the hardware loops (`DO .L UNTIL LCE;` up to `.L:`) of an assembly text.
fn loop_bodies(asm: &str) -> Vec<String> {
    let lines: Vec<&str> = asm.lines().map(str::trim).collect();
    lines
        .iter()
        .enumerate()
        .filter_map(|(i, l)| {
            let label = l.split_once("DO ")?.1.strip_suffix(" UNTIL LCE;")?;
            let end = format!("{}:", label);
            let body: Vec<&str> = lines[i + 1..]
                .iter()
                .take_while(|x| **x != end)
                .copied()
                .collect();
            Some(body.join("\n"))
        })
        .collect()
}

/// Twelve two-state integer filters in one loop (state struct, promoted): every section
/// reads its old state after computing the new one, so old and new interfere.
const FILTERS: &str = r#"
struct st { int a[12]; int b[12]; int out0; };
struct st S;
int in[40];
void run(struct st *s, int n, int *out) {
    for (int i = 0; i < n; i++) {
        int x = in[i];
        int a0 = s->a[0], b0 = s->b[0]; s->a[0] = x - b0 + (a0 >> 1); s->b[0] = b0 + (a0 >> 2); x = s->a[0] + a0 - b0;
        int a1 = s->a[1], b1 = s->b[1]; s->a[1] = x - b1 + (a1 >> 1); s->b[1] = b1 + (a1 >> 2); x = s->a[1] + a1 - b1;
        int a2 = s->a[2], b2 = s->b[2]; s->a[2] = x - b2 + (a2 >> 1); s->b[2] = b2 + (a2 >> 2); x = s->a[2] + a2 - b2;
        int a3 = s->a[3], b3 = s->b[3]; s->a[3] = x - b3 + (a3 >> 1); s->b[3] = b3 + (a3 >> 2); x = s->a[3] + a3 - b3;
        int a4 = s->a[4], b4 = s->b[4]; s->a[4] = x - b4 + (a4 >> 1); s->b[4] = b4 + (a4 >> 2); x = s->a[4] + a4 - b4;
        int a5 = s->a[5], b5 = s->b[5]; s->a[5] = x - b5 + (a5 >> 1); s->b[5] = b5 + (a5 >> 2); x = s->a[5] + a5 - b5;
        int a6 = s->a[6], b6 = s->b[6]; s->a[6] = x - b6 + (a6 >> 1); s->b[6] = b6 + (a6 >> 2); x = s->a[6] + a6 - b6;
        int a7 = s->a[7], b7 = s->b[7]; s->a[7] = x - b7 + (a7 >> 1); s->b[7] = b7 + (a7 >> 2); x = s->a[7] + a7 - b7;
        int a8 = s->a[8], b8 = s->b[8]; s->a[8] = x - b8 + (a8 >> 1); s->b[8] = b8 + (a8 >> 2); x = s->a[8] + a8 - b8;
        int a9 = s->a[9], b9 = s->b[9]; s->a[9] = x - b9 + (a9 >> 1); s->b[9] = b9 + (a9 >> 2); x = s->a[9] + a9 - b9;
        int a10 = s->a[10], b10 = s->b[10]; s->a[10] = x - b10 + (a10 >> 1); s->b[10] = b10 + (a10 >> 2); x = s->a[10] + a10 - b10;
        int a11 = s->a[11], b11 = s->b[11]; s->a[11] = x - b11 + (a11 >> 1); s->b[11] = b11 + (a11 >> 2); x = s->a[11] + a11 - b11;
        s->out0 = x;
        out[i] = x + a0 + a3 + a6 + a9 + b1 + b4 + b7 + b10;
    }
}
int out[40];
int main(void) {
    for (int k = 0; k < 40; k++) in[k] = (k * 37) % 23 - 11;
    for (int k = 0; k < 12; k++) { S.a[k] = k * 3 - 7; S.b[k] = 5 - k; }
    S.out0 = 99;
    run(&S, 0, out);
    int h = S.out0;
    run(&S, 17, out);
    run(&S, 23, out + 17);
    for (int k = 0; k < 40; k++) h = h * 31 + out[k];
    for (int k = 0; k < 12; k++) h = h * 7 + S.a[k] - S.b[k];
    return (h + S.out0) & 0x7fffffff;
}
"#;

/// Old-after-new reads of twelve promoted states, a store-only word (`out0`) written back
/// after the loop and kept by a zero-trip call: same result as the interpreter.
// TRLC-LINKS: REQ-TC-252, REQ-TC-253
#[test]
fn filters_with_old_after_new_reads() {
    check(FILTERS);
}

/// The same program at -O2, without late reads of old states: no copies between stack slots
/// remain in `run`, since each state keeps one location.
// TRLC-LINKS: REQ-TC-252, REQ-TC-253
#[test]
fn filters_keep_one_location_per_state() {
    // Without the reads of old states at the end of the body (those keep two locations).
    let src = FILTERS.replace(" + a0 + a3 + a6 + a9 + b1 + b4 + b7 + b10;", ";");
    let asm = sharc_cc::driver::to_asm(&src, "carried.c", &Default::default()).unwrap();
    let run = asm
        .split("_run:")
        .nth(1)
        .and_then(|s| s.split(".size _run").next())
        .unwrap_or(&asm);
    let loops = loop_bodies(run);
    assert!(!loops.is_empty(), "{}", run);
    for body in loops {
        assert_eq!(slot_copies(&body), 0, "{}", body);
    }
}

/// Shift registers updated only under a condition (a branch in the body, or a select):
/// copies that do not run on every iteration must stay where they are.
// TRLC-LINKS: REQ-TC-252, REQ-TC-253
#[test]
fn conditional_shift_registers() {
    check(
        r#"
struct sh { int p0, p1, p2, p3, q0, q1, q2, q3, n; };
struct sh T;
int src[64];
int g(int v) { return v * 3 + 1; }
void step(struct sh *t, int n) {
    for (int i = 0; i < n; i++) {
        int v = src[i];
        if (v > 0) { t->p3 = t->p2; t->p2 = t->p1; t->p1 = t->p0; t->p0 = v; }
        else { t->q3 = t->q2; t->q2 = t->q1; t->q1 = t->q0; t->q0 = v + t->p3; }
        t->n = t->n + (v & 3) + t->p1 - t->q2;
        if (v == 5) t->n = g(t->n);
    }
}
int main(void) {
    for (int k = 0; k < 64; k++) src[k] = ((k * 29) % 17) - 8;
    T.n = 1;
    step(&T, 0);
    step(&T, 64);
    return (T.p0 + 3 * T.p1 + 5 * T.p2 + 7 * T.p3 + 11 * T.q0 + 13 * T.q1 + 17 * T.q2 + 19 * T.q3 + T.n) & 0x7fffffff;
}
"#,
    );
}

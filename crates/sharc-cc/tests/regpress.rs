// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Register pressure (agent/regpress): values of a callee-saved register move to a free
//! caller-saved one after allocation (REQ-TC-510), and a value split around a loop is stored
//! only after the definitions whose value an exit reload can read (REQ-TC-511).
//! Checked bit for bit (interpreter of the unoptimised module against mirsim and the simulator
//! at -O2) and by the code's shape.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
__attribute__((noinline)) void ramp(float *p, unsigned n, float g, float dg)
{
    for (unsigned k = 0; k < n; k++) { p[k] = p[k] * g; g += dg; }
}

typedef struct os { float *cd, *he, *ho; unsigned n; float half; } os;
__attribute__((noinline)) void down(os *o, const float *x, float *y)
{
    float *e = o->he + 2, *od = o->ho + 2;
    unsigned i, m, n = o->n;
    for (i = 0; i < n; i++) {
        e[8 + i] = x[2u * i];
        od[8 + i] = x[2u * i + 1u];
    }
    for (i = 0; i < n; i++) {
        const float *p = od + 8 + i - 1u;
        float acc = 0.0f;
        for (m = 0; m < 8; m++)
            acc += o->cd[m] * p[-(int)m];
        y[i] = acc + o->half * e[8 + i - 4];
    }
    for (m = 0; m < 8; m++) e[m] = e[m + n];
    for (m = 0; m < 8; m++) od[m] = od[m + n];
}

float out[2048];
int nout;
static void put(float v) { out[nout++ & 2047] = v; }
unsigned seed = 5u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}
float xs[96], ev[48], ov[48], he[64], ho[64], cd[8];

int main(void)
{
    for (int k = 0; k < 96; k++) xs[k] = rnd();
    for (int k = 0; k < 64; k++) { he[k] = rnd(); ho[k] = rnd(); }
    for (unsigned n = 0; n < 6; n++) {
        ramp(xs, 5 * n, 1.0f - 0.01f * n, -0.0003f);
        for (int k = 0; k < 40; k++) put(xs[k]);
        os o;
        o.cd = cd; o.he = he; o.ho = ho; o.n = 5 * n; o.half = 0.5f;
        for (int k = 0; k < 8; k++) cd[k] = xs[k + 50];
        down(&o, xs, ev);
        for (int k = 0; k < 40; k++) { put(ev[k]); put(he[k]); put(ho[k]); }
    }
    return 7;
}
"#;

fn interp_unoptimised() -> Vec<u32> {
    let tu = cfront::parse(SRC, "rp.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    it.read_global("_out", 2048).unwrap()
}

fn first_diff(got: &[u32], want: &[u32]) -> Option<usize> {
    (0..want.len()).find(|i| got[*i] != want[*i])
}

/// The assembly of function `name` in `asm`.
fn body<'a>(asm: &'a str, name: &str) -> &'a str {
    let start = asm.find(&format!("{}:", name)).unwrap();
    let rest = &asm[start..];
    &rest[..rest.find(".size").unwrap_or(rest.len())]
}

/// The hardware loop bodies of `f`: from each DO to its end instruction.
fn loops(f: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut at = 0;
    while let Some(k) = f[at..].find(" DO ") {
        let rest = &f[at + k..];
        let end = rest[1..].find(".L").unwrap() + 1;
        let last = rest[end..].find(';').map_or(rest.len(), |j| end + j + 1);
        out.push(&rest[..last]);
        at += k + 1;
    }
    out
}

// TRLC-LINKS: REQ-TC-510, REQ-TC-511
#[test]
fn regpress_keeps_results() {
    let want = interp_unoptimised();
    let m = sharc_cc::c_to_sir(SRC, "rp.c", &Opts::default()).unwrap();
    let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    s.fuel = 50_000_000;
    s.call("_main", &[], &[]).unwrap();
    let got = s.read_global("_out", 2048).unwrap();
    assert_eq!(first_diff(&got, &want), None, "mirsim");
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("rp.c", SRC)], &Opts::default()).unwrap();
    assert_eq!(code, 7);
    let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    let got: Vec<u32> = (0..2048).map(|k| s.read_dm32(base + k).unwrap()).collect();
    assert_eq!(first_diff(&got, &want), None, "simulator");
}

// TRLC-LINKS: REQ-TC-510
#[test]
fn leaf_pointer_takes_a_caller_saved_register() {
    let m = sharc_cc::c_to_sir(SRC, "rp.c", &Opts::default()).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    let ramp = body(&asm, "_ramp");
    // No callee-saved index register (I0-I3, I5, I8-I11, I14, I15) saved and restored.
    for n in [0, 1, 2, 3, 5, 8, 9, 10, 11, 14, 15] {
        assert!(!ramp.contains(&format!("= I{n};")), "I{n} saved: {ramp}");
    }
}

// TRLC-LINKS: REQ-TC-511
#[test]
fn shift_loops_store_nothing_to_the_stack() {
    let m = sharc_cc::c_to_sir(SRC, "rp.c", &Opts::default()).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    let down = body(&asm, "_down");
    for l in loops(down) {
        assert!(!l.contains(", I6) ="), "stack store in a loop: {l}\n{down}");
    }
}

/// Many values live across a loop that also needs registers: the allocator spills and splits.
const PRESSURE: &str = r#"
__attribute__((noinline)) float many(const float *x, float *y, unsigned n)
{
    float a0 = x[0], a1 = x[1], a2 = x[2], a3 = x[3], a4 = x[4], a5 = x[5], a6 = x[6], a7 = x[7];
    float b0 = x[8], b1 = x[9], b2 = x[10], b3 = x[11], b4 = x[12], b5 = x[13], b6 = x[14];
    float b7 = x[15], c0 = x[16], c1 = x[17], c2 = x[18], c3 = x[19];
    for (unsigned k = 0; k < n; k++) {
        float v = x[k + 20];
        a0 = a0 * 0.5f + v * b0; a1 = a1 * 0.5f + a0 * b1; a2 = a2 * 0.5f + a1 * b2;
        a3 = a3 * 0.5f + a2 * b3; a4 = a4 * 0.5f + a3 * b4; a5 = a5 * 0.5f + a4 * b5;
        a6 = a6 * 0.5f + a5 * b6; a7 = a7 * 0.5f + a6 * b7;
        y[k] = a7 * c0 + a3 * c1 + a5 * c2 + v * c3;
    }
    for (unsigned k = 0; k < n; k++) y[k] = y[k] * b0 + c0;
    return a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7;
}
"#;

// TRLC-LINKS: REQ-TC-513
#[test]
fn spill_index_changes_no_output() {
    let m = sharc_cc::c_to_sir(PRESSURE, "rpi.c", &Opts::default()).unwrap();
    let with = sharc_cc::compile(&m).unwrap();
    let without = sharc_cc::spillidx::with_index(false, || sharc_cc::compile(&m).unwrap());
    assert!(with.contains(", I6) ="), "no spill: {with}");
    assert_eq!(with, without);
}

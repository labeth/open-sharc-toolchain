// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Wrapped ring positions by default (ADR-TC-RING-DEFAULT): the reverb's ring kernels
//! (`p = p + 1u < len ? p + 1u : 0u` over `buf[p]`) become DAG circular buffers in a copy
//! versioned on the position's start, and the pipeliner's alias test separates the ring
//! from the output pointer (sched/ring.rs). The interpreter (unoptimised IR), mirsim and the
//! simulator agree for starts inside and outside the ring, rings of length 1, trip counts
//! below the pipeline's depth, and an output inside the ring (the alias test's fallback).

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
typedef unsigned int uint32_t;
float ring[80];
float out[200];
float dp[4] = {0.6f, 0.4f, 0.93f, 0.25f};
float gp[1] = {0.6f};

__attribute__((noinline)) void damp(const float *buf, uint32_t len, uint32_t p, float *v,
                                    uint32_t n, float *d)
{
    float a = d[0], b = d[1], g = d[2], lp = d[3];
    uint32_t i;
    for (i = 0; i < n; i++) {
        lp = a * buf[p] + b * lp;
        v[i] = lp * g;
        p = p + 1u < len ? p + 1u : 0u;
    }
    d[3] = lp;
}

__attribute__((noinline)) void allpass(float *buf, uint32_t len, uint32_t p, float *x,
                                       uint32_t n, const float *gq)
{
    float g = gq[0], a, d;
    uint32_t i;
    for (i = 0; i < n; i++) {
        d = buf[p];
        a = x[i] + g * d;
        x[i] = d - g * a;
        buf[p] = a;
        p = p + 1u < len ? p + 1u : 0u;
    }
}

int main(void)
{
    for (int i = 0; i < 80; i++)
        ring[i] = (float)((i * 37) % 23) - 11.0f;
    for (int i = 0; i < 200; i++)
        out[i] = (float)((i * 13) % 7) - 3.0f;
    damp(ring, 61, 50, out, 32, dp);       /* wraps inside the ring */
    damp(ring, 61, 70, out + 32, 16, dp);  /* starts outside: fallback */
    damp(ring, 1, 0, out + 48, 5, dp);     /* ring of length 1 */
    damp(ring, 61, 3, out + 53, 2, dp);    /* fewer trips than stages */
    damp(ring, 40, 30, ring + 20, 12, dp); /* output inside the ring */
    allpass(ring, 64, 60, out + 60, 32, gp);
    allpass(ring, 64, 64, out + 92, 8, gp);
    allpass(ring + 10, 30, 5, ring + 20, 20, gp); /* in place over its own ring */
    allpass(ring, 1, 0, out + 100, 3, gp);
    for (int i = 0; i < 80; i++)
        out[120 + i] = ring[i];
    return 9;
}
"#;

/// `_out` (`n` words) after `_main` of `src` in the interpreter, unoptimised.
fn interp_of(src: &str, n: u32) -> Vec<u32> {
    let tu = cfront::parse(src, "rp.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 10_000_000;
    it.call("_main", &[]).unwrap();
    it.read_global("_out", n).unwrap()
}

/// `src` agrees in the interpreter, mirsim and the simulator with options `o`; the
/// simulated exit code.
fn agrees(src: &str, n: u32, o: &Opts) -> u32 {
    let want = interp_of(src, n);
    let m = sharc_cc::c_to_sir(src, "rp.c", o).unwrap();
    let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    s.fuel = 10_000_000;
    s.call("_main", &[], &[]).unwrap();
    assert_eq!(s.read_global("_out", n).unwrap(), want, "mirsim");
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("rp.c", src)], o).unwrap();
    let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    let got: Vec<u32> = (0..n).map(|k| s.read_dm32(a + k).unwrap()).collect();
    assert_eq!(got, want, "simulator");
    code
}

/// The `circ.new` count of `src` compiled with `o`.
fn rings(src: &str, o: &Opts) -> usize {
    let m = sharc_cc::c_to_sir(src, "rp.c", o).unwrap();
    let insts = m
        .funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.insts.iter());
    insts.filter(|i| i.op == sir::Opcode::CircNew).count()
}

// TRLC-LINKS: REQ-TC-233, REQ-TC-234
#[test]
fn ring_kernels_agree_by_default() {
    let o = Opts::default();
    assert!(rings(SRC, &o) >= 2, "no rings by default");
    assert_eq!(agrees(SRC, 200, &o), 9);
}

// TRLC-LINKS: REQ-TC-233
#[test]
fn no_wrapped_rings_keeps_the_loops() {
    let o = Opts {
        no_wrapped_rings: true,
        ..Opts::default()
    };
    assert_eq!(rings(SRC, &o), 0);
    assert_eq!(agrees(SRC, 200, &o), 9);
}

// TRLC-LINKS: REQ-TC-234
#[test]
fn ring_loop_pipelines_with_an_alias_test() {
    let m = sharc_cc::c_to_sir(SRC, "rp.c", &Opts::default()).unwrap();
    let (_, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let damp = funcs.iter().find(|f| f.name == "_damp").unwrap();
    // Two guards in the ring copy's tests: the ring entry (sir) and the pipeliner's alias
    // and trip tests (disjoint, code 2).
    assert!(damp.guards.iter().any(|g| g.1 == 2), "{:?}", damp.guards);
}

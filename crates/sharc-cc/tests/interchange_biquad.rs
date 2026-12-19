// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Section-major interchange of the natural biquad cascade (`sir::interchange`): a state
//! array `st[S][2]` and a coefficient array `c[S][5]` indexed by the section number, the
//! form most C code is written in. Direct form II (state read, then shifted) and transposed
//! direct form II (state read and written within the section), S = 1, 4 and 8, on both CPUs.
//!
//! The simulator's results must equal the interpreter's bit for bit twice over: with the
//! run-time test as compiled, and with the test switch `interchange_no_alias_test`, which
//! sends every call into the interchanged nest. The second run is what checks the
//! interchanged copy itself: without it a nest whose run-time test fails would hide a wrong
//! copy behind the fallback.

mod simrun;

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;

/// Direct form II: the state is read, then shifted.
const DF2: &str = "float w1 = st[s][0], w2 = st[s][1];
            float w = v - c[s][3] * w1 - c[s][4] * w2;
            v = c[s][0] * w + c[s][1] * w1 + c[s][2] * w2;
            st[s][1] = w1;
            st[s][0] = w;";

/// Transposed direct form II: each state word is read and written in its section.
const TDF2: &str = "float o = c[s][0] * v + st[s][0];
            st[s][0] = c[s][1] * v - c[s][3] * o + st[s][1];
            st[s][1] = c[s][2] * v - c[s][4] * o;
            v = o;";

/// Two calls of `biquad_block` (the state carries across them), the outputs and the state.
const PROGRAM: &str = r#"
#define N 40
#define S @S@
float c[S][5];
float st[S][2];
float in[2 * N];
float out[2 * N + 2 * S];
unsigned seed = 777u;

float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

void biquad_block(const float *x, float *y, int n)
{
    for (int i = 0; i < n; i++) {
        float v = x[i];
        for (int s = 0; s < S; s++) {
            @BODY@
        }
        y[i] = v;
    }
}

int main(void)
{
    for (int s = 0; s < S; s++) {
        c[s][0] = 0.25f + 0.125f * rnd();
        c[s][1] = 0.5f * rnd();
        c[s][2] = 0.25f * rnd();
        c[s][3] = 0.5f * rnd();
        c[s][4] = 0.25f + 0.25f * rnd();
        st[s][0] = 0.0f;
        st[s][1] = 0.0f;
    }
    for (int i = 0; i < 2 * N; i++) in[i] = rnd();
    biquad_block(in, out, N);
    biquad_block(in + N, out + N, N);
    for (int s = 0; s < S; s++) {
        out[2 * N + 2 * s] = st[s][0];
        out[2 * N + 2 * s + 1] = st[s][1];
    }
    return 2 * N + 2 * S;
}
"#;

fn source(df2: bool, s: usize) -> String {
    let body = if df2 { DF2 } else { TDF2 };
    PROGRAM
        .replace("@S@", &s.to_string())
        .replace("@BODY@", body)
}

fn interp(src: &str) -> (u32, Vec<u32>) {
    let tu = cfront::parse(src, "bq.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    let r = match it.call("_main", &[]).unwrap() {
        Some(sir::interp::Val::W(v)) => v,
        v => panic!("main returned {:?}", v),
    };
    (r, it.read_global("_out", r).unwrap())
}

/// Whether the pass interchanged `biquad_block`.
fn interchanged(src: &str, o: &Opts) -> bool {
    let mut m = sharc_cc::c_lower(src, "bq.c", o).unwrap();
    let mut hit = false;
    let mut cb = |e: &sir::opt::OptEvent| {
        if let sir::opt::OptEvent::Function {
            pass: "interchange_cascades",
            before,
            after,
            ..
        } = e
        {
            hit |= before != after && after.name == "_biquad_block";
        }
    };
    sir::opt::optimize_observed(&mut m, Some(&mut cb));
    hit
}

fn sim(src: &str, o: &Opts, n: u32) -> Vec<u32> {
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("bq.c", src)], o).unwrap();
    assert_eq!(code, n);
    let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    (0..n).map(|k| s.read_dm32(a + k).unwrap()).collect()
}

/// One run on the simulator against the interpreter's words; `forced`: the interchanged
/// copy runs whatever its run-time test says.
fn compare((src, what): (&str, &str), (o, forced): (&Opts, bool), (n, want): (u32, &[u32])) {
    sharc_cc::hooks::inject::set("interchange_no_alias_test", forced);
    let got = sim(src, o, n);
    sharc_cc::hooks::inject::set("interchange_no_alias_test", false);
    if let Some(i) = (0..n as usize).find(|i| got[*i] != want[*i]) {
        panic!(
            "{what} (forced {forced}): out[{i}] = {:#x}, interpreter {:#x}",
            got[i], want[i]
        );
    }
}

fn check(df2: bool, s: usize) {
    let src = source(df2, s);
    let (n, want) = interp(&src);
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let o = Opts {
            cpu,
            ..Default::default()
        };
        let what = format!("{} S={} {:?}", if df2 { "DF2" } else { "TDF2" }, s, cpu);
        assert!(interchanged(&src, &o), "{what}: not interchanged");
        compare((&src, &what), (&o, false), (n, &want));
        compare((&src, &what), (&o, true), (n, &want));
    }
}

// TRLC-LINKS: REQ-TC-211, REQ-TC-1160
#[test]
fn df2_cascades_are_bit_exact() {
    for s in [1, 4, 8] {
        check(true, s);
    }
}

// TRLC-LINKS: REQ-TC-211, REQ-TC-1160
#[test]
fn tdf2_cascades_are_bit_exact() {
    for s in [1, 4, 8] {
        check(false, s);
    }
}

/// Mutation: with one group per address value (the bug REQ-TC-1160 fixed) the load and the
/// store of a state word are two groups that the facts call disjoint, so promotion keeps the
/// first sample's state; with the run-time test left out that copy runs and is wrong.
// TRLC-LINKS: REQ-TC-1160
#[test]
fn groups_per_value_are_wrong_results() {
    let src = source(false, 4);
    let (n, want) = interp(&src);
    let o = Opts::default();
    let bugs = ["interchange_group_per_value", "interchange_no_alias_test"];
    for b in bugs {
        sharc_cc::hooks::inject::set(b, true);
    }
    let got = sim(&src, &o, n);
    for b in bugs {
        sharc_cc::hooks::inject::set(b, false);
    }
    assert_ne!(got, want, "one group per address value not observable");
}

/// The `stack` buffers of `biquad_block` once optimised for the ADSP-2156x: the wavefront
/// pairing's tile buffer.
fn wavefront_buffers(src: &str) -> usize {
    let o = Opts {
        cpu: Cpu::Adsp2156x,
        ..Default::default()
    };
    let mut m = sharc_cc::c_lower(src, "bq.c", &o).unwrap();
    sharc_cc::target::with(o.cpu, || sir::opt::optimize_observed(&mut m, None));
    let f = m.func("_biquad_block").unwrap();
    let insts = f.blocks.iter().flat_map(|b| &b.insts);
    insts.filter(|i| i.op == sir::Opcode::Stack).count()
}

/// A constant single section goes to the plain interchange: the wavefront pairing needs two
/// sections, and its run-time test would always send one to the original nest.
// TRLC-LINKS: REQ-TC-1161
#[test]
fn one_section_is_not_paired() {
    assert_eq!(wavefront_buffers(&source(false, 1)), 0, "S = 1 paired");
    assert!(wavefront_buffers(&source(false, 4)) > 0, "S = 4 not paired");
}

// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Splitting a nest of independent recurrences (`-fsplit-streams`, `sir::streams`): a stereo
//! TDF2 cascade with both channels in one sample-major nest and different coefficients per
//! channel becomes one nest per channel, which the interchange then turns section-major.
//!
//! The simulator's results must equal the interpreter's bit for bit on both CPUs: two blocks
//! (the state carries), a tail, one sample, none, the channels in place, adjacent outputs.
//! With the test switch `split_streams_no_alias_test` the copies run whatever the run-time
//! test says; that must still be right when the streams' memory is disjoint, and must be
//! wrong when a channel's output overwrites the other channel's input or the outputs
//! overlap partly (else the test would not be what keeps those calls on the original nest).

mod simrun;

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;

/// The joint stereo cascade, its channels coupled by `@MIX@` (empty: independent).
const BLOCK: &str = r#"
#define S 4
float c[S][5];
float cR[S][5];
float st[S][2];
float stR[S][2];
unsigned seed = 777u;

float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

__attribute__((noinline)) void biquad_block(const float *xl, const float *xr, float *yl,
                                            float *yr, int n)
{
    for (int i = 0; i < n; i++) {
        float l = xl[i], r = xr[i];
        for (int s = 0; s < S; s++) {
            float ol = c[s][0] * l + st[s][0];
            float or_ = cR[s][0] * r + stR[s][0] @MIX@;
            st[s][0] = c[s][1] * l - c[s][3] * ol + st[s][1];
            stR[s][0] = cR[s][1] * r - cR[s][3] * or_ + stR[s][1];
            st[s][1] = c[s][2] * l - c[s][4] * ol;
            stR[s][1] = cR[s][2] * r - cR[s][4] * or_;
            l = ol;
            r = or_;
        }
        yl[i] = l;
        yr[i] = r;
    }
}

void setup(void)
{
    for (int s = 0; s < S; s++) {
        c[s][0] = 0.25f + 0.125f * rnd();
        c[s][1] = 0.5f * rnd();
        c[s][2] = 0.25f * rnd();
        c[s][3] = 0.5f * rnd();
        c[s][4] = 0.25f + 0.25f * rnd();
        cR[s][0] = 0.25f + 0.125f * rnd();
        cR[s][1] = 0.5f * rnd();
        cR[s][2] = 0.25f * rnd();
        cR[s][3] = 0.5f * rnd();
        cR[s][4] = 0.25f + 0.25f * rnd();
        st[s][0] = st[s][1] = stR[s][0] = stR[s][1] = 0.0f;
    }
}

void state(float *o)
{
    for (int s = 0; s < S; s++) {
        o[4 * s] = st[s][0];
        o[4 * s + 1] = st[s][1];
        o[4 * s + 2] = stR[s][0];
        o[4 * s + 3] = stR[s][1];
    }
}
"#;

/// Calls whose streams never touch each other's memory.
const DISJOINT: &str = r#"
#define N 40
float in[2 * N];
float inR[2 * N];
float buf[2 * N];
float out[8 * N + 4 * S];

int main(void)
{
    setup();
    for (int i = 0; i < 2 * N; i++) {
        in[i] = rnd();
        inR[i] = rnd();
    }
    biquad_block(in, inR, out, out + N, N);
    biquad_block(in + N, inR + N, out + 2 * N, out + 3 * N, N - 3);
    biquad_block(in, inR, out + 4 * N, out + 5 * N, 1);
    biquad_block(in, inR, out + 4 * N + 1, out + 5 * N + 1, 0);
    for (int i = 0; i < N; i++) {
        buf[i] = in[i];
        buf[N + i] = inR[i];
    }
    biquad_block(buf, buf + N, buf, buf + N, N);
    for (int i = 0; i < 2 * N; i++)
        out[6 * N + i] = buf[i];
    state(out + 8 * N);
    return 8 * N + 4 * S;
}
"#;

/// Calls whose streams meet: the left output is the right input; the outputs overlap
/// partly.
const OVERLAP: &str = r#"
#define N 40
float in[N];
float inR[N];
float buf[3 * N];
float out[4 * N + 2 + 4 * S];

int main(void)
{
    setup();
    for (int i = 0; i < N; i++) {
        in[i] = rnd();
        inR[i] = rnd();
        buf[i] = in[i];
        buf[N + i] = inR[i];
    }
    biquad_block(buf, buf + N, buf + N, buf + 2 * N, N);
    for (int i = 0; i < 3 * N; i++)
        out[i] = buf[i];
    biquad_block(in, inR, out + 3 * N, out + 3 * N + 1, N);
    state(out + 4 * N + 2);
    return 4 * N + 2 + 4 * S;
}
"#;

fn source(main: &str, mix: &str) -> String {
    BLOCK.replace("@MIX@", mix) + main
}

fn interp(src: &str) -> (u32, Vec<u32>) {
    let tu = cfront::parse(src, "st.c", &cfront::Options::default()).unwrap();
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

/// Which of `passes` changed `biquad_block` when optimised with `o`.
fn changed(src: &str, o: &Opts, passes: &[&str]) -> Vec<String> {
    let mut m = sharc_cc::c_lower(src, "st.c", o).unwrap();
    let mut hit: Vec<String> = Vec::new();
    let mut cb = |e: &sir::opt::OptEvent| {
        if let sir::opt::OptEvent::Function {
            pass,
            before,
            after,
            ..
        } = e
        {
            let ours = after.name == "_biquad_block" && passes.contains(pass);
            if ours && before != after && !hit.iter().any(|h| h == pass) {
                hit.push(pass.to_string());
            }
        }
    };
    sharc_cc::target::with(o.cpu, || sir::opt::optimize_observed(&mut m, Some(&mut cb)));
    hit
}

fn opts(cpu: Cpu, on: bool) -> Opts {
    Opts {
        cpu,
        split_streams: on,
        ..Default::default()
    }
}

fn sim(src: &str, o: &Opts, n: u32) -> Vec<u32> {
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("st.c", src)], o).unwrap();
    assert_eq!(code, n);
    let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    (0..n).map(|k| s.read_dm32(a + k).unwrap()).collect()
}

/// The simulator's words with the run-time test as compiled (`forced`: left out).
fn run(src: &str, o: &Opts, (n, forced): (u32, bool)) -> Vec<u32> {
    sharc_cc::hooks::inject::set("split_streams_no_alias_test", forced);
    let got = sim(src, o, n);
    sharc_cc::hooks::inject::set("split_streams_no_alias_test", false);
    got
}

fn first_diff(got: &[u32], want: &[u32]) -> Option<usize> {
    (0..want.len()).find(|i| got[*i] != want[*i])
}

// TRLC-LINKS: REQ-TC-1221, REQ-TC-1222, REQ-TC-1225, REQ-TC-1227
#[test]
fn independent_channels_split_and_are_bit_exact() {
    let src = source(DISJOINT, "");
    let (n, want) = interp(&src);
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let hit = changed(
            &src,
            &opts(cpu, true),
            &["split_streams", "interchange_cascades"],
        );
        assert_eq!(hit, ["split_streams", "interchange_cascades"], "{cpu:?}");
        for forced in [false, true] {
            same(
                &run(&src, &opts(cpu, true), (n, forced)),
                &want,
                (cpu, forced),
            );
        }
    }
}

/// The simulator's words equal the interpreter's.
fn same(got: &[u32], want: &[u32], (cpu, forced): (Cpu, bool)) {
    if let Some(i) = first_diff(got, want) {
        panic!(
            "{cpu:?} forced {forced}: out[{i}] = {:#x}, interpreter {:#x}",
            got[i], want[i]
        );
    }
}

// TRLC-LINKS: REQ-TC-1220
#[test]
fn off_by_default() {
    let src = source(DISJOINT, "");
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let hit = changed(&src, &opts(cpu, false), &["split_streams"]);
        assert!(hit.is_empty(), "{cpu:?}: split without -fsplit-streams");
    }
}

/// Streams that meet go to the original nest; with the run-time test left out the copies
/// run and the results are wrong (the mutation the test must catch).
// TRLC-LINKS: REQ-TC-1223, REQ-TC-1224
#[test]
fn overlapping_channels_take_the_original_nest() {
    let src = source(OVERLAP, "");
    let (n, want) = interp(&src);
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let o = opts(cpu, true);
        assert_eq!(changed(&src, &o, &["split_streams"]), ["split_streams"]);
        same(&run(&src, &o, (n, false)), &want, (cpu, false));
        let forced = run(&src, &o, (n, true));
        // The right channel that read the left output instead of its input (out[2N..3N])
        // and the partly overlapping outputs (out[3N..4N]) are both observed wrong.
        let wrong = |r: std::ops::Range<usize>| r.clone().any(|i| forced[i] != want[i]);
        assert!(wrong(80..120), "{cpu:?}: output over input not observable");
        assert!(
            wrong(120..160),
            "{cpu:?}: partly overlapping outputs not observable"
        );
    }
}

/// Channels coupled through a value, or a call (to a function defined elsewhere) in the
/// nest: not split.
// TRLC-LINKS: REQ-TC-1221, REQ-TC-1226
#[test]
fn coupled_channels_and_calls_are_declined() {
    let coupled = source(DISJOINT, "+ 0.5f * ol");
    let call = source(DISJOINT, "").replace("l = ol;", "l = ol; tick();");
    let call = format!("void tick(void);\n{call}");
    for src in [coupled, call] {
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            let hit = changed(&src, &opts(cpu, true), &["split_streams"]);
            assert!(hit.is_empty(), "{cpu:?}: split");
        }
    }
}

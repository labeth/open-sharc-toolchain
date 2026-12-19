// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Two independent streams of a nest side by side in the two processing elements
//! (`-fpair-streams`, `sir::pairstreams`): a stereo TDF2 cascade with both channels in one
//! sample-major nest and different coefficients per channel runs section-major over an
//! interleaved buffer, two sections jammed one sample apart.
//!
//! The simulator's results must equal the interpreter's bit for bit on both CPUs: two blocks
//! (the state carries), more samples than one tile, a tail, one sample, none, the channels
//! in place, adjacent outputs; with an even, an odd and a single section. With the test
//! switch `pair_streams_no_alias_test` the paired nest runs whatever the lanes' run-time test
//! says; that must still be right when each lane's memory is disjoint, and must be wrong
//! when a channel's output overlaps its own input by a word (else the test would not be what
//! keeps that call on the copies). Channels that overlap each other go to the original nest
//! through the split's own test.

mod simrun;

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;

/// The joint stereo cascade with `@S@` sections.
const BLOCK: &str = r#"
#define S @S@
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
            float or_ = cR[s][0] * r + stR[s][0];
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

/// Calls whose lanes never touch their own or each other's words out of order.
const DISJOINT: &str = r#"
#define N 150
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
    biquad_block(in + 7, inR + 7, out + 4 * N + 1, out + 4 * N + 41, 40);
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

/// Calls whose left output overlaps the left input one word on (the lanes' test), and
/// whose left output is the right input (the split's test). The trip counts differ, so
/// the calls are not to a clone with a constant count.
const OVERLAP: &str = r#"
#define N 40
float in[N];
float inR[N];
float buf[N + 1];
float buf2[3 * N];
float out[4 * N + 4 * S];

int main(void)
{
    setup();
    for (int i = 0; i < N; i++) {
        in[i] = rnd();
        inR[i] = rnd();
        buf[i] = in[i];
    }
    biquad_block(buf, inR, buf + 1, out, N);
    for (int i = 0; i < N + 1; i++)
        out[N + i] = buf[i];
    for (int i = 0; i < N; i++) {
        buf2[i] = in[i];
        buf2[N + i] = inR[i];
    }
    biquad_block(buf2, buf2 + N, buf2 + N, buf2 + 2 * N, N - 1);
    for (int i = 0; i < 2 * N - 1; i++)
        out[2 * N + 1 + i] = buf2[N + i];
    state(out + 4 * N);
    return 4 * N + 4 * S;
}
"#;

fn source(main: &str, sections: u32) -> String {
    BLOCK.replace("@S@", &sections.to_string()) + main
}

fn interp(src: &str) -> (u32, Vec<u32>) {
    let tu = cfront::parse(src, "ps.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 200_000_000;
    let r = match it.call("_main", &[]).unwrap() {
        Some(sir::interp::Val::W(v)) => v,
        v => panic!("main returned {:?}", v),
    };
    (r, it.read_global("_out", r).unwrap())
}

/// Which of `passes` changed `biquad_block` when optimised with `o`, and whether the
/// function then holds the paired nest's interleaved buffer (a 128-word stack object).
fn changed(src: &str, o: &Opts, passes: &[&str]) -> (Vec<String>, bool) {
    let mut m = sharc_cc::c_lower(src, "ps.c", o).unwrap();
    let mut seen = (Vec::new(), false);
    let mut cb = |e: &sir::opt::OptEvent| observe(e, passes, &mut seen);
    sharc_cc::target::with(o.cpu, || sir::opt::optimize_observed(&mut m, Some(&mut cb)));
    seen
}

/// One pass of [`changed`]: notes the pass if it changed `biquad_block`, and the buffer.
fn observe(e: &sir::opt::OptEvent, passes: &[&str], (hit, buffer): &mut (Vec<String>, bool)) {
    let sir::opt::OptEvent::Function {
        pass,
        before,
        after,
        ..
    } = e
    else {
        return;
    };
    if after.name != "_biquad_block" || !passes.contains(pass) {
        return;
    }
    if before != after && !hit.iter().any(|h| h == pass) {
        hit.push(pass.to_string());
    }
    let stack128 = |x: &sir::Inst| x.op == sir::Opcode::Stack && x.imm == sir::Imm::Int(128);
    *buffer |= *pass == "interchange_cascades" && after.blocks[0].insts.iter().any(stack128);
}

fn opts(cpu: Cpu, on: bool) -> Opts {
    Opts {
        cpu,
        pair_streams: on,
        ..Default::default()
    }
}

fn sim(src: &str, o: &Opts, n: u32) -> Vec<u32> {
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("ps.c", src)], o).unwrap();
    assert_eq!(code, n);
    let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    (0..n).map(|k| s.read_dm32(a + k).unwrap()).collect()
}

/// The simulator's words with the lanes' run-time test as compiled (`forced`: left out).
fn run(src: &str, o: &Opts, (n, forced): (u32, bool)) -> Vec<u32> {
    sharc_cc::hooks::inject::set("pair_streams_no_alias_test", forced);
    let got = sim(src, o, n);
    sharc_cc::hooks::inject::set("pair_streams_no_alias_test", false);
    got
}

/// The simulator's words equal the interpreter's.
fn same(got: &[u32], want: &[u32], what: &str) {
    if let Some(i) = (0..want.len()).find(|i| got[*i] != want[*i]) {
        panic!(
            "{what}: out[{i}] = {:#x}, interpreter {:#x}",
            got[i], want[i]
        );
    }
}

// TRLC-LINKS: REQ-TC-1241, REQ-TC-1243, REQ-TC-1244, REQ-TC-1246, REQ-TC-1247
#[test]
fn stereo_channels_pair_and_are_bit_exact() {
    for sections in [4, 3, 1] {
        let src = source(DISJOINT, sections);
        let (n, want) = interp(&src);
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            paired_and_exact(&src, (cpu, sections), (n, &want));
        }
    }
}

/// `biquad_block` paired by the interchange (not split), its results the interpreter's
/// under the test and with the lanes' test left out.
fn paired_and_exact(src: &str, (cpu, sections): (Cpu, u32), (n, want): (u32, &[u32])) {
    let o = opts(cpu, true);
    let (hit, buffer) = changed(src, &o, &["split_streams", "interchange_cascades"]);
    assert_eq!(hit, ["interchange_cascades"], "{cpu:?} S={sections}");
    assert!(buffer, "{cpu:?} S={sections}: not paired");
    for forced in [false, true] {
        let what = format!("{cpu:?} S={sections} forced {forced}");
        same(&run(src, &o, (n, forced)), want, &what);
    }
}

// TRLC-LINKS: REQ-TC-1240
#[test]
fn off_by_default() {
    let src = source(DISJOINT, 4);
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (_, buffer) = changed(&src, &opts(cpu, false), &["interchange_cascades"]);
        assert!(!buffer, "{cpu:?}: paired without -fpair-streams");
    }
}

/// A lane whose output overlaps its input goes to the split copies, channels that meet to
/// the original nest; with the lanes' test left out the first is observed wrong (the
/// mutation the test must catch).
// TRLC-LINKS: REQ-TC-1242
#[test]
fn overlapping_channels_take_a_fallback() {
    let src = source(OVERLAP, 4);
    let (n, want) = interp(&src);
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let o = opts(cpu, true);
        assert!(changed(&src, &o, &["interchange_cascades"]).1, "{cpu:?}");
        same(&run(&src, &o, (n, false)), &want, &format!("{cpu:?}"));
        let forced = run(&src, &o, (n, true));
        let wrong = (40..81).any(|i| forced[i] != want[i]);
        assert!(
            wrong,
            "{cpu:?}: output one word on its input not observable"
        );
    }
}

/// Channels coupled through a value are not paired (nor split).
// TRLC-LINKS: REQ-TC-1241, REQ-TC-1248
#[test]
fn coupled_channels_are_declined() {
    let src = source(DISJOINT, 4).replace("+ stR[s][0];", "+ stR[s][0] + 0.5f * ol;");
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (_, buffer) = changed(&src, &opts(cpu, true), &["interchange_cascades"]);
        assert!(!buffer, "{cpu:?}: coupled channels paired");
    }
}

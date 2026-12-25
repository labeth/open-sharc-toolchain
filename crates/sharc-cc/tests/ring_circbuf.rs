// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `-fcircbuf` (sir `ring_idioms`, ADR-TC-CIRCBUF): a runtime-order filter over a masked
//! history and a delay line with two taps become `circ` values, and those of hardware loops
//! live in DAG index registers with B and L set (crate::circ); the interpreter (unoptimised
//! IR), mirsim and the `sharc` simulator agree, with offset taps (`MODIFY(Ir, k)`), run-time
//! steps (M registers) and random ring shapes (`SHARC_CC_SEEDS=n`: more of them). The L
//! registers are cleared before every call and return (loopcheck::check_abi rule 4 rejects
//! the code otherwise), and a loop with more rings than index registers falls back to data
//! registers.

mod simrun;

use sharc_cc::driver::Opts;
use sharc_cc::mir::{Reg, Sys, MI};
use sharc_isa::target::Cpu;

const SRC: &str = r#"
#define FH 16
float hist[FH];
float coef[8] = {0.5f, -0.25f, 0.125f, 0.75f, -0.5f, 0.0625f, 0.3f, -0.1f};
int pos;
float out[64];
float delay[64];
volatile float vin[32] = {1, -2, 3, 0.5f, -0.25f, 7, 1, 2, -3, 4, 0.125f, 9, 1, -1, 2, -2,
                          5, 6, -7, 8, 0.75f, -0.75f, 3, 3, 1, 0, -1, 2, 4, -4, 6, 0};

static float filt(float in, int n)
{
    int p = (pos + 1) & (FH - 1);
    pos = p;
    hist[p] = in;
    float o = 0.0f;
    for (int k = 0; k < n; k++)
        o += coef[k] * hist[(p - k) & (FH - 1)];
    return o;
}

static void line(float *y, int n, int w)
{
    for (int i = 0; i < n; i++) {
        delay[(w + i) & 63] = vin[i & 31];
        y[i] = delay[(w + i - 17) & 63] + delay[(w + i - 18) & 63];
    }
}

int main(void)
{
    for (int i = 0; i < 32; i++)
        out[i] = filt(vin[i], (i & 7) + 1);
    line(out + 32, 32, 5);
    line(out + 32, 32, 61);
    return 5;
}
"#;

fn opts(o: Opts) -> Opts {
    Opts { circbuf: true, ..o }
}

/// `_out` (`n` words) after `_main` of `src` in the interpreter, unoptimised.
fn interp_of(src: &str, n: u32) -> Vec<u32> {
    let tu = cfront::parse(src, "rc.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 10_000_000;
    it.call("_main", &[]).unwrap();
    it.read_global("_out", n).unwrap()
}

/// The B registers the finished code of `src` writes, by function (circular buffers set up).
fn base_writes(src: &str, o: &Opts) -> Vec<(String, usize)> {
    let m = sharc_cc::c_to_sir(src, "rc.c", o).unwrap();
    let (_, funcs) = sharc_cc::compile_mir(&m).unwrap();
    funcs
        .iter()
        .map(|f| {
            let n = f
                .insts
                .iter()
                .filter(|i| matches!(i, MI::Mov(None, Reg::Sys(Sys::B(_)), _)))
                .count();
            (f.name.clone(), n)
        })
        .collect()
}

/// [`agrees_with`] under `-fcircbuf`.
fn agrees(src: &str, n: u32) -> u32 {
    agrees_with(src, n, &opts(Opts::default()))
}

/// `src` (with `_out` of `n` words), built with `o`, agrees in the interpreter, mirsim and the
/// simulator; the simulated exit code.
fn agrees_with(src: &str, n: u32, o: &Opts) -> u32 {
    let want = interp_of(src, n);
    let m = sharc_cc::c_to_sir(src, "rc.c", o).unwrap();
    let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    s.fuel = 10_000_000;
    s.call("_main", &[], &[]).unwrap();
    assert_eq!(s.read_global("_out", n).unwrap(), want, "mirsim");
    let (code, _, mut s, exe) = simrun::run_c_program_opts(&[("rc.c", src)], o).unwrap();
    let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    let got: Vec<u32> = (0..n)
        .map(|k| simrun::read_dm32(&mut s, a + k).unwrap())
        .collect();
    assert_eq!(got, want, "simulator");
    code
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-070, REQ-TC-215
#[test]
fn rings_agree() {
    let m = sharc_cc::c_to_sir(SRC, "rc.c", &opts(Opts::default())).unwrap();
    let circs = m
        .funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == sir::Opcode::CircNew)
        .count();
    assert!(circs >= 2, "no rings:\n{}", m);
    assert_eq!(agrees(SRC, 64), 5);
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn rings_in_index_registers() {
    let on = base_writes(SRC, &opts(Opts::default()));
    assert!(
        on.iter().any(|(_, n)| *n >= 1),
        "no ring in a DAG register: {:?}",
        on
    );
    let off = base_writes(SRC, &Opts::default());
    assert!(off.iter().all(|(_, n)| *n == 0), "{:?}", off);
}

/// Eight delay lines read and written in one loop: more rings than DAG1 index registers.
const MANY: &str = r#"
float d0[16], d1[16], d2[16], d3[16], d4[16], d5[16], d6[16], d7[16];
float out[64];
int pos;
volatile float vin[64];

void step(int n)
{
    int p = pos;
    for (int i = 0; i < n; i++) {
        float x = vin[i];
        float y = d0[(p + i) & 15] + d1[(p + i) & 15] + d2[(p + i) & 15] + d3[(p + i) & 15]
                + d4[(p + i) & 15] + d5[(p + i) & 15] + d6[(p + i) & 15] + d7[(p + i) & 15];
        d0[(p + i) & 15] = x;
        d1[(p + i) & 15] = y * 0.5f;
        d2[(p + i) & 15] = x - y;
        d3[(p + i) & 15] = y * 0.25f;
        d4[(p + i) & 15] = x * 0.75f;
        d5[(p + i) & 15] = y - x;
        d6[(p + i) & 15] = x + 1.0f;
        d7[(p + i) & 15] = y * 0.125f;
        out[i] = y;
    }
    pos = (p + n) & 15;
}

int main(void)
{
    for (int i = 0; i < 64; i++)
        vin[i] = (float)((i * 37) % 11) - 5.0f;
    step(40);
    step(24);
    return 7;
}
"#;

// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn more_rings_than_registers_fall_back() {
    assert_eq!(agrees(MANY, 64), 7);
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn uncleared_length_is_rejected() {
    let m = sharc_cc::c_to_sir(SRC, "rc.c", &opts(Opts::default())).unwrap();
    sharc_cc::hooks::inject::set("circ_no_clr", true);
    let r = sharc_cc::compile_mir(&m);
    sharc_cc::hooks::inject::set("circ_no_clr", false);
    let e = r.expect_err("a length register left set must be rejected");
    assert!(e.0.contains("length register"), "{}", e.0);
}

/// A ring of 16 words stepped by the run-time `%0` (an M register) with a tap at `k`
/// (`MODIFY(Ir, k)`): each trip reads the tap and the position, then writes the trip
/// number at the position; returns a hash of the values read.
fn var_step_src(k: i64) -> String {
    format!(
        "global @buf: dm 16
func @f(i32, i32, i32) -> i32 export circbuf {{
bb0(%0: i32, %1: i32, %2: i32):
  %3: i32 = const 0
  %4: ptr.dm = addr @buf
  %5: i32 = const 16
  %6: i32 = const 15
  %7: i32 = and %2, %6
  %8: ptr.dm = ptradd %4, %7
  %9: circ.dm = circ.new %4, %5, %8
  %10: i32 = const 1
  %11: i32 = const 31
  %12: i32 = const {k}
  br bb1(%3, %9, %3)
bb1(%13: i32, %14: circ.dm, %15: i32):
  %16: i1 = cmp.lt %13, %1
  cbr %16, bb2(), bb3()
bb2():
  %17: circ.dm = circ.add %14, %12
  %18: ptr.dm = circ.ptr %17
  %19: i32 = load %18
  %20: ptr.dm = circ.ptr %14
  %21: i32 = load %20
  %22: i32 = mul %15, %11
  %23: i32 = add %22, %19
  %24: i32 = mul %23, %11
  %25: i32 = add %24, %21
  store %20, %13
  %26: circ.dm = circ.add %14, %0
  %27: i32 = add %13, %10
  br bb1(%27, %26, %25)
bb3():
  ret %15
}}
"
    )
}

/// `f(args)` of `m` returns the same and leaves the same `buf` in the interpreter and, compiled
/// to `(lm, funcs)`, in mirsim.
fn var_step_agrees(
    m: &sir::Module,
    (lm, funcs): (&sir::Module, &[sharc_cc::mir::MFunc]),
    args: &[sir::interp::Val],
) {
    use sir::interp::Val;
    let mut it = sir::Interp::new(m);
    it.fuel = 1_000_000;
    let want = match it.call("f", args).unwrap() {
        Some(Val::W(v)) => v,
        v => panic!("{:?}", v),
    };
    let mut s = sharc_cc::mirsim::Sim::new(lm, funcs);
    s.fuel = 1_000_000;
    let (got, _) = s.call("f", args, &[sir::Type::I32; 3]).unwrap();
    assert_eq!(got, want, "{:?}", args);
    let buf = s.read_global("buf", 16).unwrap();
    assert_eq!(buf, it.read_global("buf", 16).unwrap(), "{:?}", args);
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn run_time_step_and_taps() {
    use sir::interp::Val;
    for k in [-15i64, -3, 0, 1, 15] {
        let m = sir::text::parse_module(&var_step_src(k)).unwrap();
        sir::verify_module(&m).unwrap();
        let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
        let f = &funcs[0];
        let ring = f
            .insts
            .iter()
            .any(|i| matches!(i, MI::Mov(None, Reg::Sys(Sys::B(_)), _)));
        assert!(ring, "k {}: no ring in a DAG register:\n{}", k, f.listing());
        for (step, n, p0) in [
            (1i32, 40u32, 0u32),
            (-1, 33, 5),
            (5, 20, 15),
            (-15, 17, 9),
            (0, 3, 2),
        ] {
            let args = [Val::W(step as u32), Val::W(n), Val::W(p0)];
            var_step_agrees(&m, (&lm, &funcs), &args);
        }
    }
}

/// One random ring shape: buffer words (a power of two), the steps of two rings over it
/// (one runs backwards when negative), two read taps, the entry position and the trips;
/// `pm`: the buffer is in PM.
struct Shape {
    len: i64,
    step: [i64; 2],
    taps: [i64; 2],
    start: i64,
    trips: [u32; 3],
    pm: bool,
}

/// A C program with two rings over one buffer (writer at offset 0 stepping by `step[0]`,
/// a reader stepping by `step[1]` with taps), run for three blocks of `trips`.
fn shape_src(s: &Shape) -> String {
    let m = s.len - 1;
    let [s0, s1] = s.step;
    let [k0, k1] = s.taps;
    let space = if s.pm { "__pm " } else { "" };
    let trips = s.trips.map(|t| t.to_string()).join(", ");
    format!(
        "float {space}buf[{len}];
float out[64];
int w = {start}, r = {start2};
static int blk(int o, int n)
{{
    int p = w, q = r;
    float acc = 0.0f;
    for (int i = 0; i < n; i++) {{
        float a = buf[(q + {s1} * i + {k0}) & {m}];
        float b = buf[(q + {s1} * i + {k1}) & {m}];
        buf[(p + {s0} * i) & {m}] = (float)(o + i) - 0.5f * a;
        acc = acc * 0.5f + a - b;
        out[(o + i) & 63] = acc;
    }}
    w = p + {s0} * n;
    r = q + {s1} * n;
    return o + n;
}}
int main(void)
{{
    static const int t[3] = {{{trips}}};
    for (int k = 0; k < {len}; k++)
        buf[k] = (float)(k * 3 - 7);
    int o = 0;
    for (int j = 0; j < 3; j++)
        o = blk(o, t[j]);
    return o;
}}
",
        len = s.len,
        start = s.start,
        start2 = -s.start * 3 + 1,
    )
}

/// A small deterministic generator (xorshift).
fn next(x: &mut u64) -> u64 {
    *x ^= *x << 13;
    *x ^= *x >> 7;
    *x ^= *x << 17;
    *x
}

/// Random ring shapes: the interpreter (unoptimised IR) and mirsim agree on `out`, every
/// shape the backend keeps in DAG registers runs through the checkers of the compiler
/// (racheck, loopcheck), and every fourth one also in the simulator.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070, REQ-TC-215
#[test]
fn random_ring_shapes() {
    let n = std::env::var("SHARC_CC_SEEDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(24u64);
    let mut x = 0x9E37_79B9_7F4A_7C15u64;
    let mut in_dag = 0;
    for case in 0..n {
        let len = 1i64 << (1 + next(&mut x) % 7);
        let pick = |x: &mut u64, r: i64| (next(x) % (2 * r as u64 - 1)) as i64 - (r - 1);
        let s = Shape {
            len,
            step: [pick(&mut x, len.min(4)), pick(&mut x, len.min(4))],
            taps: [pick(&mut x, len), pick(&mut x, len)],
            start: (next(&mut x) % 1000) as i64 - 500,
            trips: [0, 1, 2].map(|_| (next(&mut x) % 23) as u32),
            pm: next(&mut x).is_multiple_of(3),
        };
        let src = shape_src(&s);
        let want = interp_of(&src, 64);
        let m = sharc_cc::c_to_sir(&src, "rc.c", &opts(Opts::default())).unwrap();
        let (lm, funcs) =
            sharc_cc::compile_mir(&m).unwrap_or_else(|e| panic!("case {}: {}\n{}", case, e.0, src));
        in_dag += base_writes(&src, &opts(Opts::default()))
            .iter()
            .filter(|(_, b)| *b > 0)
            .count();
        let mut sim = sharc_cc::mirsim::Sim::new(&lm, &funcs);
        sim.fuel = 10_000_000;
        sim.call("_main", &[], &[]).unwrap();
        let got = sim.read_global("_out", 64).unwrap();
        assert_eq!(got, want, "case {} (mirsim):\n{}", case, src);
        if case % 4 == 0 {
            agrees(&src, 64);
        }
    }
    assert!(in_dag > 0, "no shape kept a ring in a DAG register");
}

/// The loop body of a delay line worked on in place: the word at the position is read, `ops`
/// random operations use it and the input, and one of the last two results is written back
/// before the position steps.
fn in_place_body(x: &mut u64) -> String {
    let mut pick = |n: usize| (next(x) % n as u64) as usize;
    let ops = 2 + pick(6);
    let mut vals = ["v0", "x[k]", "0.5f"].map(String::from).to_vec();
    let mut body = String::from("float v0 = b[at]; ");
    for k in 1..=ops {
        let (a, b) = (pick(vals.len()), pick(vals.len()));
        let op = ["+", "-", "*"][pick(3)];
        body += &format!("float v{k} = {} {op} {}; ", vals[a], vals[b]);
        vals.push(format!("v{k}"));
    }
    let last = vals.len();
    let back = &vals[last - 1 - pick(2)];
    let sum = &vals[pick(last)];
    body + &format!("b[at] = {back}; s += {sum};")
}

/// Loops of the bodies `bodies` over rings of 2 to 5 words with a word on either side, from
/// every position; `out` gets each ring with its neighbours and the sums.
fn in_place_src(bodies: &[String]) -> String {
    let fun = |(n, b): (usize, &String)| {
        format!(
            "__attribute__((noinline)) float f{n}(float *restrict b, const float *restrict x,
    int n, int at, int len)
{{
    float s = 0;
    for (int k = 0; k < n; k++) {{ {b} at++; if (at >= len) at = 0; }}
    return s;
}}
"
        )
    };
    let funs: String = bodies.iter().enumerate().map(fun).collect();
    let run = |n: usize| {
        format!(
            "    for (int len = 2; len < 6; len++)
        for (int at = 0; at < len; at++) {{
            for (int k = 0; k < 8; k++) room[k] = 0.25f * k + 1;
            out[8] += f{n}(room + 1, x, 9, at, len);
            for (int k = 0; k < 8; k++) out[k] = out[k] * 0.5f + room[k];
        }}
"
        )
    };
    let runs: String = (0..bodies.len()).map(run).collect();
    format!(
        "float out[9], room[8], x[9];
{funs}int main(void)
{{
    for (int k = 0; k < 9; k++) x[k] = 0.125f * k - 0.5f;
{runs}    return 3;
}}
"
    )
}

/// Loops that read, work on and write back the words of a ring (the wrapped position of a delay
/// line, in index registers without any flag): the read of the next word stays behind the step
/// to it, so no loop reads or writes a word beside its ring.
// TRLC-LINKS: REQ-TC-053, REQ-TC-539
#[test]
fn rings_worked_on_in_place() {
    let seeds = std::env::var("SHARC_CC_SEEDS").ok();
    let n = seeds.and_then(|s| s.parse().ok()).unwrap_or(6u32);
    let mut x = 0x2545_F491_4F6C_DD1Du64;
    for case in 0..n {
        let bodies: Vec<String> = (0..12).map(|_| in_place_body(&mut x)).collect();
        let src = in_place_src(&bodies);
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            let o = Opts {
                cpu,
                ..Opts::default()
            };
            let (rings, code) =
                sharc_cc::target::with(cpu, || (base_writes(&src, &o), agrees_with(&src, 9, &o)));
            // The copies for known arguments have rings of their own.
            let lost = |n: &usize| !rings.iter().any(|(f, b)| *f == format!("_f{n}") && *b > 0);
            let lost: Vec<usize> = (0..bodies.len()).filter(lost).collect();
            assert!(
                lost.is_empty(),
                "case {case}: no index register in {lost:?} of {rings:?}"
            );
            assert_eq!(code, 3, "case {case}:\n{src}");
        }
    }
}

/// The ring shape Faust generates: the position is a struct field (`dsp->IOTA`) stepped per
/// sample beside stores through an output pointer (versioned and promoted), six delay
/// buffers in the struct, read at fixed taps and written at the position; more rings than
/// one DAG takes (the rest stay masked indices in data registers).
const FAUSTLIKE: &str = r#"
typedef struct {
    int iota;
    float a[64], b[64], c[32], d[32], e[16], f[16];
    float y1;
} dsp_t;
static dsp_t st;
float out[96];
volatile float vin[96];
static void compute(dsp_t *dsp, int count, const float *in, float *o)
{
    for (int i = 0; i < count; i++) {
        float x = in[i];
        dsp->a[dsp->iota & 63] = x + 0.5f * dsp->a[(dsp->iota - 37) & 63];
        dsp->b[dsp->iota & 63] = x - 0.25f * dsp->b[(dsp->iota - 41) & 63];
        dsp->c[dsp->iota & 31] = dsp->a[(dsp->iota - 3) & 63] + dsp->c[(dsp->iota - 19) & 31];
        dsp->d[dsp->iota & 31] = dsp->b[(dsp->iota - 5) & 63] - dsp->d[(dsp->iota - 23) & 31];
        dsp->e[dsp->iota & 15] = dsp->c[(dsp->iota - 1) & 31] + 0.125f * dsp->e[(dsp->iota - 9) & 15];
        dsp->f[dsp->iota & 15] = dsp->d[(dsp->iota - 2) & 31] + 0.75f * dsp->f[(dsp->iota - 7) & 15];
        dsp->y1 = 0.5f * dsp->y1 + dsp->e[(dsp->iota - 4) & 15] + dsp->f[(dsp->iota - 6) & 15];
        o[i] = dsp->y1;
        dsp->iota = dsp->iota + 1;
    }
}
int main(void)
{
    float in[96];
    for (int i = 0; i < 96; i++)
        in[i] = vin[i] = (float)((i * 29) % 13) - 6.0f;
    st.iota = 5;
    compute(&st, 40, in, out);
    compute(&st, 56, in + 40, out + 40);
    return st.iota;
}
"#;

// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn struct_position_rings() {
    let m = sharc_cc::c_to_sir(FAUSTLIKE, "rc.c", &opts(Opts::default())).unwrap();
    let circs = m
        .funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == sir::Opcode::CircNew)
        .count();
    assert!(circs >= 6, "the struct's rings not found:\n{}", m);
    let dag = base_writes(FAUSTLIKE, &opts(Opts::default()));
    assert!(dag.iter().any(|(_, n)| *n >= 1), "{:?}", dag);
    assert_eq!(agrees(FAUSTLIKE, 96), 101);
}

/// Wrapped positions (sir `wrapped_rings`): the firmware's delay-line write (`u32` position
/// masked by a run-time mask from a struct, unmasked access), a compare wrap up to a
/// run-time length, and a decrementing wrap with the access at the new position (fir128);
/// entered at good and at out-of-ring positions (the versioned fallback).
const WRAPPED: &str = r#"
typedef unsigned int uint32_t;
typedef struct { float *buf; uint32_t mask, pos; } delayline;
float mem[64];
float hist[32];
int hpos;
float out[160];
volatile float vin[40];
static delayline dl;

static void dl_write_block(delayline *d, const float *src, uint32_t n)
{
    float *b = d->buf;
    uint32_t i, mask = d->mask, pos = d->pos;
    for (i = 0; i < n; i++) {
        b[pos] = src[i];
        pos = (pos + 1u) & mask;
    }
    d->pos = pos;
}

static float upwrap(float *b, int p, int len, int n)
{
    float acc = 0.0f;
    for (int i = 0; i < n; i++) {
        acc = acc * 0.5f + b[p];
        b[p] = vin[i];
        if (++p >= len)
            p = 0;
    }
    return acc + (float)p;
}

static void down(const float *in, float *o, int n)
{
    for (int i = 0; i < n; i++) {
        hpos = hpos == 0 ? 31 : hpos - 1;
        hist[hpos] = in[i];
        o[i] = hist[hpos] * 0.5f + (float)hpos;
    }
}

int main(void)
{
    float in[40];
    for (int i = 0; i < 40; i++)
        in[i] = vin[i] = (float)((i * 7) % 11) - 5.0f;
    dl.buf = mem;
    dl.mask = 31;
    dl.pos = 29;
    dl_write_block(&dl, in, 40);
    dl.pos = 40;
    dl_write_block(&dl, in, 3);
    dl.mask = 23;
    dl.pos = 2;
    dl_write_block(&dl, in, 5);
    for (int i = 0; i < 64; i++)
        out[i] = mem[i];
    out[64] = upwrap(mem, 3, 17, 40);
    out[65] = upwrap(mem, 20, 17, 3);
    out[66] = (float)dl.pos;
    hpos = 2;
    down(in, out + 80, 40);
    hpos = 77;
    down(in, out + 120, 1);
    return hpos;
}
"#;

// TRLC-LINKS: REQ-TC-052, REQ-TC-053, REQ-TC-215
#[test]
fn wrapped_positions() {
    let m = sharc_cc::c_to_sir(WRAPPED, "rc.c", &opts(Opts::default())).unwrap();
    let circs = m
        .funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == sir::Opcode::CircNew)
        .count();
    assert!(circs >= 3, "the wrapped positions not found:\n{}", m);
    let dag = base_writes(WRAPPED, &opts(Opts::default()));
    assert!(dag.iter().any(|(_, n)| *n >= 1), "{:?}", dag);
    assert_eq!(agrees(WRAPPED, 160), 76);
}

/// bughunt2 csmith s7043, reduced: a loop position masked by a value that is no `x + c`
/// (a one-operand bit-field extract, `a[1] & g.f2`): the wrap matcher must check the
/// opcode before it reads two operands.
const ONE_OPERAND_MASK: &str = r#"
struct { unsigned f2 : 2; } g;
volatile unsigned v[8];
unsigned long long g10;
int f54(unsigned long long, int, unsigned long long *);
void f(void)
{
    int l58;
    int a[2];
    for (;;) {
        f54(l58, 0, &g10);
        for (; f;)
            v[4] ^ (l58 = a[1] & g.f2);
    }
}
"#;

// TRLC-LINKS: REQ-TC-053, REQ-TC-233
#[test]
fn mask_of_a_one_operand_value_compiles() {
    for flags in [&["-O2"][..], &["-O2", "-fcircbuf"]] {
        let mut args: Vec<String> = flags.iter().map(|s| s.to_string()).collect();
        args.extend(["-S".to_string(), "s7043.c".to_string()]);
        let o = sharc_cc::driver::parse_args(&args).unwrap();
        let asm = sharc_cc::driver::to_asm(ONE_OPERAND_MASK, "s7043.c", &o);
        assert!(asm.is_ok(), "{flags:?}: {asm:?}");
    }
}

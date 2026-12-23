// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Loop nests that load state before the inner loop and store it after (`sir::jam`,
//! `jamhoist`): meters, one-poles and filter banks over arrays of state. The run-time alias
//! test of such a nest may have no pair with an inner-loop load; every result of the test must
//! still lead on to a loop. Kernels over the shape of the input, the number of state arrays,
//! their stride, the inner trip count and a repeating outer loop run on state arrays apart,
//! equal, shifted and interleaved. Further kernels take their arrays as pointers, which a sweep
//! of offsets lets meet in every way, by one word at either end too. The reference is the
//! interpreter on the unoptimised IR; the paired loop of arrays apart must also be the one that
//! runs, which the cycles show.

mod simrun;

use sharc_cc::driver::{parse_args, Opts};

/// A meter whose two state arrays sit in one struct with the indices of its inputs.
const METER: &str = r#"
typedef unsigned int u;
struct g { u n, period, count; u ids[24]; float peak[24]; float sq[24]; };
struct g s;
float buf[64][32];
u out[OUT];
u reports;
__attribute__((noinline)) void report(void) { reports++; }
static float fabs1(float x) { return x < 0.0f ? -x : x; }
static float max1(float a, float b) { return a < b ? b : a; }
static void measure(u i)
{
    const float *b = buf[s.ids[i]];
    float pk = s.peak[i], sq = s.sq[i];
    u k;
    for (k = 0; k < 32; k++) {
        pk = max1(pk, fabs1(b[k]));
        sq += b[k] * b[k];
    }
    s.peak[i] = pk;
    s.sq[i] = sq;
}
__attribute__((noinline)) void meters(void)
{
    u i;
    if (s.n == 0u || s.period == 0u)
        return;
    for (i = 0; i < s.n; i++)
        measure(i);
    if (++s.count >= s.period)
        report();
}
int main(void)
{
    u i, k, n;
    for (i = 0; i < 64; i++)
        for (k = 0; k < 32; k++)
            buf[i][k] = (float)((int)((i * 37u + k * 11u) % 41u) - 20) * 0.125f;
    for (i = 0; i < 24; i++)
        s.ids[i] = (i * 5u) & 63u;
    s.period = 3;
    for (n = 0; n <= 24; n++) {
        s.n = n;
        meters();
    }
    for (i = 0; i < 24; i++) {
        out[i] = *(u *)&s.peak[i];
        out[24 + i] = *(u *)&s.sq[i];
    }
    out[48] = s.count;
    out[49] = reports;
    return 7;
}
"#;

/// Words of the result array `out` of every program.
const OUT: u32 = 128;

/// The inner loop's input of outer iteration `i` (`W`: words of one input): the same words
/// every time, one word on, a row on, a row by index, and words of the state's own array.
const SHAPES: [&str; 5] = [
    "input",
    "input + i",
    "input + i * W",
    "input + ids[i] * W",
    "mem + 70",
];

/// First words of the state arrays in `mem`: apart, equal, one word on, interleaved.
const LAYOUTS: [[u32; 3]; 4] = [[0, 32, 64], [8, 8, 8], [8, 9, 10], [0, 7, 3]];

/// The data of the kernels, their driver and a hash of the state arrays per call.
const DRIVER: &str = r#"
typedef unsigned int u;
#define W 9u
float mem[128], input[128];
u ids[8] = { 3, 0, 5, 5, 1, 7, 2, 6 };
u out[OUT], nout;
static float max1(float a, float b) { return a < b ? b : a; }
__attribute__((noinline)) static void fill(void)
{
    u i, v = 5u;
    for (i = 0; i < 128; i++) {
        v = v * 1664525u + 1013904223u;
        mem[i] = (float)((int)(v >> 20) - 2048) * (1.0f / 2048.0f);
        input[i] = (float)((int)((v >> 8) & 4095u) - 2048) * (1.0f / 2048.0f);
    }
}
__attribute__((noinline)) static void note(void)
{
    u i, h = 2166136261u;
    for (i = 0; i < 128; i++)
        h = (h ^ *(u *)&mem[i]) * 16777619u;
    out[nout % OUT] = out[nout % OUT] * 31u + h;
    nout++;
}
__attribute__((noinline)) static void drive(void (*f)(u n, u m))
{
    u n;
    for (n = 0; n < 8; n += 1u + (n > 2u) * 3u) {
        fill();
        f(n, 9);
        note();
    }
}
"#;

/// How a kernel is written: the stride of its state arrays, the trip count of its inner loop,
/// whether the outer iteration is a function of its own, and whether the nest runs twice.
struct Form {
    stride: u32,
    trips: &'static str,
    helper: bool,
    repeat: bool,
}

// TRLC-LINKS: REQ-TC-1601
const fn form(stride: u32, trips: &'static str, (helper, repeat): (bool, bool)) -> Form {
    Form {
        stride,
        trips,
        helper,
        repeat,
    }
}

const FORMS: [Form; 4] = [
    form(1, "9u", (true, false)),
    form(1, "m", (true, false)),
    form(2, "9u", (false, false)),
    form(1, "9u", (false, true)),
];

/// The kernel `name` with one state array per entry of `at` (its first word in `mem`).
fn kernel(name: &str, input: &str, (at, form): (&[u32], &Form)) -> String {
    let update = [
        "s0 = max1(s0, p[k]);",
        "s1 += p[k] * p[k];",
        "s2 = 0.5f * s2 + p[k];",
    ];
    let word = |j: usize| format!("mem[{}u + i * {}u]", at[j], form.stride);
    let each = |f: &dyn Fn(usize) -> String| (0..at.len()).map(f).collect::<String>();
    let load = each(&|j| format!("float s{j} = {};\n", word(j)));
    let body = each(&|j| update[j].to_string());
    let store = each(&|j| format!("{} = s{j};\n", word(j)));
    let trips = form.trips;
    let step = format!(
        "{{\nconst float *p = {input};\nu k;\n{load}for (k = 0; k < {trips}; k++) {{ {body} }}\n{store}}}\n"
    );
    let (helper, step) = if form.helper {
        let call = format!("step_{name}(i, m);\n");
        (format!("static void step_{name}(u i, u m)\n{step}"), call)
    } else {
        (String::new(), step)
    };
    let runs = if form.repeat { 2 } else { 1 };
    format!(
        "{helper}__attribute__((noinline)) void {name}(u n, u m)\n{{\nu i, r;\n\
         for (r = 0; r < {runs}; r++)\nfor (i = 0; i < n; i++)\n{step}}}\n"
    )
}

/// The program that runs the kernels with input `input` and `arrays` state arrays.
fn program(input: &str, arrays: usize) -> String {
    let mut src = DRIVER.to_string();
    let mut calls = String::new();
    for (l, at) in LAYOUTS.iter().enumerate() {
        for (k, form) in FORMS.iter().enumerate() {
            let name = format!("k{l}_{k}");
            src += &kernel(&name, input, (&at[..arrays], form));
            calls += &format!("drive({name});\n");
        }
    }
    src + "int main(void)\n{\n" + &calls + "return 7;\n}\n"
}

/// Kernels, called with arguments the compiler does not know, whose store `a` and load `b` are
/// pointers: a load before the inner loop, the same with stores and loads that move otherwise
/// (by two words, not at all, downwards), and loads of the inner loop forwards and backwards.
const SWEPT: &str = r#"
__attribute__((noinline)) void track(float *a, const float *b, u n, u m)
{
    u i, k;
    for (i = 0; i < n; i++) {
        float s = b[i];
        for (k = 0; k < m; k++)
            s = 0.5f * s + input[k];
        a[i] = s;
    }
}
__attribute__((noinline)) void faster(float *a, const float *b, u n, u m)
{
    u i, k;
    for (i = 0; i < n; i++) {
        float s = b[2 * i];
        for (k = 0; k < m; k++)
            s = 0.5f * s + input[k];
        a[i] = s;
    }
}
__attribute__((noinline)) void fixed(float *a, const float *b, u n, u m)
{
    u i, k;
    for (i = 0; i < n; i++) {
        float s = b[1];
        for (k = 0; k < m; k++)
            s = 0.5f * s + input[k];
        a[i] = s;
    }
}
__attribute__((noinline)) void falling(float *a, const float *b, u n, u m)
{
    u i, k;
    for (i = 0; i < n; i++) {
        float s = b[n - i];
        for (k = 0; k < m; k++)
            s = 0.5f * s + input[k];
        a[i] = s;
    }
}
__attribute__((noinline)) void sinking(float *a, const float *b, u n, u m)
{
    u i, k;
    for (i = 0; i < n; i++) {
        float s = b[i];
        for (k = 0; k < m; k++)
            s = 0.5f * s + input[k];
        a[n - i] = s;
    }
}
__attribute__((noinline)) void wide(float *a, const float *b, u n, u m)
{
    u i, k;
    for (i = 0; i < n; i++) {
        float s = b[i];
        for (k = 0; k < m; k++)
            s = 0.5f * s + input[k];
        a[2 * i] = s;
    }
}
__attribute__((noinline)) void slide(float *a, const float *b, u n, u m)
{
    u i, k;
    for (i = 0; i < n; i++) {
        float s = 0.0f;
        for (k = 0; k < m; k++)
            s += input[k] * b[i + k];
        a[i] = s;
    }
}
__attribute__((noinline)) void back(float *a, const float *b, u n, u m)
{
    u i, k;
    for (i = 0; i < n; i++) {
        float s = 0.0f;
        for (k = 0; k < m; k++)
            s += input[k] * b[(int)(i + 8u) - (int)k];
        a[i] = s;
    }
}
"#;

/// Kernels like `slide` whose inner loops are not of the form `k < bound` with step one, which
/// the run-time test can count: they must stay single, or every loaded word must be compared.
const UNCOUNTED: [(&str, &str); 4] = [
    ("skip", "for (k = 0; k < m; k += 2)"),
    ("until", "for (k = 0; k != m; k++)"),
    ("upto", "for (k = 0; k <= m; k++)"),
    ("closing", "for (k = 0, e = 2 * m; k < e; k++, e--)"),
];

// TRLC-LINKS: REQ-TC-241
fn uncounted((name, head): (&str, &str)) -> String {
    format!(
        "__attribute__((noinline)) void {name}(float *a, const float *b, u n, u m)\n{{\nu i, k, e;\n\
         for (i = 0; i < n; i++) {{\nfloat s = 0.0f;\n{head}\ns += input[k] * b[i + k];\na[i] = s;\n}}\n}}\n"
    )
}

const SWEPT_NAMES: [&str; 8] = [
    "track", "faster", "fixed", "falling", "sinking", "wide", "slide", "back",
];

/// Where the outer loops of [`started`] begin: the type of the counters and the first value, `from` a
/// variable from 0 to 4. The bound may lie below.
const STARTS: [(&str, &str); 11] = [
    ("u", "1"),
    ("u", "2"),
    ("u", "3"),
    ("u", "5"),
    ("u", "from"),
    ("int", "1"),
    ("int", "2"),
    ("int", "3"),
    ("int", "5"),
    ("int", "from"),
    ("int", "-3"),
];

/// Kernels `s0`, `s1`, ... like `slide`, one for each of [`STARTS`], that store to `out` and load from `input`.
fn started((out, input): (&str, &str)) -> String {
    let kernel = |(j, (ty, start)): (usize, &(&str, &str))| {
        format!(
            "__attribute__((noinline)) void s{j}(float *a, const float *b, u n, u m)\n{{\n{ty} i, k;\n\
             for (i = {start}; i < ({ty})n; i++) {{\nfloat s = 0.0f;\n\
             for (k = 0; k < ({ty})m; k++)\ns += input[k] * {input}[i + k];\n{out}[i] = s;\n}}\n}}\n"
        )
    };
    STARTS.iter().enumerate().map(kernel).collect()
}

/// Trip counts of the outer and the inner loop: none, fewer than a paired or fourfold pass, odd. From
/// a first value of 5 only the bound 7 gives a paired pass with no iteration left over.
/// `from` is a variable first value of an outer counter.
const COUNTS: &str = "u from, ns[7] = { 0, 1, 2, 3, 5, 7, 8 }, ms[5] = { 0, 1, 2, 3, 9 };\n";

/// The arguments of a kernel, unknown to the compiler: the words of `mem` it stores from and loads
/// from (after four that a counter below zero reaches), and the trip counts of its two loops.
const CALL: &str = r#"
volatile u at[4] = { 0, 12, 8, 9 };
#define CALL(f) f(mem + 4 + at[0], mem + 4 + at[1], at[2], at[3])
"#;

/// The program that runs the kernels `names` of `kernels`, each with its store from 12 words
/// before its load to 48 words after it, for every pair of trip counts of [`COUNTS`].
fn sweep(names: &[&str], kernels: &str) -> String {
    let calls: String = names
        .iter()
        .map(|name| format!("fill(); CALL({name}); note();\n"))
        .collect();
    format!(
        "{DRIVER}{CALL}{COUNTS}{kernels}int main(void)\n{{\nu c, d;\n\
         for (c = 0; c < 35; c++) {{\nat[2] = ns[c % 7];\nat[3] = ms[c % 5];\nfrom = c / 7;\n\
         for (d = 0; d <= 60; d++) {{\nat[0] = d;\n{calls}}}\n}}\nreturn 7;\n}}\n"
    )
}

fn with_out(src: &str) -> String {
    format!("#define OUT {OUT}\n{src}")
}

fn run_interp(m: &sir::Module) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 200_000_000;
    it.call("_main", &[]).unwrap();
    it.read_global("_out", OUT).unwrap()
}

fn opts(flags: &[&str]) -> Opts {
    let args: Vec<String> = ["-S", "x.c"]
        .iter()
        .chain(flags)
        .map(|s| s.to_string())
        .collect();
    parse_args(&args).unwrap()
}

/// The default options for both processors.
const BOTH: [&[&str]; 2] = [&[], &["-mcpu=adsp-2156x"]];

/// The options that change how a nest is transformed (`-O0` and `-O1` mean `-O2`).
const OTHER: [&[&str]; 5] = [
    &["-Os"],
    &["-fno-inline-functions"],
    &["-fno-version-loops"],
    &["-fno-unroll-loops"],
    &["-fno-simd"],
];

/// `src` compiled with each option set of `options` gives, in the simulator, the results of the
/// interpreter on its unoptimised IR.
fn check(name: &str, src: &str, options: &[&[&str]]) {
    let src = with_out(src);
    let tu = cfront::parse(&src, "js.c", &cfront::Options::default()).unwrap();
    let want = run_interp(&cfront::lower::lower_opts(&tu, false, false).unwrap());
    for flags in options {
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("js.c", &src)], &opts(flags))
            .unwrap_or_else(|e| panic!("{name} {flags:?}: {e}"));
        assert_eq!(code, 7, "{name} {flags:?}");
        let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
        let got: Vec<u32> = (0..OUT).map(|k| s.read_dm32(base + k).unwrap()).collect();
        assert_eq!(got, want, "{name} {flags:?}");
    }
}

// TRLC-LINKS: REQ-TC-1601
#[test]
fn meter_of_two_state_arrays() {
    check("meter", METER, &BOTH);
    check("meter", METER, &OTHER);
}

// TRLC-LINKS: REQ-TC-1601
#[test]
fn one_state_array() {
    for input in SHAPES {
        check(input, &program(input, 1), &BOTH);
    }
}

// TRLC-LINKS: REQ-TC-1601
#[test]
fn two_state_arrays() {
    for input in SHAPES {
        check(input, &program(input, 2), &BOTH);
    }
}

// TRLC-LINKS: REQ-TC-1601
#[test]
fn two_state_arrays_with_other_options() {
    for input in ["input", "mem + 70"] {
        check(input, &program(input, 2), &OTHER);
    }
}

// TRLC-LINKS: REQ-TC-1601
#[test]
fn three_state_arrays() {
    for input in SHAPES {
        check(input, &program(input, 3), &BOTH);
    }
}

// TRLC-LINKS: REQ-TC-1601
#[test]
fn pointers_that_meet_at_every_offset() {
    for name in SWEPT_NAMES {
        check(name, &sweep(&[name], SWEPT), &BOTH);
    }
}

// TRLC-LINKS: REQ-TC-241
#[test]
fn pointers_that_meet_an_inner_loop_without_a_plain_count() {
    for k in UNCOUNTED {
        check(k.0, &sweep(&[k.0], &uncounted(k)), &BOTH);
    }
}

// TRLC-LINKS: REQ-TC-562, REQ-TC-602
/// The loop over the paired passes is followed by the original one, which goes on where the pairs
/// end: after a run-time test of two pointers, and with a store and a load in different objects.
#[test]
fn outer_loops_that_start_above_or_below_zero() {
    let names: Vec<String> = (0..STARTS.len()).map(|j| format!("s{j}")).collect();
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    for places in [("a", "b"), ("(mem + 4)", "(input + 4)")] {
        check(places.0, &sweep(&names, &started(places)), &BOTH);
    }
}

/// Cycles of 32 calls of the kernel `name` of [`SWEPT`] with its store at word `store` of `mem`
/// and its load at word 0; `calls` is 0 for the program around them.
fn cycles(name: &str, (store, calls): (u32, u32)) -> u64 {
    let src = with_out(&format!(
        "{DRIVER}{CALL}{SWEPT}int main(void)\n{{\nu c;\nfill();\n\
         at[0] = {store}u;\nat[1] = 0;\nfor (c = 0; c < {calls}u; c++) CALL({name});\nreturn 7;\n}}\n"
    ));
    let (code, cycles, ..) = simrun::run_c_program_opts(&[("js.c", &src)], &opts(BOTH[0])).unwrap();
    assert_eq!(code, 7, "{name}");
    cycles
}

// TRLC-LINKS: REQ-TC-1601
#[test]
fn arrays_apart_run_the_paired_loop() {
    for name in SWEPT_NAMES {
        let around = cycles(name, (1, 0));
        let (apart, meeting) = (
            cycles(name, (64, 32)) - around,
            cycles(name, (1, 32)) - around,
        );
        assert!(
            10 * apart < 9 * meeting,
            "{name}: {apart} cycles apart, {meeting} meeting"
        );
    }
}

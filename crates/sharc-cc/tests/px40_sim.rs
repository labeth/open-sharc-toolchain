// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! 40-bit floats through PX where the schedulers reorder their moves (docs/perf.md, "40-bit
//! memory"): loops whose moves of PX take turns in a pipeline of several stages, straight-line
//! code scheduled as one pass, copies that leave the value in PX, values stored and loaded
//! again, moves through the halves (stack arguments, values live across a call) and accesses
//! that overlap in memory. Every case runs on the `sharc` simulator for both processors and
//! leaves the words the SIR interpreter leaves (`sir::arith`, `FMode::EXT`).

mod simrun;

use sharc_cc::driver::{self, FloatFormat, Opts};
use sharc_isa::target::Cpu;
use sir::Space;

/// The cases: `which` selects one, `n` is its count.
const PROG: &str = r#"
#define N 24
typedef double D;
struct bq { D b0, b1, b2, a1, a2, z1, z2; };
struct mix { int tag; D v; float g; D w; };
/* set by the test before the run: not zero here, so that they are data the start-up code
   does not clear */
volatile int which = 99, n = 7;
D a[N + 4], b[N + 4], c[N + 4], d[N + 4];
struct bq sec[N];
struct mix mx[N];
D res[8];

/* a pipeline of two stages: the store's moves of PX wait for the sum */
__attribute__((noinline)) static void axpy(D *restrict y, const D *restrict x, const D *restrict z, D k, int m)
{
    for (int i = 0; i < m; i++)
        y[i] = x[i] * k + z[i];
}
/* the value stays in PX */
__attribute__((noinline)) static void copy(D *restrict y, const D *restrict x, int m)
{
    for (int i = 0; i < m; i++)
        y[i] = x[i];
}
/* no restrict: the store of one pass is the load of the next when y == x + 1 */
__attribute__((noinline)) static void smear(D *y, const D *x, int m)
{
    for (int i = 0; i < m; i++)
        y[i] = x[i];
}
/* in place, reading the element after the one written */
__attribute__((noinline)) static void inplace(D *x, D k, int m)
{
    for (int i = 0; i < m; i++)
        x[i] = x[i] * k + x[i + 1];
}
/* nine memory operands a section through one pointer */
__attribute__((noinline)) static D cascade(struct bq *restrict q, D x, int m)
{
    for (int i = 0; i < m; i++) {
        D y = q[i].b0 * x + q[i].z1;
        q[i].z1 = q[i].b1 * x - q[i].a1 * y + q[i].z2;
        q[i].z2 = q[i].b2 * x - q[i].a2 * y;
        x = y;
    }
    return x;
}
/* the same as straight-line code */
__attribute__((noinline)) static D section(struct bq *q, D x)
{
    D y = q->b0 * x + q->z1;
    q->z1 = q->b1 * x - q->a1 * y + q->z2;
    q->z2 = q->b2 * x - q->a2 * y;
    return y;
}
/* a delay line shifted by hand: each store's word is the next load's */
__attribute__((noinline)) static D shift(D *t, D x)
{
    D out = t[3];
    t[3] = t[2];
    t[2] = t[1];
    t[1] = t[0];
    t[0] = x;
    return out + t[2];
}
/* 40-bit and 32-bit members through one pointer */
__attribute__((noinline)) static D members(struct mix *restrict p, int m)
{
    D s = 0;
    for (int i = 0; i < m; i++) {
        p[i].w = p[i].v * p[i].g + s;
        s += p[i].w;
        p[i].tag += i;
    }
    return s;
}
/* p and q may name one object: the value read back is the one stored last */
__attribute__((noinline)) static D stored_twice(D *p, D *q, D v)
{
    *p = v;
    *q = v + (D)1.0f;
    return *p + *q;
}
/* arguments on the stack: through the halves of PX */
__attribute__((noinline)) static D many(D p0, D p1, D p2, D p3, D p4, D p5, D *out)
{
    out[0] = p5 - p0;
    out[1] = p4 * p1;
    return p2 + p3 * p5;
}
__attribute__((noinline)) static D half(D x)
{
    return x * (D)0.5f;
}
/* values live across a call: kept in the frame and loaded again */
__attribute__((noinline)) static D across(const D *restrict x, D *restrict y, int m)
{
    D s = 0;
    for (int i = 0; i < m; i++) {
        D v = x[i];
        y[i] = v;
        s += half(v) * v;
    }
    return s;
}
int main(void)
{
    int m = n;
    for (int i = 0; i < N + 4; i++) {
        a[i] = (D)(i + 1) * (D)0.0078125f + (D)(i & 3) * (D)0x1p-30f;
        b[i] = (D)(N - i) * (D)0.015625f - (D)0x1p-29f;
        c[i] = (D)(i - 7) * (D)0x1p-33f;
        d[i] = (D)0;
    }
    for (int i = 0; i < N; i++) {
        sec[i].b0 = (D)0.25f + a[i] * (D)0x1p-8f;
        sec[i].b1 = (D)0.5f;
        sec[i].b2 = (D)0.25f;
        sec[i].a1 = (D)-0.375f - a[i] * (D)0x1p-9f;
        sec[i].a2 = (D)0.125f;
        sec[i].z1 = b[i] * (D)0x1p-4f;
        sec[i].z2 = (D)0;
        mx[i].tag = 3 * i;
        mx[i].v = b[i];
        mx[i].g = (float)(i - 9) * 0.03125f;
        mx[i].w = (D)0;
    }
    switch (which) {
    case 0: axpy(d, a, b, c[2] + (D)1.5f, m); break;
    case 1: copy(d, a, m); break;
    case 2: smear(a + 1, a, m); copy(d, a, N); break;
    case 3: inplace(a, b[3], m); copy(d, a, N); break;
    case 4: res[0] = cascade(sec, a[3], m); copy(d, &sec[0].b0, 21); break;
    case 5:
        for (int i = 0; i < m; i++)
            res[i & 7] = section(&sec[i], a[i]);
        copy(d, &sec[0].b0, 21);
        break;
    case 6:
        for (int i = 0; i < m; i++)
            res[i & 7] = shift(a + (i & 3), b[i]);
        copy(d, a, N);
        break;
    case 7: res[0] = members(mx, m); copy(d, &mx[1].w, 1); copy(d + 1, &mx[N - 1].w, 1); break;
    case 8:
        res[0] = stored_twice(a, a + 1, b[m]);
        res[1] = stored_twice(a + 2, a + 2, b[m + 1]);
        copy(d, a, 4);
        break;
    case 9: res[0] = many(a[0], a[1], a[2], b[m], b[1], b[2], d); break;
    case 10: res[0] = across(a, d, m); break;
    }
    return 0;
}
"#;

/// The cases of [`PROG`] and the counts each runs with.
const CASES: [(&str, &[u32]); 11] = [
    ("a x + y", &[0, 1, 2, 3, 4, 7, 24]),
    ("copy", &[0, 1, 2, 5, 24]),
    ("overlapping copy", &[0, 1, 2, 3, 9]),
    ("in place", &[0, 1, 2, 3, 4, 11]),
    ("biquad cascade", &[0, 1, 2, 3, 24]),
    ("biquad section", &[1, 5]),
    ("delay line", &[1, 6]),
    ("structure members", &[0, 1, 2, 3, 24]),
    ("two stores", &[0, 3]),
    ("stack arguments", &[0, 5]),
    ("live across a call", &[0, 1, 4]),
];

fn opts(cpu: Cpu) -> Opts {
    Opts {
        cpu,
        double: FloatFormat::F40,
        ..Default::default()
    }
}

/// The globals compared, with their lengths in words.
const OUT: [(&str, u32); 2] = [("_res", 16), ("_d", 56)];

/// Runs case `which` with count `n` on the simulator: the words of [`OUT`].
fn simulate(exe: &sharc_obj::Object, which: u32, n: u32) -> Vec<u32> {
    let sym = |s: &str| exe.symbols.iter().find(|x| x.name == s).unwrap().value;
    let mut sim = simrun::load(exe).unwrap();
    sim.write_dm32(sym("_which"), &[which]).unwrap();
    sim.write_dm32(sym("_n"), &[n]).unwrap();
    sim.core.pc = sym("_start");
    let mut steps = 0;
    while !sim.core.idle {
        steps += 1;
        assert!(steps < 20_000_000, "case {which}: timeout");
        sim.step(&mut sharc::NullBus).unwrap();
    }
    let mut out = Vec::new();
    for (g, len) in OUT {
        let a = sym(g);
        out.extend((0..len).map(|k| simrun::read_dm32(&mut sim, a + k).unwrap()));
    }
    out
}

/// The interpreter's words of [`OUT`] for case `which` with count `n`.
fn reference(m: &sir::Module, which: u32, n: u32) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    sharc_cc::legalize::host_helpers(&mut it);
    for (g, v) in [("_which", which), ("_n", n)] {
        let a = it.addr_of(g).unwrap();
        it.mem(Space::Dm).write(a, v);
    }
    it.call("_main", &[]).unwrap();
    let mut out = Vec::new();
    for (g, len) in OUT {
        out.extend(it.read_global(g, len).unwrap());
    }
    out
}

/// The module `m` with the alignment flags of its loads and stores dropped: every 40-bit
/// access then moves through the halves of PX (a pass may drop the flag, sir::ir::Flags).
fn unaligned(m: &sir::Module) -> sir::Module {
    let mut m = m.clone();
    let insts = m.funcs.iter_mut().flat_map(|f| f.blocks.iter_mut());
    for i in insts.flat_map(|b| b.insts.iter_mut()) {
        if matches!(i.op, sir::Opcode::Load | sir::Opcode::Store) {
            i.flags.al = false;
        }
    }
    m
}

/// Every case with every count for `cpu` against the interpreter; `halves`: every 40-bit
/// access through the halves of PX ([`unaligned`]), else long-word moves where the address
/// is known to be even.
fn check(cpu: Cpu, halves: bool) {
    let o = opts(cpu);
    let m = driver::to_sir(PROG, "px.c", &o).unwrap();
    let asm = if halves {
        sharc_cc::compile_opts(&unaligned(&m), &o).unwrap()
    } else {
        driver::to_asm(PROG, "px.c", &o).unwrap()
    };
    let obj = driver::assemble(&asm, "px.c", &o).unwrap();
    let exe = driver::link(vec![("px.c".into(), obj)], &o).unwrap().exe;
    for (which, (name, counts)) in CASES.iter().enumerate() {
        for &n in *counts {
            let got = simulate(&exe, which as u32, n);
            let want = reference(&m, which as u32, n);
            assert_eq!(
                got, want,
                "{name} with count {n} on {cpu:?} (halves: {halves})"
            );
            // The cases do something: not every word is the zero of the start-up code.
            assert!(
                n == 0 || got.iter().any(|w| *w != 0),
                "{name}: nothing written"
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-1561, REQ-TC-1562, REQ-TC-1563, REQ-TC-1564
#[test]
fn long_word_moves_keep_results_2146x() {
    check(Cpu::Adsp2146x, false);
}

// TRLC-LINKS: REQ-TC-1561, REQ-TC-1562, REQ-TC-1563, REQ-TC-1564
#[test]
fn long_word_moves_keep_results_2156x() {
    check(Cpu::Adsp2156x, false);
}

// TRLC-LINKS: REQ-TC-1561, REQ-TC-1562, REQ-TC-1563, REQ-TC-1564
#[test]
fn half_moves_keep_results_2146x() {
    check(Cpu::Adsp2146x, true);
}

// TRLC-LINKS: REQ-TC-1561, REQ-TC-1562, REQ-TC-1563, REQ-TC-1564
#[test]
fn half_moves_keep_results_2156x() {
    check(Cpu::Adsp2156x, true);
}

/// Volatile 40-bit objects: a store read back, a store made twice, reads of two objects in
/// turn between computations.
const VOLATILE: &str = r#"
volatile double v, w;
double back(double a) { v = a; return v; }
void twice(double a) { v = a; v = a; }
double turns(double a, double b) { double x = v * a, y = w * b, z = v; w = x + y; return z - x; }
"#;

/// The symbols of the memory accesses through PX of function `f` in assembly text `asm`, in
/// their order, a load as `=v` and a store as `v=`.
fn accesses(asm: &str, f: &str) -> Vec<String> {
    let from = asm.find(&format!("\n_{f}:")).unwrap();
    let body = &asm[from..from + asm[from..].find(".size").unwrap()];
    let object = |l: &str| {
        ["_v", "_w"]
            .into_iter()
            .find(|s| l.contains(&format!("({s}")))
    };
    let access = |l: &str| {
        let name = object(l)?.trim_start_matches('_');
        let load = l.trim_start().starts_with("PX");
        Some(if load {
            format!("={name}")
        } else {
            format!("{name}=")
        })
    };
    body.lines().filter_map(access).collect()
}

// TRLC-LINKS: REQ-TC-1563, REQ-TC-1564
/// Every access to a volatile 40-bit object is made, and in the order of the source.
#[test]
fn volatile_accesses_stay() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let asm = driver::to_asm(VOLATILE, "vol.c", &opts(cpu)).unwrap();
        assert_eq!(accesses(&asm, "back"), ["v=", "=v"], "{cpu:?}");
        assert_eq!(accesses(&asm, "twice"), ["v=", "v="], "{cpu:?}");
        assert_eq!(accesses(&asm, "turns"), ["=v", "=w", "=v", "w="], "{cpu:?}");
    }
}

// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! 40-bit floating-point values in memory (docs/abi.md, "40-bit values in memory"): one C
//! program that keeps `double` values in arrays, structures, unions, automatic objects,
//! static initialisers, stack and variadic arguments, and passes pointers to them between
//! functions, runs on the `sharc` simulator for both processors and leaves the words the SIR
//! interpreter leaves, whose 40-bit arithmetic and memory image are `sir::arith`
//! (`FMode::EXT`, `f40_words`). The same source is built with `-fdouble=40` (`double`) and in
//! the default model with `__f40`.

mod simrun;

use sharc_cc::driver::{self, FloatFormat, Opts};
use sharc_isa::target::Cpu;
use sir::arith;

/// The program: every way a 40-bit value reaches memory or leaves it. `D` is the 40-bit type.
const PROG: &str = r#"
#include <stdarg.h>
void *memcpy(void *restrict, const void *restrict, unsigned);
void *memmove(void *, const void *, unsigned);
#ifdef USE_F40
typedef __f40 D;
#define K(x) x##w
#else
typedef double D;
#define K(x) x
#endif
struct rec { int tag; D a; char c; D b[3]; };
union both { D d; unsigned w[2]; };
volatile D in[8] = { K(0x1.99999998p-4), K(0x1.55555556p-2), K(0x1.4p+1), K(-0x1.dp+2),
                     K(0x1.2a05f2p+33), K(0x1.81ccp+13), K(0x1.00000002p+0), K(-0x1.fffffffep+126) };
static const D tab[4] = { K(0x1.00000002p+0), K(-0x1.fffffffep+126), K(0x1p-126), K(0x1.23456788p+3) };
struct rec gs = { 7, K(0x1.99999998p-4), 'x', { K(1.5), K(-2.25), K(0x1.55555556p-2) } };
union both gu = { K(0x1.23456786p+3) };
D out[64];
unsigned wout[24];
int iout[8];
struct rec sout[2];

__attribute__((noinline)) static D sumv(int n, ...)
{
    va_list ap;
    D s = 0;
    va_start(ap, n);
    for (int i = 0; i < n; i++) {
        if (i & 1)
            s -= va_arg(ap, D);
        else
            s += va_arg(ap, D) * (D)va_arg(ap, int);
    }
    va_end(ap);
    return s;
}
__attribute__((noinline)) static void scale(D *restrict d, const volatile D *restrict s, D k, int n)
{
    for (int i = 0; i < n; i++)
        d[i] = s[i] * k;
}
__attribute__((noinline)) static D dot(const D *a, const D *b, int n)
{
    D s = 0;
    for (int i = 0; i < n; i++)
        s += a[i] * b[i];
    return s;
}
__attribute__((noinline)) static void copy(D *restrict d, const D *restrict s, int n)
{
    for (int i = 0; i < n; i++)
        d[i] = s[i];
}
__attribute__((noinline)) static void swap(D *a, D *b)
{
    D t = *a;
    *a = *b;
    *b = t;
}
/* more 40-bit arguments than argument registers: e and f arrive in stack words */
__attribute__((noinline)) static D many(int a, D b, int c, D d, D e, D f)
{
    return (b - d) * e + f * (D)(a + c);
}
__attribute__((noinline)) static struct rec make(D x, const struct rec *r)
{
    struct rec t = *r;
    t.a = x * r->b[2];
    t.b[1] = t.a - r->a;
    t.tag = r->tag + 1;
    return t;
}
/* a value live across calls is kept in the frame; a local array and scalar by address */
__attribute__((noinline)) static D frame(D x, int depth)
{
    D loc[3];
    D one = x * in[2];
    loc[0] = x;
    loc[1] = one;
    loc[2] = depth ? frame(one, depth - 1) : in[5];
    swap(&loc[0], &one);
    return dot(loc, loc, 3) + one;
}
static void wcopy(unsigned *d, const unsigned *s, unsigned n)
{
    while (n--)
        *d++ = *s++;
}
int main(void)
{
    D loc[8];
    union both u;
    struct rec ls;
    scale(loc, in, in[1], 8);
    for (int i = 0; i < 8; i++)
        out[i] = loc[i];
    out[8] = dot(loc, tab, 4);
    out[9] = sumv(5, in[0], 3, in[1], in[2], -2, in[3], tab[3], 1);
    out[10] = many(3, in[0], 4, in[1], in[2], in[3]);
    out[11] = frame(in[0], 3);
    copy(&out[12], tab, 4);
    swap(&out[12], &out[15]);
    ls = make(in[4], &gs);
    sout[0] = ls;
    sout[1] = gs;
    sout[1].b[0] = ls.b[1] + gs.b[1];
    out[16] = ls.a;
    out[17] = sout[1].b[0];
    /* the words of a value, through a union, memcpy and a word copy */
    u.d = in[6];
    wout[0] = u.w[0];
    wout[1] = u.w[1];
    u.w[0] = gu.w[0] | 0x03000000u;
    u.w[1] = gu.w[1];
    out[18] = u.d;
    memcpy(&wout[2], &tab[3], sizeof(D));
    memcpy(&out[19], &wout[2], sizeof(D));
    wcopy(&wout[4], (const unsigned *)&gs.a, 2);
    memmove(&out[20], &out[12], 4 * sizeof(D));
    /* a pointer that walks a structure's members */
    {
        D *p = gs.b;
        D acc = gs.a;
        for (int i = 0; i < 3; i++)
            acc = acc * *p++ + tab[i];
        out[24] = acc;
    }
    iout[0] = sizeof(D);
    iout[1] = sizeof(struct rec);
    iout[2] = (int)((unsigned *)&gs.a - (unsigned *)&gs);
    iout[3] = (int)((unsigned *)&gs.b[1] - (unsigned *)&gs);
    iout[4] = out[12] == tab[3];
    iout[5] = sizeof(union both);
    return 0;
}
"#;

/// The objects compared, with their sizes in words when a `D` has two.
const GLOBALS: &[(&str, u32)] = &[
    ("out", 128),
    ("wout", 24),
    ("iout", 8),
    ("gs", 12),
    ("sout", 24),
];

/// The build of [`PROG`] whose 40-bit type is `double` (`-fdouble=40`) or `__f40`.
fn opts(cpu: Cpu, as_double: bool) -> Opts {
    Opts {
        cpu,
        double: if as_double {
            FloatFormat::F40
        } else {
            FloatFormat::default()
        },
        defines: if as_double {
            vec![]
        } else {
            vec![("USE_F40".into(), None)]
        },
        ..Default::default()
    }
}

/// The interpreter's words of every object of [`GLOBALS`] after `main`.
fn reference(o: &Opts) -> Vec<Vec<u32>> {
    let m = driver::to_sir(PROG, "m.c", o).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    // memcpy and memmove (libsharc-rt on the simulator): words, read before any is written.
    for name in ["_memcpy", "_memmove"] {
        it.hook(
            name,
            Box::new(|dm, _, a| {
                let (d, s, n) = (a[0].w(), a[1].w(), a[2].w());
                let words: Vec<u32> = (0..n).map(|k| dm.read(s + k)).collect();
                for (k, w) in words.into_iter().enumerate() {
                    dm.write(d + k as u32, w);
                }
                Ok(Some(a[0]))
            }),
        );
    }
    it.call("_main", &[]).unwrap();
    GLOBALS
        .iter()
        .map(|(g, n)| it.read_global(&format!("_{g}"), *n).unwrap())
        .collect()
}

/// Runs [`PROG`] on the simulator for `cpu` and compares every object with the interpreter's.
fn check(cpu: Cpu, as_double: bool) {
    let o = opts(cpu, as_double);
    let want = reference(&o);
    let (code, cycles, mut s, exe) = simrun::run_c_program_opts(&[("m.c", PROG)], &o).unwrap();
    assert_eq!(code, 0);
    eprintln!("{cpu:?} double={as_double}: {cycles} cycles");
    let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
    for ((g, n), w) in GLOBALS.iter().zip(&want) {
        let a = sym(&format!("_{g}"));
        let got: Vec<u32> = (0..*n)
            .map(|k| simrun::read_dm32(&mut s, a + k).unwrap())
            .collect();
        assert_eq!(&got, w, "{g} on {cpu:?}, double={as_double}");
    }
    // The memory image is the two halves of PX (arith::f40_words), here of 1 + 2^-31 and of a
    // static initialiser; the unread 24 bits of the first word are written as zeros.
    let x = arith::f40_words(0x3F_8000_0001);
    assert_eq!(&want[1][0..2], &x);
    assert_eq!(x, [0x0100_0000, 0x3F80_0000]);
    let t3 = arith::f40_words(0x41_11A2_B3C4);
    assert_eq!(&want[1][2..4], &t3);
    // sizeof: two words a value.
    assert_eq!(want[2][0], 2);
}

// TRLC-LINKS: REQ-TC-1520, REQ-TC-1521
#[test]
fn memory_forms_2146x_double() {
    check(Cpu::Adsp2146x, true);
}

// TRLC-LINKS: REQ-TC-1520, REQ-TC-1521
#[test]
fn memory_forms_2156x_double() {
    check(Cpu::Adsp2156x, true);
}

// TRLC-LINKS: REQ-TC-1520, REQ-TC-1521
#[test]
fn memory_forms_2146x_f40() {
    check(Cpu::Adsp2146x, false);
}

// TRLC-LINKS: REQ-TC-1520, REQ-TC-1521
#[test]
fn memory_forms_2156x_f40() {
    check(Cpu::Adsp2156x, false);
}

// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The C type `__f40` (SHARC 40-bit extended float, cfront) end to end: literals with the
//! `w` suffix, globals, arithmetic, conversions, division and square root (libsharc-rt
//! `__sharc_fdiv40` / `__sharc_fsqrt40`, correctly rounded at the 40-bit boundary, i.e.
//! `sir::arith::fdiv` / `fsqrt` with `FMode::EXT`), f40 arguments and results (one 40-bit
//! register each, docs/abi.md) and f40 values live across calls (spilled, never kept in a
//! callee-saved register). Interpreter, mirsim and the `sharc` simulator agree bit for bit.

mod simrun;

use sharc_cc::driver::Opts;
use sharc_cc::mirsim::Sim;
use sir::arith::{self, FMode};

const PROG: &str = r#"
__f40 tenth = 0.1w;
__f40 third = 1.0w / 3.0w;
float fout[8];
__f40 xout[16];
int iout[4];
unsigned uo[4];
volatile unsigned uin[3] = {0xFFFFFFFFu, 0x80000001u, 7u};

__f40 hyp(__f40 a, __f40 b) { return __builtin_sqrtf40(a * a + b * b); }
__f40 quot(__f40 a, __f40 b) { return a / b; }
static __f40 (*volatile pq)(__f40, __f40) = quot;
/* f40 arguments on the stack (two words each, docs/abi.md). */
__f40 four(__f40 a, __f40 b, __f40 c, __f40 d) { return a * b + c - d; }
__f40 mixed(int i, int j, int k, __f40 x, int l) { return x * (__f40)(i + j + k + l); }
static __f40 (*volatile pfour)(__f40, __f40, __f40, __f40) = four;

__f40 series(int n)
{
    /* sum of 1/k: every term a division, the sum live across the calls. */
    __f40 s = 0.0w;
    for (int k = 1; k <= n; k++)
        s += pq(1.0w, (__f40)k);
    return s;
}

int main(void)
{
    __f40 t = (__f40)3.0f * tenth;
    xout[0] = t;
    xout[1] = third;
    xout[2] = quot(t, third);
    xout[3] = hyp(t, 1.0w);
    xout[4] = series(20);
    xout[5] = __builtin_sqrtf40(2.0w);
    xout[6] = pq(-7.0w, 0.0w);
    xout[7] = __builtin_sqrtf40(-1.0w);
    xout[8] = quot(1e-30w, 1e30w);
    xout[9] = __builtin_fabsf40(-tenth) - 0.1w;
    xout[10] = pfour(tenth, third, 1.0w, third / 7.0w);
    xout[11] = mixed(1, 2, 3, third, 4);
    /* unsigned conversions, exact for every 32-bit value */
    xout[12] = (__f40)uin[0];
    xout[13] = (__f40)uin[1] * 0.5w;
    uo[0] = (unsigned)xout[12];
    uo[1] = (unsigned)((__f40)uin[1] + 0.75w);
    uo[2] = (unsigned)((__f40)uin[2] * 3.5w);
    uo[3] = (unsigned)(-0.5w);
    float f = 1.0f;
    for (int k = 0; k < 3; k++) {
        __f40 x = (__f40)f;
        x = x / 7.0w;
        fout[k] = (float)x;
        f = f * 3.0f;
    }
    fout[3] = (float)series(5);
    long double ld = 2.0L;
    fout[4] = (float)ld;
    iout[0] = sizeof(__f40);
    iout[1] = (int)(series(4) * 12.0w);
    iout[2] = third < tenth;
    iout[3] = (int)(1.5w * 4.0w);
    return 3;
}
"#;

const GLOBALS: [(&str, u32); 4] = [("_fout", 8), ("_xout", 32), ("_iout", 4), ("_uo", 4)];

fn sim() -> Vec<Vec<u32>> {
    let (code, _, s, exe) = simrun::run_c_program(&[("f40.c", PROG)]).unwrap();
    assert_eq!(code, 3);
    let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
    GLOBALS
        .iter()
        .map(|(g, n)| (0..*n).map(|k| s.read_dm32(sym(g) + k).unwrap()).collect())
        .collect()
}

fn reference(mir: bool) -> Vec<Vec<u32>> {
    let m = sharc_cc::c_to_sir(PROG, "f40.c", &Opts::default()).unwrap();
    if !mir {
        let mut it = sir::Interp::new(&m);
        sharc_cc::legalize::host_helpers(&mut it);
        it.fuel = 10_000_000;
        it.call("_main", &[]).unwrap();
        return GLOBALS
            .iter()
            .map(|(g, n)| it.read_global(g, *n).unwrap())
            .collect();
    }
    let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let mut s = Sim::new(&lm, &funcs);
    s.fuel = 10_000_000;
    s.call("_main", &[], &[]).unwrap();
    GLOBALS
        .iter()
        .map(|(g, n)| s.read_global(g, *n).unwrap())
        .collect()
}

fn f40_of(w: &[u32]) -> u64 {
    arith::f40_from_words(w[0], w[1])
}

/// The 40-bit results of the program: 1/3 and sqrt(2) correctly rounded at 40 bits, and
/// the specials.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn check_f40_values(x: &[u32]) {
    let e = FMode::EXT;
    let one = arith::f32_to_40(1.0f32.to_bits());
    let three = arith::f32_to_40(3.0f32.to_bits());
    // 1/3 correctly rounded at 40 bits, more precise than any f32.
    assert_eq!(f40_of(&x[2..4]), arith::fdiv(one, three, e));
    assert_ne!(f40_of(&x[2..4]) & 0xFF, 0);
    // sqrt(2) at 40 bits.
    let two = arith::f32_to_40(2.0f32.to_bits());
    assert_eq!(f40_of(&x[10..12]), arith::fsqrt(two, e));
    // -7 / 0 = -infinity, sqrt(-1) = NaN (all ones), |-0.1w| - 0.1w = 0.
    assert_eq!(f40_of(&x[12..14]), 0xFF_8000_0000);
    assert_eq!(f40_of(&x[14..16]), 0xFF_FFFF_FFFF);
    assert_eq!(f40_of(&x[18..20]), 0);
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn f40_c_program() {
    let got = sim();
    assert_eq!(got, reference(false), "interpreter vs simulator");
    assert_eq!(got, reference(true), "mirsim vs simulator");
    check_f40_values(&got[1]);
    assert_eq!(got[2], vec![2, 25, 0, 6]);
    // 2^31 + 1.75 rounds to 2^31 + 2 at the 40-bit boundary (ulp 1 there).
    assert_eq!(&got[3][..3], &[0xFFFF_FFFF, 0x8000_0002, 24]);
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

/// Special and boundary f40 operands: zeros, infinities, NaN, one and its neighbour,
/// the largest normal, the smallest normal and a denormal pattern.
const SPECIALS: [u64; 10] = [
    0,
    1 << 39,
    0x7F_8000_0000,
    0xFF_8000_0000,
    0x7F_C000_0000,
    0x3F_8000_0000,
    0x3F_8000_0001,
    0x7F_7FFF_FFFF,
    0x00_8000_0000,
    0x00_0000_0001,
];

/// A random normal f40 value.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn rand40(r: &mut Rng) -> u64 {
    let e = r.next() % 254 + 1;
    (r.next() & 1) << 39 | e << 31 | (r.next() & 0x7FFF_FFFF)
}

/// Division operands: every pair of specials, then `n` random pairs (one in four with a
/// quotient near 1).
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn div_pairs(r: &mut Rng, n: u32) -> Vec<(u64, u64)> {
    let mut pairs: Vec<(u64, u64)> = SPECIALS
        .iter()
        .flat_map(|&a| SPECIALS.iter().map(move |&b| (a, b)))
        .collect();
    for _ in 0..n {
        let a = rand40(r);
        let b = if r.next().is_multiple_of(4) {
            (a & !0x7FFF_FFFF)
                | ((a & 0x7FFF_FFFF).wrapping_add(r.next() % 5).wrapping_sub(2) & 0x7FFF_FFFF)
        } else {
            rand40(r)
        };
        pairs.push((a, b));
    }
    pairs
}

/// Square-root operands: the specials, random ones, exact squares of small integers and
/// their neighbours.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn sqrt_inputs(r: &mut Rng, scale: u32) -> Vec<u64> {
    let mut roots: Vec<u64> = SPECIALS.to_vec();
    for _ in 0..400 / scale {
        roots.push(rand40(r) & !(1 << 39));
    }
    for k in 1..200 / scale {
        let v = (k * k * 3 + 1) as f32;
        let b = arith::f32_to_40(v.to_bits());
        roots.extend([b, b + 1, b - 1]);
    }
    roots
}

/// f40 values as C initializers of two words each.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn words(v: &[u64]) -> String {
    v.iter()
        .map(|x| arith::f40_words(*x))
        .map(|w| format!("0x{:X}u, 0x{:X}u", w[0], w[1]))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The program dividing every pair and taking every square root.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn d40_src(pairs: &[(u64, u64)], roots: &[u64]) -> String {
    let (n, m) = (pairs.len(), roots.len());
    let a: Vec<u64> = pairs.iter().map(|p| p.0).collect();
    let b: Vec<u64> = pairs.iter().map(|p| p.1).collect();
    format!(
        "union u {{ unsigned w[2]; __f40 f; }};\n\
         union u xa[{n}] = {{ {} }};\nunion u xb[{n}] = {{ {} }};\nunion u xs[{m}] = {{ {} }};\n\
         union u q[{n}]; union u s[{m}];\n\
         int main(void) {{\n\
           for (int k = 0; k < {n}; k++) q[k].f = xa[k].f / xb[k].f;\n\
           for (int k = 0; k < {m}; k++) s[k].f = __builtin_sqrtf40(xs[k].f);\n\
           return 0; }}\n",
        words(&a),
        words(&b),
        words(roots)
    )
}

/// `__sharc_fdiv40` and `__sharc_fsqrt40` over many operands in one simulator run, against
/// `sir::arith` (`FMode::EXT`) bit for bit: random 40-bit significands over the exponent
/// range, quotients near 1, ties, overflow, underflow, specials, exact squares.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn f40_division_and_sqrt_many_cases() {
    let mut r = Rng(0x40F4_0F40_1234_5678);
    // Fewer cases in a debug build (the simulator and the compiled helpers are slow there).
    let scale = if cfg!(debug_assertions) { 8 } else { 1 };
    let pairs = div_pairs(&mut r, 800 / scale);
    // Square roots: random, exact squares of 16-bit integers, their neighbours.
    let roots = sqrt_inputs(&mut r, scale);
    let (n, m) = (pairs.len(), roots.len());
    let src = d40_src(&pairs, &roots);
    let (_, cycles, sim, exe) = simrun::run_c_program(&[("d40.c", &src)]).unwrap();
    eprintln!(
        "{} f40 divisions and {} square roots: {} cycles",
        n, m, cycles
    );
    let sym = |nm: &str| exe.symbols.iter().find(|x| x.name == nm).unwrap().value;
    let rd = |base: u32, k: usize| {
        let w0 = sim.read_dm32(base + 2 * k as u32).unwrap();
        let w1 = sim.read_dm32(base + 2 * k as u32 + 1).unwrap();
        arith::f40_from_words(w0, w1)
    };
    let e = FMode::EXT;
    for (k, (x, y)) in pairs.iter().enumerate() {
        assert_eq!(
            rd(sym("_q"), k),
            arith::fdiv(*x, *y, e),
            "{:010X} / {:010X}",
            x,
            y
        );
    }
    for (k, x) in roots.iter().enumerate() {
        assert_eq!(rd(sym("_s"), k), arith::fsqrt(*x, e), "sqrt {:010X}", x);
    }
}

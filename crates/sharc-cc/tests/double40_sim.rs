// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `-fdouble=40` end to end: C `double` is the SHARC 40-bit extended float. One source built
//! with `-fdouble=40` and with `-fdouble=32` runs on the `sharc` simulator and gives the
//! bits of a host model of the format (`sir::arith`, `sir::interp::convert`) in each; folded
//! 40-bit constants equal the simulator's run-time results for random, range-edge and tie
//! operands; the 40-bit conversions (64-bit integers, binary64, fixed point) agree with the
//! interpreter's definition; and objects compiled for different `double` formats do not link.

mod simrun;

use sharc_cc::driver::{self, FloatFormat, Opts};
use sir::arith::{self, FMode};
use sir::interp::{convert, Val};
use sir::Type;

fn opts(d: FloatFormat) -> Opts {
    Opts {
        double: d,
        ..Default::default()
    }
}

/// A program that ran to its end on the simulator: its memory, read by symbol.
struct Ran {
    s: sharc::Sharc,
    exe: sharc_obj::Object,
}

/// Runs the program to its end (main returns 0).
fn run(src: &str, o: &Opts) -> Ran {
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("d.c", src)], o).unwrap();
    assert_eq!(code, 0);
    Ran { s, exe }
}

impl Ran {
    fn addr(&self, n: &str) -> u32 {
        self.exe.symbols.iter().find(|x| x.name == n).unwrap().value
    }

    /// Word `k` of the object `name`.
    fn word(&mut self, name: &str, k: u32) -> u32 {
        let a = self.addr(name) + k;
        simrun::read_dm32(&mut self.s, a).unwrap()
    }

    /// Element `k` of the two-word array `name` as a 64-bit value (low word first).
    fn dword(&mut self, name: &str, k: u32) -> u64 {
        (self.word(name, 2 * k + 1) as u64) << 32 | self.word(name, 2 * k) as u64
    }

    /// Element `k` of the `double` array `name` as a 40-bit register pattern: two words
    /// (bits 39-8, then 7-0) with `-fdouble=40`, one IEEE single word (widened) with
    /// `-fdouble=32`.
    fn dbl(&mut self, name: &str, k: u32, ext: bool) -> u64 {
        if !ext {
            return arith::f32_to_40(self.word(name, k));
        }
        (self.word(name, 2 * k) as u64) << 8 | (self.word(name, 2 * k + 1) as u64 & 0xFF)
    }
}

/// The program of [`one_source_two_formats`]: arithmetic, a loop of divisions, conversions
/// and comparisons on `double`; the inputs are 40-bit values (exact hexadecimal literals,
/// rounded to float under `-fdouble=32`).
const PROG: &str = r#"
volatile double in[6] = { 0x1.99999998p-4, 0x1.55555556p-2, 0x1.4p+1, -0x1.dp+2,
                          0x1.2a05f2p+33, 0x1.81ccp+13 };
volatile int ii = -123456789;
volatile unsigned uu = 4000000000u;
volatile float ff = 0x1.333334p-2f;
double out[12];
int iout[6];
float fout[1];
static double harmonic(int n)
{
    double s = 0.0;
    for (int k = 1; k <= n; k++)
        s += 1.0 / (double)k;
    return s;
}
int main(void)
{
    double a = in[0], b = in[1];
    out[0] = a + b;
    out[1] = a - b;
    out[2] = a * b;
    out[3] = a / b;
    out[4] = harmonic(30);
    out[5] = (double)ii;
    out[6] = (double)uu;
    out[7] = (double)ff;
    out[8] = in[4] * in[1] + in[5];
    out[9] = -in[3] * in[2];
    out[10] = in[5] - in[4] / 0x1p+20;
    out[11] = (in[0] < in[1]) ? in[2] : in[3];
    iout[0] = (int)in[5];
    iout[1] = (int)(unsigned)(in[4] / 4.0);
    iout[2] = a < b;
    iout[3] = a == b;
    iout[4] = in[3] <= -7.25;
    iout[5] = sizeof(double);
    fout[0] = (float)(a * b);
    return 0;
}
"#;

/// The host model of [`PROG`] in the format of `m` (`FMode::EXT`: 40-bit; `FMode::ABI`:
/// IEEE single): the `out`, `iout` and `fout` values.
fn model(m: FMode) -> (Vec<u64>, Vec<u32>, u32) {
    let h = Host { m };
    let ins: Vec<u64> = [
        f64::from_bits(0x3FB9_9999_9980_0000),
        f64::from_bits(0x3FD5_5555_5560_0000),
        2.5,
        -7.25,
        1.0e10,
        12345.5,
    ]
    .iter()
    .map(|v| h.input(*v))
    .collect();
    let f = arith::f40_to_32(arith::frnd(
        h.op('*', ins[0], ins[1]),
        arith::Round::Nearest,
    ));
    (model_out(&h, &ins), model_iout(&h, &ins), f)
}

/// The host model of `double` in mode `m` (`FMode::EXT`: 40-bit; `FMode::ABI`: IEEE single),
/// values as 40-bit register patterns.
struct Host {
    m: FMode,
}

impl Host {
    fn ext(&self) -> bool {
        self.m == FMode::EXT
    }

    fn ty(&self) -> Type {
        if self.ext() {
            Type::F40
        } else {
            Type::F32
        }
    }

    /// A 40-bit input, rounded to float under -fdouble=32 (the hexadecimal literal's value).
    fn input(&self, v: f64) -> u64 {
        let b = cfront::types::f64_to_f40_bits(v);
        if self.ext() {
            return b;
        }
        arith::f32_to_40(arith::f40_to_32(arith::frnd(b, arith::Round::Nearest)))
    }

    fn op(&self, op: char, x: u64, y: u64) -> u64 {
        match op {
            '+' => arith::fadd(x, y, self.m),
            '-' => arith::fsub(x, y, self.m),
            '*' => arith::fmul(x, y, self.m),
            _ => arith::fdiv(x, y, self.m),
        }
    }

    /// A one-word value of type `from` converted to `double`.
    fn from_word(&self, w: u32, from: Type) -> u64 {
        match convert(Val::W(w), from, self.ty()) {
            Val::D(d) => d,
            Val::W(w) => arith::f32_to_40(w),
            v => panic!("{v:?}"),
        }
    }

    /// A `double` converted to the one-word type `to`.
    fn to_word(&self, x: u64, to: Type) -> u32 {
        let v = if self.ext() {
            Val::D(x)
        } else {
            Val::W(arith::f40_to_32(x))
        };
        match convert(v, self.ty(), to) {
            Val::W(w) => w,
            v => panic!("{v:?}"),
        }
    }

    fn cmp(&self, x: u64, y: u64) -> Option<std::cmp::Ordering> {
        arith::fcmp(x, y, self.m.boundary)
    }
}

/// [`PROG`]'s `out` in the host model.
fn model_out(h: &Host, ins: &[u64]) -> Vec<u64> {
    let (a, b) = (ins[0], ins[1]);
    let one = h.input(1.0);
    let harmonic = (1..=30).fold(0, |s, k| {
        h.op('+', s, h.op('/', one, h.from_word(k, Type::I32)))
    });
    let lt = h.cmp(a, b) == Some(std::cmp::Ordering::Less);
    vec![
        h.op('+', a, b),
        h.op('-', a, b),
        h.op('*', a, b),
        h.op('/', a, b),
        harmonic,
        h.from_word(-123456789i32 as u32, Type::I32),
        h.from_word(4_000_000_000, Type::U32),
        h.from_word(0x3E99_999A, Type::F32),
        h.op('+', h.op('*', ins[4], ins[1]), ins[5]),
        h.op('*', arith::fneg(ins[3], h.m.boundary), ins[2]),
        h.op('-', ins[5], h.op('/', ins[4], h.input(1048576.0))),
        if lt { ins[2] } else { ins[3] },
    ]
}

/// [`PROG`]'s `iout` in the host model.
fn model_iout(h: &Host, ins: &[u64]) -> Vec<u32> {
    use std::cmp::Ordering::*;
    let quarter = h.op('/', ins[4], h.input(4.0));
    vec![
        h.to_word(ins[5], Type::I32),
        h.to_word(quarter, Type::U32),
        (h.cmp(ins[0], ins[1]) == Some(Less)) as u32,
        (h.cmp(ins[0], ins[1]) == Some(Equal)) as u32,
        (h.cmp(ins[3], h.input(-7.25)) != Some(Greater)) as u32,
        if h.ext() { 2 } else { 1 },
    ]
}

// TRLC-LINKS: REQ-TC-1460, REQ-TC-1464
/// The same source with `-fdouble=40` and `-fdouble=32` gives, on the simulator, the bits of
/// the host model of each format; the 40-bit results differ from the float ones.
#[test]
fn one_source_two_formats() {
    let mut forty = Vec::new();
    for (d, m) in [
        (FloatFormat::F40, FMode::EXT),
        (FloatFormat::F32, FMode::ABI),
    ] {
        let ext = d == FloatFormat::F40;
        let mut r = run(PROG, &opts(d));
        let (out, iout, f) = model(m);
        let got: Vec<u64> = (0..out.len() as u32)
            .map(|k| r.dbl("_out", k, ext))
            .collect();
        assert_eq!(got, out, "{d:?} out");
        let got: Vec<u32> = (0..iout.len() as u32).map(|k| r.word("_iout", k)).collect();
        assert_eq!(got, iout, "{d:?} iout");
        assert_eq!(r.word("_fout", 0), f, "{d:?} fout");
        if ext {
            forty = out;
        } else {
            // The 40-bit quotient and sum carry bits a float cannot.
            assert_ne!(forty[3], out[3]);
            assert_ne!(forty[4], out[4]);
        }
    }
}

/// A xorshift generator.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

/// A finite nonzero 40-bit value: random significand, exponent near the range ends when
/// `edge`, else moderate.
fn rand40(r: &mut Rng, edge: bool) -> u64 {
    let e = if edge {
        [1u64, 2, 30, 200, 253, 254][(r.next() % 6) as usize]
    } else {
        87 + r.next() % 80
    };
    (r.next() & 1) << 39 | e << 31 | (r.next() & 0x7FFF_FFFF)
}

/// The exact hexadecimal literal of a finite nonzero 40-bit value.
fn hex40(b: u64) -> String {
    let sign = if b >> 39 & 1 == 1 { "-" } else { "" };
    let e = (b >> 31 & 0xFF) as i32 - 127;
    format!("{sign}0x1.{:08x}p{e:+}", (b & 0x7FFF_FFFF) << 1)
}

/// The operand pairs of the folding test: random, near the ends of the range (every third)
/// and (every fourth) b about half a unit of a's last place, a tie or next to one.
fn fold_pairs(n: usize) -> Vec<(u64, u64)> {
    let mut r = Rng(0x5DEE_CE66_D1CE_4E5B);
    let mut pairs = Vec::new();
    for k in 0..n {
        let a = rand40(&mut r, k % 3 == 2);
        let e = (a >> 31 & 0xFF).saturating_sub(32).max(1);
        let near_tie = (r.next() & 1) << 39 | e << 31 | (a & 0x7FFF_FFFC) | (r.next() & 3);
        let b = if k % 4 == 1 {
            near_tie
        } else {
            rand40(&mut r, k % 3 == 2)
        };
        pairs.push((a, b));
    }
    pairs
}

const OPS: [char; 4] = ['+', '-', '*', '/'];

/// The C array initialiser of `f` applied to every pair.
fn initialiser(pairs: &[(u64, u64)], f: impl Fn(&(u64, u64)) -> String) -> String {
    let items: Vec<String> = pairs.iter().map(f).collect();
    format!("{{\n  {}\n}}", items.join(",\n  "))
}

/// The folding program: `foldK` holds `a op b` folded by the compiler, `runK` the same
/// computed at run time from the volatile `va`, `vb`.
fn fold_program(pairs: &[(u64, u64)]) -> String {
    let n = pairs.len();
    let mut src = format!(
        "volatile double va[{n}] = {};\nvolatile double vb[{n}] = {};\n",
        initialiser(pairs, |p| hex40(p.0)),
        initialiser(pairs, |p| hex40(p.1))
    );
    let mut body = String::new();
    for (k, op) in OPS.iter().enumerate() {
        let folded = initialiser(pairs, |p| format!("({}) {op} ({})", hex40(p.0), hex40(p.1)));
        src += &format!("double fold{k}[{n}] = {folded};\ndouble run{k}[{n}];\n");
        body += &format!("        run{k}[i] = va[i] {op} vb[i];\n");
    }
    src + &format!("int main(void)\n{{\n    for (int i = 0; i < {n}; i++) {{\n{body}    }}\n    return 0;\n}}\n")
}

/// `a op b` in the 40-bit format as the SHARC computes it (RND32 clear).
fn op40(op: char, a: u64, b: u64) -> u64 {
    let m = FMode::EXT;
    match op {
        '+' => arith::fadd(a, b, m),
        '-' => arith::fsub(a, b, m),
        '*' => arith::fmul(a, b, m),
        _ => arith::fdiv(a, b, m),
    }
}

// TRLC-LINKS: REQ-TC-1463
/// `+ - * /` folded by the compiler and computed by the SHARC at run time (division by the
/// run-time routine) give the same bits, and those of `sir::arith`, for random operands,
/// operands near the ends of the range (underflow to zero, overflow to infinity) and
/// additions on ties.
#[test]
fn folded_constants_equal_run_time_results() {
    let pairs = fold_pairs(96);
    let mut r = run(&fold_program(&pairs), &opts(FloatFormat::F40));
    for (k, op) in OPS.iter().enumerate() {
        let want: Vec<u64> = pairs.iter().map(|&(a, b)| op40(*op, a, b)).collect();
        let n = pairs.len() as u32;
        let run: Vec<u64> = (0..n)
            .map(|i| r.dbl(&format!("_run{k}"), i, true))
            .collect();
        let fold: Vec<u64> = (0..n)
            .map(|i| r.dbl(&format!("_fold{k}"), i, true))
            .collect();
        assert_eq!(run, want, "run time {op}");
        assert_eq!(fold, run, "folded {op}");
    }
}

/// Conversions to and from `double` under `-fdouble=40`: the source types, values and the
/// C spelling of each.
const CONV: &str = r#"
volatile long long ll[4] = { -9007199254740993LL, 0x7FFFFFFFFFFFFFFFLL, -1LL, 0x123456789ABCDEFLL };
volatile unsigned long long ull[2] = { 0xFFFFFFFFFFFFFFFFULL, 0x8000000180000001ULL };
volatile _Fract q[3] = { -1.0r, 0.999999999534339r, -0.000000001r };
volatile unsigned _Fract uq[2] = { 0.999999999767169ur, 0.5ur };
volatile double d[6] = { -0x1.23456789p+62, 0x1.fffffffep+70, 0x1.8p-1, -0x1.0000002p-30,
                         0x1.fffffffep-1, -0x1.4p+0 };
double to_d[9];
long long to_ll[4];
unsigned long long to_ull[2];
_Fract to_q[3];
unsigned _Fract to_uq[3];
int main(void)
{
    for (int i = 0; i < 4; i++) to_d[i] = (double)ll[i];
    for (int i = 0; i < 2; i++) to_d[4 + i] = (double)ull[i];
    to_d[6] = (double)q[0] + (double)q[1];
    to_d[7] = (double)q[2];
    to_d[8] = (double)uq[0] + (double)uq[1];
    to_ll[0] = (long long)d[0];
    to_ll[1] = (long long)d[1];
    to_ll[2] = (long long)d[3];
    to_ll[3] = (long long)(-d[1]);
    to_ull[0] = (unsigned long long)d[1];
    to_ull[1] = (unsigned long long)-d[0];
    to_q[0] = (_Fract)d[2];
    to_q[1] = (_Fract)d[3];
    to_q[2] = (_Fract)d[5];
    to_uq[0] = (unsigned _Fract)d[2];
    to_uq[1] = (unsigned _Fract)d[4];
    to_uq[2] = (unsigned _Fract)d[5];
    return 0;
}
"#;

// TRLC-LINKS: REQ-TC-1464
/// The conversions the run-time helpers do (`__sharc_l2x`, `__sharc_x2l`, `__sharc_q2x`,
/// ...) give the bits `sir::interp::convert` defines, which the interpreter and the folder
/// use too.
#[test]
fn wide_and_fixed_point_conversions() {
    let mut r = run(CONV, &opts(FloatFormat::F40));
    let x = |v: u64, from: Type| conv(v, from, Type::F40);
    let m = FMode::EXT;
    // to double
    let lls = [-9007199254740993i64, i64::MAX, -1, 0x123456789ABCDEF];
    let mut want: Vec<u64> = lls.iter().map(|v| x(*v as u64, Type::I64)).collect();
    want.extend([u64::MAX, 0x8000_0001_8000_0001].map(|v| x(v, Type::U64)));
    let q: Vec<u64> = (0..3)
        .map(|k| x(r.word("_q", k) as u64, Type::Q31))
        .collect();
    let uq: Vec<u64> = (0..2)
        .map(|k| x(r.word("_uq", k) as u64, Type::UQ32))
        .collect();
    want.extend([
        arith::fadd(q[0], q[1], m),
        q[2],
        arith::fadd(uq[0], uq[1], m),
    ]);
    let got: Vec<u64> = (0..9).map(|k| r.dbl("_to_d", k, true)).collect();
    assert_eq!(got, want, "to double");
    // from double
    let d: Vec<u64> = (0..6).map(|k| r.dbl("_d", k, true)).collect();
    let neg = |v: u64| arith::fneg(v, arith::Boundary::B40);
    let from =
        |vs: &[u64], to: Type| -> Vec<u64> { vs.iter().map(|v| conv(*v, Type::F40, to)).collect() };
    let got: Vec<u64> = (0..4).map(|k| r.dword("_to_ll", k)).collect();
    assert_eq!(got, from(&[d[0], d[1], d[3], neg(d[1])], Type::I64), "x2l");
    let got: Vec<u64> = (0..2).map(|k| r.dword("_to_ull", k)).collect();
    assert_eq!(got, from(&[d[1], neg(d[0])], Type::U64), "x2ul");
    let got: Vec<u64> = (0..3).map(|k| r.word("_to_q", k) as u64).collect();
    assert_eq!(got, from(&[d[2], d[3], d[5]], Type::Q31), "x2q");
    let got: Vec<u64> = (0..3).map(|k| r.word("_to_uq", k) as u64).collect();
    assert_eq!(got, from(&[d[2], d[4], d[5]], Type::UQ32), "x2uq");
    // 1 - 2^-32 keeps its last bits in 0.32 (float's clamp would give 0xFFFFFF00).
    assert_eq!(r.word("_to_uq", 1), 0xFFFF_FFFF);
}

/// `sir::interp::convert` of the bits `v` (one word in the low bits, or two) from `from`
/// to `to`.
fn conv(v: u64, from: Type, to: Type) -> u64 {
    let wide = matches!(from, Type::I64 | Type::U64 | Type::F64 | Type::F40);
    let v = if wide { Val::D(v) } else { Val::W(v as u32) };
    match convert(v, from, to) {
        Val::D(d) => d,
        Val::W(w) => w as u64,
        v => panic!("{v:?}"),
    }
}

/// `__f40` and binary64 under `-fdouble=64`.
const F40_F64: &str = r#"
volatile double d[3] = { 0.1, -1e300, 0x1.ffffffffp+0 };
volatile __f40 x[2] = { 0.1w, -0x1.fffffffep+127 };
__f40 to_x[3];
double to_d[2];
int main(void)
{
    for (int i = 0; i < 3; i++) to_x[i] = (__f40)d[i];
    for (int i = 0; i < 2; i++) to_d[i] = (double)x[i];
    return 0;
}
"#;

// TRLC-LINKS: REQ-TC-1464
/// `__f40` to and from binary64 (`-fdouble=64`; `__sharc_d2x`, `__sharc_x2d`): exact
/// widening, narrowing rounded once (overflow to infinity, ties to even).
#[test]
fn f40_and_binary64() {
    let mut r = run(F40_F64, &opts(FloatFormat::F64));
    let ds = [0.1f64, -1e300, f64::from_bits(0x3FFF_FFFF_FFF0_0000)];
    let want: Vec<u64> = ds
        .iter()
        .map(|v| conv(v.to_bits(), Type::F64, Type::F40))
        .collect();
    let got: Vec<u64> = (0..3).map(|k| r.dbl("_to_x", k, true)).collect();
    assert_eq!(got, want, "d2x");
    let want: Vec<u64> = (0..2)
        .map(|k| conv(r.dbl("_x", k, true), Type::F40, Type::F64))
        .collect();
    let got: Vec<u64> = (0..2).map(|k| r.dword("_to_d", k)).collect();
    assert_eq!(got, want, "x2d");
}

/// An object of `src` compiled with `o`, its floating formats recorded as the driver does.
fn object(src: &str, name: &str, o: &Opts) -> (String, sharc_obj::Object) {
    let (asm, abi) = driver::to_asm_abi(src, name, o).unwrap();
    let mut obj = driver::assemble(&asm, name, o).unwrap();
    driver::mark_float_abi(&mut obj, abi);
    (name.to_string(), obj)
}

// TRLC-LINKS: REQ-TC-1465, REQ-TC-1466
/// Objects record the formats their interface uses; the link refuses a 32-bit-`double`
/// object with a 40-bit one, names both, and accepts an object that uses no `double` in its
/// interface (and the run-time library) with either. A listing of a non-default format says
/// so, and so does the object assembled from it on its own.
#[test]
fn mixed_double_formats_do_not_link() {
    let (f32o, f40o) = (opts(FloatFormat::F32), opts(FloatFormat::F40));
    let callee = "double half(double x) { return x * 0.5; }";
    let caller = "double half(double); int main(void) { return (int)half(4.0); }";
    let any = "int twice(int x) { return 2 * x; }";
    let var = "int printish(const char *, ...); int main(void) { return printish(\"\", 1.5f); }";
    let flags = |o: &(String, sharc_obj::Object)| sharc_obj::float_abi_of(o.1.flags);
    assert_eq!(flags(&object(callee, "a.c", &f32o)), (32, 0));
    assert_eq!(flags(&object(callee, "a.c", &f40o)), (40, 0));
    assert_eq!(flags(&object(any, "n.c", &f40o)), (0, 0));
    // a float through `...` is promoted to double: the call depends on its format
    assert_eq!(flags(&object(var, "v.c", &f40o)), (40, 0));
    let ld = "long double g(long double x) { return x; }";
    let ld40 = Opts {
        long_double: Some(FloatFormat::F40),
        ..Default::default()
    };
    assert_eq!(flags(&object(ld, "l.c", &ld40)), (0, 40));

    let mixed = vec![object(callee, "a.c", &f32o), object(caller, "b.c", &f40o)];
    let e = driver::link(mixed, &f40o).err().expect("refused");
    assert!(
        e.contains("a.c uses 32-bit double") || e.contains("b.c uses 40-bit double"),
        "{e}"
    );
    assert!(e.contains("-fdouble"), "{e}");
    for o in [&f32o, &f40o] {
        let ok = vec![
            object(callee, "a.c", o),
            object(caller, "b.c", o),
            object(any, "n.c", &f32o),
        ];
        let exe = driver::link(ok, o).unwrap().exe;
        let bits = if o.double == FloatFormat::F40 { 40 } else { 32 };
        assert_eq!(sharc_obj::float_abi_of(exe.flags), (bits, 0));
    }
    // The listing: a directive for the 40-bit format, none for the default.
    let l40 = driver::to_asm(callee, "a.c", &f40o).unwrap();
    assert!(l40.contains(".double_size 40;"), "{l40}");
    let l32 = driver::to_asm(callee, "a.c", &f32o).unwrap();
    assert!(!l32.contains("_size"), "{l32}");
    let alone = driver::assemble(&l40, "a.s", &f40o).unwrap();
    assert_eq!(sharc_obj::float_abi_of(alone.flags), (40, 0));
}

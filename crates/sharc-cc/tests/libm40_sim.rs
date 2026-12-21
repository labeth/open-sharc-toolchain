// ENGMODEL-OWNER-UNIT: FU-TC-RT
//! The 40-bit libm in the simulator (docs/libm.md).
//!
//! - The model the host tests compute with is what the SHARC computes: 40-bit operations
//!   compiled by sharc-cc and run in the `sharc` simulator give `sir::arith`'s `FMode::EXT`
//!   results on random and edge operands (tests/libm40_host.rs ties the host model to
//!   `sir::arith`).
//! - Each `__sharc_<name>40` function, called as `double` maths under `-fdouble=40`, gives
//!   the host build's bits on arguments from every class.
//! - One C program of `double` maths is more accurate built with `-fdouble=40` than with
//!   `-fdouble=32`.
//!
//! Each of these on the adsp-2146x and on the adsp-2156x.
//!
//! `cargo test -p sharc-cc --test libm40_sim -- --nocapture` prints cycles per call.

mod libm40host;
mod simrun;

use sharc_cc::driver::{FloatFormat, Opts};
use sharc_isa::target::Cpu;
use sir::arith::{self, Boundary, FMode, FixMode, Round};

struct Rng(u64);

/// The kinds of operand, each (first exponent, number of exponents, fraction mask): around
/// the flush boundary, around overflow, near 1, few significant bits, and moderate numbers
/// twice.
const OPERAND_KINDS: [(u64, u64, u64); 6] = [
    (0, 6, 0x7FFF_FFFF),
    (250, 6, 0x7FFF_FFFF),
    (125, 5, 0x7FFF_FFFF),
    (0, 256, 3),
    (127, 34, 0x7FFF_FFFF),
    (127, 34, 0x7FFF_FFFF),
];

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    /// A 40-bit operand: one of [`OPERAND_KINDS`] six times in eight, else any encoding.
    fn operand(&mut self) -> u64 {
        let r = self.next();
        let Some(&(first, exponents, mask)) = OPERAND_KINDS.get((r % 8) as usize) else {
            return (r >> 16) & 0xFF_FFFF_FFFF;
        };
        ((r >> 55) & 1) << 39 | (first + (r >> 8) % exponents) << 31 | ((r >> 20) & mask)
    }
}

/// The processors every test runs on.
const CPUS: [(Cpu, &str); 2] = [
    (Cpu::Adsp2146x, "adsp-2146x"),
    (Cpu::Adsp2156x, "adsp-2156x"),
];

fn opts_of(cpu: Cpu) -> Opts {
    Opts {
        cpu,
        ..Default::default()
    }
}

fn opts40(cpu: Cpu) -> Opts {
    Opts {
        double: FloatFormat::F40,
        ..opts_of(cpu)
    }
}

fn is_nan(v: u64) -> bool {
    (v >> 31) & 0xFF == 255 && v & 0x7FFF_FFFF != 0
}

/// The two memory words of a 40-bit value (docs/abi.md), as C initialisers.
fn words(v: &[u64]) -> String {
    v.iter()
        .map(|x| format!("{:#x}u, {:#x}u", (x >> 8) as u32, (x & 0xFF) as u32))
        .collect::<Vec<_>>()
        .join(", ")
}

/// A program that ran to its end on the simulator.
struct Ran {
    s: sharc::Sharc,
    exe: sharc_obj::Object,
    cycles: u64,
}

fn run(src: &str, o: &Opts) -> Result<Ran, String> {
    let (code, cycles, s, exe) = simrun::run_c_program_opts(&[("t.c", src)], o)?;
    if code != 7 {
        return Err(format!("exit code {code}"));
    }
    Ok(Ran { s, exe, cycles })
}

impl Ran {
    fn word(&mut self, name: &str, k: u32) -> u32 {
        let a = self
            .exe
            .symbols
            .iter()
            .find(|x| x.name == name)
            .unwrap_or_else(|| panic!("no {name}"))
            .value;
        simrun::read_dm32(&mut self.s, a + k).unwrap()
    }

    /// Element `k` of the 40-bit array `name`.
    fn f40(&mut self, name: &str, k: u32) -> u64 {
        (self.word(name, 2 * k) as u64) << 8 | (self.word(name, 2 * k + 1) as u64 & 0xFF)
    }
}

/// The operations of the model, each on the operand pairs `a[i]`, `b[i]`.
const OPS_PROG: &str = r#"
#define N @N@
typedef union { __f40 f; unsigned w[2]; } fw;
fw a[N] = { @A@ };
fw b[N] = { @B@ };
__f40 o_add[N], o_sub[N], o_mul[N], o_div[N], o_mac[N], o_msub[N], o_sqrt[N], o_neg[N], o_abs[N], o_flt[N];
float o_f[N];
int o_int[N], o_cmp[N];
int main(void)
{
    for (int i = 0; i < N; i++) {
        __f40 x = a[i].f, y = b[i].f;
        o_add[i] = x + y;
        o_sub[i] = x - y;
        o_mul[i] = x * y;
        o_div[i] = x / y;
        o_mac[i] = x * y + y;
        o_msub[i] = x * x - y;
        o_sqrt[i] = __builtin_sqrtf40(x);
        o_neg[i] = -x;
        o_abs[i] = __builtin_fabsf40(x);
        o_flt[i] = (__f40)(int)a[i].w[0];
        o_f[i] = (float)x;
        o_int[i] = (int)x;
        o_cmp[i] = (x < y) | (x <= y) << 1 | (x == y) << 2 | (x != y) << 3 | (x > y) << 4 | (x >= y) << 5;
    }
    return 7;
}
"#;

/// The comparison bits of [`OPS_PROG`].
fn cmp_bits(x: u64, y: u64) -> u32 {
    use std::cmp::Ordering::*;
    match arith::fcmp(x, y, Boundary::B40) {
        None => 1 << 3,
        Some(Less) => 1 | 1 << 1 | 1 << 3,
        Some(Equal) => 1 << 1 | 1 << 2 | 1 << 5,
        Some(Greater) => 1 << 3 | 1 << 4 | 1 << 5,
    }
}

/// [`OPS_PROG`] for the operand pairs.
fn ops_source(pairs: &[(u64, u64)]) -> String {
    let init = |sel: fn(&(u64, u64)) -> u64| {
        let one = |p: &(u64, u64)| format!("{{.w = {{{}}}}}", words(&[sel(p)]));
        pairs.iter().map(one).collect::<Vec<_>>().join(", ")
    };
    OPS_PROG
        .replace("@N@", &pairs.len().to_string())
        .replace("@A@", &init(|p| p.0))
        .replace("@B@", &init(|p| p.1))
}

/// `n` operand pairs; a quarter of the second operands nearly opposite or nearly equal to
/// the first.
fn op_pairs(rng: &mut Rng, n: usize) -> Vec<(u64, u64)> {
    let mut pair = || {
        let (a, r, b) = (rng.operand(), rng.next(), rng.operand());
        let near = a ^ ((r >> 3) & 1) << 39 ^ ((r >> 8) & 0xFF);
        (a, if r % 4 == 0 { near } else { b })
    };
    (0..n).map(|_| pair()).collect()
}

/// `sir::arith`'s results of the 40-bit outputs of [`OPS_PROG`] for one operand pair.
fn sir_f40(x: u64, y: u64) -> [(&'static str, u64); 10] {
    let m = FMode::EXT;
    [
        ("_o_add", arith::fadd(x, y, m)),
        ("_o_sub", arith::fsub(x, y, m)),
        ("_o_mul", arith::fmul(x, y, m)),
        ("_o_div", arith::fdiv(x, y, m)),
        ("_o_mac", arith::fadd(arith::fmul(x, y, m), y, m)),
        ("_o_msub", arith::fsub(arith::fmul(x, x, m), y, m)),
        ("_o_sqrt", arith::fsqrt(x, m)),
        ("_o_neg", arith::fneg(x, Boundary::B40)),
        ("_o_abs", arith::fabs(x, Boundary::B40)),
        (
            "_o_flt",
            arith::ffloat((x >> 8) as u32 as i32, 0, Round::Nearest),
        ),
    ]
}

/// `sir::arith`'s results of the one-word outputs: the comparisons, the conversion to float
/// unless x is a NaN, and the conversion to int inside the int range (it saturates outside).
fn sir_words(x: u64, y: u64) -> Vec<(&'static str, u32)> {
    let mut v = vec![("_o_cmp", cmp_bits(x, y))];
    if !is_nan(x) {
        v.push(("_o_f", arith::f40_to_32(arith::frnd(x, Round::Nearest))));
    }
    if (x >> 31) & 0xFF < 127 + 31 {
        v.push((
            "_o_int",
            arith::ffix(x, 0, FixMode::new(true, false, FMode::EXT)),
        ));
    }
    v
}

/// The outputs of pair `k` of a run of [`OPS_PROG`] that differ from `sir::arith`.
fn ops_differences(r: &mut Ran, k: u32, (x, y): (u64, u64)) -> Vec<String> {
    let mut bad = Vec::new();
    for (name, want) in sir_f40(x, y) {
        let got = r.f40(name, k);
        let same = got == want || is_nan(got) && is_nan(want);
        bad.extend((!same).then(|| {
            format!("{name}({x:#012x}, {y:#012x}): simulator {got:#012x}, sir {want:#012x}")
        }));
    }
    for (name, want) in sir_words(x, y) {
        let got = r.word(name, k);
        bad.extend((got != want).then(|| {
            format!("{name}({x:#012x}, {y:#012x}): simulator {got:#010x}, sir {want:#010x}")
        }));
    }
    bad
}

/// The differences of one run of [`OPS_PROG`] on a processor.
fn ops_run(pairs: &[(u64, u64)], cpu: Cpu) -> Vec<String> {
    let mut r = run(&ops_source(pairs), &opts_of(cpu)).unwrap();
    let all = pairs.iter().enumerate();
    all.flat_map(|(k, &p)| ops_differences(&mut r, k as u32, p))
        .collect()
}

/// The 40-bit operations sharc-cc compiles (sum, difference, product, quotient, the multiply
/// and add pairs, square root, negation, absolute value, conversions, comparisons) give
/// `sir::arith`'s results in the simulator: the model of the host tests is the chip's.
// TRLC-LINKS: REQ-TC-1480
#[test]
fn model_operations_equal_the_simulator() {
    let mut rng = Rng(0x40_5eed_1357);
    let mut bad = Vec::new();
    for _ in 0..4 {
        let pairs = op_pairs(&mut rng, 384);
        for (cpu, cpu_name) in CPUS {
            bad.extend(
                ops_run(&pairs, cpu)
                    .into_iter()
                    .map(|d| format!("{cpu_name} {d}")),
            );
        }
    }
    assert!(
        bad.is_empty(),
        "{} differences, first: {:#?}",
        bad.len(),
        &bad[..bad.len().min(8)]
    );
}

/// A function under test: the harness name, the C function of the `double` arguments
/// (`w_sin` and `w_cos` are the two results of `sincos`), whether it takes two, and the range
/// of typical arguments.
struct Fun {
    name: &'static str,
    c: &'static str,
    binary: bool,
    typical: (f64, f64),
}

const fn un(name: &'static str, c: &'static str, typical: (f64, f64)) -> Fun {
    Fun {
        name,
        c,
        binary: false,
        typical,
    }
}

const fn bi(name: &'static str, c: &'static str, typical: (f64, f64)) -> Fun {
    Fun {
        name,
        c,
        binary: true,
        typical,
    }
}

const FNS: &[Fun] = &[
    un("exp", "exp", (-10.0, 10.0)),
    un("exp2", "exp2", (-10.0, 10.0)),
    un("exp10", "exp10", (-5.0, 5.0)),
    un("expm1", "expm1", (-2.0, 2.0)),
    un("log", "log", (0.01, 100.0)),
    un("log2", "log2", (0.01, 100.0)),
    un("log10", "log10", (0.01, 100.0)),
    un("log1p", "log1p", (-0.5, 10.0)),
    un("sin", "sin", (-6.3, 6.3)),
    un("cos", "cos", (-6.3, 6.3)),
    un("tan", "tan", (-6.3, 6.3)),
    un("sincos_s", "w_sin", (-6.3, 6.3)),
    un("sincos_c", "w_cos", (-6.3, 6.3)),
    un("cbrt", "cbrt", (-100.0, 100.0)),
    un("sqrt", "sqrt", (0.0, 100.0)),
    un("sinpi", "sinpi", (-4.0, 4.0)),
    un("cospi", "cospi", (-4.0, 4.0)),
    un("sinh", "sinh", (-5.0, 5.0)),
    un("cosh", "cosh", (-5.0, 5.0)),
    un("tanh", "tanh", (-3.0, 3.0)),
    un("asinh", "asinh", (-100.0, 100.0)),
    un("acosh", "acosh", (1.0, 100.0)),
    un("atanh", "atanh", (-1.0, 1.0)),
    bi("pow", "pow", (0.1, 10.0)),
    bi("hypot", "hypot", (-100.0, 100.0)),
];

/// An f64 as the nearest 40-bit pattern (round to nearest even at 32 bits).
fn to40(x: f64) -> u64 {
    if x == 0.0 {
        return 0;
    }
    let b = x.to_bits();
    let (s, e, f) = (
        b >> 63,
        ((b >> 52) & 0x7FF) as i32 - 1023,
        (b & ((1 << 52) - 1)) | 1 << 52,
    );
    arith::fround_int(
        if s == 1 { -(f as i128) } else { f as i128 },
        e - 52,
        FMode::EXT,
    )
}

/// The exact value of a 40-bit pattern.
fn from40(v: u64) -> f64 {
    let e = ((v >> 31) & 0xFF) as i32;
    let sign = if v >> 39 & 1 == 1 { -1.0 } else { 1.0 };
    match e {
        0 => 0.0 * sign,
        255 if v & 0x7FFF_FFFF != 0 => f64::NAN,
        255 => f64::INFINITY * sign,
        _ => sign * ((v & 0x7FFF_FFFF) | 0x8000_0000) as f64 * 2f64.powi(e - 127 - 31),
    }
}

const SPECIALS: &[u64] = &[
    0x00_0000_0000,
    0x80_0000_0000,
    0x7F_8000_0000,
    0xFF_8000_0000,
    0xFF_FFFF_FFFF,
    0x7F_C000_0000,
    0x3F_8000_0000,
    0xBF_8000_0000,
    0x00_8000_0000,
    0x80_8000_0000,
    0x7F_7FFF_FFFF,
    0xFF_7FFF_FFFF,
    0x00_0000_0001,
    0x00_4000_0000,
    0x3F_8000_0001,
    0x3F_7FFF_FFFF,
    0x40_0000_0000,
    0x3F_0000_0000,
    0x42_B171_E9FF,
    0xC2_AEAC_4F00,
    0x43_0000_0000,
    0xC2_FC00_0000,
    0x3F_490F_DAA2,
    0x40_490F_DAA2,
    0x44_C800_0000,
    0x44_C7FF_FFFF,
    0x5F_0000_0000,
    0x7E_ead2_2c36 & 0xFF_FFFF_FFFF,
    // 1/4, 12.5, 90, 2^-17, 2^20, 2^29, 2^31 and 3/2: where the hyperbolic functions and
    // sinpi, cospi branch
    0x3E_8000_0000,
    0x41_4800_0000,
    0x42_B400_0000,
    0x37_0000_0000,
    0x49_8000_0000,
    0x4E_0000_0000,
    0x4F_0000_0000,
    0x3F_C000_0000,
    0xBE_8000_0000,
    0xC1_4800_0000,
    0x4E_0000_0003,
    0x4E_8000_0001,
];

/// A value of the function's typical range, from a random word.
fn typical_value(f: &Fun, r: u64) -> f64 {
    f.typical.0 + (f.typical.1 - f.typical.0) * (r >> 11) as f64 / (1u64 << 53) as f64
}

/// A first argument: any operand, one of the typical range, or one of 64 times that range.
fn class_arg(f: &Fun, rng: &mut Rng) -> u64 {
    let r = rng.next();
    match r % 4 {
        0 => rng.operand(),
        1 => to40(typical_value(f, r) * 64.0),
        _ => to40(typical_value(f, r)),
    }
}

/// A second argument (zero for a unary function): any operand, a small integer, or one of
/// the typical range.
fn class_arg2(f: &Fun, rng: &mut Rng) -> u64 {
    let r = rng.next();
    match (f.binary, r % 4) {
        (false, _) => 0,
        (true, 0) => rng.operand(),
        (true, 1) => to40(((r >> 8) % 41) as f64 - 20.0),
        _ => to40(typical_value(f, r)),
    }
}

/// Arguments of every class for `f`: the specials (as both arguments), encodings of any
/// exponent, and arguments inside the function's own range, where its branches are.
fn class_inputs(f: &Fun, n: usize, seed: u64) -> Vec<(u64, u64)> {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15 ^ seed);
    let second = |i: usize| SPECIALS[(i * 7 + 3) % SPECIALS.len()] * f.binary as u64;
    let mut v: Vec<(u64, u64)> = SPECIALS
        .iter()
        .enumerate()
        .map(|(i, &a)| (a, second(i)))
        .collect();
    while v.len() < n {
        let a = class_arg(f, &mut rng);
        v.push((a, class_arg2(f, &mut rng)));
    }
    v
}

/// Arguments of one run of [`all_functions_program`].
const CHUNK: usize = 512;

/// One program for every function of [`FNS`]: the test writes the function's index to `sel`,
/// the number of arguments to `count` and the arguments to `in0` and `in1` (two words per
/// 40-bit value) in the loaded image, and the program stores the results in `out`. The
/// functions are called through a table, so each call is the library's function. One link
/// per processor serves every function and argument set (the link compiles the run-time
/// library and the 40-bit libm).
fn all_functions_program() -> String {
    let table = |binary: bool| {
        FNS.iter()
            .filter(|f| f.binary == binary)
            .map(|f| f.c)
            .collect::<Vec<_>>()
            .join(", ")
    };
    format!(
        "#include <math.h>\n\
         #define N {CHUNK}\n\
         typedef union {{ double d; unsigned w[2]; }} dw;\n\
         static double w_sin(double x) {{ double s, c; sincos(x, &s, &c); return s; }}\n\
         static double w_cos(double x) {{ double s, c; sincos(x, &s, &c); return c; }}\n\
         static double (*const f1[])(double) = {{ {u} }};\n\
         static double (*const f2[])(double, double) = {{ {b} }};\n\
         #define N1 ((int)(sizeof f1 / sizeof f1[0]))\n\
         volatile int sel = 1, count = 1;\n\
         unsigned in0[2 * N] = {{ 1 }};\n\
         unsigned in1[2 * N] = {{ 1 }};\n\
         double out[N];\n\
         int main(void)\n{{\n    int f = sel, n = count;\n    for (int i = 0; i < n; i++) {{\n\
                 dw x, y;\n        x.w[0] = in0[2 * i]; x.w[1] = in0[2 * i + 1];\n\
                 y.w[0] = in1[2 * i]; y.w[1] = in1[2 * i + 1];\n\
                 out[i] = f < N1 ? f1[f](x.d) : f2[f - N1](x.d, y.d);\n    }}\n    return 7;\n}}\n",
        u = table(false),
        b = table(true)
    )
}

/// The executable of [`all_functions_program`] for a processor, linked once per process.
fn linked(cpu: Cpu) -> Result<&'static sharc_obj::Object, String> {
    static EXE: [std::sync::OnceLock<Result<sharc_obj::Object, String>>; 2] =
        [std::sync::OnceLock::new(), std::sync::OnceLock::new()];
    EXE[cpu.has_dp() as usize]
        .get_or_init(|| {
            let o = opts40(cpu);
            let asm = sharc_cc::driver::to_asm(&all_functions_program(), "t.c", &o)?;
            let obj = sharc_cc::driver::assemble(&asm, "t.c", &o)?;
            Ok(sharc_cc::driver::link(vec![("t.c".into(), obj)], &o)?.exe)
        })
        .as_ref()
        .map_err(|e| e.clone())
}

/// The loaded image of [`all_functions_program`] in a fresh simulator.
struct Image {
    s: sharc::Sharc,
    exe: &'static sharc_obj::Object,
}

impl Image {
    fn load(cpu: Cpu) -> Result<Image, String> {
        let exe = linked(cpu)?;
        Ok(Image {
            s: simrun::load(exe)?,
            exe,
        })
    }

    fn sym(&self, name: &str) -> Result<u32, String> {
        let s = self.exe.symbols.iter().find(|x| x.name == name);
        s.map(|x| x.value).ok_or(format!("no symbol {name}"))
    }

    fn poke(&mut self, addr: u32, v: u32) {
        assert!(
            self.s.side.dma_write(addr, sharc::Width::W32, v as u64),
            "cannot write {addr:#x}"
        );
    }

    /// Writes the two words of a 40-bit value (docs/abi.md).
    fn poke40(&mut self, addr: u32, v: u64) {
        self.poke(addr, (v >> 8) as u32);
        self.poke(addr + 1, (v & 0xFF) as u32);
    }

    fn peek(&mut self, addr: u32) -> u64 {
        simrun::read_dm32(&mut self.s, addr).unwrap() as u64
    }

    /// Runs from `_start` until the core idles; returns the cycles.
    fn run(&mut self) -> Result<u64, String> {
        self.s.core.pc = self.sym("_start")?;
        let mut bus = sharc::NullBus;
        let (mut steps, mut cycles) = (0u64, 0u64);
        while !self.s.core.idle {
            steps += 1;
            let step = self.s.step(&mut bus);
            cycles +=
                step.map_err(|e| format!("stopped: {:?} at {:#x}", e, self.s.core.pc))? as u64;
            if steps > 50_000_000 {
                return Err(format!("timeout at pc {:#x}", self.s.core.pc));
            }
        }
        Ok(cycles)
    }
}

/// The index of `f` in the table of its arity; the binary table follows the unary one.
fn table_index(f: &Fun) -> usize {
    let same = |g: &&Fun| g.binary == f.binary;
    let unary = FNS.iter().filter(|g| !g.binary).count();
    FNS.iter()
        .filter(same)
        .position(|g| g.name == f.name)
        .unwrap()
        + unary * f.binary as usize
}

/// The simulator's results of `f` on `args` (at most [`CHUNK`]), and the cycles of the run.
fn simulate(f: &Fun, args: &[(u64, u64)], cpu: Cpu) -> Result<(Vec<u64>, u64), String> {
    assert!(args.len() <= CHUNK);
    let mut im = Image::load(cpu)?;
    let (sel, count, exit) = (
        im.sym("_sel")?,
        im.sym("_count")?,
        im.sym("__sharc_exit_code")?,
    );
    let (in0, in1, out) = (im.sym("_in0")?, im.sym("_in1")?, im.sym("_out")?);
    im.poke(sel, table_index(f) as u32);
    im.poke(count, args.len() as u32);
    for (k, &(a, b)) in (0u32..).zip(args) {
        im.poke40(in0 + 2 * k, a);
        im.poke40(in1 + 2 * k, b);
    }
    let cycles = im.run().map_err(|e| format!("{}: {e}", f.name))?;
    if im.peek(exit) != 7 {
        return Err(format!("{}: exit code {}", f.name, im.peek(exit)));
    }
    let value = |k: u32| im.peek(out + 2 * k) << 8 | (im.peek(out + 2 * k + 1) & 0xFF);
    Ok(((0..args.len() as u32).map(value).collect(), cycles))
}

/// Simulator bits against the host build's.
fn check(f: &Fun, args: &[(u64, u64)], cpu: Cpu) -> Result<(), String> {
    let (got, _) = simulate(f, args, cpu)?;
    let want = libm40host::eval(f.name, args);
    let differs = |k: &usize| got[*k] != want[*k] && !(is_nan(got[*k]) && is_nan(want[*k]));
    let Some(k) = (0..args.len()).find(differs) else {
        return Ok(());
    };
    Err(format!(
        "{}({:#012x}, {:#012x}): simulator {:#012x} ({:e}), host {:#012x} ({:e})",
        f.name,
        args[k].0,
        args[k].1,
        got[k],
        from40(got[k]),
        want[k],
        from40(want[k])
    ))
}

/// Cycles per call of `f` on `args`, the loop and the call through the table included: the
/// run over the arguments against the run over none.
fn cycles_per_call(f: &Fun, args: &[(u64, u64)], cpu: Cpu) -> Result<f64, String> {
    let base = simulate(f, &[], cpu)?.1;
    let with = simulate(f, args, cpu)?.1;
    Ok((with - base) as f64 / args.len() as f64)
}

fn selected(name: &str) -> bool {
    match std::env::var("SHARC_LIBM40_ONLY") {
        Ok(v) => v.split(',').any(|n| n == name),
        Err(_) => true,
    }
}

/// `SHARC_LIBM40_SIM_INPUTS` (default 2048): arguments per function and processor.
fn sim_inputs() -> usize {
    let v = std::env::var("SHARC_LIBM40_SIM_INPUTS").ok();
    v.and_then(|v| v.parse().ok()).unwrap_or(2048)
}

/// 128 arguments of the function's typical range.
fn typical_inputs(f: &Fun) -> Vec<(u64, u64)> {
    let mut rng = Rng(0x7919_1234_5678);
    let mut pair = || {
        let a = to40(typical_value(f, rng.next()));
        (
            a,
            if f.binary {
                to40(typical_value(f, rng.next()))
            } else {
                0
            },
        )
    };
    (0..128).map(|_| pair()).collect()
}

/// Checks `f` on a processor over the arguments of every class and the typical ones;
/// returns its row of the cycles table.
fn function_row(f: &Fun, cpu: Cpu) -> Result<String, String> {
    for chunk in 0..sim_inputs().div_ceil(CHUNK) {
        check(f, &class_inputs(f, CHUNK, chunk as u64), cpu)?;
    }
    let typical = typical_inputs(f);
    check(f, &typical, cpu)?;
    Ok(format!(
        "| {} | {:.0} |\n",
        f.name,
        cycles_per_call(f, &typical, cpu)?
    ))
}

/// Every function, compiled by sharc-cc for `cpu` with `-fdouble=40` and run in the
/// simulator, gives the host build's bits on `SHARC_LIBM40_SIM_INPUTS` arguments from every
/// class; prints the cycles per call on 128 typical arguments.
fn equals_host(cpu: Cpu, cpu_name: &str) {
    let mut fails = Vec::new();
    let mut table = format!("| function | cycles/call (typical), {cpu_name} |\n|---|---|\n");
    for f in FNS.iter().filter(|f| selected(f.name)) {
        match function_row(f, cpu) {
            Ok(row) => table += &row,
            Err(e) => fails.push(format!("{cpu_name}: {e}")),
        }
    }
    eprintln!("{table}");
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

/// The 40-bit functions on the adsp-2146x give the host build's bits.
// TRLC-LINKS: REQ-TC-1487
#[test]
fn simulator_equals_host_adsp2146x() {
    equals_host(CPUS[0].0, CPUS[0].1);
}

/// The 40-bit functions on the adsp-2156x give the host build's bits.
// TRLC-LINKS: REQ-TC-1487
#[test]
fn simulator_equals_host_adsp2156x() {
    equals_host(CPUS[1].0, CPUS[1].1);
}

/// One source of `double` maths for both formats: every value is computed from decimal
/// constants and stored in `out`.
const ACCURACY_PROG: &str = r#"
#include <math.h>
#define N 18
double out[N];
volatile double in[4] = { 0.7, 2.3, 1.1, 12.5 };
int main(void)
{
    double a = in[0], b = in[1], c = in[2], d = in[3];
    out[0] = exp(a);
    out[1] = log(b);
    out[2] = sin(b);
    out[3] = cos(a);
    out[4] = tan(c);
    out[5] = pow(b, c);
    out[6] = sqrt(d);
    out[7] = cbrt(d);
    out[8] = hypot(a, b);
    out[9] = exp2(c) + exp10(a) + expm1(a * 0.001);
    out[10] = log2(d) + log10(d) + log1p(a * 0.001);
    out[11] = sin(a) * sin(a) + cos(a) * cos(a);
    out[12] = exp(log(d));
    out[13] = pow(a, b) * pow(a, -b);
    /* a sum that cancels: the rounding of each term shows */
    out[14] = (exp(a) - 2.0) + (log(b) - 0.8) + (sin(d) + 0.07);
    /* a short iteration: x <- cos x */
    double x = a;
    for (int k = 0; k < 20; k++)
        x = cos(x);
    out[15] = x;
    out[16] = sinh(a) + cosh(c) + tanh(b);
    out[17] = sinpi(a * 0.25) + cospi(a * 0.25);
    return 7;
}
"#;

/// The exact results of [`ACCURACY_PROG`] to binary64.
fn accuracy_reference() -> Vec<f64> {
    let (a, b, c, d) = (0.7f64, 2.3f64, 1.1f64, 12.5f64);
    let mut x = a;
    for _ in 0..20 {
        x = x.cos();
    }
    vec![
        a.exp(),
        b.ln(),
        b.sin(),
        a.cos(),
        c.tan(),
        b.powf(c),
        d.sqrt(),
        d.cbrt(),
        a.hypot(b),
        c.exp2() + 10f64.powf(a) + (a * 0.001).exp_m1(),
        d.log2() + d.log10() + (a * 0.001).ln_1p(),
        1.0,
        d,
        1.0,
        (a.exp() - 2.0) + (b.ln() - 0.8) + (d.sin() + 0.07),
        x,
        a.sinh() + c.cosh() + b.tanh(),
        (a * 0.25 * std::f64::consts::PI).sin() + (a * 0.25 * std::f64::consts::PI).cos(),
    ]
}

/// The relative errors of [`ACCURACY_PROG`]'s results on a processor: (built with
/// `-fdouble=32`, built with `-fdouble=40`) per result.
fn relative_errors(cpu: Cpu) -> Vec<(f64, f64)> {
    let mut r40 = run(ACCURACY_PROG, &opts40(cpu)).unwrap();
    let mut r32 = run(ACCURACY_PROG, &opts_of(cpu)).unwrap();
    let error = |(k, w): (u32, f64)| {
        let v40 = from40(r40.f40("_out", k));
        let v32 = f32::from_bits(r32.word("_out", k)) as f64;
        (((v32 - w) / w).abs(), ((v40 - w) / w).abs())
    };
    (0u32..).zip(accuracy_reference()).map(error).collect()
}

/// One source using `double` maths, built with `-fdouble=32` and with `-fdouble=40`: every
/// result of the 40-bit build is at least as close to the exact value, and the errors are
/// two orders of magnitude smaller over all.
// TRLC-LINKS: REQ-TC-1488
#[test]
fn double_maths_is_more_accurate_with_fdouble_40() {
    for (cpu, cpu_name) in CPUS {
        let errs = relative_errors(cpu);
        for (k, (e32, e40)) in errs.iter().enumerate() {
            eprintln!("{cpu_name} out[{k}]: relative error {e32:.2e} (32), {e40:.2e} (40)");
        }
        let worse: Vec<usize> = (0..errs.len()).filter(|&k| errs[k].1 > errs[k].0).collect();
        assert!(
            worse.is_empty(),
            "{cpu_name}: less accurate with -fdouble=40: out{worse:?}"
        );
        let (sum32, sum40) = errs.iter().fold((0.0, 0.0), |s, e| (s.0 + e.0, s.1 + e.1));
        assert!(
            sum40 * 100.0 < sum32,
            "{cpu_name}: errors {sum40:e} (40), {sum32:e} (32)"
        );
    }
}

/// Maths in the type `@T@` with the functions of suffix `@S@`, on arguments every format holds
/// exactly.
const LONG_DOUBLE_PROG: &str = r#"
#include <math.h>
#define N 8
@T@ out[N];
volatile @T@ in[2] = { 0.75, 2.5 };
int main(void)
{
    @T@ a = in[0], b = in[1], s, c;
    out[0] = exp@S@(a);
    out[1] = log@S@(b);
    out[2] = pow@S@(b, a);
    sincos@S@(b, &s, &c);
    out[3] = s;
    out[4] = c;
    out[5] = sqrt@S@(b) + fabs@S@(-a);
    out[6] = tan@S@(a);
    out[7] = cbrt@S@(b) + hypot@S@(a, b);
    return 7;
}
"#;

/// The outputs of [`LONG_DOUBLE_PROG`] in the type `t` with the functions of suffix `s`:
/// `words` words of memory each.
fn long_double_out(ts: (&str, &str), o: &Opts, words: u32) -> Vec<u64> {
    let src = LONG_DOUBLE_PROG.replace("@T@", ts.0).replace("@S@", ts.1);
    let mut r = run(&src, o).unwrap();
    let mut one = |k: u32| match words {
        1 => r.word("_out", k) as u64,
        _ => r.f40("_out", k),
    };
    (0..8).map(&mut one).collect()
}

/// The host build's results of [`LONG_DOUBLE_PROG`] in the 40-bit format.
fn long_double_host() -> Vec<u64> {
    let (a, b) = (to40(0.75), to40(2.5));
    let host = |name: &str, x: u64, y: u64| libm40host::eval(name, &[(x, y)])[0];
    let m = FMode::EXT;
    vec![
        host("exp", a, 0),
        host("log", b, 0),
        host("pow", b, a),
        host("sincos_s", b, 0),
        host("sincos_c", b, 0),
        arith::fadd(arith::fsqrt(b, m), a, m),
        host("tan", a, 0),
        arith::fadd(host("cbrt", b, 0), host("hypot", a, b), m),
    ]
}

/// The `long double` names of `<math.h>` are the float functions where `long double` has 32
/// bits (the float names' bits) and the 40-bit functions where it has 40 bits, with
/// `-flong-double=40` and with `-fdouble=40` (the host build's bits).
// TRLC-LINKS: REQ-TC-1513
#[test]
fn long_double_maths_follows_its_format() {
    let want40 = long_double_host();
    let ld = ("long double", "l");
    for (cpu, cpu_name) in CPUS {
        let float = long_double_out(("float", "f"), &opts_of(cpu), 1);
        assert_eq!(
            long_double_out(ld, &opts_of(cpu), 1),
            float,
            "{cpu_name}: 32 bits"
        );
        let ld40 = Opts {
            long_double: Some(FloatFormat::F40),
            ..opts_of(cpu)
        };
        for (what, o) in [("-flong-double=40", ld40), ("-fdouble=40", opts40(cpu))] {
            assert_eq!(long_double_out(ld, &o, 2), want40, "{cpu_name} {what}");
        }
    }
}

/// The 40-bit functions `<math.h>` names that the 40-bit libm members of this file's tests
/// do not define: none. A name listed here would be one a program can call and not link.
const NOT_PROVIDED: &[&str] = &[
    // the exact functions and the inverse trigonometric ones: another set of sources
    "fabs",
    "copysign",
    "fmin",
    "fmax",
    "fdim",
    "trunc",
    "floor",
    "ceil",
    "round",
    "rint",
    "nearbyint",
    "lrint",
    "lround",
    "modf",
    "frexp",
    "ldexp",
    "scalbn",
    "scalbln",
    "logb",
    "ilogb",
    "fmod",
    "remainder",
    "nextafter",
    "atan",
    "atan2",
    "asin",
    "acos",
];

/// The names `<math.h>` maps to a 40-bit function: `#define NAME __sharc_NAME40`, and the
/// same for the long double name `NAMEl`.
fn mapped_names(math: &'static str) -> std::collections::BTreeSet<&'static str> {
    let mapping = |l: &'static str| {
        let mut w = l.strip_prefix("#define ")?.split_whitespace();
        let (name, sym) = (w.next()?, w.next()?);
        let base = sym.strip_prefix("__sharc_")?.strip_suffix("40")?;
        let names_it = name == base || name.strip_suffix('l') == Some(base);
        (names_it && w.next().is_none()).then_some(base)
    };
    math.lines().filter_map(mapping).collect()
}

/// The symbols the 40-bit libm members define for a processor.
fn defined_symbols(cpu: Cpu) -> std::collections::BTreeSet<String> {
    let members = sharc_cc::driver::libm_f40_objects(cpu).unwrap();
    let symbols = members.iter().flat_map(|(_, o)| &o.symbols);
    let defined = symbols.filter(|s| s.section != sharc_obj::SymSection::Undef);
    defined.map(|s| s.name.clone()).collect()
}

/// Every `__sharc_<name>40` function `<math.h>` maps a double or long double name to is
/// defined by a 40-bit libm member, on both processors, but for the names of
/// [`NOT_PROVIDED`], which must not be defined (so the list cannot go stale).
// TRLC-LINKS: REQ-TC-1487
#[test]
fn every_mapped_function_is_provided() {
    let mapped = mapped_names(cfront::headers::builtin_header("math.h").unwrap());
    assert!(mapped.len() >= 51 && mapped.contains("atanh"), "{mapped:?}");
    for (cpu, cpu_name) in CPUS {
        let defined = defined_symbols(cpu);
        for base in &mapped {
            let has = defined.contains(&format!("___sharc_{base}40"));
            assert_eq!(
                has,
                !NOT_PROVIDED.contains(base),
                "{cpu_name}: __sharc_{base}40 defined: {has}"
            );
        }
    }
}

/// Whether a link symbol has the form of a 40-bit libm function's.
fn has_f40_form(name: &str) -> bool {
    name.starts_with("___sharc_") && name.ends_with("40")
}

/// The driver compiles the 40-bit members only for a symbol they define: every such symbol
/// of the compiled members is recognised, and nothing else is, neither the members' other
/// symbols and references nor the `*40` helpers of the run-time and C libraries.
// TRLC-LINKS: REQ-TC-1487
#[test]
fn only_the_members_functions_ask_for_the_40_bit_library() {
    use libsharc_rt::libm_f40_defines;
    for (cpu, cpu_name) in CPUS {
        let members = sharc_cc::driver::libm_f40_objects(cpu).unwrap();
        let defined = defined_symbols(cpu);
        assert!(
            defined.iter().any(|n| has_f40_form(n)),
            "{cpu_name}: {defined:?}"
        );
        for s in members.iter().flat_map(|(_, o)| &o.symbols) {
            let theirs = has_f40_form(&s.name) && defined.contains(&s.name);
            assert_eq!(libm_f40_defines(&s.name), theirs, "{cpu_name}: {}", s.name);
        }
    }
    let others = [
        "___sharc_fdiv40",
        "___sharc_fsqrt40",
        "__sharc_fdiv40",
        "__sharc_fsqrt40",
        "___sharc_strtod40",
        "___sharc_vsnprintf40",
        "___sharc_40",
        "_exp40",
        "",
    ];
    for name in others {
        assert!(!libm_f40_defines(name), "{name}");
    }
}

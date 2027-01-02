// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The C run-time helpers (libsharc-rt rt.c), compiled by sharc-cc and run in the `sharc`
//! simulator, must compute exactly the bits the `sir` interpreter defines.

mod simrun;
use sir::interp::Val;
use sir::Type;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn word(&mut self) -> u32 {
        let r = self.next();
        match r % 7 {
            0 => [0u32, 1, u32::MAX, 0x8000_0000, 0x7FFF_FFFF, 2, 3][(r >> 8) as usize % 7],
            1 => (r >> 16) as u32 % 1000,
            2 => (r >> 20) as u32 >> ((r >> 4) % 32),
            3 => {
                let f = [
                    0.5f32,
                    -1.25,
                    3.0,
                    1e-3,
                    1e10,
                    -7.5e-5,
                    0.0,
                    -0.0,
                    2.0e38,
                    1.0e-37,
                    f32::INFINITY,
                    f32::NAN,
                ];
                f[(r >> 8) as usize % f.len()].to_bits()
            }
            _ => (r >> 13) as u32,
        }
    }
}

/// The levels and processors rt.c is tested at. The driver builds the library at -Os.
const RT_BUILDS: [[&str; 2]; 4] = [
    ["-Os", "-mcpu=adsp-2146x"],
    ["-O2", "-mcpu=adsp-2146x"],
    ["-Os", "-mcpu=adsp-2156x"],
    ["-O2", "-mcpu=adsp-2156x"],
];

fn rt_asm(o: &sharc_cc::driver::Opts) -> String {
    sharc_cc::driver::to_asm(libsharc_rt::RT_C, "rt.c", o).unwrap()
}

/// Dividends around each end of the range and around every divisor at or next to a power of two.
fn division_operands() -> Vec<(u32, u32)> {
    let mut rng = Rng(0x1234_5678_abcd_ef01);
    let mut pairs = Vec::new();
    for k in 0..32 {
        let d = 1u32 << k;
        for y in [d - 1, d, d + 1, d.wrapping_neg(), rng.word()] {
            let dividends = [0, 0x8000_0000, u32::MAX, y.wrapping_sub(1), y, rng.word()];
            pairs.extend(dividends.map(|x| (x, y)));
        }
    }
    pairs
}

// TRLC-LINKS: REQ-TC-217
#[test]
fn aligned_word_division() {
    let pairs = division_operands();
    for cpu in ["adsp-2137x", "adsp-21489"] {
        let opts = sharc_cc::driver::parse_args(&[format!("-mcpu={cpu}"), "-Os".into()]).unwrap();
        let asm = rt_asm(&opts);
        for name in [
            "__sharc_udiv",
            "__sharc_urem",
            "__sharc_sdiv",
            "__sharc_srem",
        ] {
            let linked = simrun::build_for(&asm, name, opts.cpu).unwrap();
            pairs.iter().for_each(|&(x, y)| {
                let want = host(name, &[Val::W(x), Val::W(y)]).0;
                let got = simrun::run(&linked, &[x, y, 0], 0).unwrap().0;
                assert_eq!(got, want, "{cpu} {name}({x:#x}, {y:#x})");
            });
        }
    }
}

fn host(name: &str, args: &[Val]) -> (u32, u32) {
    let empty = sir::Module::default();
    let mut it = sir::Interp::new(&empty);
    sharc_cc::legalize::host_helpers(&mut it);
    match it.call(name, args).unwrap() {
        Some(Val::W(w)) => (w, 0),
        Some(Val::D(d)) => (d as u32, (d >> 32) as u32),
        r => panic!("{:?}", r),
    }
}

/// A run-time helper: its name, parameter types and whether it returns two words.
type Helper = (&'static str, &'static [Type], bool);

const HELPERS: &[Helper] = &[
    ("__sharc_udiv", &[Type::U32, Type::U32], false),
    ("__sharc_urem", &[Type::U32, Type::U32], false),
    ("__sharc_sdiv", &[Type::I32, Type::I32], false),
    ("__sharc_srem", &[Type::I32, Type::I32], false),
    ("__sharc_mul64", &[Type::U64, Type::U64], true),
    ("__sharc_udiv64", &[Type::U64, Type::U64], true),
    ("__sharc_urem64", &[Type::U64, Type::U64], true),
    ("__sharc_sdiv64", &[Type::I64, Type::I64], true),
    ("__sharc_srem64", &[Type::I64, Type::I64], true),
    ("__sharc_shl64", &[Type::U64, Type::I32], true),
    ("__sharc_lshr64", &[Type::U64, Type::I32], true),
    ("__sharc_ashr64", &[Type::I64, Type::I32], true),
    ("__sharc_scmp64", &[Type::I64, Type::I64], false),
    ("__sharc_ucmp64", &[Type::U64, Type::U64], false),
    ("__sharc_fdiv", &[Type::F32, Type::F32], false),
    ("__sharc_fsqrt", &[Type::F32], false),
    ("__sharc_l2f", &[Type::I64], false),
    ("__sharc_ul2f", &[Type::U64], false),
    ("__sharc_f2l", &[Type::F32], true),
    ("__sharc_f2ul", &[Type::F32], true),
    ("__sharc_uq2f", &[Type::UQ32], false),
    ("__sharc_f2uq", &[Type::F32], false),
];

/// Random arguments of the types `tys` of helper `name` (shift counts of the 64-bit
/// helpers below 80).
// TRLC-LINKS: REQ-TC-052, REQ-TC-217
fn rand_args(rng: &mut Rng, name: &str, tys: &[Type]) -> Vec<Val> {
    tys.iter()
        .map(|t| match t {
            Type::U64 | Type::I64 => {
                let hi = if rng.next().is_multiple_of(3) {
                    0
                } else {
                    rng.word()
                };
                Val::D((hi as u64) << 32 | rng.word() as u64)
            }
            Type::I32 if tys.len() == 2 && name.contains("64") => Val::W(rng.word() % 80),
            _ => Val::W(rng.word()),
        })
        .collect()
}

/// The compiled run-time library, its processor and the number of random cases per helper.
struct RtRun<'a> {
    asm: &'a str,
    cpu: sharc_isa::target::Cpu,
    n: usize,
}

/// The mismatches of helper `h` in the simulator against the interpreter on `run.n`
/// random cases.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070, REQ-TC-217
fn helper_fails(run: &RtRun, h: &Helper, rng: &mut Rng) -> Vec<String> {
    let (name, tys, wide) = *h;
    let l = simrun::build_for(run.asm, name, run.cpu).unwrap_or_else(|e| panic!("{}", e));
    let mut fails = Vec::new();
    let powers = matches!(
        name,
        "__sharc_udiv" | "__sharc_urem" | "__sharc_sdiv" | "__sharc_srem"
    );
    let edges = [1, 8, (-8i32) as u32, 1 << 31]
        .into_iter()
        .filter(|_| powers)
        .map(|d| vec![Val::W((-19i32) as u32), Val::W(d)]);
    for args in edges.chain((0..run.n).map(|_| rand_args(rng, name, tys))) {
        let want = host(name, &args);
        let (w, nstack) = simrun::layout(&args, tys, tys.len());
        let (r0, r1, _, _) =
            simrun::run(&l, &w, nstack).unwrap_or_else(|e| panic!("{} {:?}: {}", name, args, e));
        let got = (r0, if wide { r1 } else { 0 });
        if got != want {
            fails.push(format!(
                "{}({:x?}) = {:x?}, want {:x?}",
                name, args, got, want
            ));
        }
    }
    fails
}

/// Every helper of rt.c compiled at -Os and -O2 for both processors, on random arguments.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070, REQ-TC-217
#[test]
fn runtime_helpers_match_interpreter() {
    let n: usize = std::env::var("SHARC_RT_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(40);
    let mut rng = Rng(0x2545_F491_4F6C_DD1D);
    for flags in RT_BUILDS {
        let o = sharc_cc::driver::parse_args(&flags.map(String::from)).unwrap();
        let asm = rt_asm(&o);
        let run = RtRun {
            asm: &asm,
            cpu: o.cpu,
            n,
        };
        let fails: Vec<String> = HELPERS
            .iter()
            .flat_map(|h| helper_fails(&run, h, &mut rng))
            .collect();
        assert!(
            fails.is_empty(),
            "{flags:?}: {} mismatches:\n{}",
            fails.len(),
            fails[..fails.len().min(30)].join("\n")
        );
    }
}

/// The 40-bit value nearest to `v` (ties to even), negated if `negative`.
fn f40_of_int(negative: bool, v: u64) -> u64 {
    if v == 0 {
        return 0;
    }
    let exponent = u64::from(63 - v.leading_zeros());
    // the leading one at bit 63; the significand is the upper 32 bits
    let aligned = v << (63 - exponent);
    let (kept, rest) = (aligned >> 32, aligned & 0xFFFF_FFFF);
    let up = rest > 1 << 31 || (rest == 1 << 31 && kept & 1 == 1);
    // a carry out of the significand goes into the exponent
    let magnitude = ((126 + exponent) << 31) + kept + u64::from(up);
    (u64::from(negative) << 39) | magnitude
}

/// The conversions of 64-bit integers to `__f40`, on powers of two, their neighbours, ties
/// and random values, with rt40.c compiled at -Os and -O2 for both processors.
// TRLC-LINKS: REQ-TC-1464
#[test]
fn wide_integers_convert_to_the_nearest_f40() {
    let mut rng = Rng(0x40B1_7000_0000_0005);
    let edges = (0..64).flat_map(|k| [1u64 << k, (1 << k) - 1, (1 << k) | 1, (3 << k) >> 1]);
    let ties = (0..32).map(|k| (0x1_8000_0001u64 << k) | (1 << k >> 1));
    let random = (0..200).map(|k| rng.next() >> (k % 60));
    let xs: Vec<u64> = edges.chain(ties).chain(random).collect();
    let n = xs.len();
    let halves: Vec<u32> = xs
        .iter()
        .flat_map(|x| [*x as u32, (x >> 32) as u32])
        .collect();
    let src = format!(
        "{}\nunsigned x[{}] = {{ {} }};\n__f40 u[{n}], i[{n}];\nint go(void) {{ for (int k = 0; k < {n}; k++) {{ u64 v = (u64)x[2 * k + 1] << 32 | x[2 * k]; u[k] = _sharc_ul2x(v); i[k] = _sharc_l2x((i64)v); }} return 0; }}\n",
        libsharc_rt::RT40_C,
        2 * n,
        words(&halves)
    );
    for flags in RT_BUILDS {
        let o = sharc_cc::driver::parse_args(&flags.map(String::from)).unwrap();
        let asm = sharc_cc::driver::to_asm(&src, "rt40.c", &o).unwrap() + &rt_asm(&o);
        let l = simrun::build_for(&asm, "_go", o.cpu).unwrap();
        let (_, _, _, s) = simrun::run(&l, &[], 0).unwrap();
        let read = |name: &str, k: u32| {
            let at = l.sym(name) + 2 * k;
            [at, at + 1].map(|a| s.read_dm32(a).unwrap())
        };
        for (k, x) in (0u32..).zip(&xs) {
            let signed = *x as i64;
            let want = [
                f40_of_int(false, *x),
                f40_of_int(signed < 0, signed.unsigned_abs()),
            ];
            let want = want.map(sir::arith::f40_words);
            assert_eq!([read("_u", k), read("_i", k)], want, "{flags:?}: {x:#x}");
        }
    }
}

/// Words as a C initializer list.
// TRLC-LINKS: REQ-TC-052
fn words(v: &[u32]) -> String {
    v.iter()
        .map(|x| format!("0x{:X}u", x))
        .collect::<Vec<_>>()
        .join(", ")
}

/// A normal float of random sign, significand and exponent.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn rand_normal(r: &mut Rng) -> u32 {
    (r.next() as u32 & 0x807F_FFFF) | (((r.next() % 254) as u32 + 1) << 23)
}

/// Every pair of special and boundary operands of the division test.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn special_pairs() -> Vec<(u32, u32)> {
    let specials = [
        0u32,
        0x8000_0000,
        1,
        0x3F80_0000,
        0xBF80_0000,
        0x7F7F_FFFF,
        0x0080_0000,
        0x7F80_0000,
        0xFF80_0000,
        0x7FC0_0000,
        0x3FFF_FFFF,
        0x3F80_0001,
        0x4040_0000,
        0x3EAA_AAAB,
    ];
    specials
        .iter()
        .flat_map(|a| specials.iter().map(move |b| (*a, *b)))
        .collect()
}

/// A random division: a normal dividend over a random normal divisor, or (one in four) a
/// divisor with the dividend's significand +-small (quotient near 1).
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn random_pair(r: &mut Rng) -> (u32, u32) {
    let a = rand_normal(r);
    let b = match r.next() % 4 {
        0 => {
            (a & 0xFF80_0000)
                | ((a & 0x7F_FFFF)
                    .wrapping_add((r.next() % 5) as u32)
                    .wrapping_sub(2)
                    & 0x7F_FFFF)
        }
        _ => rand_normal(r),
    };
    (a, b)
}

/// `__sharc_fdiv` (float division) over many operand pairs in one simulator run, against
/// `sir::arith::fdiv` bit for bit: random significands and exponents, quotients near 1, 2
/// and powers of two, ties, overflow and underflow, specials.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn float_division_many_cases() {
    let mut r = Rng(0xD1F1_5EED_0000_0001);
    let mut pairs = special_pairs();
    for _ in 0..3000 {
        pairs.push(random_pair(&mut r));
    }
    for cpu in ["-mcpu=adsp-2146x", "-mcpu=adsp-2156x", "-mcpu=adsp-21489"] {
        compare_divisions(cpu, &pairs);
    }
    for chunk in pairs.chunks(2048) {
        compare_divisions("-mcpu=adsp-2137x", chunk);
    }
}

/// Runs division on processor `cpu` and compares its quotients of `pairs`.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn compare_divisions(cpu: &str, pairs: &[(u32, u32)]) {
    let n = pairs.len();
    let xa: Vec<u32> = pairs.iter().map(|p| p.0).collect();
    let xb: Vec<u32> = pairs.iter().map(|p| p.1).collect();
    let src = format!(
        "union u {{ unsigned w; float f; }};\nunion u xa[{n}] = {{ {} }};\nunion u xb[{n}] = {{ {} }};\nunsigned q[{n}];\nint main(void) {{ for (int k = 0; k < {n}; k++) {{ union u t; t.f = xa[k].f / xb[k].f; q[k] = t.w; }} return 0; }}\n",
        words(&xa),
        words(&xb)
    );
    let o = sharc_cc::driver::parse_args(&[cpu.into(), "-Os".into()]).unwrap();
    let (_, cycles, s, exe) = simrun::run_c_program_opts(&[("d.c", &src)], &o).unwrap();
    eprintln!(
        "{} divisions: {} cycles ({:.0} per division)",
        n,
        cycles,
        cycles as f64 / n as f64
    );
    let a = exe.symbols.iter().find(|x| x.name == "_q").unwrap().value;
    let m = sir::arith::FMode::ABI;
    for (k, (x, y)) in pairs.iter().enumerate() {
        let want = sir::arith::f40_to_32(sir::arith::fdiv(
            sir::arith::f32_to_40(*x),
            sir::arith::f32_to_40(*y),
            m,
        ));
        let got = s.read_dm32(a + k as u32).unwrap();
        assert_eq!(got, want, "{:08X} / {:08X}", x, y);
    }
}

/// `_sharc_fdiv_special` as rt.c has it, under a name of its own.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn special_source() -> String {
    let from = libsharc_rt::RT_C
        .find("float _sharc_fdiv_special(")
        .unwrap();
    let body = &libsharc_rt::RT_C[from..];
    let body = &body[..body.find("\n}\n").unwrap() + 3];
    format!(
        "typedef unsigned int u32;\ntypedef union {{ float f; u32 u; }} fbits;\n#define F_NAN 0xFFFFFFFFu\nfloat _sharc_fdiv_special(float, float);\n__attribute__((noinline)) {}",
        body.replace("_sharc_fdiv_special", "special")
    )
}

/// Operands of every class that `_sharc_fdiv_special` tells apart: both signs, a biased
/// exponent of 0, 255 or between, a fraction of zero or not.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn division_classes() -> Vec<u32> {
    let exponents = [0u32, 1, 127, 254, 255];
    let fractions = [0u32, 1, 0x40_0000, 0x7F_FFFF];
    let parts = exponents
        .iter()
        .flat_map(|e| fractions.map(|m| (e << 23) | m));
    parts.flat_map(|x| [x, x | (1 << 31)]).collect()
}

/// The quotients of all pairs of `xs` by `function`, compiled with `flags`.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn special_quotients(xs: &[u32], function: &str, flags: [&str; 2]) -> Vec<u32> {
    let n = xs.len();
    let src = format!(
        "{}\nu32 x[{n}] = {{ {} }};\nu32 q[{n}][{n}];\nint main(void) {{ for (int i = 0; i < {n}; i++) for (int k = 0; k < {n}; k++) {{ fbits a, b, r; a.u = x[i]; b.u = x[k]; r.f = {function}(a.f, b.f); q[i][k] = r.u; }} return 0; }}\n",
        special_source(),
        words(xs)
    );
    let o = sharc_cc::driver::parse_args(&flags.map(String::from)).unwrap();
    let (_, _, s, exe) = simrun::run_c_program_opts(&[("s.c", &src)], &o).unwrap();
    let q = exe.symbols.iter().find(|x| x.name == "_q").unwrap().value;
    (0..(n * n) as u32)
        .map(|k| s.read_dm32(q + k).unwrap())
        .collect()
}

/// Compares the quotients of `function` compiled with `flags` with those `sir::arith::fdiv`
/// defines, for every pair of `xs` with a special operand; returns how many there are.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn compare_special(xs: &[u32], function: &str, flags: [&str; 2]) -> usize {
    let is_special = |x: u32| matches!((x >> 23) & 0xFF, 0 | 255);
    let got = special_quotients(xs, function, flags);
    let pairs = xs.iter().flat_map(|a| xs.iter().map(move |b| (*a, *b)));
    let mut compared = 0;
    for ((a, b), got) in pairs.zip(got) {
        if is_special(a) || is_special(b) {
            let [wa, wb] = [a, b].map(sir::arith::f32_to_40);
            let q = sir::arith::fdiv(wa, wb, sir::arith::FMode::ABI);
            let want = sir::arith::f40_to_32(q);
            assert_eq!(got, want, "{function} {flags:?}: {a:08X} / {b:08X}");
            compared += 1;
        }
    }
    compared
}

/// `_sharc_fdiv_special`, the library's own and its source compiled at every level, for
/// both processors, for every pair of classes with a special operand.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn special_division_of_every_class_at_every_level() {
    let xs = division_classes();
    let processors = ["-mcpu=adsp-2146x", "-mcpu=adsp-2156x"];
    let levels = ["-O0", "-O1", "-O2", "-O3", "-Os"];
    let flags = processors
        .iter()
        .flat_map(|cpu| levels.map(|level| [level, *cpu]));
    for f in flags {
        for function in ["special", "_sharc_fdiv_special"] {
            assert_eq!(compare_special(&xs, function, f), 1024);
        }
    }
}

/// The inputs of the square-root test: specials, random significands over the whole
/// exponent range, exact squares and inputs next to a rounding midpoint.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn sqrt_inputs(r: &mut Rng) -> Vec<u32> {
    let mut xs: Vec<u32> = vec![
        0,
        0x8000_0000,
        1,
        0x0080_0000,
        0x0080_0001,
        0x3F80_0000,
        0x4000_0000,
        0x4080_0000,
        0x3F7F_FFFF,
        0x7F7F_FFFF,
        0x7F80_0000,
        0xFF80_0000,
        0x7FC0_0000,
        0xBF80_0000,
        0x4040_0000,
    ];
    for _ in 0..1500 {
        xs.push((r.next() as u32 & 0x007F_FFFF) | (((r.next() % 254) as u32 + 1) << 23));
    }
    for _ in 0..500 {
        // Exact squares of 12-bit significands.
        let q = (r.next() % 4096) as f32 + 1.0;
        let e = (r.next() % 60) as i32 - 30;
        xs.push((q * q * 2f32.powi(2 * e)).to_bits());
    }
    for _ in 0..1000 {
        // (q + 1/2)^2 for a 24-bit q, rounded to float, and its neighbours.
        let q = (1u64 << 23) + r.next() % (1u64 << 23);
        let v = ((q as f64 + 0.5) * (q as f64 + 0.5)) * 2f64.powi(-46);
        let b = (v as f32).to_bits();
        let e = ((r.next() % 40) as u32) << 24; // even exponent change keeps the pattern
        xs.extend([b, b + 1, b - 1].map(|w| w.wrapping_add(e) & 0x7FFF_FFFF));
    }
    xs
}

/// `__sharc_fsqrt` over many inputs in one simulator run, against `sir::arith::fsqrt` bit
/// for bit: specials, random significands over the whole exponent range, exact squares and
/// inputs whose square root lies next to a rounding midpoint.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn float_sqrt_many_cases() {
    let xs = sqrt_inputs(&mut Rng(0x5A27_0000_0000_0001));
    for cpu in ["-mcpu=adsp-2146x", "-mcpu=adsp-2156x", "-mcpu=adsp-21489"] {
        compare_roots(cpu, &xs);
    }
    // The 21371 has only 8192 normal words per internal bank.
    for chunk in xs.chunks(2048) {
        compare_roots("-mcpu=adsp-2137x", chunk);
    }
}

/// Runs the square-root helper on processor `cpu` and compares its roots of `xs`.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn compare_roots(cpu: &str, xs: &[u32]) {
    let n = xs.len();
    let src = format!(
        "union u {{ unsigned w; float f; }};\nfloat _sharc_fsqrt(float);\nunion u xa[{n}] = {{ {} }};\nunsigned q[{n}];\nint main(void) {{ for (int k = 0; k < {n}; k++) {{ union u t; t.f = _sharc_fsqrt(xa[k].f); q[k] = t.w; }} return 0; }}\n",
        words(xs)
    );
    let o = sharc_cc::driver::parse_args(&[cpu.into()]).unwrap();
    let (_, cycles, s, exe) = simrun::run_c_program_opts(&[("s.c", &src)], &o).unwrap();
    eprintln!(
        "{} square roots: {} cycles ({:.0} per call)",
        n,
        cycles,
        cycles as f64 / n as f64
    );
    let a = exe.symbols.iter().find(|x| x.name == "_q").unwrap().value;
    let m = sir::arith::FMode::ABI;
    for (k, x) in xs.iter().enumerate() {
        let want = sir::arith::f40_to_32(sir::arith::fsqrt(sir::arith::f32_to_40(*x), m));
        let got = s.read_dm32(a + k as u32).unwrap();
        assert_eq!(got, want, "sqrt {:08X}", x);
    }
}

/// Expected ISO C11 7.24.4 `strcmp` result (-1, 0, 1) for NUL-terminated 32-bit
/// `unsigned char` strings.
fn iso_strcmp(a: &[u32], b: &[u32]) -> i32 {
    for (&x, &y) in a.iter().zip(b.iter()) {
        if x != y || x == 0 {
            return x.cmp(&y) as i32;
        }
    }
    0
}

/// C source calling libsharc-rt's `strcmp` on every ordered pair of `strs` and storing the
/// results into `out`.
fn strcmp_program(strs: &[&[u32]]) -> String {
    let n = strs.len();
    let mut src = String::from("int strcmp(const char *a, const char *b);\n");
    for (i, s) in strs.iter().enumerate() {
        let init: Vec<String> = s.iter().map(|w| format!("(char)0x{w:X}u")).collect();
        src.push_str(&format!(
            "static const char s{i}[] = {{ {} }};\n",
            init.join(", ")
        ));
    }
    let names: Vec<String> = (0..n).map(|i| format!("s{i}")).collect();
    src.push_str(&format!(
        "static const char *const strs[{n}] = {{ {} }};\nint out[{}];\n\
         int main(void) {{ int k = 0; for (int i = 0; i < {n}; i++) \
         for (int j = 0; j < {n}; j++) out[k++] = strcmp(strs[i], strs[j]); return 0; }}\n",
        names.join(", "),
        n * n
    ));
    src
}

/// `strcmp` in libsharc-rt compares characters as `unsigned char` (ISO C11 7.24.4),
/// including characters with bit 31 set (which plain signed 32-bit `char` orders below 0).
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn strcmp_unsigned_char_order() {
    let strs: &[&[u32]] = &[
        &[0],
        &[b'a' as u32, 0],
        &[b'a' as u32, b'b' as u32, 0],
        &[b'a' as u32, b'b' as u32, b'c' as u32, 0],
        &[b'a' as u32, b'b' as u32, b'd' as u32, 0],
        &[1, 0],
        &[0x7FFF_FFFF, 0],
        &[0x8000_0000, 0],
        &[0xFFFF_FFFF, 0],
        &[b'a' as u32, 0x8000_0000, 0],
        &[b'a' as u32, 0x8000_0000, 1, 0],
        &[b'a' as u32, 0x8000_0000, 0xFFFF_FFFF, 0],
        &[b'a' as u32, 0, 0xFFFF_FFFF, 0],
        &[b'a' as u32, 0, 1, 0],
    ];
    let src = strcmp_program(strs);
    let (_, _, sim, exe) = simrun::run_c_program(&[("c.c", &src)]).unwrap();
    let out = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    let n = strs.len();
    for (i, a) in strs.iter().enumerate() {
        for (j, b) in strs.iter().enumerate() {
            let got = sim.read_dm32(out + (i * n + j) as u32).unwrap() as i32;
            let want = iso_strcmp(a, b);
            assert_eq!(got, want, "strcmp({a:x?}, {b:x?}) = {got}, want {want}");
        }
    }
}

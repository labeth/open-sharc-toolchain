// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The soft-double helpers (libsharc-rt softdouble.c), compiled by sharc-cc and run in the
//! `sharc` simulator, must compute exactly the bits `legalize::host_helpers` defines (sir
//! semantics: IEEE binary64 nearest-even with subnormals, canonical NaN, SHARC-format
//! float and fract conversions). A `-fdouble64` C program checks the helpers end to end.

mod simrun;
use sharc::NullBus;
use sir::interp::Val;
use sir::Type;

/// Test stub: calls `__t_fn` once per table entry. An entry is five words (R4, R8, R12 and
/// two stack argument words); each call stores R0 and R1 to the result table.
const LOOP_STUB: &str = r#"
    .section .data;
    .global __t_count;
__t_count:
    .space 1;
    .global __t_args;
__t_args:
    .space 10240;
    .global __t_ret;
__t_ret:
    .space 4096;
    .section .text;
    .global _start;
_start:
    M5 = 0;
    M6 = 1;
    M7 = -1;
    M13 = 0;
    M14 = 1;
    M15 = -1;
    L0 = 0; L1 = 0; L2 = 0; L3 = 0; L4 = 0; L5 = 0; L6 = 0; L7 = 0;
    L8 = 0; L9 = 0; L10 = 0; L11 = 0; L12 = 0; L13 = 0; L14 = 0; L15 = 0;
    BIT SET MODE1 0x11000;
    BIT CLR MODE1 0x8000;
    NOP;
    I7 = __stack_end;
    MODIFY(I7, -17);
    I6 = I7;
    I0 = __t_args;
    I1 = __t_ret;
    R3 = DM(__t_count);
.Lt_next:
    R4 = DM(I0, M6);
    R8 = DM(I0, M6);
    R12 = DM(I0, M6);
    R0 = DM(I0, M6);
    DM(1, I7) = R0;
    R0 = DM(I0, M6);
    DM(2, I7) = R0;
    CJUMP __t_fn (DB);
    DM(I7, M7) = R2;
    DM(I7, M7) = PC;
    DM(I1, M6) = R0;
    DM(I1, M6) = R1;
    R3 = R3 - 1;
    IF NE JUMP .Lt_next;
.Lt_halt:
    IDLE;
    JUMP .Lt_halt;
"#;
const MAX_CASES: usize = 2048;

fn assemble(name: &str, text: &str) -> sharc_ld::Input {
    let (obj, d) = sharc_as::assemble_str(name, text, &sharc_as::Options::default());
    sharc_ld::Input {
        name: name.into(),
        obj: obj.unwrap_or_else(|| panic!("{}: {}", name, d.errors.join("\n"))),
    }
}

fn link(inputs: &[sharc_ld::Input]) -> sharc_obj::Object {
    let mem = sharc_ld::memory::MemoryMap::parse(sharc_cc::driver::DEFAULT_MEM).unwrap();
    sharc_ld::link(inputs, &mem, &sharc_ld::Options::default())
        .unwrap()
        .exe
}

fn sym(exe: &sharc_obj::Object, n: &str) -> u32 {
    exe.symbols
        .iter()
        .find(|s| s.name == n)
        .unwrap_or_else(|| panic!("no symbol {}", n))
        .value
}

fn rt_asm() -> String {
    sharc_cc::driver::to_asm(libsharc_rt::RT_C, "rt.c", &sharc_cc::driver::runtime_opts()).unwrap()
}

/// Runs `func` over every argument table entry; returns (R0, R1) per entry and the steps.
fn run_table(sd_asm: &str, func: &str, entries: &[[u32; 5]]) -> (Vec<(u32, u32)>, u64) {
    // rt.c too: -Os code returns through its shared save/restore routines.
    let rt = rt_asm();
    let exe = link(&[
        assemble("softdouble.s", sd_asm),
        assemble("rt.s", &rt),
        assemble("stub.s", &LOOP_STUB.replace("__t_fn", func)),
    ]);
    let mut out = Vec::new();
    let mut steps = 0u64;
    for chunk in entries.chunks(MAX_CASES) {
        let mut s = simrun::load(&exe).unwrap();
        let words: Vec<u32> = chunk.iter().flatten().copied().collect();
        s.write_dm32(sym(&exe, "__t_args"), &words).unwrap();
        s.write_dm32(sym(&exe, "__t_count"), &[chunk.len() as u32])
            .unwrap();
        s.core.pc = sym(&exe, "_start");
        let mut bus = NullBus;
        let mut n = 0u64;
        while !s.core.idle {
            n += 1;
            assert!(n < 200_000_000, "{}: timeout at pc {:#x}", func, s.core.pc);
            s.step(&mut bus)
                .unwrap_or_else(|e| panic!("{}: {:?} at {:#x}", func, e, s.core.pc));
        }
        steps += n;
        let r = sym(&exe, "__t_ret");
        for i in 0..chunk.len() as u32 {
            out.push((
                s.read_dm32(r + 2 * i).unwrap(),
                s.read_dm32(r + 2 * i + 1).unwrap(),
            ));
        }
    }
    (out, steps)
}

fn sd_asm() -> String {
    let m = sharc_cc::c_to_sir(
        libsharc_rt::SOFTDOUBLE_C,
        "softdouble.c",
        &sharc_cc::driver::runtime_opts(),
    )
    .unwrap();
    sharc_cc::compile(&m).unwrap()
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

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn pick<T: Copy>(&mut self, v: &[T]) -> T {
        v[(self.next() >> 7) as usize % v.len()]
    }
}

/// binary64 edge encodings: zeros, subnormals, normal limits, infinities, NaNs and powers of
/// two around the double epsilon.
const F64_EDGE_BITS: [u64; 20] = [
    0,
    1,
    2,
    3,
    0x000F_FFFF_FFFF_FFFF,
    0x0008_0000_0000_0000,
    0x0010_0000_0000_0000,
    0x0010_0000_0000_0001,
    0x001F_FFFF_FFFF_FFFF,
    0x0020_0000_0000_0000,
    0x7FEF_FFFF_FFFF_FFFF,
    0x7FE0_0000_0000_0000,
    0x7FF0_0000_0000_0000,
    0x7FF8_0000_0000_0000,
    0x7FF0_0000_0000_0001,
    0x7FFF_FFFF_FFFF_FFFF,
    0x7FF4_0000_0000_0000,
    0x3CA0_0000_0000_0000, // 2^-53
    0x3CB0_0000_0000_0000, // 2^-52
    0x3C90_0000_0000_0000, // 2^-54
];

/// Simple values, large values and the integer saturation boundaries.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn f64_simple_values() -> Vec<f64> {
    vec![
        1.0f64,
        1.5,
        2.0,
        3.0,
        0.5,
        0.75,
        0.1,
        1.0 / 3.0,
        10.0,
        1e300,
        1e-300,
        std::f64::consts::PI,
        2147483647.0,
        2147483647.5,
        2147483648.0,
        2147483648.5,
        4294967295.0,
        4294967295.75,
        4294967296.0,
        9223372036854775807.0,
        9223372036854775808.0,
        18446744073709551615.0,
        18446744073709551616.0,
    ]
}

/// Values near one, near the f32 rounding points and at the f32 range limits.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn f64_boundary_values() -> Vec<f64> {
    vec![
        0.999999999,
        0.9999999701976776, // around 1 - 2^-25
        1.0 - 2f64.powi(-24),
        1.0 - 2f64.powi(-25),
        1.0 - 2f64.powi(-32),
        1.0 - 2f64.powi(-33),
        0.5 + 2f64.powi(-32),
        0.5 + 2f64.powi(-33),
        2f64.powi(-31),
        2f64.powi(-32),
        2f64.powi(-33),
        3.0 * 2f64.powi(-33),
        1.0 + 2f64.powi(-24),
        1.0 + 3.0 * 2f64.powi(-24),
        1.0 + 2f64.powi(-24) + 2f64.powi(-50),
        (2.0 - 2f64.powi(-24)) * 2f64.powi(127),
        (2.0 - 2f64.powi(-25)) * 2f64.powi(127),
        (2.0 - 2f64.powi(-24)) * 2f64.powi(-127),
        2f64.powi(-126),
        2f64.powi(-127),
        f32::MAX as f64,
        f32::MIN_POSITIVE as f64,
        1e38,
        1e-38,
        1e-45,
    ]
}

/// binary64 edge values: zeros, subnormals, normal limits, infinities, NaNs, values near
/// one and the integer saturation boundaries (each value with its neighbours), both signs.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn f64_edges() -> Vec<u64> {
    let mut v: Vec<u64> = F64_EDGE_BITS.to_vec();
    for x in f64_simple_values().into_iter().chain(f64_boundary_values()) {
        v.push(x.to_bits());
        v.push(f64::from_bits(x.to_bits() + 1).to_bits());
        v.push(f64::from_bits(x.to_bits() - 1).to_bits());
    }
    let neg: Vec<u64> = v.iter().map(|x| x ^ (1 << 63)).collect();
    v.extend(neg);
    v
}

fn f64_random(r: &mut Rng, edges: &[u64]) -> u64 {
    let x = r.next();
    match x % 8 {
        0 => r.pick(edges),
        1 => (0x3FFu64 << 52) ^ (r.next() & 0x800F_FFFF_FFFF_FFFF) ^ ((r.next() % 3) << 52),
        2 => (r.next() >> ((x >> 8) % 64)) | ((x >> 20) & 1) << 63,
        3 => {
            let k = (x >> 8) % 52;
            (r.next() >> k) << k
        }
        4 => (r.next() & 0x800F_FFFF_FFFF_FFFF) | (((x >> 8) % 2047) << 52),
        5 => {
            let e = 1023 + ((x >> 8) % 130) as i64 - 65;
            (r.next() & 0x800F_FFFF_FFFF_FFFF) | ((e as u64) << 52)
        }
        _ => r.next(),
    }
}

/// A second operand related to the first: same or near exponent (cancellation, rounding
/// ties in addition), or a near copy.
fn f64_partner(r: &mut Rng, a: u64, edges: &[u64]) -> u64 {
    let b = f64_random(r, edges);
    match r.next() % 6 {
        0 => (b & !(0x7FFu64 << 52)) | (a & (0x7FFu64 << 52)),
        1 => a ^ (r.next() & 7) ^ ((r.next() & 1) << 63),
        2 => {
            // exponent difference 52..56: the shifted-out bits decide the rounding
            let ea = ((a >> 52) & 0x7FF) as i64 - 52 - (r.next() % 5) as i64;
            let e = ea.clamp(0, 2046) as u64;
            (b & 0x800F_FFFF_FFFF_FFFF) & !((1u64 << (r.next() % 52)) - 1) | (e << 52)
        }
        _ => b,
    }
}

fn f32_edges() -> Vec<u32> {
    let mut v = vec![
        0u32,
        1,
        0x007F_FFFF,
        0x0080_0000,
        0x3F80_0000,
        0x3F80_0001,
        0x7F7F_FFFF,
        0x7F80_0000,
        0x7FC0_0000,
        0x7F80_0001,
        0x7FFF_FFFF,
        0x3EAA_AAAB,
        0x4F00_0000,
    ];
    let neg: Vec<u32> = v.iter().map(|x| x ^ 0x8000_0000).collect();
    v.extend(neg);
    v
}

fn word_edges() -> Vec<u32> {
    vec![
        0,
        1,
        2,
        3,
        4,
        5,
        7,
        0x7FFF_FFFF,
        0x8000_0000,
        0x8000_0001,
        0x8000_0002,
        0x8000_0003,
        0x8000_0004,
        0x8000_0005,
        0x8000_0006,
        0xFFFF_FFFF,
        0xFFFF_FFFE,
        0xFFFF_FFFD,
        0xFFFF_FFFC,
        0x4000_0000,
        0x0080_0001,
        0x0100_0001,
        0x00FF_FFFF,
        0x0123_4567,
    ]
}

fn word_random(r: &mut Rng) -> u32 {
    let x = r.next();
    match x % 4 {
        0 => r.pick(&word_edges()),
        1 => (r.next() >> 32) as u32 >> ((x >> 8) % 32),
        _ => (r.next() >> 13) as u32,
    }
}

fn u64_edges() -> Vec<u64> {
    let mut v: Vec<u64> = vec![
        0,
        1,
        u64::MAX,
        1 << 63,
        (1 << 63) + 1,
        (1 << 63) - 1,
        (1 << 53) - 1,
        1 << 53,
        (1 << 53) + 1,
        (1 << 53) + 3,
        (1 << 54) + 2,
        (1 << 54) + 6,
        (1 << 54) + 1,
        0xFFFF_FFFF,
        0x1_0000_0000,
        0x1_0000_0001,
        0xFFFF_FFFF_FFFF_FC00,
        0xFFFF_FFFF_FFFF_FBFF,
        0xFFFF_FFFF_FFFF_F800,
        0x8000_0000_0000_0400,
        0x8000_0000_0000_0C00,
        0x8000_0000_0000_0401,
    ];
    let neg: Vec<u64> = v.iter().map(|x| x.wrapping_neg()).collect();
    v.extend(neg);
    v
}

fn u64_random(r: &mut Rng, edges: &[u64]) -> u64 {
    let x = r.next();
    match x % 4 {
        0 => r.pick(edges),
        1 => r.next() >> ((x >> 8) % 64),
        2 => (r.next() >> ((x >> 8) % 64)).wrapping_neg(),
        _ => r.next(),
    }
}

/// Packs arguments into a stub table entry per the ABI (docs/abi.md).
fn entry(args: &[Val], tys: &[Type]) -> [u32; 5] {
    let (w, nstack) = simrun::layout(args, tys, tys.len());
    assert!(nstack <= 2);
    let mut e = [0u32; 5];
    e[..w.len()].copy_from_slice(&w);
    e
}

struct Helper {
    name: &'static str,
    tys: &'static [Type],
    wide: bool,
}

const fn h(name: &'static str, tys: &'static [Type], wide: bool) -> Helper {
    Helper { name, tys, wide }
}

const D: Type = Type::F64;
const HELPERS: &[Helper] = &[
    h("__sharc_dadd", &[D, D], true),
    h("__sharc_dsub", &[D, D], true),
    h("__sharc_dmul", &[D, D], true),
    h("__sharc_ddiv", &[D, D], true),
    h("__sharc_dsqrt", &[D], true),
    h("__sharc_dmin", &[D, D], true),
    h("__sharc_dmax", &[D, D], true),
    h("__sharc_dcmp", &[D, D], false),
    h("__sharc_d2f", &[D], false),
    h("__sharc_f2d", &[Type::F32], true),
    h("__sharc_d2i", &[D], false),
    h("__sharc_d2u", &[D], false),
    h("__sharc_d2l", &[D], true),
    h("__sharc_d2ul", &[D], true),
    h("__sharc_i2d", &[Type::I32], true),
    h("__sharc_u2d", &[Type::U32], true),
    h("__sharc_l2d", &[Type::I64], true),
    h("__sharc_ul2d", &[Type::U64], true),
    h("__sharc_q2d", &[Type::Q31], true),
    h("__sharc_d2q", &[D], false),
    h("__sharc_uq2d", &[Type::UQ32], true),
    h("__sharc_d2uq", &[D], false),
];

/// Explicit rounding cases of the two-operand helpers: ties, borrows, subnormal results,
/// overflow and underflow thresholds.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn rounding_pairs() -> Vec<(f64, f64)> {
    let p = |e: i32| 2f64.powi(e);
    vec![
        (1.0, p(-53)),                   // tie, stays even
        (1.0 + p(-52), p(-53)),          // tie, rounds up
        (1.0, p(-53) + p(-105)),         // just above the tie
        (1.0, -p(-54)),                  // borrow below the tie
        (1.0, -p(-53)),                  // exact 1 - 2^-53
        (p(-1022), -p(-1074)),           // normal - subnormal = subnormal
        (p(-1074), p(-1074)),            // subnormal sum
        (p(-1022) - p(-1074), p(-1074)), // carry into the normal range
        (f64::MAX, f64::MAX),            // overflow
        (f64::MAX, p(970)),              // tie at the overflow threshold
        (f64::MAX, p(969)),              // below the threshold
        (p(-1074), 0.5),                 // mul: tie to zero
        (p(-1074), 0.75),                // mul: rounds to min subnormal
        (p(-1074), 1.5),                 // mul: tie to even (2 ulp)
        (p(-1000), p(-60)),              // mul: subnormal result
        (p(-1000), p(-100)),             // mul: underflow to zero
        (p(1000), p(30)),                // mul: overflow
        (1.0 + p(-52), 1.0 - p(-53)),    // mul/div rounding
        (3.0, 3.0),
        (1.0, 3.0),
        (2.0, 3.0),
        (p(-1022), 3.0),       // div: subnormal result
        (p(-1074), 2.0),       // div: tie to zero
        (3.0 * p(-1074), 2.0), // div: tie to even
        (1.0, f64::MAX),       // div: subnormal result
        (f64::MAX, 0.5),       // div: overflow
        (f64::MIN_POSITIVE, f64::MAX),
    ]
}

/// Two-operand cases: a reduced edge set squared (keeps the table small), the rounding
/// cases in both orders and negated, then `n` random pairs.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn binary_f64_cases(n: usize, r: &mut Rng) -> Vec<Vec<Val>> {
    let fe = f64_edges();
    let d = |x: f64| Val::D(x.to_bits());
    let small: Vec<u64> = fe.iter().step_by(4).copied().collect();
    let mut out: Vec<Vec<Val>> = small
        .iter()
        .flat_map(|&a| small.iter().map(move |&b| vec![Val::D(a), Val::D(b)]))
        .collect();
    for (a, b) in rounding_pairs() {
        out.push(vec![d(a), d(b)]);
        out.push(vec![d(b), d(a)]);
        out.push(vec![d(-a), d(b)]);
    }
    for _ in 0..n {
        let a = f64_random(r, &fe);
        let b = f64_partner(r, a, &fe);
        out.push(vec![Val::D(a), Val::D(b)]);
    }
    out
}

/// One-operand double cases: every edge value, squares and their neighbours (exact and
/// nearly exact square roots), then `n` random values.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn unary_f64_cases(n: usize, r: &mut Rng) -> Vec<Vec<Val>> {
    let fe = f64_edges();
    let d = |x: f64| Val::D(x.to_bits());
    let mut out: Vec<Vec<Val>> = fe.iter().map(|&a| vec![Val::D(a)]).collect();
    for i in 0..64 {
        let s = (1.0 + i as f64 / 64.0) * 2f64.powi(i * 16 - 530);
        let sq = s * s;
        for x in [
            sq,
            f64::from_bits(sq.to_bits() + 1),
            f64::from_bits(sq.to_bits() - 1),
        ] {
            out.push(vec![d(x)]);
        }
    }
    for _ in 0..n {
        out.push(vec![Val::D(f64_random(r, &fe))]);
    }
    out
}

/// One-operand cases: each of `edges`, then `n` from `random`.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn single_cases(edges: Vec<Val>, n: usize, mut random: impl FnMut() -> Val) -> Vec<Vec<Val>> {
    let mut out: Vec<Vec<Val>> = edges.into_iter().map(|a| vec![a]).collect();
    for _ in 0..n {
        out.push(vec![random()]);
    }
    out
}

/// Argument lists for one helper: every edge value (every edge pair for two operands, in
/// both orders), explicit rounding cases, then `n` random ones.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn cases(hl: &Helper, n: usize, r: &mut Rng) -> Vec<Vec<Val>> {
    match hl.tys {
        [Type::F64, Type::F64] => binary_f64_cases(n, r),
        [Type::F64] => unary_f64_cases(n, r),
        [Type::F32] => {
            let edges = f32_edges().into_iter().map(Val::W).collect();
            single_cases(edges, n, || Val::W(r.next() as u32))
        }
        [Type::I32 | Type::U32 | Type::Q31 | Type::UQ32] => {
            let edges = word_edges().into_iter().map(Val::W).collect();
            single_cases(edges, n, || Val::W(word_random(r)))
        }
        [Type::I64 | Type::U64] => {
            let ue = u64_edges();
            let edges = ue.iter().map(|&a| Val::D(a)).collect();
            single_cases(edges, n, || Val::D(u64_random(r, &ue)))
        }
        t => panic!("no generator for {:?}", t),
    }
}

/// The mismatches of helper `hl` in the simulator against the interpreter on `args`.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn table_fails(asm: &str, hl: &Helper, args: &[Vec<Val>]) -> Vec<String> {
    let entries: Vec<[u32; 5]> = args.iter().map(|a| entry(a, hl.tys)).collect();
    let (got, _) = run_table(asm, hl.name, &entries);
    let mut fails = Vec::new();
    for (a, g) in args.iter().zip(got) {
        let want = host(hl.name, a);
        let g = (g.0, if hl.wide { g.1 } else { 0 });
        if g != want {
            fails.push(format!(
                "{}({:x?}) = {:x?}, want {:x?}",
                hl.name, a, g, want
            ));
        }
    }
    fails
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn softdouble_helpers_match_interpreter() {
    let asm = sd_asm();
    let n: usize = std::env::var("SHARC_SD_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(400);
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let mut fails = Vec::new();
    let mut total = 0usize;
    for hl in HELPERS {
        let args = cases(hl, n, &mut rng);
        total += args.len();
        fails.extend(table_fails(&asm, hl, &args));
    }
    eprintln!("{} soft-double cases checked", total);
    assert!(
        fails.is_empty(),
        "{} mismatches:\n{}",
        fails.len(),
        fails[..fails.len().min(30)].join("\n")
    );
}

/// Simulator steps per call on ordinary operands (normal numbers of moderate exponent);
/// the stub's per-call overhead, measured with an empty function, is subtracted.
#[test]
fn softdouble_cycle_counts() {
    let asm = sd_asm() + "\n    .section .text;\n    .global __t_nop;\n__t_nop:\n    I12 = DM(-1, I6);\n    JUMP (M14, I12) (DB);\n    NOP;\n    RFRAME;\n";
    let mut rng = Rng(0x1234_5678_9ABC_DEF1);
    let cnt = 200;
    let normal = |r: &mut Rng| {
        let e = 1023 + (r.next() % 64) as i64 - 32;
        (r.next() & 0x800F_FFFF_FFFF_FFFF) | ((e as u64) << 52)
    };
    let pairs: Vec<(u64, u64)> = (0..cnt)
        .map(|_| (normal(&mut rng), normal(&mut rng)))
        .collect();
    let mk = |two: bool, abs: bool| -> Vec<[u32; 5]> {
        pairs
            .iter()
            .map(|&(a, b)| {
                let a = if abs { a & !(1 << 63) } else { a };
                if two {
                    entry(&[Val::D(a), Val::D(b)], &[D, D])
                } else {
                    entry(&[Val::D(a)], &[D])
                }
            })
            .collect()
    };
    let (_, base) = run_table(&asm, "__t_nop", &mk(true, false));
    let mut report = Vec::new();
    for (name, two) in [
        ("__sharc_dadd", true),
        ("__sharc_dsub", true),
        ("__sharc_dmul", true),
        ("__sharc_ddiv", true),
        ("__sharc_dsqrt", false),
        ("__sharc_dcmp", true),
        ("__sharc_i2d", false),
        ("__sharc_d2i", false),
    ] {
        let (_, steps) = run_table(&asm, name, &mk(two, true));
        let per = (steps.saturating_sub(base)) as f64 / cnt as f64;
        report.push(format!("{} {:.0}", name, per));
        assert!(per < 2000.0, "{}: {:.0} steps per call", name, per);
    }
    eprintln!("steps per call: {}", report.join(", "));
}

/// Compiles and runs a C program with `-fdouble64`; returns main's result and the
/// executable and simulator for reading globals.
fn run_c_double64(src: &str) -> (u32, sharc::Sharc, sharc_obj::Object) {
    let o = sharc_cc::driver::Opts {
        double: sharc_cc::driver::FloatFormat::F64,
        ..Default::default()
    };
    let asm = sharc_cc::driver::to_asm(src, "main.c", &o).unwrap();
    let obj = sharc_cc::driver::assemble(&asm, "main.c", &o).unwrap();
    let exe = sharc_cc::driver::link(vec![("main.o".into(), obj)], &o)
        .unwrap()
        .exe;
    let mut s = simrun::load(&exe).unwrap();
    s.core.pc = sym(&exe, "_start");
    let mut bus = NullBus;
    let mut n = 0u64;
    while !s.core.idle {
        n += 1;
        assert!(n < 50_000_000, "timeout at pc {:#x}", s.core.pc);
        s.step(&mut bus)
            .unwrap_or_else(|e| panic!("{:?} at {:#x}", e, s.core.pc));
    }
    let code = s.read_dm32(sym(&exe, "__sharc_exit_code")).unwrap();
    (code, s, exe)
}

/// A `-fdouble64` program: a series sum, Newton square roots, conversions and compares.
const D64_SRC: &str = r#"
double out[8];
float outf;
long long outl;
static double newton_sqrt(double x)
{
    double r = 1.0;
    for (int i = 0; i < 8; i++)
        r = 0.5 * (r + x / r);
    return r;
}
int main(void)
{
    double s = 0.0;
    for (int i = 1; i <= 20; i++)
        s += 1.0 / (double)(i * i);
    out[0] = s;
    out[1] = newton_sqrt(2.0);
    out[2] = (double)123456789012345LL * 0.001;
    out[3] = -s * 1e-310;
    double m = out[0] < out[1] ? out[0] : out[1];
    out[4] = m - (double)(unsigned)3000000000u;
    out[5] = (out[1] > 1.25) ? 1.0 : -1.0;
    float g = 0.1f;
    out[6] = (double)g * 3.0;
    outf = (float)out[1];
    outl = (long long)(out[2] * 1000.0);
    return (int)(s * 1000000.0);
}
"#;

// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn double64_program_end_to_end() {
    let src = D64_SRC;
    let (code, s, exe) = run_c_double64(src);
    let mut sum = 0.0f64;
    for i in 1..=20 {
        sum += 1.0 / ((i * i) as f64);
    }
    let mut r = 1.0f64;
    for _ in 0..8 {
        r = 0.5 * (r + 2.0 / r);
    }
    let mut want = [0f64; 8];
    want[0] = sum;
    want[1] = r;
    want[2] = 123456789012345_f64 * 0.001;
    want[3] = -sum * 1e-310;
    want[4] = sum.min(r) - 3000000000.0;
    want[5] = if r > 1.25 { 1.0 } else { -1.0 };
    want[6] = 0.1f32 as f64 * 3.0;
    let out = sym(&exe, "_out");
    for (i, w) in want.iter().enumerate() {
        let lo = s.read_dm32(out + 2 * i as u32).unwrap() as u64;
        let hi = s.read_dm32(out + 2 * i as u32 + 1).unwrap() as u64;
        assert_eq!(
            hi << 32 | lo,
            w.to_bits(),
            "out[{}]: {:e}",
            i,
            f64::from_bits(hi << 32 | lo)
        );
    }
    let f = s.read_dm32(sym(&exe, "_outf")).unwrap();
    assert_eq!(f, (r as f32).to_bits());
    let l = s.read_dm32(sym(&exe, "_outl")).unwrap() as u64
        | (s.read_dm32(sym(&exe, "_outl") + 1).unwrap() as u64) << 32;
    assert_eq!(l as i64, (want[2] * 1000.0) as i64);
    assert_eq!(code as i32, (sum * 1000000.0) as i32);
}

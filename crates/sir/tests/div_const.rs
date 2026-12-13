//! `opt::div_const`: division and remainder by a constant through a magic-number multiply,
//! against the interpreter's division (the run-time's semantics, `sir::arith::udiv`/`sdiv`)
//! for edge and pseudo-random dividends and many divisors, signed and unsigned.

use sir::interp::{Interp, Val};

fn module(ty: &str, op: &str, d: i64) -> String {
    format!(
        "func @f({ty}) -> {ty} {{\nbb0(%0: {ty}):\n  %1: {ty} = const {d}\n  \
         %2: {ty} = {op} %0, %1\n  ret %2\n}}\n"
    )
}

fn dividends() -> Vec<u32> {
    let mut v: Vec<u32> = vec![
        0,
        1,
        2,
        3,
        5,
        6,
        7,
        9,
        10,
        99,
        100,
        101,
        0x7FFF_FFFE,
        0x7FFF_FFFF,
        0x8000_0000,
        0x8000_0001,
        0xFFFF_FFFE,
        0xFFFF_FFFF,
    ];
    for k in 0..32 {
        let p = 1u32 << k;
        v.extend([p, p.wrapping_sub(1), p.wrapping_add(1), p.wrapping_neg()]);
    }
    let mut s: u64 = 0x9E37_79B9_7F4A_7C15;
    for _ in 0..3000 {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        v.push(s as u32);
    }
    v
}

fn divisors() -> Vec<i64> {
    let mut v: Vec<i64> = vec![
        3,
        5,
        6,
        7,
        9,
        10,
        11,
        12,
        13,
        25,
        60,
        100,
        125,
        641,
        1000,
        4800,
        48000,
        65_535,
        65_537,
        1_000_000,
        0x7FFF_FFFF,
    ];
    for k in 2..31 {
        v.push((1i64 << k) - 1);
        v.push((1i64 << k) + 1);
    }
    v
}

/// One division or remainder by a constant: the operand type, `div` or `rem`, the divisor.
#[derive(Clone, Copy)]
struct Case<'a> {
    ty: &'a str,
    op: &'a str,
    d: i64,
}

/// `div_const` replaces the operation of `c` and keeps its result for every dividend of `xs`.
fn check(c: Case, xs: &[u32]) {
    let Case { ty, op, d } = c;
    let src = module(ty, op, d);
    let m = sir::parse_module(&src).unwrap();
    let mut g = m.clone();
    sir::opt::div_const(&mut g.funcs[0]);
    sir::verify_module(&g).unwrap();
    assert!(
        !g.funcs[0].blocks[0]
            .insts
            .iter()
            .any(|i| matches!(i.op, sir::Opcode::Div | sir::Opcode::Rem)),
        "{ty} {op} {d}: not replaced\n{g}"
    );
    let (mut a, mut b) = (Interp::new(&m), Interp::new(&g));
    for &x in xs {
        let arg = [Val::W(x)];
        let want = a.call("f", &arg).unwrap();
        let got = b.call("f", &arg).unwrap();
        assert_eq!(got, want, "{ty} {x:#x} {op} {d}");
    }
}

// TRLC-LINKS: REQ-TC-206
#[test]
fn unsigned_div_and_rem() {
    let xs = dividends();
    let mut ds = divisors();
    ds.extend([0x8000_0001, 0xFFFF_FFFD, 0xFFFF_FFFF, 0xC000_0000 + 3]);
    for d in ds {
        for op in ["div", "rem"] {
            check(Case { ty: "u32", op, d }, &xs);
        }
    }
}

// TRLC-LINKS: REQ-TC-206
#[test]
fn signed_div_and_rem() {
    let xs = dividends();
    let signed = divisors().into_iter().flat_map(|d| [d, -d]);
    for (d, op) in signed.flat_map(|d| [(d, "div"), (d, "rem")]) {
        check(Case { ty: "i32", op, d }, &xs);
    }
    for d in [-0x7FFF_FFFF, 0x7FFF_FFFF - 2] {
        check(
            Case {
                ty: "i32",
                op: "div",
                d,
            },
            &xs,
        );
    }
}

// TRLC-LINKS: REQ-TC-206
#[test]
fn left_alone() {
    // powers of two (div_pow2), 0, 1, -1 and functions compiled for size
    for (ty, d) in [
        ("u32", 0),
        ("u32", 1),
        ("u32", 64),
        ("i32", -1),
        ("i32", -8),
        ("i32", 1),
    ] {
        let mut m = sir::parse_module(&module(ty, "div", d)).unwrap();
        let before = m.clone();
        sir::opt::div_const(&mut m.funcs[0]);
        assert_eq!(m, before, "{ty} / {d}");
    }
    let mut m = sir::parse_module(&module("u32", "div", 10)).unwrap();
    m.funcs[0].attrs.opt_size = true;
    let before = m.clone();
    sir::opt::div_const(&mut m.funcs[0]);
    assert_eq!(m, before);
}

// TRLC-LINKS: REQ-TC-206
#[test]
fn short_magic_numbers() {
    // the classic ones: x / 10 = mulhu(x, 0xCCCCCCCD) >> 3; 7 has none (needs the add step)
    assert_eq!(sir::opt::magic_u32_short(10), Some((0xCCCC_CCCD, 3)));
    assert_eq!(sir::opt::magic_u32_short(3), Some((0xAAAA_AAAB, 1)));
    assert_eq!(sir::opt::magic_u32_short(7), None);
    // every found one is exact at the boundary dividends of its divisor
    for d in 2..5000u32 {
        if let Some(ms) = sir::opt::magic_u32_short(d) {
            short_magic_exact(d, ms);
        }
    }
}

/// The short magic number `(m, s)` of `d` divides the boundary dividends of `d` exactly.
fn short_magic_exact(d: u32, (m, s): (u32, u32)) {
    let top = (u32::MAX / d) * d;
    for x in [u32::MAX, u32::MAX - 1, top, top - 1] {
        let q = (((x as u64) * (m as u64)) >> 32) as u32 >> s;
        assert_eq!(q, x / d, "{x} / {d}");
    }
}

/// The sequences `div_const` emits, step for step in native arithmetic (the interpreter
/// tests above tie them to the IR). The magic numbers of an unsigned divisor: the short form
/// `(m, s)` if one exists, else `(m, l)` of the form with the add step.
#[derive(Clone, Copy)]
enum UMagic {
    Short(u32, u32),
    Add(u32, u32),
}

fn umagic(d: u32) -> UMagic {
    match sir::opt::magic_u32_short(d) {
        Some((m, s)) => UMagic::Short(m, s),
        None => {
            let (m, l) = sir::opt::magic_u32(d);
            UMagic::Add(m, l)
        }
    }
}

/// Unsigned quotient as `div_const` emits it.
fn seq_u(x: u32, g: UMagic) -> u32 {
    let mulhu = |a: u32, b: u32| ((a as u64 * b as u64) >> 32) as u32;
    match g {
        UMagic::Short(m, s) => mulhu(x, m) >> s,
        UMagic::Add(m, l) => {
            let t = mulhu(x, m);
            (t.wrapping_add(x.wrapping_sub(t) >> 1)) >> (l - 1)
        }
    }
}

/// Signed quotient of `x / d` as `div_const` emits it (`ml` = magic_i32(d)).
fn seq_s(x: i32, d: i32, ml: (u32, u32)) -> i32 {
    let (m, l) = ml;
    let xu = x as u32;
    let t = ((xu as u64 * m as u64) >> 32) as u32;
    let sx = (x >> 31) as u32;
    let mut h = t.wrapping_sub(sx & m);
    if (m as i32) < 0 {
        h = h.wrapping_sub(xu);
    }
    let q0 = ((xu.wrapping_add(h) as i32) >> (l - 1)).wrapping_sub(x >> 31);
    if d < 0 {
        q0.wrapping_neg()
    } else {
        q0
    }
}

/// The emitted sequences of the unsigned divisors `us` and the signed `ss` against native
/// division, for every `step`-th 32-bit dividend.
fn exhaustive(step: usize, us: &[u32], ss: &[i32]) {
    exhaustive_unsigned(step, us);
    exhaustive_signed(step, ss);
}

fn exhaustive_unsigned(step: usize, us: &[u32]) {
    for &d in us {
        let g = umagic(d);
        for x in (0..=u32::MAX).step_by(step) {
            assert_eq!(seq_u(x, g), x / d, "{x} / {d}");
        }
    }
}

fn exhaustive_signed(step: usize, ss: &[i32]) {
    for &d in ss {
        let ml = sir::opt::magic_i32(d);
        for x in (0..=u32::MAX).step_by(step) {
            let x = x as i32;
            assert_eq!(seq_s(x, d, ml), x.wrapping_div(d), "{x} / {d}");
        }
    }
}

// TRLC-LINKS: REQ-TC-206
#[test]
fn every_256th_dividend() {
    let us = [
        3,
        5,
        6,
        7,
        10,
        11,
        12,
        25,
        100,
        641,
        1000,
        48000,
        0x7FFF_FFFF,
        0xFFFF_FFFF,
    ];
    let ss = [
        3,
        5,
        7,
        10,
        100,
        1000,
        48000,
        0x7FFF_FFFF,
        -3,
        -7,
        -100,
        -0x7FFF_FFFF,
    ];
    exhaustive(256, &us, &ss);
}

// TRLC-LINKS: REQ-TC-206
/// Every 32-bit dividend for one divisor of each kind: a short magic number (10), the add
/// step (7), signed (7) and a negative divisor (-100) (`cargo test --release -p sir --test
/// div_const -- --ignored`).
#[test]
#[ignore]
fn every_dividend() {
    exhaustive(1, &[10, 7], &[7, -100]);
}

/// Every divisor the project's C uses (tests/data/divisors.txt, collected from the project's
/// application C at -O2), each for every 32-bit
/// dividend: the emitted sequence against the hardware-independent quotient. Release builds
/// only (about 2^32 steps per divisor, two threads).
#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "release builds only (2^32 dividends per divisor)"
)]
// TRLC-LINKS: REQ-TC-206
fn project_divisors_every_dividend() {
    let ds = project_divisors(include_str!("data/divisors.txt"));
    assert!(!ds.is_empty());
    for (t, d) in ds {
        let bad: u64 = std::thread::scope(|sc| {
            let hs: Vec<_> = (0..2u64)
                .map(|h| sc.spawn(move || wrong_quotients((t, d), h)))
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).sum()
        });
        assert_eq!(bad, 0, "{t} / {d}: {bad} wrong quotients");
    }
}

/// The `u32 D` / `i32 D` lines of tests/data/divisors.txt (comments and blank lines skipped).
fn project_divisors(list: &str) -> Vec<(&str, i64)> {
    list.lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| {
            let (t, d) = l.split_once(' ').expect("`u32 D` or `i32 D`");
            (t, d.trim().parse().expect("divisor"))
        })
        .collect()
}

/// The wrong quotients of the divisor `td` (type, value) over half `h` of the 32-bit dividends.
fn wrong_quotients(td: (&str, i64), h: u64) -> u64 {
    let (lo, hi) = (h << 31, ((h + 1) << 31) - 1);
    if td.0 == "u32" {
        wrong_unsigned(td.1 as u32, (lo, hi))
    } else {
        wrong_signed(td.1 as i32, (lo, hi))
    }
}

/// The reference quotient and remainder are stepped along with the dividend (no division per
/// step): x = q d + r, 0 <= r < d.
fn wrong_unsigned(d: u32, (lo, hi): (u64, u64)) -> u64 {
    let g = umagic(d);
    let (mut q, mut r) = ((lo as u32) / d, (lo as u32) % d);
    let mut n = 0u64;
    for x in lo..=hi {
        n += (seq_u(x as u32, g) != q) as u64;
        r += 1;
        if r == d {
            r = 0;
            q += 1;
        }
    }
    n
}

fn wrong_signed(d: i32, (lo, hi): (u64, u64)) -> u64 {
    let ml = sir::opt::magic_i32(d);
    let mut n = 0u64;
    for x in lo..=hi {
        let x = x as u32 as i32;
        n += (seq_s(x, d, ml) != x.wrapping_div(d)) as u64;
    }
    n
}

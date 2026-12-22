// ENGMODEL-OWNER-UNIT: FU-TC-RT
//! The decimal conversions of libsharc-rt on the host (docs/stdio.md): the conversion core
//! (fpscan.c, fpdec.c, fpfmt.c, shortest.c, vformat.c) built with the system cc and checked
//! against an exact reference in Rust (tests/convref) and against glibc's printf of the value
//! widened exactly to binary64, for the float and the 40-bit format: printf conversions with
//! flags, width and precision; correctly rounded reading of random, halfway and long inputs;
//! the round trip (formatting with 9 or 11 significant digits, or the shortest digits, then
//! reading gives the same bits); classic hard cases. `SHARC_CONV_CASES=n` sets the number of
//! random values per check (default 8000).

mod convhost;
mod convref;

use convref::{Dec, Fp};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    /// An encoding of the p-bit format: arbitrary, near the range ends, near 1, or with few
    /// significand bits.
    fn value(&mut self, p: u32) -> u64 {
        let fb = p - 1;
        let r = self.next();
        let sign = (r >> 63) << (fb + 8);
        let frac = (r >> 7) & ((1u64 << fb) - 1);
        let ex = match r % 8 {
            0 => 1 + self.below(4),
            1 => 251 + self.below(5),
            2 => 120 + self.below(16),
            _ => self.below(256),
        };
        let frac = match (r >> 3) % 4 {
            0 => frac & !((1u64 << self.below(fb as u64 + 1)) - 1),
            1 => frac | ((1u64 << self.below(fb as u64)) - 1),
            _ => frac,
        };
        sign | ex << fb | frac
    }
}

fn cases() -> usize {
    std::env::var("SHARC_CONV_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(8000)
}

/// `total` cases in batches of at most 5000 (a long sweep would not fit in memory as one):
/// the batch sizes, at least one.
fn batches(total: usize) -> Vec<usize> {
    const MAX: usize = 5000;
    (0..total.div_ceil(MAX).max(1))
        .map(|k| (total - (k * MAX).min(total)).min(MAX))
        .collect()
}

/// The harness's words of an encoding: (w0, w1) of the 40-bit format, (bits, 0) of float.
fn words(p: u32, bits: u64) -> (u64, u64) {
    if p == 24 {
        (bits, 0)
    } else {
        // the memory words of docs/abi.md: bits 7-0 in the top byte, then bits 39-8
        ((bits & 0xff) << 24, bits >> 8)
    }
}

/// printf formats checked against glibc (all) and the reference (those with Some).
const FORMATS: &[(&str, Option<(char, i32)>)] = &[
    ("%.0e", Some(('e', 0))),
    ("%.3e", Some(('e', 3))),
    ("%.8e", Some(('e', 8))),
    ("%.10e", Some(('e', 10))),
    ("%.17e", Some(('e', 17))),
    ("%e", Some(('e', 6))),
    ("%E", None),
    ("%f", Some(('f', 6))),
    ("%.0f", Some(('f', 0))),
    ("%.3f", Some(('f', 3))),
    ("%.30f", Some(('f', 30))),
    ("%g", Some(('g', 6))),
    ("%G", None),
    ("%.1g", Some(('g', 1))),
    ("%.9g", Some(('g', 9))),
    ("%.11g", Some(('g', 11))),
    ("%#g", Some(('#', 6))),
    ("%#.3g", Some(('#', 3))),
    ("%a", Some(('a', -1))),
    ("%A", None),
    ("%.0a", Some(('a', 0))),
    ("%.3a", Some(('a', 3))),
    ("%.10a", Some(('a', 10))),
    ("%+012.4e", None),
    ("%-15.3f|", None),
    ("% .2g", None),
    ("%015.3e", None),
    ("%#.0e", None),
    ("%#.0f", None),
    ("%.60e", Some(('e', 60))),
    ("[%20.5g]", None),
    ("[%-+20.10a]", None),
];

fn reference(p: u32, v: Fp, (conv, prec): (char, i32)) -> String {
    match conv {
        'e' => convref::fmt_e(v, prec),
        'f' => convref::fmt_f(v, prec),
        'g' => convref::fmt_g(v, prec),
        '#' => fmt_g_alt(v, prec),
        _ => convref::fmt_a(v, p, prec),
    }
}

/// `%#.<prec>g` (C11 7.21.6.1p8, prec > 0) from the reference's %e and %f: the style from the
/// exponent X of the %e text, all digits kept, always a point.
fn fmt_g_alt(v: Fp, prec: i32) -> String {
    let e = convref::fmt_e(v, prec - 1);
    let Some((mant, x)) = e.split_once('e') else {
        return e; // infinity, NaN
    };
    let x: i32 = x.parse().unwrap();
    if prec > x && x >= -4 {
        let f = convref::fmt_f(v, prec - 1 - x);
        return if f.contains('.') { f } else { f + "." };
    }
    if mant.contains('.') {
        e
    } else {
        e.replace('e', ".e")
    }
}

/// Whether `glibc` is `ours` without the zeros after a mantissa of 1: glibc (seen in 2.44)
/// prints 999.66 with `%#.3g` as `1.e+03`, where C11 asks for `1.00e+03`. It loses the zeros
/// when rounding to the precision carries into a new digit and so changes the style to %e.
fn glibc_lost_zeros(f: &str, ours: &str, glibc: &str) -> bool {
    let (Some((m, x)), Some((gm, gx))) = (ours.split_once('e'), glibc.split_once('e')) else {
        return false;
    };
    let alt_g = f.starts_with("%#") && f.ends_with('g');
    let one = gm.trim_start_matches('-') == "1.";
    alt_g && one && (m.trim_end_matches('0'), x) == (gm, gx)
}

/// Fails with the number of differences and the first ten.
fn report(bad: &[String], total: usize) {
    let first = &bad[..bad.len().min(10)];
    let n = bad.len();
    assert!(bad.is_empty(), "{n} of {total} differ, first: {first:#?}");
}

// TRLC-LINKS: REQ-TC-1492
#[test]
fn glibc_difference_is_the_known_one() {
    assert!(glibc_lost_zeros("%#.3g", "-1.00e+03", "-1.e+03"));
    assert!(!glibc_lost_zeros("%#.3g", "1.10e+03", "1.1e+03"));
    assert!(!glibc_lost_zeros("%.3e", "1.00e+03", "1.e+03"));
    let v = convref::from_bits(32, 0xc4_79ea_5cbf); // -999.66...
    assert_eq!(fmt_g_alt(v, 3), "-1.00e+03");
    assert_eq!(fmt_g_alt(v, 4), "-999.7");
}

// TRLC-LINKS: REQ-TC-1492
#[test]
fn printf_matches_glibc_and_the_reference() {
    let mut rng = Rng(0x00c0_ffee_1234_5678);
    for n in batches(cases() / 4) {
        check_printf(&mut rng, n);
    }
}

/// `n` random values and the edge values of each format through every one of [`FORMATS`].
fn check_printf(rng: &mut Rng, n: usize) {
    let mut want = Vec::new();
    for p in [24u32, 32] {
        let mut vals: Vec<u64> = (0..n).map(|_| rng.value(p)).collect();
        vals.extend(edge_values(p));
        want.extend(
            vals.iter()
                .flat_map(|&bits| FORMATS.iter().map(move |&(f, r)| Printed { p, bits, f, r })),
        );
    }
    let req: Vec<String> = want.iter().map(Printed::request).collect();
    let got = convhost::run(&req);
    let bad: Vec<String> = got
        .iter()
        .zip(&want)
        .filter_map(|(line, w)| w.difference(line))
        .collect();
    report(&bad, got.len());
}

/// One printf conversion to check: an encoding of the p-bit format, the format string and the
/// reference's conversion and precision.
struct Printed {
    p: u32,
    bits: u64,
    f: &'static str,
    r: Option<(char, i32)>,
}

impl Printed {
    fn request(&self) -> String {
        let (w0, w1) = words(self.p, self.bits);
        format!("f {} {w0:x} {w1:x} {}", (self.p == 32) as u32, self.f)
    }

    /// How the harness's answer (ours, a tab, glibc's) differs from glibc or the reference.
    fn difference(&self, line: &str) -> Option<String> {
        let (ours, glibc) = line.split_once('\t').unwrap();
        let v = convref::from_bits(self.p, self.bits);
        let glibc = if v == Fp::Nan {
            glibc.replace("-nan", "nan").replace("-NAN", "NAN")
        } else {
            glibc.to_string()
        };
        let rf = self.r.map(|r| reference(self.p, v, r));
        let as_glibc = ours == glibc || glibc_lost_zeros(self.f, ours, &glibc);
        if as_glibc && rf.as_deref().is_none_or(|r| r == ours) {
            return None;
        }
        let Printed { p, bits, f, .. } = self;
        Some(format!(
            "p{p} {bits:#x} {f}: ours {ours:?} glibc {glibc:?} reference {rf:?}"
        ))
    }
}

/// Range ends, powers of two and ten, ties of rounding to few digits.
fn edge_values(p: u32) -> Vec<u64> {
    let fb = p - 1;
    let enc = |ex: u64, frac: u64| ex << fb | frac;
    let all = (1u64 << fb) - 1;
    let mut v = vec![
        0,
        1u64 << (fb + 8),
        enc(255, 0),
        enc(255, 1),
        enc(1, 0),
        enc(1, all),
        enc(254, all),
        enc(254, 0),
        enc(127, 0),
        enc(127, all),
        enc(126, all),
        enc(0, 5), // a subnormal encoding reads as zero
    ];
    // 0.5, 1.5, 2.5, ..., 0.125, 0.375: ties for %.0f, %.1f, %.2f
    for k in 0..40u64 {
        let x = k as f64 + 0.5;
        v.push(encode(p, x));
        v.push(encode(p, x / 4.0));
        v.push(encode(p, x / 8.0));
    }
    for k in -37..39 {
        v.push(encode(p, 10f64.powi(k)));
    }
    v
}

/// The p-bit encoding of a binary64 value that the format holds exactly (or rounds).
fn encode(p: u32, x: f64) -> u64 {
    let s = format!("{x:e}");
    convref::to_bits(p, convref::parse(&s, p).0)
}

/// Strings whose correct rounding is hard: around `n` random values the halfway points
/// ([`halfway_strings`]), their own digits and random text, then [`FIXED`].
fn hard_strings(p: u32, rng: &mut Rng, n: usize) -> Vec<String> {
    let mut out = Vec::new();
    for _ in 0..n {
        if let Fp::Num { m, e, .. } = convref::from_bits(p, rng.value(p)) {
            halfway_strings(&mut out, rng, (m, e));
            own_digits(&mut out, rng, (m, e));
            random_text(&mut out, rng);
        }
    }
    out.extend(FIXED.iter().map(|s| s.to_string()));
    out
}

/// The exact halfway point between m * 2^e and the next value, and texts just above and just
/// below it (the difference as far as past the 128th significant digit).
fn halfway_strings(out: &mut Vec<String>, rng: &mut Rng, (m, e): (u64, i32)) {
    let h = Dec::of(2 * m + 1, e - 1);
    let txt = h.text(h.lead(), h.last);
    let sci = |t: &str| format!("{}.{}e{}", &t[..1], &t[1..], h.lead());
    out.push(sci(&txt));
    let zeros = "0".repeat(rng.below(160) as usize);
    out.push(sci(&format!("{txt}{zeros}1")));
    // one unit less in the last digit (not 0: the digits are normalised), then nines
    let (rest, last) = txt.split_at(txt.len() - 1);
    let last = last.parse::<u8>().unwrap() - 1;
    let nines = "9".repeat(1 + rng.below(160) as usize);
    out.push(sci(&format!("{rest}{last}{nines}")));
}

/// The value m * 2^e with 6 to 13 digits, and its exact digits.
fn own_digits(out: &mut Vec<String>, rng: &mut Rng, (m, e): (u64, i32)) {
    let x = Dec::of(m, e);
    let k = 5 + rng.below(9) as i32;
    for d in [x.round(x.lead() - k, 0), x] {
        out.push(format!("{}e{}", d.text(d.lead(), d.last), d.last));
    }
}

/// Random decimal and hexadecimal text.
fn random_text(out: &mut Vec<String>, rng: &mut Rng) {
    let nd = 1 + rng.below(30);
    let digits = random_digits(rng, nd, 10);
    let ex = rng.below(100) as i64 - 60;
    out.push(format!("{digits}e{ex}"));
    out.push(format!("0.{digits}E{}", ex + 10));
    let nd = 1 + rng.below(20);
    let hd = random_digits(rng, nd, 16);
    let ex = rng.below(300) as i64 - 150;
    out.push(format!("0x{}.{}p{ex}", &hd[..1], &hd[1..]));
}

fn random_digits(rng: &mut Rng, n: u64, radix: u32) -> String {
    (0..n)
        .map(|_| char::from_digit(rng.below(radix as u64) as u32, radix).unwrap())
        .collect()
}

/// Fixed strings: words, malformed tails, range ends and known hard cases.
const FIXED: &[&str] = &[
    "0",
    "-0",
    "+0.0e10",
    "inf",
    "-INF",
    "Infinity",
    "-infinityx",
    "nan",
    "NAN(abc_1)",
    "nan(",
    "nan()",
    " \t\u{b}\u{c}\r1.5",
    "1e",
    "1e+",
    "1.e5",
    ".5",
    ".",
    "-.e1",
    "0x",
    "0x.",
    "0x.8",
    "0X1P-126",
    "0x1.fffffep127",
    "0x1.ffffffp127",
    "0x1.fffffffep127",
    "0x1.ffffffffp127",
    "0x1p-127",
    "0x1.ffffffp-127",
    "0x1.ffffffffp-127",
    "1e-38",
    "1e-39",
    "1e-45",
    "3.4028235e38",
    "3.40282357e38",
    "1e39",
    "1e40",
    "1e400",
    "1e-400",
    "1e999999999999",
    "0.000000000000000000000000000000000000000000000000001e51",
    "7.038531e-26",
    "8.589973e9",
    "1.00000005960464477539062499",
    "1.000000059604644775390625",
    "1.00000005960464477539062501",
    "1.00000000023283064365386962890625",
    "1.000000000232830643653869628906249999",
    "4294967295.5",
    "4294967296.5",
    "2147483648.4999999999",
    "123456789012345678901234567890",
    "1.17549435e-38",
    "1.1754943e-38",
    "1.17549428e-38",
    "1.1754942807573643e-38",
    "1.1754942807573644e-38",
];

// TRLC-LINKS: REQ-TC-1495
#[test]
fn reading_is_correctly_rounded() {
    let mut rng = Rng(0x0dec_1a55_0000_0001);
    for n in batches(cases() / 4) {
        check_reading(&mut rng, n);
    }
}

/// [`hard_strings`] around `n` random values of each format.
fn check_reading(rng: &mut Rng, n: usize) {
    let mut cases = Vec::new();
    for p in [24u32, 32] {
        cases.extend(hard_strings(p, rng, n).into_iter().map(|s| (p, s)));
    }
    let req: Vec<String> = cases.iter().map(|(p, s)| format!("p {p} {s}")).collect();
    let got = convhost::run(&req);
    let bad: Vec<String> = got
        .iter()
        .zip(&cases)
        .filter_map(|(line, (p, s))| {
            let (v, used) = convref::parse(s, *p);
            let want = (convref::to_bits(*p, v), used);
            let ours = read_answer(line);
            (ours != want).then(|| format!("p{p} {s:?}: (bits, read) {ours:x?}, not {want:x?}"))
        })
        .collect();
    report(&bad, got.len());
}

/// The harness's answer to a `p` request: the encoding and the characters read.
fn read_answer(line: &str) -> (u64, usize) {
    let (b, u) = line.split_once(' ').unwrap();
    (u64::from_str_radix(b, 16).unwrap(), u.parse().unwrap())
}

/// Expected bits of classic cases (float as 8 hex digits, 40-bit as 10).
const CLASSIC: &[(u32, &str, u64)] = &[
    (24, "1.000000059604644775390625", 0x3f80_0000), // tie, to even
    (24, "1.00000005960464477539062501", 0x3f80_0001),
    (24, "1.0000001788139343261718750", 0x3f80_0002), // tie, to even (up)
    (24, "0.1", 0x3dcc_cccd),
    (24, "7.038531e-26", 0x15ae_43fd),
    (24, "3.4028235677973366e38", 0x7f7f_ffff),
    (24, "3.4028235677973366163753939545814e38", 0x7f7f_ffff), // just below the tie
    (24, "340282356779733661637539395458142568448", 0x7f80_0000), // tie: to 2^128, infinite
    (24, "1.1754943508222875e-38", 0x0080_0000),
    (24, "1.1754942807573643e-38", 0x0000_0000), // below FLT_MIN: no subnormals
    (24, "1.17549428e-38", 0x0000_0000),
    (24, "1.17549434e-38", 0x0080_0000), // rounds up to FLT_MIN
    (24, "-0x1.8p-1", 0xbf40_0000),
    (24, "nan", 0xffff_ffff),
    (32, "1.00000000023283064365386962890625", 0x3f_8000_0000), // tie, to even
    (32, "1.00000000023283064365386962890626", 0x3f_8000_0001),
    (32, "0.1", 0x3d_cccc_cccd),
    (32, "4294967296.5", 0x4f_8000_0000),
    (32, "4294967297", 0x4f_8000_0000), // tie at 2^32 + 1: to even
    (32, "4294967299", 0x4f_8000_0002),
    (
        32,
        "340282366881324382206242438634996236288",
        0x7f_8000_0000,
    ), // 2^128 - 2^95: tie
    (
        32,
        "340282366881324382206242438634996236287",
        0x7f_7fff_ffff,
    ),
    (32, "3.40282366e38", 0x7f_7fff_fff4),
    (32, "0x1.fffffffep127", 0x7f_7fff_ffff),
    (32, "nan", 0xff_ffff_ffff),
];

// TRLC-LINKS: REQ-TC-1495
#[test]
fn classic_hard_cases() {
    let req: Vec<String> = CLASSIC
        .iter()
        .map(|(p, s, _)| format!("p {p} {s}"))
        .collect();
    let got = convhost::run(&req);
    for (line, &(p, s, want)) in got.iter().zip(CLASSIC) {
        let b = u64::from_str_radix(line.split(' ').next().unwrap(), 16).unwrap();
        assert_eq!(b, want, "p{p} {s}: ours {b:#x}");
        let r = convref::to_bits(p, convref::parse(s, p).0);
        assert_eq!(r, want, "p{p} {s}: reference {r:#x}");
    }
}

// TRLC-LINKS: REQ-TC-1496
#[test]
fn shortest_and_full_precision_round_trip() {
    let mut rng = Rng(0x5407_7e57_0000_0003);
    for n in batches(cases() / 2) {
        check_round_trip(&mut rng, n);
    }
}

/// `n` random values and the edge values of each format, printed and read back.
fn check_round_trip(rng: &mut Rng, n: usize) {
    let mut vals = Vec::new();
    for p in [24u32, 32] {
        vals.extend((0..n).map(|_| (p, rng.value(p))));
        vals.extend(edge_values(p).into_iter().map(|b| (p, b)));
    }
    // the shortest text and the one with 9 or 11 digits, one after the other
    let mut req = Vec::new();
    for &(p, bits) in &vals {
        let (w0, w1) = words(p, bits);
        req.push(format!("s {p} {bits:x}"));
        req.push(match p {
            24 => format!("f 0 {w0:x} 0 %.8e"),
            _ => format!("f 1 {w0:x} {w1:x} %.10e"),
        });
    }
    let got = convhost::run(&req);
    let texts: Vec<&str> = got.iter().map(|l| l.split('\t').next().unwrap()).collect();
    // read the texts back with the C reader too
    let back: Vec<String> = texts
        .iter()
        .enumerate()
        .map(|(k, t)| format!("p {} {t}", vals[k / 2].0))
        .collect();
    let read = convhost::run(&back);
    let bad: Vec<String> = vals
        .iter()
        .zip(texts.chunks(2).zip(read.chunks(2)))
        .filter_map(|(&v, (t, r))| round_trip_difference(v, t, r))
        .collect();
    report(&bad, vals.len());
}

/// What is wrong with the two texts of a value (p, bits), the shortest first, and with what
/// they read back as.
fn round_trip_difference((p, bits): (u32, u64), texts: &[&str], read: &[String]) -> Option<String> {
    let v = convref::from_bits(p, bits);
    let want = convref::to_bits(p, v);
    let short = convref::shortest_text(p, v);
    let same = read.iter().all(|r| read_answer(r).0 == want);
    (texts[0] != short || !same).then(|| {
        format!("p{p} {bits:#x}: {texts:?} read back as {read:?}, reference shortest {short:?}")
    })
}

/// 64-bit integer conversions checked against glibc.
const INT_FORMATS: &[&str] = &[
    "%lld",
    "%llu",
    "%llx",
    "%#llX",
    "%#llo",
    "%-25lld|",
    "%+.30lld",
    "% 22lld",
    "%024lld",
    "%.0lld",
    "%#.0llo",
    "%-+#30llx|",
];

// TRLC-LINKS: REQ-TC-1492
#[test]
fn integers_match_glibc() {
    let mut rng = Rng(0x1234_9876_0000_0007);
    let mut req = Vec::new();
    let mut vals: Vec<i64> = vec![
        0,
        1,
        -1,
        i64::MIN,
        i64::MAX,
        1 << 32,
        (1 << 32) - 1,
        999_999_999,
        1_000_000_000,
        9_999_999_999,
        10_000_000_000,
    ];
    vals.extend((0..2000).map(|_| (rng.next() >> rng.below(64)) as i64));
    for v in vals {
        for f in INT_FORMATS {
            req.push(format!("i {v} {f}"));
        }
    }
    let got = convhost::run(&req);
    let bad: Vec<_> = got
        .iter()
        .zip(&req)
        .filter(|(l, _)| {
            let (a, b) = l.split_once('\t').unwrap();
            a != b
        })
        .collect();
    assert!(
        bad.is_empty(),
        "{} differ, first: {:?}",
        bad.len(),
        &bad[..bad.len().min(5)]
    );
}

// TRLC-LINKS: REQ-TC-1497
/// The integer-only functions write the same text (the harness answers `i` requests with both
/// and reports a difference), and stop converting at a floating conversion.
#[test]
fn integer_only_functions_stop_at_a_floating_conversion() {
    let got = convhost::run(&["n %d|%5.1f %s%%".to_string(), "n %x %c".to_string()]);
    assert_eq!(got, ["65|%5.1f %s%% 13", "41 B 4"]);
}

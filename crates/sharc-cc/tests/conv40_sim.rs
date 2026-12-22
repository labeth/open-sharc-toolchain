// ENGMODEL-OWNER-UNIT: FU-TC-RT
//! libsharc-rt's decimal conversions on the simulator (docs/stdio.md): one C program built for
//! the ADSP-2146x and the ADSP-2156x, with `-fdouble=32` (the default), `-fdouble=40` and
//! `-flong-double=40`, formats sampled values with snprintf (%e %g %a %f, a `double` argument
//! read in the model's format), reads hard strings with strtof, strtod and __sharc_strtof40,
//! prints the shortest round-trip digits and writes through printf and puts to a program's own
//! `__sharc_putchar`. Every result equals the exact host reference (libsharc-rt
//! tests/convref).

#[path = "../../libsharc-rt/tests/convref/mod.rs"]
mod convref;
mod simrun;

use convref::{Dec, Fp};
use sharc_cc::driver::{parse_args, FloatFormat, Opts};

/// The program: VALS and STRS are spliced in.
const PROG: &str = r#"
#include <stdio.h>
#include <stdlib.h>
unsigned vbits[NV][2] = { VALS };
const char *strs[NS] = { STRS };
char out[6000];
char shortbuf[NV][24];
unsigned pbits[NS][5];
char hook[200];
int hook_n;
int __sharc_putchar(int c)
{
    if (hook_n < 199)
        hook[hook_n++] = (char)c;
    return c;
}
static double value(int i)
{
#if __SHARC_DOUBLE_BITS__ == 40
    union { unsigned w[2]; double d; } u;
    u.w[0] = vbits[i][0];
    u.w[1] = vbits[i][1];
#else
    union { unsigned w[1]; double d; } u;
    u.w[0] = vbits[i][0];
#endif
    return u.d;
}
int main(void)
{
    char *p = out;
    int i;
    for (i = 0; i < NV; i++) {
        double x = value(i);
        p += snprintf(p, (size_t)(out + sizeof out - p), "%.10e|%g|%a|%.3f|%.0e\n", x, x, x, x, x);
#if __SHARC_DOUBLE_BITS__ == 40
        __sharc_ftoa_shortest40(shortbuf[i], 24, x);
#else
        __sharc_ftoa_shortestf(shortbuf[i], 24, x);
#endif
    }
    for (i = 0; i < NS; i++) {
        union { float f; unsigned u; } a;
        union { __f40 f; unsigned w[2]; } b;
        union { double d; unsigned w[2]; } c;
        char *end;
        a.f = strtof(strs[i], &end);
        pbits[i][0] = a.u;
        pbits[i][1] = (unsigned)(end - strs[i]);
        b.f = __sharc_strtof40(strs[i], 0);
        pbits[i][2] = b.w[0];
        pbits[i][3] = b.w[1];
        c.d = strtod(strs[i], 0);
        pbits[i][4] = c.w[0];
    }
    {
        float f = 0.1f;
        long double l = 2.5L;
        printf("%d %s %5.2f|%.9e|%Lg|", 42, "ok", 1.5, f, l);
        puts("end");
    }
    return 0;
}
"#;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

/// Sampled encodings of the p-bit format: range ends, zeros, infinity, NaN, random.
fn values(p: u32, n: usize, rng: &mut Rng) -> Vec<u64> {
    let fb = p - 1;
    let all = (1u64 << fb) - 1;
    let mut v = vec![
        0,
        1u64 << (fb + 8),
        0xff << fb,
        0xff << fb | 1,
        1 << fb,
        254 << fb | all,
        127 << fb | 1 << (fb - 1),
    ];
    while v.len() < n {
        let r = rng.next();
        let ex = 1 + (r >> 40) % 254;
        v.push((r >> 63) << (fb + 8) | ex << fb | (r & all));
    }
    v
}

/// Strings to read: halfway points and their neighbours past the 128th digit, and fixed cases.
fn strings(rng: &mut Rng) -> Vec<String> {
    let mut out: Vec<String> = [
        "0.1",
        "-1.5e-3x",
        "0x1.fffffffep127",
        "1.000000059604644775390625",
        "1.00000000023283064365386962890625",
        "4294967297",
        "3.40282366e38",
        "1e39",
        "1.1754942807573643e-38",
        "  -INFINITY",
        "nan(1)",
        "7.038531e-26",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    for p in [24u32, 32] {
        let v = convref::from_bits(p, values(p, 9, rng)[8]);
        if let Fp::Num { m, e, .. } = v {
            let h = Dec::of(2 * m + 1, e - 1);
            let t = h.text(h.lead(), h.last);
            out.push(format!("{}.{}e{}", &t[..1], &t[1..], h.lead()));
            out.push(format!(
                "{}.{}{}1e{}",
                &t[..1],
                &t[1..],
                "0".repeat(140),
                h.lead()
            ));
        }
    }
    out
}

fn c_string(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}

/// A program that ran: memory read by symbol.
struct Ran {
    s: sharc::Sharc,
    exe: sharc_obj::Object,
}

impl Ran {
    fn word(&mut self, name: &str, k: u32) -> u32 {
        let a = self
            .exe
            .symbols
            .iter()
            .find(|x| x.name == name)
            .unwrap()
            .value;
        simrun::read_dm32(&mut self.s, a + k).unwrap()
    }
    /// The NUL-terminated string at word k of `name`.
    fn text(&mut self, name: &str, k: u32) -> String {
        let mut s = String::new();
        for i in k.. {
            let c = self.word(name, i);
            if c == 0 {
                break;
            }
            s.push(char::from_u32(c).unwrap());
        }
        s
    }
}

/// What the program converts: encodings of the p-bit format to print, strings to read.
struct Work {
    p: u32,
    vals: Vec<u64>,
    strs: Vec<String>,
}

impl Work {
    /// [`PROG`] with the values and strings in it.
    fn source(&self) -> String {
        let val = |&b: &u64| match self.p {
            32 => {
                let w = sir::arith::f40_words(b);
                format!("{{{:#x}u, {:#x}u}}", w[0], w[1])
            }
            _ => format!("{{{b:#x}u, 0u}}"),
        };
        let vals: Vec<String> = self.vals.iter().map(val).collect();
        let strs: Vec<String> = self.strs.iter().map(|s| c_string(s)).collect();
        PROG.replace("NV", &vals.len().to_string())
            .replace("NS", &strs.len().to_string())
            .replace("VALS", &vals.join(", "))
            .replace("STRS", &strs.join(", "))
    }

    /// The lines of snprintf that differ from the reference.
    fn printed(&self, r: &mut Ran) -> Vec<String> {
        let out = r.text("_out", 0);
        assert_eq!(out.lines().count(), self.vals.len(), "{out}");
        let line = |b: u64| {
            let v = convref::from_bits(self.p, b);
            [
                convref::fmt_e(v, 10),
                convref::fmt_g(v, 6),
                convref::fmt_a(v, self.p, -1),
                convref::fmt_f(v, 3),
                convref::fmt_e(v, 0),
            ]
            .join("|")
        };
        out.lines()
            .zip(&self.vals)
            .filter(|(l, &b)| *l != line(b))
            .map(|(l, &b)| format!("{b:#x}: {l:?}, reference {:?}", line(b)))
            .collect()
    }

    /// The shortest texts that differ from the reference.
    fn shortest(&self, r: &mut Ran) -> Vec<String> {
        let mut bad = Vec::new();
        for (k, &b) in self.vals.iter().enumerate() {
            let got = r.text("_shortbuf", 24 * k as u32);
            let want = convref::shortest_text(self.p, convref::from_bits(self.p, b));
            if got != want {
                bad.push(format!("shortest {b:#x}: {got:?}, reference {want:?}"));
            }
        }
        bad
    }

    /// The strings that strtof, __sharc_strtof40 or strtod reads otherwise than the reference:
    /// the words of `pbits` (the float, the characters read, the two words of the 40-bit value,
    /// the first word of the double).
    fn read(&self, r: &mut Ran) -> Vec<String> {
        let mut bad = Vec::new();
        for (k, s) in self.strs.iter().enumerate() {
            let mut got = [0; 5];
            for (j, w) in got.iter_mut().enumerate() {
                *w = r.word("_pbits", (5 * k + j) as u32);
            }
            let (f, used) = convref::parse(s, 24);
            let f = convref::to_bits(24, f) as u32;
            let x = convref::to_bits(32, convref::parse(s, 32).0);
            let [x0, x1] = sir::arith::f40_words(x);
            let d = if self.p == 32 { x0 } else { f };
            let want = [f, used as u32, x0, x1, d];
            if got != want {
                bad.push(format!("{s:?}: {got:#x?}, reference {want:#x?}"));
            }
        }
        bad
    }
}

/// Builds and runs the program; checks every result against the reference.
fn check(args: &[&str]) {
    let o: Opts = parse_args(&args.iter().map(|s| s.to_string()).collect::<Vec<_>>()).unwrap();
    let p = if o.double == FloatFormat::F40 { 32 } else { 24 };
    let mut rng = Rng(0x0005_eed5_c0ff_ee00 ^ args.len() as u64);
    let w = Work {
        p,
        vals: values(p, 14, &mut rng),
        strs: strings(&mut rng),
    };
    let (code, cycles, s, exe) =
        simrun::run_c_program_opts(&[("conv.c", &w.source())], &o).unwrap();
    assert_eq!(code, 0);
    let mut r = Ran { s, exe };
    let mut bad = w.printed(&mut r);
    bad.extend(w.shortest(&mut r));
    bad.extend(w.read(&mut r));
    // printf and puts through the program's hook
    assert_eq!(
        r.text("_hook", 0),
        "42 ok  1.50|1.000000015e-01|2.5|end\n",
        "{args:?}"
    );
    assert!(bad.is_empty(), "{args:?}: {bad:#?}");
    eprintln!("{args:?}: {cycles} cycles");
}

// TRLC-LINKS: REQ-TC-1492, REQ-TC-1495, REQ-TC-1496
#[test]
fn conversions_2146x_double32() {
    check(&[]);
}

// TRLC-LINKS: REQ-TC-1492, REQ-TC-1495, REQ-TC-1496
#[test]
fn conversions_2146x_double40() {
    check(&["-fdouble=40"]);
}

// TRLC-LINKS: REQ-TC-1492, REQ-TC-1495, REQ-TC-1496
#[test]
fn conversions_2146x_long_double40() {
    check(&["-flong-double=40"]);
}

// TRLC-LINKS: REQ-TC-1492, REQ-TC-1495, REQ-TC-1496
#[test]
fn conversions_2156x_double32() {
    check(&["-mcpu=adsp-2156x"]);
}

// TRLC-LINKS: REQ-TC-1492, REQ-TC-1495, REQ-TC-1496
#[test]
fn conversions_2156x_double40() {
    check(&["-mcpu=adsp-2156x", "-fdouble=40"]);
}

// TRLC-LINKS: REQ-TC-1492, REQ-TC-1495, REQ-TC-1496
#[test]
fn conversions_2156x_long_double40() {
    check(&["-mcpu=adsp-2156x", "-flong-double=40"]);
}

/// A program that prints integers with __SHARC_INTEGER_PRINTF__, through the hook and into a
/// buffer.
const INT_PROG: &str = r#"
#define __SHARC_INTEGER_PRINTF__
#include <stdio.h>
char hook[100];
char buf[100];
int hook_n;
int __sharc_putchar(int c)
{
    hook[hook_n++] = (char)c;
    return c;
}
int main(void)
{
    volatile int x = -1234567;
    int n = printf("%d|%08x|%-5s|%c\n", x, 0xbeefu, "ab", 'z');
    n += snprintf(buf, sizeof buf, "%llu %+d", 18446744073709551615ull, x);
    n += sprintf(buf + 40, "%o %d", 8u, 5);
    return n;
}
"#;

// TRLC-LINKS: REQ-TC-1497
/// The integer-only functions print, in every double model, and link no float formatter.
#[test]
fn integer_printf_links_no_float_formatter() {
    for args in [
        &["-fdouble=32"][..],
        &["-fdouble=40"],
        &["-fdouble=64", "-mcpu=adsp-2156x"],
    ] {
        let o = parse_args(&args.iter().map(|s| s.to_string()).collect::<Vec<_>>()).unwrap();
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("ip.c", INT_PROG)], &o).unwrap();
        let has = |n: &str| exe.symbols.iter().any(|s| s.name == n);
        assert!(has("___sharc_vformat"), "{args:?}: the engine is linked");
        for n in ["___sharc_fmt_fp", "___sharc_dec_set", "___sharc_fp_from32"] {
            assert!(!has(n), "{args:?}: {n} is linked");
        }
        let mut r = Ran { s, exe };
        assert_eq!(r.text("_hook", 0), "-1234567|0000beef|ab   |z\n");
        assert_eq!(r.text("_buf", 0), "18446744073709551615 -1234567");
        assert_eq!(r.text("_buf", 40), "10 5");
        assert_eq!(code, 26 + 29 + 4);
    }
}

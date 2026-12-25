// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Code size of the benchmark kernels and the run-time library, in instruction units
//! (48-bit words of the code sections), with `-Os` and `-O2`. Fails if a file grows past
//! its budget (the measured size plus 5 %, rounded up; update the table with the
//! measurement when a change is meant to grow code) or if `-Os` is larger than `-O2`.
//! Print the table with `cargo test -p sharc-cc --test code_size -- --nocapture`
//! (docs/perf.md).

use sharc_cc::driver::{self, Opts};
use std::path::Path;

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

/// (file, budget -Os, budget -O2) in instruction units.
const BUDGET: &[(&str, u32, u32)] = &[
    // -O2 717 measured (409 before): the section-major interchange adds its run-time test and
    // the interchanged nest, the original stays as the fallback (5 993 -> 1 733 cycles).
    ("biquad_cascade.c", 262, 760),
    ("bq_block.c", 356, 485),
    // -O2 1170 measured (-Os 141 <= 260): Run 4 unrolled/SIMD-pipelined conv_cmac at -O2
    // (24 730 -> 20 216 cycles, -18.3%).
    ("conv_cmac.c", 260, 1250),
    ("fir_cab.c", 188, 446),
    // -O2 960 / 780 measured (about 752 / 653 before, from the old budgets): divisions are
    // inline at -O2 (isel's fdiv, ~30 words per site and a stub, instead of a call).
    // -O2 1249 measured (960 before): loops with inline divisions are iteration-paired
    // (REQ-TC-711), the paired loop and its fix-up next to the original one (sharc-bench
    // lstm_cell -O2 266 132 -> 183 596 cycles).
    ("lstm_cell.c", 446, 1312),
    // -O2 830 measured after the SIMD extensions (780 before): node_mix's SIMD loops are
    // now pipelined in two stages (12 151 -> 12 202 cycles, short trips).
    ("node_mix.c", 360, 872),
    ("svf_voices.c", 410, 506),
    ("wavenet_layers.c", 727, 1199),
    // With -fegraph -fproven-peep (the flags gate) 519 / 573 measured: the FFT and biquad
    // loops are pipelined (biquad 5 625 -> 5 439, FFT 17 736 -> 16 987 cycles there).
    // 592 / 646 measured (420 / 474 before): `sharc_biquad_f` is `hot`, so -Os compiles it
    // for speed too, and the section-major interchange adds its test and nest (+172 words).
    // -O2 700 measured with the inline divisions (646 before).
    // 680 / 746 measured after run-3 inline-helper and spill-home changes (`sharc_biquad_f` is `hot`).
    ("dsp.c", 714, 784),
    // Together 2 981 / 3 605 measured.
    ("rt.c", 1410, 1715),
    ("rt40.c", 1663, 2005),
    ("string.c", 59, 68),
    ("softdouble.c", 3831, 6160),
];

fn text_words(path: &Path, size: bool) -> u32 {
    let src = std::fs::read_to_string(path).unwrap();
    let name = path.file_name().unwrap().to_string_lossy().into_owned();
    let o = Opts {
        opt_size: size,
        ..Default::default()
    };
    let asm = driver::to_asm(&src, &name, &o).unwrap();
    let obj = driver::assemble(&asm, &name, &o).unwrap();
    obj.sections
        .iter()
        .filter(|s| s.name.starts_with(".text"))
        .map(|s| s.size)
        .sum()
}

// TRLC-LINKS: REQ-TC-061, REQ-TC-056, REQ-TC-205
#[test]
fn code_size_within_budget() {
    let bench = Path::new(ROOT).join("tests/bench");
    let rt = Path::new(ROOT).join("../libsharc-rt/src");
    let mut fails = Vec::new();
    eprintln!("| file | -Os | -O2 |\n|---|---|---|");
    let (mut tot_s, mut tot_o) = (0, 0);
    for (f, bs, bo) in BUDGET {
        let p = if bench.join(f).exists() {
            bench.join(f)
        } else {
            rt.join(f)
        };
        let (s, o) = (text_words(&p, true), text_words(&p, false));
        eprintln!("| `{}` | {} | {} |", f, s, o);
        tot_s += s;
        tot_o += o;
        if s > *bs || o > *bo {
            fails.push(format!(
                "{}: -Os {} (budget {}), -O2 {} (budget {})",
                f, s, bs, o, bo
            ));
        }
        if s > o {
            fails.push(format!("{}: -Os {} larger than -O2 {}", f, s, o));
        }
    }
    eprintln!("| total | {} | {} |", tot_s, tot_o);
    assert!(fails.is_empty(), "code size:\n{}", fails.join("\n"));
}

/// Per-function selection: in an `-Os` file, `hot` and `optimize("O2")` functions are
/// optimised for speed; in an `-O2` file, `cold` and `optimize("Os")` ones for size.
#[test]
fn per_function_attributes() {
    let src = r#"
float a[64], b[64];
float plain(int n) { float s = 0; for (int k = 0; k < n; k++) s += a[k] * b[k]; return s; }
__attribute__((hot)) float fast1(int n) { return plain(n); }
__attribute__((optimize("O2"))) float fast2(int n) { return plain(n); }
__attribute__((cold)) float small1(int n) { return plain(n); }
__attribute__((optimize("Os"))) float small2(int n) { return plain(n); }
"#;
    for file_size in [true, false] {
        let o = Opts {
            opt_size: file_size,
            ..Default::default()
        };
        let m = sharc_cc::c_to_sir(src, "attr.c", &o).unwrap();
        let size = |n: &str| m.func(n).unwrap().attrs.opt_size;
        assert_eq!(size("_plain"), file_size);
        assert!(!size("_fast1") && !size("_fast2"));
        assert!(size("_small1") && size("_small2"));
    }
}

/// `__attribute__((noinline))` keeps calls to a function as calls, also when it is small
/// enough to inline into a smaller caller.
// TRLC-LINKS: REQ-TC-205
#[test]
fn noinline_attribute() {
    let src = r#"
static int __attribute__((noinline)) twice(int x) { return x + x; }
static int __attribute__((__noinline__)) thrice(int x) { return x + x + x; }
static int once(int x) { return x + 1; }
int use(int x) { return twice(x) + thrice(x) + once(x); }
"#;
    let m = sharc_cc::c_to_sir(src, "ni.c", &Opts::default()).unwrap();
    let f = m.func("_use").unwrap();
    let calls: Vec<String> = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter(|i| i.op == sir::Opcode::Call)
        .map(|i| format!("{:?}", i.imm))
        .collect();
    assert_eq!(calls.len(), 2, "{:?}", calls);
    assert!(
        calls.iter().any(|c| c.contains("twice")) && calls.iter().any(|c| c.contains("thrice"))
    );
    assert!(m.func("_twice").unwrap().attrs.noinline);
}

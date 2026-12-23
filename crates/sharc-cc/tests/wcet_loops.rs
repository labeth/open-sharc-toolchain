// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `#pragma loop_count` and `-fwcet-info` to the `.wcet.loops` section (crate::wcet): three
//! words per loop (header address, max, min), the header being the first body instruction
//! of a hardware loop or the back-edge target of a branch loop; the section survives
//! sharc-as and sharc-ld with its relocations resolved; nothing is emitted without a pragma
//! or the flag. The bounds divide when iterations of a loop run together.

use sharc_cc::driver::{parse_args, to_asm, to_sir, Opts};

const SRC: &str = r#"
float acc[64];
int tab[32];
void scale(float *x, int n, float g)
{
    #pragma loop_count(4, 64)
    for (int k = 0; k < n; k++)
        x[k] = x[k] * g;
}
int search(const int *p, int key)
{
    int k = 0;
    #pragma loop_count(32)
    while (p[k] != key)
        k++;
    return k;
}
void fill(void)
{
    for (int k = 0; k < 32; k++)
        tab[k] = k * 3;
}
"#;

/// The `.word` lines of the `.wcet.loops` section.
fn entries(asm: &str) -> Vec<String> {
    match asm.find(".section .wcet.loops") {
        Some(a) => asm[a..]
            .lines()
            .skip(1)
            .take_while(|l| l.trim_start().starts_with(".word"))
            .map(|l| l.trim().trim_end_matches(';').to_string())
            .collect(),
        None => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-223
#[test]
fn pragma_loop_count_gives_wcet_entries() {
    let asm = to_asm(SRC, "w.c", &Opts::default()).unwrap();
    let e = entries(&asm);
    // scale: hardware loops with a register count (min 0: the pipelined kernel may run
    // fewer times), one entry for each copy (SIMD, pipelined, fallback); search: a branch
    // loop with (32, 0); fill: no pragma, no entry.
    let scale: Vec<&String> = e.iter().filter(|x| x.contains("_scale_")).collect();
    assert!(
        !scale.is_empty()
            && scale
                .iter()
                .all(|x| x.starts_with(".word .Lwcet__scale_") && x.ends_with(", 64, 0")),
        "{:?}\n{}",
        e,
        asm
    );
    let search: Vec<&String> = e.iter().filter(|x| x.contains("_search_")).collect();
    assert_eq!(search.len(), 1, "{:?}", e);
    assert!(
        search[0].starts_with(".word .L_search_") && search[0].ends_with(", 32, 0"),
        "{:?}",
        e
    );
    assert!(!e.iter().any(|x| x.contains("_fill_")), "{:?}", e);
    // The DO loop's header label is right after its DO instruction.
    let l = scale[0]
        .split_whitespace()
        .nth(1)
        .unwrap()
        .trim_end_matches(',');
    let at = asm.find(&format!("\n{}:", l)).unwrap();
    let before = asm[..at].lines().last().unwrap();
    assert!(
        before.contains("DO") && before.contains("UNTIL LCE"),
        "{}",
        before
    );
}

// TRLC-LINKS: REQ-TC-223
#[test]
fn wcet_info_adds_constant_count_loops() {
    let o = Opts {
        wcet_info: true,
        ..Default::default()
    };
    let asm = to_asm(SRC, "w.c", &o).unwrap();
    let e = entries(&asm);
    assert!(
        e.iter()
            .any(|x| x.starts_with(".word .Lwcet__fill_") && x.ends_with(", 32, 32")),
        "{:?}\n{}",
        e,
        asm
    );
}

/// The bounds (max, min) of the loops of `f` in the optimised IR for `processor`, with
/// `loop_count(least, 65)` on an outer loop whose iterations the compiler runs several at a time.
fn outer_bounds(processor: &str, least: u32) -> Vec<(u32, u32)> {
    let src = format!(
        "float input[128];\nvoid f(float *a, const float *b, int n, int m)\n{{\n\
         #pragma loop_count({least}, 65)\nfor (int i = 0; i < n; i++) {{\nfloat s = 0.0f;\n\
         for (int k = 0; k < m; k++)\ns += input[k] * b[i + k];\na[i] = s;\n}}\n}}\n"
    );
    let o = parse_args(&["-S".into(), processor.into(), "p.c".into()]).unwrap();
    let m = to_sir(&src, "p.c", &o).unwrap();
    let mut bounds: Vec<_> = m.funcs[0]
        .blocks
        .iter()
        .filter_map(|b| b.loop_count)
        .collect();
    bounds.sort_unstable();
    bounds
}

// TRLC-LINKS: REQ-TC-223, REQ-TC-562
/// A paired loop runs a half, a fourfold one a quarter of the stated iterations, rounded down (a
/// least count of 1 becomes 0); the fourfold one leaves up to 3 over, the paired one a single one
/// without a loop. The loop as written stays for pointers that meet.
#[test]
fn iterations_run_together_divide_the_bounds() {
    for (least, half, quarter) in [(0, 0, 0), (1, 0, 0), (3, 1, 0), (5, 2, 1), (65, 32, 16)] {
        let two = outer_bounds("-mcpu=adsp-2146x", least);
        assert_eq!(two, [(32, half), (65, least)]);
        let four = outer_bounds("-mcpu=adsp-2156x", least);
        assert_eq!(four, [(3, 0), (16, quarter), (65, least)]);
    }
}

#[test]
fn no_pragma_no_section() {
    let src = "int t[8]; void f(void) { for (int k = 0; k < 8; k++) t[k] = k; }";
    let asm = to_asm(src, "n.c", &Opts::default()).unwrap();
    assert!(!asm.contains(".wcet.loops"), "{}", asm);
}

// TRLC-LINKS: REQ-TC-227
#[test]
fn bad_pragma_is_an_error() {
    let src = "void f(int n) {\n#pragma loop_count(8, 2)\nfor (int k = 0; k < n; k++) ; }";
    let e = to_asm(src, "b.c", &Opts::default()).unwrap_err();
    assert!(e.contains("loop_count"), "{}", e);
}

/// The section assembles and links: the header words become the loops' addresses.
#[test]
fn section_survives_assembler_and_linker() {
    let asm = to_asm(SRC, "w.c", &Opts::default()).unwrap();
    let (obj, d) = sharc_as::assemble_str("w.s", &asm, &Default::default());
    let obj = obj.unwrap_or_else(|| panic!("{:?}\n{}", d.errors, asm));
    let w = &obj.sections[obj.section_index(".wcet.loops").unwrap()];
    assert!(!w.flags.alloc);
    let n = entries(&asm).len();
    assert_eq!(w.data.len(), 3 * n);
    assert_eq!(w.relocs.len(), n);
}

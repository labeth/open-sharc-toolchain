// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The index of a delay line, `t = head - delay; if (head < delay) t += length`: the
//! subtraction sets the flags of the comparison, and the addition is conditional. On every
//! processor family, also where the difference overflows.

use sharc_cc::driver::{parse_args, to_asm, Opts};

const WRAP: &str = "unsigned wrap(int head, int delay, unsigned length) {
    unsigned t = (unsigned)head - (unsigned)delay;
    if (head < delay) t += length;
    return t;
}
";
const FAMILIES: [&str; 4] = ["adsp-2146x", "adsp-2137x", "adsp-21489", "adsp-2156x"];

/// The options `-Os` for `family`.
fn options(family: &str) -> Opts {
    parse_args(&[format!("-mcpu={family}"), "-Os".into()]).unwrap()
}

/// A `main` that returns how often `wrap` gives another value than here.
fn main_source() -> String {
    let ends = [0, 1, -1, 7, i32::MAX, i32::MIN + 1];
    let pairs = ends.iter().flat_map(|a| ends.iter().map(move |b| (*a, *b)));
    let rows: Vec<String> = pairs
        .map(|(a, b)| {
            let t = a.wrapping_sub(b);
            let want = if a < b { t.wrapping_add(48) } else { t };
            format!("{{{a}, {b}, {}}}", want)
        })
        .collect();
    format!(
        "unsigned wrap(int, int, unsigned);
const int rows[][3] = {{ {} }};
int main(void) {{
    int wrong = 0;
    for (int i = 0; i < {}; i++) wrong += (int)wrap(rows[i][0], rows[i][1], 48) != rows[i][2];
    return wrong;
}}
",
        rows.join(", "),
        rows.len()
    )
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn the_subtraction_is_the_comparison() {
    for family in FAMILIES {
        let asm = to_asm(WRAP, "wrap.c", &options(family)).unwrap();
        assert!(!asm.contains("COMP"), "{family}\n{asm}");
        assert_eq!(asm.matches("IF LT").count(), 1, "{family}\n{asm}");
    }
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn wrapped_indices_are_exact() {
    let main = main_source();
    for family in FAMILIES {
        let sources = [("wrap.c", WRAP), ("main.c", main.as_str())];
        let (status, ..) =
            sharc_bench::simrun::run_c_program_opts(&sources, &options(family)).unwrap();
        assert_eq!(status, 0, "{family}");
    }
}

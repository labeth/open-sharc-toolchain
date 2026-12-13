// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! The texts pasted into generated sources (`crates/sharc-faust/mit/`, MIT: they become part of
//! the user's program, README Licences) and the small text scanners the generator needs.

/// Every template file starts with this line, which is not part of the text.
const SPDX_LINE: &str = "/* SPDX-License-Identifier: MIT */\n";

// TRLC-LINKS: REQ-TC-055
/// A template's text without its licence line.
fn body(file: &'static str) -> &'static str {
    file.strip_prefix(SPDX_LINE)
        .expect("template file without its SPDX line")
}

// TRLC-LINKS: REQ-TC-055
/// The prelude of generated C: `FAUSTFLOAT`, the UI and metadata glue types, integer max/min.
pub fn prelude() -> &'static str {
    body(include_str!("../mit/prelude.c.in"))
}

// TRLC-LINKS: REQ-TC-055
/// The sharc-bench harness (`--bench`): `@name@`, `@nin@`, `@nout@`.
pub fn bench_harness() -> &'static str {
    body(include_str!("../mit/bench_harness.c.in"))
}

// TRLC-LINKS: REQ-TC-055
/// The SIR module's declarations: `@name@`, `@words@`.
pub fn sir_decls() -> &'static str {
    body(include_str!("../mit/sir_decls.c.in"))
}

// TRLC-LINKS: REQ-TC-070
/// The difftest's bump allocator for Faust's table sub-containers.
pub fn difftest_alloc() -> &'static str {
    body(include_str!("../mit/difftest_alloc.c.in"))
}

// TRLC-LINKS: REQ-TC-070
/// The difftest harness: `@name@`, `@frames@`, `@nset@`, `@nin@`, `@nout@`, `@rate@`,
/// `@ratio@`.
pub fn difftest_harness() -> &'static str {
    body(include_str!("../mit/difftest_harness.c.in"))
}

// TRLC-LINKS: REQ-TC-151
/// The difftest's SIR-path declarations: `@name@`, `@words@`.
pub fn difftest_sir_decls() -> &'static str {
    body(include_str!("../mit/difftest_sir_decls.c.in"))
}

// TRLC-LINKS: REQ-TC-055
/// `tpl` with every `@key@` replaced by its value.
pub fn fill(tpl: &str, vars: &[(&str, &str)]) -> String {
    let mut s = tpl.to_string();
    for (k, v) in vars {
        s = s.replace(&format!("@{k}@"), v);
    }
    s
}

// TRLC-LINKS: REQ-TC-055
/// A word character (regex `\w` on ASCII text).
pub fn is_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

// TRLC-LINKS: REQ-TC-055
/// The leading ASCII digits of `s` as a number and the rest, or None without a digit.
pub fn number_prefix(s: &str) -> Option<(u64, &str)> {
    let n = s.bytes().take_while(u8::is_ascii_digit).count();
    let v = s[..n].parse().ok()?;
    Some((v, &s[n..]))
}

// TRLC-LINKS: REQ-TC-055
/// Occurrences of the whole word `w` in `text` (regex `\bw\b`).
pub fn count_word(text: &str, w: &str) -> usize {
    let mut n = 0;
    let mut from = 0;
    while let Some(k) = text[from..].find(w) {
        let at = from + k;
        let end = at + w.len();
        let before = text[..at].chars().next_back().is_some_and(is_word);
        let after = text[end..].chars().next().is_some_and(is_word);
        if !before && !after {
            n += 1;
            from = end;
        } else {
            from = at + 1;
        }
    }
    n
}

// TRLC-LINKS: REQ-TC-055
/// The first span of `code` that starts with `head` and ends with the first `tail` after it
/// (regex `head.*?tail` with `.` matching newlines): (start, end).
pub fn span(code: &str, (head, tail): (&str, &str), from: usize) -> Option<(usize, usize)> {
    let at = from + code[from..].find(head)?;
    let body = at + head.len();
    let end = body + code[body..].find(tail)? + tail.len();
    Some((at, end))
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-055
    #[test]
    fn templates_lose_only_their_licence_line() {
        assert!(prelude().starts_with("\n/* ---- "));
        assert!(bench_harness().contains("static @name@ bench_dsp;"));
        assert!(!difftest_harness().contains("SPDX"));
    }

    // TRLC-LINKS: REQ-TC-055
    #[test]
    fn words_are_whole() {
        assert_eq!(count_word("fRec0[0] = fRec0[1] + fRec01;", "fRec0"), 2);
        assert_eq!(count_word("a_b a", "a"), 1);
        assert_eq!(span("x\nf() {\n}\ny", ("\nf()", "\n}\n"), 0), Some((1, 10)));
    }
}

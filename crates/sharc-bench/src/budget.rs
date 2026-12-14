// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Cycle budgets (`budgets.toml`) and the generated table in docs/perf.md.
//!
//! `budgets.toml` holds the last accepted measurement per flag set and kernel: cycles and
//! executed stack accesses of `bench_run()`, and the identity of the programs they were
//! measured on (`code`, crate::sim::program_id). The simulator is deterministic, so a
//! measurement repeats exactly; a kernel fails when it exceeds the accepted value by more than
//! [`MARGIN_PCT`] percent (the margin of sharc-cc's code-size budgets). A measurement more than
//! [`IMPROVED_PCT`] percent below the accepted value is reported, not failed (a ratchet: run
//! `sharc-bench --update-budgets` to accept it).
//!
//! A row is one measurement: its cycles and stack accesses come from the same run of the same
//! code, as `--update-budgets` writes them. A row whose fields were taken from different
//! builds (each field lowered on its own) pairs numbers no build produced and hides a rise of
//! the other one; when the measured code is the row's code but the numbers differ, the row
//! fails ([`judge`]). The file is a small TOML subset written and read here:
//!
//! ```toml
//! [O2]
//! "fir128.c" = { cycles = 12345, stack = 15, code = "0123456789abcdef" }
//! ```

use crate::{Kernel, Measured, Set};
use std::collections::BTreeMap;

/// Allowed growth over the accepted measurement, in percent.
pub const MARGIN_PCT: u64 = 5;
/// A measurement this many percent below the accepted one is reported as an improvement.
pub const IMPROVED_PCT: u64 = 3;

/// Markers around the generated table in docs/perf.md.
pub const BEGIN: &str = "<!-- bench:begin -->";
pub const END: &str = "<!-- bench:end -->";

/// An accepted measurement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Accepted {
    pub cycles: u64,
    pub stack: u64,
    /// The programs measured (crate::sim::program_id).
    pub code: u64,
}

/// Accepted measurements by (set, kernel file).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Budgets(pub BTreeMap<(Set, String), Accepted>);

/// The largest value within budget for an accepted value.
// TRLC-LINKS: REQ-TC-071
pub fn limit(accepted: u64) -> u64 {
    accepted + (accepted * MARGIN_PCT).div_ceil(100)
}

/// Checks a measurement against its accepted value: `Err` above budget, `Ok(Some(note))` for
/// an improvement to accept, `Ok(None)` otherwise.
// TRLC-LINKS: REQ-TC-071
pub fn judge(a: Accepted, m: Measured) -> Result<Option<String>, String> {
    let Measured {
        cycles,
        stack,
        code,
    } = m;
    if code == a.code && (cycles, stack) != (a.cycles, a.stack) {
        return Err(format!(
            "the accepted row (cycles {}, stack accesses {}) is not this code's measurement \
             (cycles {}, stack accesses {}): a row is one measurement, written by \
             `sharc-bench --update-budgets`, never lowered field by field",
            a.cycles, a.stack, cycles, stack
        ));
    }
    let mut over = Vec::new();
    if cycles > limit(a.cycles) {
        over.push(format!(
            "cycles {} over budget {} (accepted {}, +{:.1} %)",
            cycles,
            limit(a.cycles),
            a.cycles,
            pct(cycles, a.cycles)
        ));
    }
    if stack > limit(a.stack) {
        over.push(format!(
            "stack accesses {} over budget {} (accepted {})",
            stack,
            limit(a.stack),
            a.stack
        ));
    }
    if !over.is_empty() {
        return Err(over.join("; "));
    }
    if cycles * 100 < a.cycles * (100 - IMPROVED_PCT) {
        return Ok(Some(format!(
            "improved by {:.1} % ({} -> {} cycles): run `sharc-bench --update-budgets`",
            -pct(cycles, a.cycles),
            a.cycles,
            cycles
        )));
    }
    Ok(None)
}

// TRLC-LINKS: REQ-TC-071
fn pct(x: u64, base: u64) -> f64 {
    (x as f64 - base as f64) * 100.0 / (base as f64).max(1.0)
}

// TRLC-LINKS: REQ-TC-071
/// An inline table `{ cycles = N, stack = N, code = "HEX" }`.
fn accepted(val: &str) -> Result<Accepted, &'static str> {
    let inner = val
        .trim()
        .strip_prefix('{')
        .and_then(|v| v.strip_suffix('}'))
        .ok_or("value must be an inline table")?;
    let (mut cycles, mut stack, mut code) = (None, None, None);
    for field in inner.split(',') {
        let (k, v) = field.split_once('=').ok_or("expected field = value")?;
        let v = v.trim();
        let num = || v.parse::<u64>().map_err(|_| "not a number");
        match k.trim() {
            "cycles" => cycles = Some(num()?),
            "stack" => stack = Some(num()?),
            "code" => code = Some(code_id(v)?),
            _ => return Err("unknown field"),
        }
    }
    Ok(Accepted {
        cycles: cycles.ok_or("no cycles")?,
        stack: stack.ok_or("no stack")?,
        code: code.ok_or("no code (the programs the row was measured on)")?,
    })
}

// TRLC-LINKS: REQ-TC-071
/// A quoted program identity, 16 hexadecimal digits.
fn code_id(v: &str) -> Result<u64, &'static str> {
    let hex = v
        .strip_prefix('"')
        .and_then(|x| x.strip_suffix('"'))
        .filter(|x| x.len() == 16)
        .ok_or("code must be 16 hexadecimal digits in quotes")?;
    u64::from_str_radix(hex, 16).map_err(|_| "code must be 16 hexadecimal digits in quotes")
}

impl Budgets {
    // TRLC-LINKS: REQ-TC-071
    pub fn get(&self, set: Set, file: &str) -> Option<Accepted> {
        self.0.get(&(set, file.to_string())).copied()
    }

    // ENGMODEL-LINKS: IF-TC-BENCH-CLI, DO-TC-BUDGETS
    /// Parses `budgets.toml`.
    // TRLC-LINKS: REQ-TC-071
    pub fn parse(text: &str) -> Result<Budgets, String> {
        let mut b = Budgets::default();
        let mut set = None;
        for (n, raw) in text.lines().enumerate() {
            let line = raw.split('#').next().unwrap_or("").trim();
            if line.is_empty() {
                continue;
            }
            b.line(line, &mut set)
                .map_err(|m| format!("budgets.toml:{}: {}", n + 1, m))?;
        }
        Ok(b)
    }

    // TRLC-LINKS: REQ-TC-071
    /// One line: a `[set]` header or an entry of the current set.
    fn line(&mut self, line: &str, set: &mut Option<Set>) -> Result<(), &'static str> {
        if let Some(s) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
            *set = Some(Set::parse(s.trim()).ok_or("unknown flag set")?);
            return Ok(());
        }
        let set = set.ok_or("entry before a [set] header")?;
        let (key, val) = line.split_once('=').ok_or("expected key = value")?;
        let file = key
            .trim()
            .strip_prefix('"')
            .and_then(|k| k.strip_suffix('"'))
            .ok_or("key must be a quoted file name")?;
        let a = accepted(val)?;
        if self.0.insert((set, file.to_string()), a).is_some() {
            return Err("duplicate entry");
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-071
    /// The files of a set: the kernels in table order, then the others.
    fn files<'a>(&'a self, set: Set, kernels: &[Kernel]) -> Vec<&'a str> {
        let mut files: Vec<&str> = kernels.iter().map(|k| k.file).collect();
        let others = self.0.keys().filter(|(st, _)| *st == set);
        for (_, f) in others {
            if !files.contains(&f.as_str()) {
                files.push(f);
            }
        }
        files
    }

    // TRLC-LINKS: REQ-TC-071
    /// Writes `budgets.toml`, kernels in table order within each set.
    pub fn format(&self, kernels: &[Kernel]) -> String {
        let mut s = String::from(
            "# Accepted cycles and stack accesses of bench_run() per flag set and kernel\n\
             # (crates/sharc-bench/README.md). A kernel fails above the accepted value + 5 %.\n\
             # Each row is one measurement of the programs `code` names; never edit a field.\n\
             # Written by `cargo run -p sharc-bench --release -- --update-budgets`.\n",
        );
        for set in Set::ALL {
            s.push_str(&format!("\n[{}]\n", set.name()));
            let entries = self
                .files(set, kernels)
                .into_iter()
                .filter_map(|f| self.get(set, f).map(|a| (f, a)));
            for (f, a) in entries {
                s.push_str(&format!(
                    "\"{}\" = {{ cycles = {}, stack = {}, code = \"{:016x}\" }}\n",
                    f, a.cycles, a.stack, a.code
                ));
            }
        }
        s
    }

    /// The docs/perf.md table (between [`BEGIN`] and [`END`]).
    // TRLC-LINKS: REQ-TC-071
    pub fn perf_table(&self, kernels: &[Kernel]) -> String {
        let cell = |set: Set, f: &str| self.get(set, f).map_or("-".into(), |a| group(a.cycles));
        let mut s = String::from(
            "| kernel | file | -O2 cycles | per inner-loop unit | -O2 stack accesses | \
             -ffast-math cycles | -Os cycles |\n|---|---|---|---|---|---|---|\n",
        );
        for k in kernels {
            let o2 = self.get(Set::O2, k.file);
            s.push_str(&format!(
                "| {} | `{}` | {} | {} | {} | {} | {} |\n",
                k.what,
                k.file,
                cell(Set::O2, k.file),
                o2.map_or("-".into(), |a| format!(
                    "{:.1} per {}",
                    a.cycles as f64 / k.units as f64,
                    k.unit
                )),
                o2.map_or("-".into(), |a| group(a.stack)),
                cell(Set::Fast, k.file),
                cell(Set::Os, k.file),
            ));
        }
        s
    }
}

// TRLC-LINKS: REQ-TC-071
/// Digits in groups of three separated by spaces, as in docs/perf.md.
pub fn group(n: u64) -> String {
    let d = n.to_string();
    let mut s = String::new();
    for (i, c) in d.chars().enumerate() {
        if i > 0 && (d.len() - i).is_multiple_of(3) {
            s.push(' ');
        }
        s.push(c);
    }
    s
}

/// `md` with the text between the markers replaced by `table`.
// TRLC-LINKS: REQ-TC-071
pub fn splice(md: &str, table: &str) -> Result<String, String> {
    let b = md
        .find(BEGIN)
        .ok_or("docs/perf.md: no bench:begin marker")?;
    let e = md.find(END).ok_or("docs/perf.md: no bench:end marker")?;
    if e < b {
        return Err("docs/perf.md: bench markers out of order".into());
    }
    Ok(format!("{}\n{}{}", &md[..b + BEGIN.len()], table, &md[e..]))
}

// TRLC-LINKS: REQ-TC-071
/// The table currently between the markers of `md`.
pub fn current_table(md: &str) -> Option<&str> {
    let b = md.find(BEGIN)? + BEGIN.len();
    let e = md.find(END)?;
    md.get(b..e).map(|t| t.trim_start_matches('\n'))
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-071
    #[test]
    fn margin() {
        assert_eq!(limit(100), 105);
        assert_eq!(limit(101), 107);
        assert_eq!(limit(0), 0);
    }

    // TRLC-LINKS: REQ-TC-071
    #[test]
    fn verdicts() {
        let a = Accepted {
            cycles: 1000,
            stack: 10,
            code: 7,
        };
        let cases = [
            (1050, 10, Ok(false)),
            (1051, 10, Err(())),
            (1000, 11, Ok(false)),
            (1000, 12, Err(())),
            (969, 10, Ok(true)),
            (971, 10, Ok(false)),
        ];
        for (cycles, stack, want) in cases {
            let m = Measured {
                cycles,
                stack,
                code: 8,
            };
            let got = judge(a, m).map(|n| n.is_some()).map_err(|_| ());
            assert_eq!(got, want, "{cycles} {stack}");
        }
        let same = |cycles, stack| Measured {
            cycles,
            stack,
            code: 7,
        };
        assert_eq!(judge(a, same(1000, 10)), Ok(None));
    }

    // TRLC-LINKS: REQ-TC-071
    /// A row whose fields do not come from one measurement of its code fails on that code,
    /// even within the margin: the cycles of one build with the stack accesses of another.
    #[test]
    fn mixed_row_rejected() {
        let mixed = Accepted {
            cycles: 166_228,
            stack: 3979,
            code: 7,
        };
        let m = Measured {
            cycles: 166_228,
            stack: 4100,
            code: 7,
        };
        assert!(judge(mixed, m).is_err());
        assert_eq!(judge(mixed, Measured { code: 8, ..m }), Ok(None));
    }

    // TRLC-LINKS: REQ-TC-071
    #[test]
    fn round_trip() {
        let mut b = Budgets::default();
        b.0.insert(
            (Set::O2, "x.c".into()),
            Accepted {
                cycles: 12,
                stack: 3,
                code: 0x0123_4567_89ab_cdef,
            },
        );
        b.0.insert(
            (Set::Os, "x.c".into()),
            Accepted {
                cycles: 20,
                stack: 0,
                code: 1,
            },
        );
        assert_eq!(Budgets::parse(&b.format(&[])).unwrap(), b);
    }

    // TRLC-LINKS: REQ-TC-071
    /// A row outside a set, an unknown set, a row without stack accesses or without the code
    /// it was measured on, and a code that is not 16 hex digits are refused.
    #[test]
    fn malformed_rows_are_refused() {
        let bad = [
            "\"x.c\" = { cycles = 1, stack = 1 }",
            "[O3]",
            "[O2]\n\"x.c\" = { cycles = 1 }",
            "[O2]\n\"x.c\" = { cycles = 1, stack = 1 }",
            "[O2]\n\"x.c\" = { cycles = 1, stack = 1, code = \"12\" }",
        ];
        for text in bad {
            assert!(Budgets::parse(text).is_err(), "{text}");
        }
    }

    // TRLC-LINKS: REQ-TC-071
    #[test]
    fn grouping_and_splice() {
        assert_eq!(group(1234567), "1 234 567");
        assert_eq!(group(999), "999");
        let md = format!("a\n{}\nold\n{}\nb\n", BEGIN, END);
        let new = splice(&md, "| t |\n").unwrap();
        assert_eq!(new, format!("a\n{}\n| t |\n{}\nb\n", BEGIN, END));
        assert_eq!(current_table(&new), Some("| t |\n"));
    }
}

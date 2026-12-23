// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! Reports: counts per directory and verdict, the possibly out-of-bounds accesses with their
//! context path, the assumptions with the accesses that need them, and the baseline check
//! (accepted assumptions may only shrink).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::analyze::{Access, AccessKind, Verdict};

// TRLC-LINKS: REQ-TC-120
fn group(loc: &str) -> String {
    match loc.split_once('/') {
        Some((d, _)) => d.to_string(),
        None => "other".into(),
    }
}

// TRLC-LINKS: REQ-TC-120
fn kind(k: AccessKind) -> &'static str {
    match k {
        AccessKind::Load => "load",
        AccessKind::Store => "store",
        AccessKind::AsmCall => "asm-call",
        AccessKind::Unmodelled => "unmodelled",
        AccessKind::Dma => "dma",
        AccessKind::Array => "array",
        AccessKind::WrapCompare => "wrapping-compare",
    }
}

/// The state of [`normalize`]: the text so far, the bracket depth, whether the last
/// character written is a `#`.
#[derive(Default)]
struct Norm {
    o: String,
    depth: u32,
    last_hash: bool,
}

// TRLC-LINKS: REQ-TC-122
/// The index of the next space at or after `i` (or past the end).
fn to_space(cs: &[char], i: usize) -> usize {
    let mut j = i;
    while j < cs.len() && cs[j] != ' ' {
        j += 1;
    }
    j
}

// TRLC-LINKS: REQ-TC-122
/// Whether a symbolic bound (`<= s12+3`) starts at `i`.
fn sym_bound(cs: &[char], i: usize) -> bool {
    cs.get(i + 1) == Some(&'=') && cs.get(i + 3) == Some(&'s')
}

impl Norm {
    // TRLC-LINKS: REQ-TC-122
    fn hash(&mut self) {
        if !self.last_hash {
            self.o.push('#');
            self.last_hash = true;
        }
    }

    // TRLC-LINKS: REQ-TC-122
    fn open(&mut self) {
        if self.depth == 0 {
            self.hash();
        }
        self.depth += 1;
    }

    // TRLC-LINKS: REQ-TC-122
    /// A number (hex included) from `i`: one `#`; the index after it.
    fn number(&mut self, cs: &[char], i: usize) -> usize {
        let mut i = i;
        while i + 1 < cs.len() && (cs[i + 1].is_ascii_hexdigit() || cs[i + 1] == 'x') {
            i += 1;
        }
        self.hash();
        i + 1
    }

    // TRLC-LINKS: REQ-TC-122
    /// Takes the character at `i`; returns the index of the next one to take.
    fn step(&mut self, cs: &[char], i: usize) -> usize {
        let c = cs[i];
        match c {
            '[' | '{' => self.open(),
            ']' | '}' => self.depth = self.depth.saturating_sub(1),
            _ if self.depth > 0 => {}
            // a symbolic bound "<= s12+3": skip to the next space
            '<' | '>' if sym_bound(cs, i) => {
                return to_space(cs, to_space(cs, i) + 1);
            }
            '0'..='9' => return self.number(cs, i),
            '-' if cs.get(i + 1).is_some_and(|d| d.is_ascii_digit()) => {}
            _ => {
                self.o.push(c);
                self.last_hash = false;
            }
        }
        i + 1
    }
}

// TRLC-LINKS: REQ-TC-122
/// The text of a reason or an assumption without numbers, ranges and symbol names, so that
/// a key does not change when code moves or a bound shifts: digits become `#`, bracketed
/// ranges and sets become `#`, symbolic bounds (`<= s12+3`) are dropped.
pub fn normalize(t: &str) -> String {
    let cs: Vec<char> = t.chars().collect();
    let mut n = Norm::default();
    let mut i = 0;
    while i < cs.len() {
        i = n.step(&cs, i);
    }
    n.o.split_whitespace().collect::<Vec<_>>().join(" ")
}

// TRLC-LINKS: REQ-TC-122
/// The baseline keys of one access.
fn access_keys(a: &Access) -> Vec<String> {
    match &a.verdict {
        Verdict::Needs(s) => s
            .iter()
            .map(|x| format!("{} | {} | {}", a.func, kind(a.kind), normalize(x)))
            .collect(),
        Verdict::Oob(why, _) => vec![format!(
            "{} | {} | OOB: {}",
            a.func,
            kind(a.kind),
            normalize(why)
        )],
        Verdict::Proven => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-122
/// Keys of the baseline with their counts: every assumption use (function | kind |
/// assumption) and every POSSIBLE-OUT-OF-BOUNDS access still accepted while its fix is
/// pending (function | kind | OOB: reason). No line numbers: moved code keeps its keys.
/// A source line counts once per key: the copies of one access that unrolling or
/// duplication by the compiler makes are one access of the C.
pub fn keys(results: &[Access]) -> BTreeMap<String, usize> {
    let mut k: BTreeMap<String, usize> = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let uses = results
        .iter()
        .flat_map(|a| access_keys(a).into_iter().map(move |key| (&a.loc, key)));
    for (loc, key) in uses {
        if loc.is_empty() || seen.insert((loc.clone(), key.clone())) {
            *k.entry(key).or_default() += 1;
        }
    }
    k
}

#[derive(Debug)]
pub struct Counts {
    pub proven: usize,
    /// Of the proven: in code no analysed context reaches.
    pub unreachable: usize,
    pub needs: usize,
    pub oob: usize,
}

// TRLC-LINKS: REQ-TC-120
pub fn counts(results: &[Access]) -> Counts {
    let mut c = Counts {
        proven: 0,
        unreachable: 0,
        needs: 0,
        oob: 0,
    };
    for a in results {
        match a.verdict {
            Verdict::Proven => c.proven += 1,
            Verdict::Needs(_) => c.needs += 1,
            Verdict::Oob(..) => c.oob += 1,
        }
        if a.detail.starts_with("unreachable") {
            c.unreachable += 1;
        }
    }
    c
}

// TRLC-LINKS: REQ-TC-120
/// The accesses per directory: proven, assumption, possible out of bounds.
fn dir_counts(results: &[Access]) -> BTreeMap<String, [usize; 3]> {
    let mut by: BTreeMap<String, [usize; 3]> = BTreeMap::new();
    for a in results {
        let e = by.entry(group(&a.loc)).or_default();
        match a.verdict {
            Verdict::Proven => e[0] += 1,
            Verdict::Needs(_) => e[1] += 1,
            Verdict::Oob(..) => e[2] += 1,
        }
    }
    by
}

// TRLC-LINKS: REQ-TC-120
/// Counts per directory and verdict.
fn dir_table(o: &mut String, results: &[Access]) {
    let by = dir_counts(results);
    let _ = writeln!(
        o,
        "\n{:<12} {:>8} {:>8} {:>8}",
        "directory", "proven", "assume", "possible-oob"
    );
    let mut tot = [0usize; 3];
    for (g, c) in &by {
        let _ = writeln!(o, "{:<12} {:>8} {:>8} {:>8}", g, c[0], c[1], c[2]);
        for (t, n) in tot.iter_mut().zip(c) {
            *t += n;
        }
    }
    let _ = writeln!(
        o,
        "{:<12} {:>8} {:>8} {:>8}",
        "total", tot[0], tot[1], tot[2]
    );
}

// TRLC-LINKS: REQ-TC-120
/// Every POSSIBLE-OUT-OF-BOUNDS access with its context path and pointer.
fn oob_section(o: &mut String, results: &[Access]) {
    let _ = writeln!(o, "\n== POSSIBLE-OUT-OF-BOUNDS ==");
    for a in results {
        if let Verdict::Oob(why, path) = &a.verdict {
            let _ = writeln!(
                o,
                "{} {} ({} {}w): {}\n    path {}\n    pointer {}",
                a.loc,
                a.func,
                kind(a.kind),
                a.words,
                why,
                path,
                a.detail
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-120
/// Every assumption with the accesses that need it (the first six).
fn needs_section(o: &mut String, results: &[Access]) {
    let _ = writeln!(o, "\n== NEEDS-ASSUMPTION (assumption: accesses) ==");
    let mut need: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let uses = results
        .iter()
        .filter_map(|a| match &a.verdict {
            Verdict::Needs(s) => Some((a, s)),
            _ => None,
        })
        .flat_map(|(a, s)| s.iter().map(move |x| (x, a)));
    for (x, a) in uses {
        need.entry(x.clone())
            .or_default()
            .push(format!("{} {}", a.loc, a.func));
    }
    for (k, v) in &need {
        let _ = writeln!(o, "{} ({})", k, v.len());
        for x in v.iter().take(6) {
            let _ = writeln!(o, "    {}", x);
        }
        if v.len() > 6 {
            let _ = writeln!(o, "    ... {} more", v.len() - 6);
        }
    }
}

// TRLC-LINKS: REQ-TC-120
pub fn text(results: &[Access], notes: &BTreeSet<String>, header: &str) -> String {
    let mut o = String::new();
    let _ = writeln!(o, "{}", header);
    dir_table(&mut o, results);
    oob_section(&mut o, results);
    needs_section(&mut o, results);
    let _ = writeln!(o, "\n== notes ==");
    for n in notes {
        let _ = writeln!(o, "{}", n);
    }
    o
}

/// The accepted list: `frozen DATE`, then lines `DATE COUNT key`.
#[derive(Debug)]
pub struct Baseline {
    pub frozen: String,
    pub entries: BTreeMap<String, (String, usize)>,
    pub errors: Vec<String>,
}

// TRLC-LINKS: REQ-TC-122
pub fn parse_baseline(list: &str) -> Baseline {
    let mut b = Baseline {
        frozen: String::new(),
        entries: BTreeMap::new(),
        errors: Vec::new(),
    };
    for l in list.lines() {
        let l = l.trim();
        if l.is_empty() || l.starts_with('#') {
            continue;
        }
        if let Some(d) = l.strip_prefix("frozen ") {
            b.frozen = d.trim().to_string();
            continue;
        }
        let mut it = l.splitn(3, ' ');
        match (
            it.next(),
            it.next().and_then(|n| n.parse::<usize>().ok()),
            it.next(),
        ) {
            (Some(d), Some(n), Some(k)) => {
                b.entries.insert(k.trim().to_string(), (d.to_string(), n));
            }
            _ => b.errors.push(format!("bad baseline line: {}", l)),
        }
    }
    b
}

// TRLC-LINKS: REQ-TC-122
/// Checks the uses against the accepted list. Fails on a key not listed, on a count above
/// the listed one, and on an entry dated after the frozen date. A count that fell, or a key
/// no longer used, is a notice (the list may be lowered with `--update-baseline`): code that
/// moves or gets safer never fails the check, new or more findings do.
pub fn check_baseline(used: &BTreeMap<String, usize>, list: &str) -> (Vec<String>, Vec<String>) {
    let b = parse_baseline(list);
    let mut errs = b.errors.clone();
    let mut notes = Vec::new();
    for (k, (d, n)) in &b.entries {
        if !b.frozen.is_empty() && d.as_str() > b.frozen.as_str() {
            errs.push(format!(
                "entry dated {} after frozen {}: {}",
                d, b.frozen, k
            ));
        }
        notes.extend(fallen(k, *n, used.get(k)));
    }
    errs.extend(
        used.iter()
            .filter_map(|(k, u)| risen(k, *u, b.entries.get(k).map(|e| e.1))),
    );
    (errs, notes)
}

// TRLC-LINKS: REQ-TC-122
/// The notice for a listed key used less (or no longer).
fn fallen(k: &str, n: usize, used: Option<&usize>) -> Option<String> {
    match used {
        None => Some(format!("no longer needed (lower the list): {}", k)),
        Some(u) if *u < n => Some(format!("fell from {} to {} (lower the list): {}", n, u, k)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-122
/// The error for a key not listed, or used more than listed.
fn risen(k: &str, u: usize, listed: Option<usize>) -> Option<String> {
    match listed {
        None => Some(format!("new ({}): {}", u, k)),
        Some(n) if u > n => Some(format!("rose from {} to {}: {}", n, u, k)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-122
/// The list lowered to the current counts (entries gone are removed, counts that fell are
/// lowered, dates kept); new or risen entries are left out (they still fail the check).
pub fn lower_baseline(used: &BTreeMap<String, usize>, list: &str, header: &str) -> String {
    let b = parse_baseline(list);
    let mut s = String::from(header);
    s.push_str(&format!("frozen {}\n", b.frozen));
    for (k, (d, n)) in &b.entries {
        if let Some(u) = used.get(k) {
            s.push_str(&format!("{} {} {}\n", d, (*u).min(*n), k));
        }
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-122
    #[test]
    fn baseline_counts_only_fall() {
        let used: BTreeMap<String, usize> = [("f | load | A".to_string(), 2)].into();
        let ok = "frozen 2026-11-27\n2026-11-27 2 f | load | A\n";
        assert!(check_baseline(&used, ok).0.is_empty());
        let (e, n) = check_baseline(
            &used,
            "frozen 2026-11-27\n2026-11-27 3 f | load | A\n2026-11-27 1 g | load | B\n",
        );
        assert!(e.is_empty() && n.len() == 2, "{:?} {:?}", e, n);
        let e = check_baseline(&used, "frozen 2026-11-27\n2026-11-27 1 f | load | A\n").0;
        assert!(e[0].contains("rose"));
        let e = check_baseline(&used, "frozen 2026-11-27\n2026-11-28 2 f | load | A\n").0;
        assert!(e[0].contains("after frozen"));
        let e = check_baseline(&used, "frozen 2026-11-27\n").0;
        assert!(e[0].contains("new"));
        let l = lower_baseline(
            &used,
            "frozen 2026-11-27\n2026-11-27 3 f | load | A\n2026-11-27 1 g | load | B\n",
            "",
        );
        assert_eq!(l, "frozen 2026-11-27\n2026-11-27 2 f | load | A\n");
    }

    // TRLC-LINKS: REQ-TC-122
    #[test]
    fn unrolled_copies_of_one_access_count_once() {
        let acc = |loc: &str| Access {
            func: "f".into(),
            loc: loc.into(),
            kind: AccessKind::Load,
            words: 1,
            verdict: Verdict::Oob("offset [0, 9] in a of {8} words".into(), String::new()),
            detail: String::new(),
            contexts: 1,
        };
        let k = keys(&[acc("t.c:3"), acc("t.c:3"), acc("t.c:4")]);
        assert_eq!(k.values().copied().collect::<Vec<_>>(), vec![2]);
    }

    // TRLC-LINKS: REQ-TC-122
    #[test]
    fn keys_survive_code_movement() {
        assert_eq!(
            normalize("offset [6, 8956] <= s12+3 (+1 words) in g_eng of {8878} words"),
            normalize("offset [7, 9000] (+1 words) in g_eng of {8879} words")
        );
        assert_eq!(
            normalize("A-SIZE: arg 0 of f has at least 12 words"),
            "A-SIZE: arg # of f has at least # words"
        );
    }
}

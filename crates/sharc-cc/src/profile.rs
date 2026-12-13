// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Profile-guided speed or size per function (`-fprofile-use=FILE`). The profile comes
//! from the simulator's per-function cycle profiler (`sharc::profile::Profiler::per_function`,
//! written by a run harness). The format:
//!
//! ```text
//! # sharc-profile v1
//! <symbol>[@<file stem>] <cycles> [<calls> [<max cycles per call>]]
//! ```
//!
//! Lines starting with `#` are comments, and several files may be concatenated. Values for
//! the same symbol add up; for the per-call maximum the larger one wins. A `@stem`
//! qualifier names the translation unit, for static functions whose names repeat across
//! files. For a symbol with qualified lines, only those of this file count; otherwise the
//! unqualified lines do.
//!
//! A function of the translation unit is hot (compiled for speed) if its total cycles are
//! at least `-fprofile-hot=N` (default 1, so any function that ran), or its largest single
//! call reaches `-fprofile-hot-call=N`. Every other function is compiled for size. Explicit
//! `hot`, `cold` and `optimize(...)` attributes win over the profile.

use std::collections::BTreeMap;

/// One symbol's totals: cycles, calls, largest call.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Entry {
    pub cycles: u64,
    pub calls: u64,
    pub max_call: u64,
}

/// A parsed profile: (symbol, optional file stem) to totals.
#[derive(Clone, Debug, Default)]
pub struct Profile {
    entries: BTreeMap<(String, Option<String>), Entry>,
}

impl Profile {
    // TRLC-LINKS: REQ-TC-391
    pub fn parse(text: &str) -> Result<Profile, String> {
        let mut p = Profile::default();
        for (n, line) in text.lines().enumerate() {
            let l = line.trim();
            if l.is_empty() || l.starts_with('#') {
                continue;
            }
            let bad = || {
                format!(
                    "profile line {}: expected `symbol[@stem] cycles [calls [max]]`",
                    n + 1
                )
            };
            let mut w = l.split_whitespace();
            let sym = w.next().ok_or_else(bad)?;
            let num = |s: Option<&str>| -> Result<Option<u64>, String> {
                s.map(|x| x.parse::<u64>().map_err(|_| bad())).transpose()
            };
            let cycles = num(w.next())?.ok_or_else(bad)?;
            let calls = num(w.next())?.unwrap_or(0);
            let max_call = num(w.next())?.unwrap_or(0);
            if w.next().is_some() {
                return Err(bad());
            }
            let (name, stem) = match sym.split_once('@') {
                Some((a, b)) => (a.to_string(), Some(b.to_string())),
                None => (sym.to_string(), None),
            };
            let e = p.entries.entry((name, stem)).or_default();
            e.cycles += cycles;
            e.calls += calls;
            e.max_call = e.max_call.max(max_call);
        }
        Ok(p)
    }

    // TRLC-LINKS: REQ-TC-391
    /// The totals of `sym` in the translation unit with file stem `stem`.
    pub fn get(&self, sym: &str, stem: &str) -> Option<Entry> {
        let qualified = self
            .entries
            .range((sym.to_string(), Some(String::new()))..)
            .take_while(|((s, q), _)| s == sym && q.is_some())
            .count()
            > 0;
        if qualified {
            self.entries
                .get(&(sym.to_string(), Some(stem.to_string())))
                .copied()
        } else {
            self.entries.get(&(sym.to_string(), None)).copied()
        }
    }

    // TRLC-LINKS: REQ-TC-390, REQ-TC-391
    /// The cycles of all lines (every translation unit's functions).
    pub fn total(&self) -> u64 {
        self.entries.values().map(|e| e.cycles).sum()
    }

    // TRLC-LINKS: REQ-TC-391
    /// Symbols qualified with `stem`.
    pub fn qualified(&self, stem: &str) -> Vec<&str> {
        self.entries
            .keys()
            .filter(|(_, q)| q.as_deref() == Some(stem))
            .map(|(s, _)| s.as_str())
            .collect()
    }
}

/// The profile options of the driver.
#[derive(Clone, Debug, Default)]
pub struct Use {
    pub profile: Profile,
    /// Hot at this many total cycles.
    pub hot: u64,
    /// Hot at this many cycles in one call (column 4), if set.
    pub hot_call: Option<u64>,
    /// A profile was read (`-fprofile-hot` alone changes nothing).
    pub loaded: bool,
}

impl Use {
    // TRLC-LINKS: REQ-TC-391
    pub fn is_hot(&self, e: Option<Entry>) -> bool {
        e.is_some_and(|e| e.cycles >= self.hot || self.hot_call.is_some_and(|h| e.max_call >= h))
    }
}

/// The file a profile is applied to ([`apply`]).
pub struct File<'a> {
    /// The file's stem, which qualified profile lines name.
    pub stem: &'a str,
    /// Whether an attribute fixes the speed or size of a function.
    pub explicit: &'a dyn Fn(&str) -> bool,
}

impl std::fmt::Debug for File<'_> {
    // TRLC-LINKS: REQ-TC-390, REQ-TC-391
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("File")
            .field("stem", &self.stem)
            .finish_non_exhaustive()
    }
}

// TRLC-LINKS: REQ-TC-390, REQ-TC-391
/// Sets `opt_size` and `heat` of the module's functions from the profile, except those whose speed or
/// size an attribute fixes (`file.explicit`). Returns the diagnostics: qualified profile lines of
/// this file without a function.
pub fn apply(m: &mut sir::Module, u: &Use, file: &File) -> Vec<String> {
    let File { stem, explicit } = *file;
    let total = u.profile.total().max(1);
    for f in &mut m.funcs {
        let e = u.profile.get(&f.name, stem);
        let share = e.map_or(0, |e| e.cycles.saturating_mul(1000) / total);
        f.attrs.heat = u.loaded.then(|| share.min(1000) as u16);
        if explicit(&f.name) {
            continue;
        }
        f.attrs.opt_size = !u.is_hot(e);
    }
    u.profile
        .qualified(stem)
        .into_iter()
        .filter(|s| !m.funcs.iter().any(|f| f.name == *s))
        .map(|s| {
            format!(
                "profile names `{}@{}`, which this file does not define",
                s, stem
            )
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-391
    #[test]
    fn qualified_lines_win_and_sum() {
        let p = Profile::parse(
            "# sharc-profile v1\n_run 100 4 30\n_run 5\n_report@tuner 7 1 7\n_report@looper 0\n",
        )
        .unwrap();
        let run = p.get("_run", "x").unwrap();
        assert_eq!(run.cycles, 105);
        assert_eq!(run.max_call, 30);
        assert_eq!(p.get("_report", "tuner").unwrap().cycles, 7);
        assert_eq!(p.get("_report", "looper").unwrap().cycles, 0);
        let other = p.get("_report", "other");
        assert_eq!(other, None);
        assert!(Profile::parse("_x y\n").is_err());
        let u = Use {
            profile: p,
            hot: 1,
            hot_call: Some(20),
            loaded: true,
        };
        assert!(u.is_hot(u.profile.get("_run", "x")));
        assert!(!u.is_hot(u.profile.get("_report", "looper")));
        assert!(!u.is_hot(None));
    }
}

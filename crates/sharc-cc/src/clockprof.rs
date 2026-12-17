// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Clocking profiles (docs/design/clocking.md 4.30, REQ-TC-1020..1026): the samples and fires a
//! profile run measured for each clocked loop, and the cycles of the plain loop and of the
//! fires, which the gain decision ([`crate::clockgain`]) weighs in place of an assumed fire
//! rate and of the terms that depend on the input.
//!
//! The flow, as for a cycle profile (`-fprofile-use`, [`crate::profile`]):
//!
//! 1. `-fclock-profile-generate`: the gain decision weighs every bound loop as usual but keeps
//!    every kernel, so the profile run takes each one, and records each loop's
//!    [`Loop`] (its function, kernel, guard routine and [`key`]) for the harness
//!    ([`take_loops`]); its note names the key.
//! 2. A run of a representative input in the simulator (sharc-bench `--clock-profile-out`):
//!    a loop's fires are the entries to its guard's routine, its samples the iterations of
//!    the function's one hardware loop in the same program built without the pass (the
//!    decision's `T` is that loop's cost an iteration), its calls the entries to the kernel;
//!    and the cycles the plain loop's body took and those the guard's routine and the exact
//!    iteration took. Nothing in the code under test changes: the simulator counts
//!    executions and cycles by address.
//! 3. `-fclock-profile-use=FILE`: when the file has a line for a loop's function with its
//!    key, the decision's rate is its fires over its samples, its `T` the plain loop's
//!    cycles a sample, and a fire's routine and exact iteration their cycles a fire: the
//!    terms that depend on the input, measured on it (the kernel's own, `II`, `B`, `C` and
//!    its way back into the loop, stay read from the listing).
//!
//! The format:
//!
//! ```text
//! # sharc-clock-profile v1
//! <function symbol> <key> <samples> <fires> [<calls> [<plain cycles> <fire cycles>]]
//! ```
//!
//! `#` starts a comment line; files may be concatenated (several inputs): lines with the same
//! function and key add up. The key is 16 hexadecimal digits, a 64-bit FNV-1a hash of the
//! code the decision weighs (the plain function's instructions, the kernel's and the guard
//! routine's): a profile measured on other code, after the source, the options or the
//! compiler changed, has another key; its line is stale, ignored with a note
//! ([`Found::Stale`]), and the loop is decided as if it had no line.

use std::cell::RefCell;
use std::collections::BTreeMap;

/// The first line of a profile the harness writes.
pub const HEADER: &str = "# sharc-clock-profile v1";

/// What a profile run measured for one loop.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Entry {
    /// The plain loop's iterations (samples).
    pub samples: u64,
    /// The entries to the guard's routine (fires, the budget's forced ones included).
    pub fires: u64,
    /// The entries to the kernel (calls), for the report.
    pub calls: u64,
    /// The cycles of the plain loop's body over the run (0: not measured).
    pub plain_cycles: u64,
    /// The cycles of the guard's routine and the exact iteration over the run.
    pub fire_cycles: u64,
}

impl Entry {
    // TRLC-LINKS: REQ-TC-1026
    /// Adds `o`'s counts.
    fn merge(&mut self, o: &Entry) {
        self.samples += o.samples;
        self.fires += o.fires;
        self.calls += o.calls;
        self.plain_cycles += o.plain_cycles;
        self.fire_cycles += o.fire_cycles;
    }
}

/// A parsed clocking profile: (function symbol, key) to totals.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Profile {
    entries: BTreeMap<(String, u64), Entry>,
}

/// What a profile says about one loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Found {
    /// A line with the loop's key, from a run that ran the loop.
    Measured(Entry),
    /// A line with the loop's key from a run that never ran the loop (no samples).
    NotRun,
    /// Lines for the function, none with the loop's key: measured on other code.
    Stale,
    /// No line for the function.
    Absent,
}

impl Profile {
    // TRLC-LINKS: REQ-TC-1021
    /// Parses profile text (the module's format).
    ///
    /// # Errors
    ///
    /// A line that is not `function key samples fires [calls [plain fire]]`, with its number.
    pub fn parse(text: &str) -> Result<Profile, String> {
        let mut p = Profile::default();
        for (n, line) in text.lines().enumerate() {
            let l = line.trim();
            if l.is_empty() || l.starts_with('#') {
                continue;
            }
            let bad = || {
                format!(
                    "clock profile line {}: expected `function key samples fires [calls [plain \
                     fire]]`",
                    n + 1
                )
            };
            let w: Vec<&str> = l.split_whitespace().collect();
            if ![4, 5, 7].contains(&w.len()) {
                return Err(bad());
            }
            let key = u64::from_str_radix(w[1], 16).map_err(|_| bad())?;
            let mut v = [0u64; 5];
            for (x, s) in v.iter_mut().zip(&w[2..]) {
                *x = s.parse::<u64>().map_err(|_| bad())?;
            }
            let [samples, fires, calls, plain_cycles, fire_cycles] = v;
            let e = Entry {
                samples,
                fires,
                calls,
                plain_cycles,
                fire_cycles,
            };
            p.add(w[0], key, e);
        }
        Ok(p)
    }

    // TRLC-LINKS: REQ-TC-1021, REQ-TC-1022
    /// What the profile says about the loop of function `func` whose code has key `key`.
    pub fn find(&self, func: &str, key: u64) -> Found {
        match self.entries.get(&(func.to_string(), key)) {
            Some(e) if e.samples > 0 => Found::Measured(*e),
            Some(_) => Found::NotRun,
            None if self.entries.keys().any(|(f, _)| f == func) => Found::Stale,
            None => Found::Absent,
        }
    }

    // TRLC-LINKS: REQ-TC-1092
    /// Whether the profile has a line for function `func` (with any key).
    pub fn has_function(&self, func: &str) -> bool {
        self.entries.keys().any(|(f, _)| f == func)
    }

    // TRLC-LINKS: REQ-TC-1090
    /// This profile with the lines of `new` in place of its own with the same function and
    /// key: a profile run's lines written over a file's, which keeps the lines of other code
    /// (the other processor's, other options').
    pub fn updated(&self, new: &Profile) -> Profile {
        let mut p = self.clone();
        for (k, e) in &new.entries {
            p.entries.insert(k.clone(), *e);
        }
        p
    }

    // TRLC-LINKS: REQ-TC-1021
    /// Adds a measured line.
    pub fn add(&mut self, func: &str, key: u64, e: Entry) {
        let t = self.entries.entry((func.to_string(), key)).or_default();
        t.merge(&e);
    }

    // TRLC-LINKS: REQ-TC-1021
    /// The profile as text ([`Profile::parse`] reads it back).
    pub fn text(&self) -> String {
        let mut s =
            format!("{HEADER}\n# function key samples fires calls plain-cycles fire-cycles\n");
        for ((f, k), e) in &self.entries {
            s.push_str(&format!(
                "{f} {k:016x} {} {} {} {} {}\n",
                e.samples, e.fires, e.calls, e.plain_cycles, e.fire_cycles
            ));
        }
        s
    }

    // TRLC-LINKS: REQ-TC-1021
    /// Whether the profile has no line.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

// TRLC-LINKS: REQ-TC-1022
/// The key of a loop's code: a 64-bit FNV-1a hash of the instruction texts of `parts` (the
/// plain function, the kernel, the guard's routine), each part and each instruction ended.
pub fn key(parts: &[&[String]]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut eat = |b: u8| h = (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3);
    for p in parts {
        for i in *p {
            i.bytes().for_each(&mut eat);
            eat(b'\n');
        }
        eat(0);
    }
    h
}

/// A loop the gain decision weighed: what a harness needs to measure it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Loop {
    /// The function whose loop it is (its plain build has the loop the samples count).
    pub func: String,
    /// The kernel's symbol (its entries are the calls).
    pub kernel: String,
    /// The guard's routine (its entries are the fires).
    pub routine: String,
    /// The exact iteration (its cycles and the routine's are a fire's).
    pub exact: String,
    /// The key of its code ([`key`]).
    pub key: u64,
}

thread_local! {
    /// The loops weighed on this thread since the last [`take_loops`].
    static LOOPS: RefCell<Vec<Loop>> = const { RefCell::new(Vec::new()) };
    /// The kernels a profile run's build kept on this thread since the last [`take_kept`].
    static KEPT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

// TRLC-LINKS: REQ-TC-1090
/// Counts a kernel a profile run's build kept (`-fclock-profile-generate`).
pub fn kept() {
    KEPT.with(|k| k.set(k.get() + 1));
}

// TRLC-LINKS: REQ-TC-1090
/// The kernels a profile run's build kept on this thread since the last call: none, and the
/// build is the one without a profile (a harness then need not run or compile it again).
pub fn take_kept() -> usize {
    KEPT.with(|k| k.replace(0))
}

// TRLC-LINKS: REQ-TC-1020
/// Records a loop the gain decision weighed.
pub fn record(l: Loop) {
    LOOPS.with(|v| v.borrow_mut().push(l));
}

// TRLC-LINKS: REQ-TC-1020
/// The loops the gain decision weighed on this thread since the last call (a harness's
/// profile run, after compiling with `-fclock-profile-generate`).
pub fn take_loops() -> Vec<Loop> {
    LOOPS.with(|v| std::mem::take(&mut *v.borrow_mut()))
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "# sharc-clock-profile v1\n_f 00000000000000ab 256 11 8 46500 11484\n\
                        _f 00000000000000ab 4096 150\n_g 1 0 0 0\n";

    // TRLC-LINKS: REQ-TC-1021, REQ-TC-1022, REQ-TC-1026
    #[test]
    fn a_profile_adds_up_and_finds_stale_lines() {
        let p = Profile::parse(TEXT).unwrap();
        let m = Entry {
            samples: 4352,
            fires: 161,
            calls: 8,
            plain_cycles: 46500,
            fire_cycles: 11484,
        };
        assert_eq!(p.find("_f", 0xab), Found::Measured(m));
        assert_eq!(p.find("_f", 0xac), Found::Stale);
        assert_eq!(p.find("_g", 1), Found::NotRun);
        assert_eq!(p.find("_h", 1), Found::Absent);
    }

    // TRLC-LINKS: REQ-TC-1026
    #[test]
    fn a_profile_reads_back_and_bad_lines_are_errors() {
        let p = Profile::parse(TEXT).unwrap();
        assert_eq!(Profile::parse(&p.text()).unwrap(), p);
        assert!(Profile::parse("_f ab 1").is_err());
        assert!(Profile::parse("_f ab 1 2 3 4").is_err());
        assert!(Profile::parse("_f zz 1 2").is_err());
    }

    // TRLC-LINKS: REQ-TC-1022
    #[test]
    fn the_key_follows_the_code() {
        let a = vec!["R0 = 1;".to_string()];
        let b = vec!["R0 = 2;".to_string()];
        assert_eq!(key(&[&a, &b]), key(&[&a, &b]));
        assert_ne!(key(&[&a, &b]), key(&[&b, &a]));
        // The parts are delimited: the same instructions split differently differ.
        let ab = vec!["R0 = 1;".to_string(), "R0 = 2;".to_string()];
        assert_ne!(key(&[&ab, &[]]), key(&[&a, &b]));
    }
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The proof ledger: discharged obligations as committed text, so that generated code
//! never depends on a solver being installed (docs/design/clocking.md section 3.1,
//! REQ-TC-797).
//!
//! A ledger is a text file of obligation functions ([`crate::oblige`]), each named
//! `@ob_<16 hex digits>`: a hash of [`ENCODING`] and of the function's text under the name
//! `@obligation`. An obligation is *in* a ledger when a function of that exact text is; the
//! hash only names the entry and marks entries written for another encoding (or edited by
//! hand), which are ignored. One ledger is compiled into this crate
//! (`proofs/obligations.sir`); a build may add its own file (`SIR_PROOFS=FILE`).
//!
//! A compile is *locked* by default: it reads ledgers and starts no solver, so an
//! obligation that is not recorded is not discharged, on every machine alike. With
//! `SIR_PROOFS_UPDATE=1` (and `SIR_PROOFS=FILE`) a missing obligation goes to the solvers
//! and, when discharged, is written to the file: the way entries are made. The test
//! `ledger_entries_are_proved` discharges every committed entry again.

use sir::Function;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::Mutex;

/// The version of the obligation encodings ([`crate::fexact`], [`crate::sem`],
/// [`crate::oblige`]). A change that could make a recorded proof stale raises it; entries
/// of another version are ignored.
pub const ENCODING: u32 = 1;

/// The name every obligation has when it is compared.
const PLAIN: &str = "@obligation";

/// The ledger compiled into this crate.
const BUILTIN: &str = include_str!("../proofs/obligations.sir");

// TRLC-LINKS: REQ-TC-797
/// The entry name of obligation text `plain` (a function named `@obligation`).
fn entry_name(plain: &str) -> String {
    let mut h: u64 = 0xCBF2_9CE4_8422_2325;
    let head = format!("encoding {ENCODING}\n");
    for b in head.bytes().chain(plain.bytes()) {
        h = (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01B3);
    }
    format!("@ob_{h:016x}")
}

// TRLC-LINKS: REQ-TC-797
/// The text obligation `f` is compared by: its text under the name `@obligation`.
fn plain_text(f: &Function) -> String {
    let mut g = f.clone();
    g.name = PLAIN[1..].to_string();
    g.to_string()
}

// TRLC-LINKS: REQ-TC-797
/// The entry name of obligation `f` (for messages).
pub fn name_of(f: &Function) -> String {
    entry_name(&plain_text(f))
}

/// A set of discharged obligations, and of *questions* the solvers answered with no
/// (entries named `@no_..`: a claim asked to choose between two sound forms, such as
/// "this row is an edge"; a recorded no only saves asking again).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Ledger {
    /// Entry name to the obligation's text under the name `@obligation`.
    entries: BTreeMap<String, String>,
    /// The same for the questions answered with no.
    refused: BTreeMap<String, String>,
}

// TRLC-LINKS: REQ-TC-868
/// The entry name of a question with text `plain` that was answered with no.
fn refusal_name(plain: &str) -> String {
    entry_name(plain).replacen("@ob_", "@no_", 1)
}

// TRLC-LINKS: REQ-TC-797
/// The functions of ledger text `text`: (name, text under that name).
fn chunks(text: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut cur: Option<(String, String)> = None;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("func ") {
            let name: String = rest.chars().take_while(|c| *c != '(').collect();
            cur = Some((name, String::new()));
        }
        let Some((_, body)) = cur.as_mut() else {
            continue;
        };
        body.push_str(line);
        body.push('\n');
        if line == "}" {
            out.extend(cur.take());
        }
    }
    out
}

impl Ledger {
    // TRLC-LINKS: REQ-TC-797
    /// The entries of ledger text `text`. A function whose name is not the hash of its text
    /// under the current [`ENCODING`] is not an entry.
    pub fn parse(text: &str) -> Ledger {
        let (mut entries, mut refused) = (BTreeMap::new(), BTreeMap::new());
        for (name, body) in chunks(text) {
            let plain = body.replacen(&name, PLAIN, 1);
            if entry_name(&plain) == name {
                entries.insert(name, plain);
            } else if refusal_name(&plain) == name {
                refused.insert(name, plain);
            }
        }
        Ledger { entries, refused }
    }

    // TRLC-LINKS: REQ-TC-797
    /// The ledger compiled into this crate.
    pub fn builtin() -> Ledger {
        Ledger::parse(BUILTIN)
    }

    // TRLC-LINKS: REQ-TC-797
    /// Whether obligation `f` is recorded: an entry with exactly its text.
    pub fn holds(&self, f: &Function) -> bool {
        let plain = plain_text(f);
        self.entries.get(&entry_name(&plain)) == Some(&plain)
    }

    // TRLC-LINKS: REQ-TC-797
    /// Records obligation `f`. The caller has discharged it.
    pub fn record(&mut self, f: &Function) {
        let plain = plain_text(f);
        self.refused.remove(&refusal_name(&plain));
        self.entries.insert(entry_name(&plain), plain);
    }

    // TRLC-LINKS: REQ-TC-868
    /// Whether question `f` is recorded as answered with no.
    pub fn refuses(&self, f: &Function) -> bool {
        let plain = plain_text(f);
        self.refused.get(&refusal_name(&plain)) == Some(&plain)
    }

    // TRLC-LINKS: REQ-TC-868
    /// Records that the solvers did not discharge question `f`.
    pub fn record_refused(&mut self, f: &Function) {
        let plain = plain_text(f);
        self.refused.insert(refusal_name(&plain), plain);
    }

    // TRLC-LINKS: REQ-TC-797
    /// The ledger as text: a header and the entries in name order.
    pub fn render(&self) -> String {
        let mut s = format!(
            "; sir-smt proof ledger, encoding {ENCODING}: obligations the solvers discharged.\n\
             ; Written with SIR_PROOFS_UPDATE=1 (docs/design/clocking.md section 3.1); not edited by hand.\n"
        );
        for (name, plain) in self.entries.iter().chain(&self.refused) {
            s.push_str(&plain.replacen(PLAIN, name, 1));
        }
        s
    }

    // TRLC-LINKS: REQ-TC-797
    /// Every entry as a function named after the entry (for proving it again).
    pub fn functions(&self) -> Vec<Function> {
        let parse = |(name, plain): (&String, &String)| {
            let text = plain.replacen(PLAIN, name, 1);
            let m = sir::parse_module(&text).unwrap_or_else(|e| panic!("ledger {name}: {e}"));
            m.funcs.into_iter().next().expect("one function per entry")
        };
        self.entries.iter().map(parse).collect()
    }

    // TRLC-LINKS: REQ-TC-797
    /// The number of entries.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    // TRLC-LINKS: REQ-TC-797
    /// Whether there is no entry.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// How an obligation was decided.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Recorded in a ledger: discharged, no solver started.
    Recorded,
    /// Not recorded, discharged by the solvers now and written to the build's ledger
    /// (update mode only).
    Proved,
    /// Not recorded and the compile is locked: not discharged, whatever is installed.
    Missing,
    /// Not recorded and the solvers did not discharge it (update mode only).
    Refused,
}

impl Verdict {
    // TRLC-LINKS: REQ-TC-797
    /// Whether the obligation counts as discharged.
    pub fn discharged(self) -> bool {
        matches!(self, Verdict::Recorded | Verdict::Proved)
    }
}

/// The ledgers of one build and what it does about a missing obligation.
#[derive(Clone, Debug, Default)]
pub struct Proofs {
    /// The compiled-in ledger.
    pub builtin: Ledger,
    /// The build's own ledger (the contents of `path`).
    pub local: Ledger,
    /// Where `local` is written in update mode.
    pub path: Option<PathBuf>,
    /// Update mode: prove what is missing and record it.
    pub update: bool,
}

impl Proofs {
    // TRLC-LINKS: REQ-TC-797
    /// The build's ledgers after `SIR_PROOFS` (a ledger file, read if it exists) and
    /// `SIR_PROOFS_UPDATE=1` (update mode; needs `SIR_PROOFS`, else the compile stays locked).
    pub fn from_env() -> Proofs {
        let path = std::env::var_os("SIR_PROOFS").map(PathBuf::from);
        let text = path.as_ref().and_then(|p| std::fs::read_to_string(p).ok());
        let update = std::env::var("SIR_PROOFS_UPDATE").is_ok_and(|v| v == "1");
        Proofs {
            builtin: Ledger::builtin(),
            local: Ledger::parse(&text.unwrap_or_default()),
            update: update && path.is_some(),
            path,
        }
    }

    // TRLC-LINKS: REQ-TC-797
    /// Decides obligation `f`. `prove` (the solvers) is called only in update mode and only
    /// for an obligation no ledger holds; what it discharges is recorded and the file
    /// written.
    pub fn decide(&mut self, f: &Function, prove: &mut dyn FnMut(&Function) -> bool) -> Verdict {
        if self.builtin.holds(f) || self.local.holds(f) {
            return Verdict::Recorded;
        }
        if !self.update {
            return Verdict::Missing;
        }
        if !prove(f) {
            return Verdict::Refused;
        }
        self.local.record(f);
        self.write();
        Verdict::Proved
    }

    // TRLC-LINKS: REQ-TC-868
    /// Answers question `f`: a claim whose failure is an answer, not a fault. Like
    /// [`Proofs::decide`], but a recorded no is [`Verdict::Refused`] without a solver, and
    /// update mode records the answer either way.
    pub fn ask(&mut self, f: &Function, prove: &mut dyn FnMut(&Function) -> bool) -> Verdict {
        if self.builtin.holds(f) || self.local.holds(f) {
            return Verdict::Recorded;
        }
        if self.builtin.refuses(f) || self.local.refuses(f) {
            return Verdict::Refused;
        }
        match self.update {
            true => self.answered(f, prove(f)),
            false => Verdict::Missing,
        }
    }

    // TRLC-LINKS: REQ-TC-868
    /// Records the solvers' answer `yes` to question `f` and writes the file.
    fn answered(&mut self, f: &Function, yes: bool) -> Verdict {
        let verdict = match yes {
            true => {
                self.local.record(f);
                Verdict::Proved
            }
            false => {
                self.local.record_refused(f);
                Verdict::Refused
            }
        };
        self.write();
        verdict
    }

    // TRLC-LINKS: REQ-TC-797
    /// Writes the build's ledger (whole file, through a temporary beside it).
    fn write(&self) {
        let Some(path) = &self.path else { return };
        let tmp = path.with_extension("tmp");
        let done =
            std::fs::write(&tmp, self.local.render()).and_then(|()| std::fs::rename(&tmp, path));
        if let Err(e) = done {
            eprintln!(
                "sir-smt: cannot write the proof ledger {}: {e}",
                path.display()
            );
        }
    }
}

static SESSION: Mutex<Option<Proofs>> = Mutex::new(None);

// TRLC-LINKS: REQ-TC-797
/// Decides obligation `f` for this process's build ([`Proofs::from_env`], read once):
/// from the ledgers, or in update mode by [`crate::oblige::discharged`] within
/// `timeout_ms` per obligation.
pub fn decide(f: &Function, timeout_ms: u64) -> Verdict {
    let mut s = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    let proofs = s.get_or_insert_with(Proofs::from_env);
    proofs.decide(f, &mut |g| crate::oblige::discharged(g, timeout_ms))
}

// TRLC-LINKS: REQ-TC-868
/// Answers question `f` for this process's build ([`Proofs::ask`]), in update mode by
/// [`crate::oblige::discharged`] within `timeout_ms`.
pub fn ask(f: &Function, timeout_ms: u64) -> Verdict {
    let mut s = SESSION.lock().unwrap_or_else(|e| e.into_inner());
    let proofs = s.get_or_insert_with(Proofs::from_env);
    proofs.ask(f, &mut |g| crate::oblige::discharged(g, timeout_ms))
}

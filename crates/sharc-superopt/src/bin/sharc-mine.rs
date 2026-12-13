// ENGMODEL-OWNER-UNIT: FU-TC-SUPEROPT
//! `sharc-mine [-I dir] [-D def] [--] manifest`: compiles each C file listed in the manifest
//! (one per line: `-Os|-O2 [flags] path`) and prints the most frequent straight-line windows
//! of 2 and 3 instructions at the `after-peep` hook point, with their counts.

use sharc_cc::hooks::{register_mir_pass, MirPass, Point};
use sharc_cc::mir::MFunc;
use sharc_cc::mir::MI;
use sharc_superopt::mine::{windows, Counts, Examples, Shape};
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

struct Grab(Arc<Mutex<Vec<MFunc>>>);

impl MirPass for Grab {
    // TRLC-LINKS: REQ-TC-106
    fn name(&self) -> &str {
        "mine"
    }
    // TRLC-LINKS: REQ-TC-106
    fn run(&self, f: &mut MFunc) {
        self.0.lock().unwrap().push(f.clone());
    }
}

/// Window counts per window length, and the examples.
struct Mined {
    counts: BTreeMap<usize, Counts>,
    examples: Examples,
    total: usize,
}

// ENGMODEL-LINKS: IF-TC-MINE-CLI, IF-TC-PASS-HOOK, FLOW-TC-PROVE-RULES, DO-TC-MIR, DO-TC-MINED-WINDOWS
// TRLC-LINKS: REQ-TC-106
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (common, manifest) = args.split_at(args.len() - 1);
    let store = Arc::new(Mutex::new(Vec::new()));
    register_mir_pass("mine", Point::AfterPeep, Arc::new(Grab(store.clone())));
    let mut m = Mined {
        counts: BTreeMap::new(),
        examples: BTreeMap::new(),
        total: 0,
    };
    for line in std::fs::read_to_string(&manifest[0]).unwrap().lines() {
        if line.trim().is_empty() {
            continue;
        }
        if let Some(fs) = compile(common, line, &store) {
            m.add(&fs);
        }
    }
    println!("# {} instructions at after-peep", m.total);
    println!("# instructions a rule per found window would save (overlapping windows counted once each): {}", m.saved());
    for (k, c) in &m.counts {
        m.print(*k, c);
    }
}

// TRLC-LINKS: REQ-TC-106
/// Compiles one manifest line and returns its functions at the hook point.
fn compile(common: &[String], line: &str, store: &Arc<Mutex<Vec<MFunc>>>) -> Option<Vec<MFunc>> {
    let mut a: Vec<String> = common.to_vec();
    a.extend(line.split_whitespace().map(String::from));
    a.push("-fmine".into());
    let mut o = sharc_cc::driver::parse_args(&a).unwrap_or_else(|e| panic!("{}: {}", line, e));
    let path = o.inputs.pop().unwrap();
    let src = std::fs::read_to_string(&path).unwrap();
    store.lock().unwrap().clear();
    if let Err(e) = sharc_cc::driver::to_asm(&src, &path, &o) {
        eprintln!("{}: {}", path, e);
        return None;
    }
    let fs = store.lock().unwrap().clone();
    Some(fs)
}

// TRLC-LINKS: REQ-TC-106
fn asm_line(c: &[MI]) -> String {
    c.iter()
        .map(|m| m.asm("f").trim().trim_end_matches(';').to_string())
        .collect::<Vec<_>>()
        .join("; ")
}

impl Mined {
    // TRLC-LINKS: REQ-TC-106
    fn add(&mut self, fs: &[MFunc]) {
        self.total += fs.iter().map(|f| f.insts.len()).sum::<usize>();
        for k in [1, 2, 3] {
            windows(
                fs,
                k,
                (self.counts.entry(k).or_default(), &mut self.examples),
            );
        }
    }

    // TRLC-LINKS: REQ-TC-106
    /// Instructions a rule per found window would save.
    fn saved(&self) -> u64 {
        let mut saved: u64 = 0;
        for (k, c) in &self.counts {
            for (s, n) in c {
                let (w, dead) = &self.examples[s];
                let found = sharc_superopt::search::search(w, *dead, 200);
                saved += found.map_or(0, |f| *n * (*k as u64 - f.len() as u64));
            }
        }
        saved
    }

    // TRLC-LINKS: REQ-TC-106
    fn print(&self, k: usize, c: &Counts) {
        let mut v: Vec<(&Shape, &u64)> = c.iter().collect();
        v.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
        println!("## windows of {}", k);
        for (s, n) in v.iter().take(if k == 1 { 60 } else { 150 }) {
            let (w, dead) = &self.examples[*s];
            let f = match sharc_superopt::search::search(w, *dead, 400) {
                Some(c) if c.is_empty() => "  =>  (delete)".to_string(),
                Some(c) => format!("  =>  {}", asm_line(&c)),
                None => String::new(),
            };
            println!("{:6}  {}   [{}]{}", n, s.text, s.live, f);
        }
    }
}

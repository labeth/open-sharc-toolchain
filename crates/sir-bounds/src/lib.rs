// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! `sir-bounds`: static proof that a program's loads and stores stay inside the memory it
//! owns, by value-range analysis over the compiler's middle language (`sir`).
//!
//! * [`link`]: compiles the program's C sources with their build flags and merges them into
//!   one `sir` module.
//! * [`dom`]: the abstract domain (integer sets and intervals with symbolic bounds,
//!   pointers as region + offset range, circular-buffer pointers).
//! * [`mem`]: regions (globals, stack slots, allocations, contract objects, absolute
//!   ranges) and the flow-insensitive heap.
//! * [`analyze`]: the interprocedural abstract interpreter and the bounds check of each
//!   access: PROVEN-IN-BOUNDS, NEEDS-ASSUMPTION (stated), POSSIBLE-OUT-OF-BOUNDS (with the
//!   call path of the context and the pointer's value).
//! * [`linrel`]: linear relations (pointer induction variables `p = B + O + k*i`).
//! * [`config`]: the program description (sources, owned memory, entries, allocators,
//!   assembly contracts, accepted assumptions).
//! * [`asmscan`]: the inventory of hand-written assembly (symbols, the C-visible functions,
//!   memory it addresses, circular-buffer and DMA set-up).
//! * [`report`]: text report and the baseline of accepted assumptions (may only shrink).
//!
//! Soundness rests on: the `sir` semantics (the compiler lowers the C program to the IR that
//! is analysed; the backend's correctness is tested separately), the contracts of the
//! assembly functions and of the entries (each listed as an assumption), and the heap model
//! being valid while every store stays in its object (exactly what is proved).

pub mod analyze;
pub mod asmscan;
pub mod config;
pub mod dom;
pub mod link;
pub mod linrel;
pub mod mem;
pub mod order;
pub mod report;

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::Path;

/// Runs the whole analysis of a configuration.
#[derive(Debug)]
pub struct Outcome {
    pub results: Vec<analyze::Access>,
    pub notes: BTreeSet<String>,
    pub header: String,
    pub converged: bool,
    pub cfg: config::Config,
}

// TRLC-LINKS: REQ-TC-120
/// Every instruction of a function with its block and index.
fn insts_of(f: &sir::Function) -> impl Iterator<Item = (usize, usize, &sir::Inst)> {
    f.blocks
        .iter()
        .enumerate()
        .flat_map(|(bi, b)| b.insts.iter().enumerate().map(move |(ii, i)| (bi, ii, i)))
}

// TRLC-LINKS: REQ-TC-120
/// The symbols the code or an initialised global refers to.
fn referenced_syms(m: &sir::Module) -> HashSet<String> {
    let mut referenced = HashSet::new();
    for f in &m.funcs {
        referenced.extend(insts_of(f).filter_map(|(_, _, i)| match &i.imm {
            sir::Imm::Sym(s, _) => Some(s.clone()),
            _ => None,
        }));
    }
    let words = m.globals.iter().flat_map(|g| g.init.iter().flatten());
    referenced.extend(words.filter_map(|w| match w {
        sir::InitWord::Addr(s, _) => Some(s.clone()),
        _ => None,
    }));
    referenced
}

// TRLC-LINKS: REQ-TC-120
/// The access kind of a load or store.
fn access_kind(op: sir::Opcode) -> Option<analyze::AccessKind> {
    match op {
        sir::Opcode::Load => Some(analyze::AccessKind::Load),
        sir::Opcode::Store => Some(analyze::AccessKind::Store),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-120
/// The accesses never reached in any analysed context: in bounds vacuously.
fn unreached_accesses(
    m: &sir::Module,
    seen: &BTreeMap<(usize, usize, usize, usize), analyze::Access>,
    dead: &HashSet<usize>,
) -> Vec<analyze::Access> {
    let sites = m.funcs.iter().enumerate().flat_map(|(fi, f)| {
        insts_of(f).filter_map(move |(bi, ii, i)| Some((fi, f, bi, ii, access_kind(i.op)?)))
    });
    sites
        .filter(|(fi, _, bi, ii, kind)| !seen.contains_key(&(*fi, *bi, *ii, *kind as usize)))
        .map(|(fi, f, bi, ii, kind)| analyze::Access {
            func: link::c_name(&f.name),
            loc: link::loc_of(f, bi, ii).unwrap_or_else(|| link::c_name(&f.name)),
            kind,
            words: 0,
            verdict: analyze::Verdict::Proven,
            detail: if dead.contains(&fi) {
                "unreachable: unreferenced local function".into()
            } else {
                "unreachable in every analysed context".into()
            },
            contexts: 0,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-120
/// The summary line of an analysis.
fn header(m: &sir::Module, a: &analyze::Analyzer, (live, dead): (usize, usize)) -> String {
    format!(
        "sir-bounds: {} functions ({} without a caller in the analysed code, analysed with unknown arguments against the final heap; {} unreferenced local functions skipped), {} entries, {} passes, {} steps{}",
        m.funcs.len(),
        live,
        dead,
        a.entries.len(),
        a.passes,
        a.steps,
        if a.converged { "" } else { " (NOT CONVERGED: the limit of steps is reached, nothing is proven)" }
    )
}

/// What an analysis found.
#[derive(Debug, Default)]
pub struct Analysis {
    pub results: Vec<analyze::Access>,
    pub notes: BTreeSet<String>,
    /// The summary line.
    pub header: String,
    /// Whether the analysis came to its end; there are no results when it did not.
    pub converged: bool,
}

// TRLC-LINKS: REQ-TC-120
/// Analyses a linked module: the configured entries, then every function no entry reaches
/// (with unknown arguments).
pub fn analyze_module(m: &sir::Module, cfg: &config::Config) -> Result<Analysis, String> {
    let mut a = analyze::Analyzer::new(m, cfg);
    a.setup_entries()?;
    a.run();
    // local functions nobody calls or takes the address of (inlined everywhere) are dead
    let referenced = referenced_syms(m);
    let un = a.unreached();
    let (dead, live): (Vec<usize>, Vec<usize>) = un.iter().partition(|fi| {
        let f = &m.funcs[**fi];
        !f.attrs.export && !referenced.contains(&f.name)
    });
    let extra: Vec<_> = live
        .iter()
        .map(|fi| {
            let args = a.unknown_args(*fi);
            let what = format!("{} (no caller)", link::c_name(&m.funcs[*fi].name));
            (*fi, args, what)
        })
        .collect();
    if let Some(pat) = a.dump.clone() {
        eprint!("{}", a.regions.dump(&pat));
    }
    let dma = a.dma_check();
    a.run_frozen(extra);
    let header = header(m, &a, (live.len(), dead.len()));
    if !a.converged {
        return Ok(Analysis {
            header,
            notes: a.stopped().into_iter().collect(),
            ..Analysis::default()
        });
    }
    let mut results: Vec<analyze::Access> = a.results.values().cloned().collect();
    let deadset: HashSet<usize> = dead.iter().copied().collect();
    results.extend(unreached_accesses(m, &a.results, &deadset));
    results.extend(dma);
    merge_sizes(&mut results);
    Ok(Analysis {
        results,
        notes: a.notes.clone(),
        header,
        converged: true,
    })
}

// TRLC-LINKS: REQ-TC-120
/// The object and word count of a size assumption ("A-SIZE: X has at least N words").
fn parse_size(t: &str) -> Option<(String, Option<u128>)> {
    let r = t.strip_prefix("A-SIZE: ")?;
    let (name, rest) = r.rsplit_once(" has at least ")?;
    let n = rest.strip_suffix(" words")?;
    Some((name.to_string(), n.parse().ok()))
}

// TRLC-LINKS: REQ-TC-120
/// The largest size any access needs of each object (`None`: unbounded).
fn largest_sizes(results: &[analyze::Access]) -> BTreeMap<String, Option<u128>> {
    let mut max: BTreeMap<String, Option<u128>> = BTreeMap::new();
    let needs = results.iter().filter_map(|a| match &a.verdict {
        analyze::Verdict::Needs(s) => Some(s),
        _ => None,
    });
    for (name, n) in needs.flatten().filter_map(|t| parse_size(t)) {
        let e = max.entry(name).or_insert(Some(0));
        *e = match (*e, n) {
            (Some(x), Some(y)) => Some(x.max(y)),
            _ => None,
        };
    }
    max
}

// TRLC-LINKS: REQ-TC-120
/// An assumption with a size assumption raised to the object's largest.
fn merged_size(t: &str, max: &BTreeMap<String, Option<u128>>) -> String {
    let Some((name, _)) = parse_size(t) else {
        return t.to_string();
    };
    let n = match max[&name] {
        Some(n) => n.to_string(),
        None => "an unbounded number of".to_string(),
    };
    format!("A-SIZE: {} has at least {} words", name, n)
}

// TRLC-LINKS: REQ-TC-120
/// One size assumption per object: the largest size any access needs
/// ("A-SIZE: X has at least N words").
fn merge_sizes(results: &mut [analyze::Access]) {
    let max = largest_sizes(results);
    for a in results.iter_mut() {
        if let analyze::Verdict::Needs(s) = &mut a.verdict {
            *s = s.iter().map(|t| merged_size(t, &max)).collect();
        }
    }
}

// TRLC-LINKS: REQ-TC-120
/// The modules of the program: every source, and the reference functions of each
/// assembly kernel's C model.
fn compile_all(cfg: &config::Config) -> Result<Vec<(String, sir::Module)>, String> {
    let mut mods = Vec::new();
    for s in &cfg.sources {
        mods.push((s.path.clone(), link::compile(s)?));
    }
    for (src, names) in &cfg.asm_refs {
        let m = link::compile(src)?;
        let m = link::extract_refs(m, names).map_err(|e| format!("{}: {}", src.path, e))?;
        mods.push((format!("{}.ref", src.path), m));
    }
    Ok(mods)
}

// TRLC-LINKS: REQ-TC-120
/// A reviewed POSSIBLE-OUT-OF-BOUNDS access becomes an assumption (its review); every
/// review must name an access.
fn apply_reviews(results: &mut [analyze::Access], cfg: &config::Config) -> Result<(), String> {
    let oob = results
        .iter_mut()
        .filter(|a| matches!(a.verdict, analyze::Verdict::Oob(..)));
    for a in oob {
        let review = cfg
            .reviews
            .iter()
            .find(|(f, l, _)| *f == a.func && *l == a.loc);
        if let Some((_, _, why)) = review {
            a.verdict = analyze::Verdict::Needs([format!("A-REVIEW: {}", why)].into());
        }
    }
    let missing = cfg
        .reviews
        .iter()
        .find(|(f, l, _)| !results.iter().any(|a| a.func == *f && a.loc == *l));
    match missing {
        Some((f, l, _)) => Err(format!("review {} {}: no such access", f, l)),
        None => Ok(()),
    }
}

// ENGMODEL-LINKS: STATE-BOUNDS-COMPILING, STATE-BOUNDS-ERROR, TR-BOUNDS-COMPILED, TR-BOUNDS-ERROR, EVT-SM-BOUNDS-COMPILED, EVT-SM-BOUNDS-ERROR
// TRLC-LINKS: REQ-TC-120
pub fn run_config(path: &Path) -> Result<Outcome, String> {
    let cfg = config::Config::parse_file(path)?;
    let m = link::merge(compile_all(&cfg)?)?;
    let mut found = analyze_module(&m, &cfg)?;
    if found.converged {
        apply_reviews(&mut found.results, &cfg)?;
    }
    Ok(Outcome {
        converged: found.converged,
        results: found.results,
        notes: found.notes,
        header: format!("{} ({} sources)", found.header, cfg.sources.len()),
        cfg,
    })
}

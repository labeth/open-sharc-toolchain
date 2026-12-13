// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Static worst-case execution time (WCET) analysis of linked ADSP-2146x SHARC images.
//!
//! Given an executable and a function, the analysis proves an upper bound on the core cycles
//! of one call (from its first instruction to its return), or reports why it cannot:
//!
//! 1. **Control flow and values** ([`explore`]): the flow graph is discovered from the entry,
//!    with delayed branches, hardware loops and calls (analysed in the caller's state), and an
//!    interval value analysis of the data and DAG registers and the stack ([`state`]).
//! 2. **Loop bounds**: from the DO loop count (LCNTR) where the value analysis proves it,
//!    else from annotations ([`annot`]); a loop with neither is UNBOUNDED.
//! 3. **Timing** ([`timing`], [`pipe`], [`ddr2`]): the cycles of each instruction under the
//!    PGR pipeline rules, the instruction cache (persistence in loops, else miss) and the
//!    external memory worst case.
//! 4. **Bound** ([`wcet`]): structural longest path over the loop nest.
//!
//! Interrupts are not part of a function's bound: they are bounded separately (their own
//! entry points) and added by the preset check ([`graph`]). Sources: SHARC Processor
//! Programming Reference rev 2.4 (PGR), ADSP-214xx Hardware Reference rev 1.1 (HWR),
//! ADSP-21467/21469 data sheet. Model and assumptions: README.md.

pub mod annot;
pub mod ddr2;
pub mod edgepipe;
pub mod explore;
pub mod graph;
pub mod guards;
pub mod hwind;
pub mod image;
pub mod induction;
pub mod mem;
pub mod pipe;
pub mod ring;
pub mod rodata;
pub mod state;
pub mod streams;
pub mod timing;
pub mod val;
pub mod wcet;

use annot::{Annotations, Entry, FactVal, Facts, MemKey};
use explore::Func;
use image::Image;
use mem::RegionMap;
use state::State;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use val::{Base, Val};

// TRLC-LINKS: REQ-TC-110
/// The timing model of the analysed processor (sharc_isa::machine): the ADSP-2146x, the one
/// target this analyser covers (SHARC+ images are refused by [`image::Image::from_object`]).
pub(crate) fn machine() -> &'static dyn sharc_isa::machine::Machine {
    sharc_isa::target::Cpu::Adsp2146x.machine()
}

/// Timing model options.
#[derive(Clone, Debug)]
pub struct Config {
    pub ddr2: ddr2::Ddr2,
    /// Charge a DM access to the block instructions are fetched from (PGR 4-83, 7-20).
    pub fetch_block_conflict: bool,
    /// No cache hits at all (the fallback model).
    pub always_miss: bool,
}

impl Default for Config {
    // TRLC-LINKS: REQ-TC-110
    fn default() -> Self {
        Config {
            ddr2: ddr2::Ddr2::engine_board(),
            fetch_block_conflict: true,
            always_miss: false,
        }
    }
}

/// The analysis of one entry.
#[derive(Debug)]
pub struct Analyzer<'a> {
    pub im: &'a Image,
    pub ent: Entry,
    pub facts: Facts,
    pub regions: RegionMap,
    pub cfg: Config,
    pub funcs: Vec<Func>,
    memo: HashMap<(u32, State), usize>,
    /// Bounds found by abstract unrolling, per (invocation, header node).
    pub unrolled: HashMap<(usize, usize), Option<u64>>,
    /// Address of the analysed root function.
    pub root: u32,
    active: Vec<u32>,
    /// The image's versioning guards (`.wcet.guards`) with their annotations.
    pub guards: Vec<guards::Known>,
    /// Per guard (index in `guards`), how its fallback edges were treated.
    pub guard_log: BTreeMap<usize, BTreeSet<&'static str>>,
}

/// Result for one entry.
#[derive(Clone, Debug)]
pub struct Report {
    pub entry: String,
    pub name: String,
    pub addr: u32,
    /// The proven bound in core cycles; `None`: UNBOUNDED (see `unbounded`).
    pub wcet: Option<u64>,
    /// The figure with unbounded loops taken once (not a bound).
    pub partial: u64,
    pub unbounded: Vec<String>,
    /// Loops of the root function and their bounds.
    pub loops: Vec<timing::LoopReport>,
    /// Functions analysed (invocations).
    pub invocations: usize,
    pub assumptions: Vec<String>,
    /// Cycles per execution of each instruction of the root function (worst context).
    pub listing: Vec<(u32, u64)>,
    /// The versioning guards met: whether their fallbacks were dropped, and why.
    pub guards: Vec<String>,
}

impl<'a> Analyzer<'a> {
    // TRLC-LINKS: REQ-TC-110, REQ-TC-112, REQ-TC-115
    pub fn new(im: &'a Image, mut ent: Entry, cfg: Config) -> Result<Analyzer<'a>, String> {
        // compiler-emitted bounds (`#pragma loop_count`), after the text annotations
        for &(h, max, _) in &im.wcet_loops {
            // `max` counts body iterations (sharc-cc wcet.rs); a top-tested branch loop runs
            // its header (the test) once more, so the bound in header executions is max + 1
            ent.loops.push((h, max + 1));
            ent.lines
                .push(format!("loop {:#x} = {max} (compiler, .wcet.loops)", h));
        }
        let mut facts = Facts {
            ro: rodata::RoWords::new(im.rodata.clone()),
            ..Facts::default()
        };
        let mut regions = RegionMap::default();
        if let Some(r) = ent.unknown {
            regions.unknown = r;
        }
        // the stack: annotation, else the image's __stack_start/__stack_end
        if let (Ok(a), Ok(b)) = (im.resolve("__stack_start"), im.resolve("__stack_end")) {
            facts.stack_range = Some((a as i64, b as i64));
            regions.stack = mem::region_of_range(a as u64, b as u64);
        }
        if let Some(r) = ent.stack {
            regions.stack = r;
        }
        for s in im.sections.iter().filter(|s| !s.exec && s.end > s.start) {
            facts.secs.push((s.start as i64, s.end as i64));
            regions
                .secs
                .push(mem::region_of_range(s.start as u64, s.end as u64 - 1));
        }
        let cfg = ent.config(cfg);
        let guards = known_guards(im, &ent);
        let mut an = Analyzer {
            im,
            ent,
            facts,
            regions,
            cfg,
            funcs: vec![],
            memo: HashMap::new(),
            unrolled: HashMap::new(),
            root: 0,
            active: vec![],
            guards,
            guard_log: BTreeMap::new(),
        };
        an.facts_from_annotations()?;
        Ok(an)
    }

    // TRLC-LINKS: REQ-TC-112
    fn facts_from_annotations(&mut self) -> Result<(), String> {
        for (n, r) in self.ent.objs.clone() {
            let v = self.facts.new_obj(r);
            self.facts.named.push((n, v));
        }
        for (k, v) in self.ent.mem.clone() {
            match k {
                MemKey::Abs(a) => {
                    let val = self.facts.val(v);
                    self.facts.abs.push((a, val));
                }
                MemKey::Named(n, off) => {
                    let Some(Val::Rel(Base::Obj(o), 0, 0)) =
                        self.facts.val(FactVal::Named(n.clone())).into()
                    else {
                        return Err(format!("mem {n}: not an object"));
                    };
                    let val = self.facts.val(v);
                    self.facts.fields.push((o, off, val));
                }
                MemKey::Arg(..) => {}
            }
        }
        self.regions.objs = self.facts.regions.clone();
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-112
    /// The entry state of the root function: ABI state plus the annotated arguments.
    pub fn root_state(&mut self) -> Result<State, String> {
        let mut s = State::abi_entry();
        let mut argv: HashMap<u8, Val> = HashMap::new();
        for (k, v) in self.ent.args.clone() {
            let val = self.facts.val(v);
            argv.insert(k, val);
            place_arg(&mut s, k, val);
        }
        for (k, v) in self.ent.mem.clone() {
            if let MemKey::Arg(a, off) = k {
                self.arg_field((a, off), v, &argv)?;
            }
        }
        self.regions.objs = self.facts.regions.clone();
        Ok(s)
    }

    // TRLC-LINKS: REQ-TC-112
    /// `mem argA+OFF = v`: a field of the object passed as argument A.
    fn arg_field(
        &mut self,
        (a, off): (u8, i64),
        v: FactVal,
        argv: &HashMap<u8, Val>,
    ) -> Result<(), String> {
        let Some(Val::Rel(Base::Obj(o), 0, 0)) = argv.get(&a).copied() else {
            // a named object passed as the argument is described by its own lines
            return Err(format!("mem arg{a}+{off}: argument {a} is not an `obj`"));
        };
        let val = self.facts.val(v);
        self.facts.fields.push((o, off, val));
        Ok(())
    }

    // ENGMODEL-LINKS: SM-TC-WCET-CALL, STATE-WCET-BOUNDED, STATE-WCET-UNBOUNDED
    // TRLC-LINKS: REQ-TC-110, REQ-TC-111, REQ-TC-112, REQ-TC-115
    /// Analyse the function at `addr`.
    pub fn run(&mut self, addr: u32) -> Result<Report, String> {
        let s = self.root_state()?;
        self.root = addr;
        let k = self.explore(addr, s);
        timing::bound(self, k);
        let t = self.funcs[k].timing.clone().unwrap_or_default();
        let mut unbounded = t.unbounded.clone();
        unbounded.sort();
        unbounded.dedup();
        let mut assumptions = vec![
            "interrupts excluded (bounded separately)".to_string(),
            "ABI state at entry: L = 0, M5/M6/M7 = 0/1/-1, M13/M14/M15 = 0/1/-1, SISD, CBUFEN, cache enabled and not frozen".to_string(),
            format!(
                "stack in {:?}; unknown addresses in {:?}",
                self.regions.stack, self.regions.unknown
            ),
            "no DMA block conflicts (bounded per block period by the preset check)".to_string(),
        ];
        assumptions.extend(self.ent.lines.iter().cloned());
        assumptions.extend(self.facts.ro.assumption());
        Ok(Report {
            entry: self.ent.sym.clone(),
            name: self.ent.name.clone(),
            addr,
            wcet: t.wcet,
            partial: t.partial,
            unbounded,
            loops: t.loops,
            invocations: self.funcs.len(),
            assumptions,
            guards: self.guard_lines(),
            listing: {
                let mut m: BTreeMap<u32, u64> = Default::default();
                for (pc, c) in &t.node_cycles {
                    let e = m.entry(*pc).or_insert(0);
                    *e = (*e).max(*c);
                }
                m.into_iter().collect()
            },
        })
    }
}

// TRLC-LINKS: REQ-TC-114
/// The image's guards, each with whether a `guard` annotation assumes it.
fn known_guards(im: &Image, ent: &Entry) -> Vec<guards::Known> {
    im.wcet_guards
        .iter()
        .map(|g| {
            let func = im.func_range(g.fallback).0;
            let assumed = ent
                .guards
                .iter()
                .any(|&(f, k)| f == func && (k == 0 || k == g.id));
            guards::Known {
                guard: g.clone(),
                func,
                assumed,
            }
        })
        .collect()
}

impl Analyzer<'_> {
    // TRLC-LINKS: REQ-TC-114
    /// The report lines of the guards met: `SYM#K (kind): fallback ADDR dropped (why)` or
    /// `kept`.
    fn guard_lines(&self) -> Vec<String> {
        self.guard_log
            .iter()
            .map(|(&k, how)| {
                let g = &self.guards[k];
                let how: Vec<&str> = how.iter().copied().collect();
                format!(
                    "{}#{} ({}): fallback {} {}",
                    self.im.name(g.func),
                    g.guard.id,
                    g.guard.kind.name(),
                    self.im.name(g.guard.fallback),
                    how.join(", ")
                )
            })
            .collect()
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-112
/// Argument `k` of the root function in its register or stack word (docs/abi.md).
fn place_arg(s: &mut State, k: u8, val: Val) {
    match k {
        0 => s.r[4] = val,
        1 => s.r[8] = val,
        2 => s.r[12] = val,
        k => {
            s.stack.insert(1 + (k as i64 - 3), val);
        }
    }
}

// TRLC-LINKS: REQ-TC-110
/// Bound one entry of an image with annotations.
pub fn analyze(
    (im, ann): (&Image, &Annotations),
    entry: &str,
    cfg: &Config,
) -> Result<Report, String> {
    let ent = ann.for_entry(entry);
    let addr = im.resolve(&ent.sym)?;
    let mut an = Analyzer::new(im, ent, cfg.clone())?;
    an.run(addr)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-114
/// A titled list of the text form.
fn list(s: &mut String, title: &str, items: &[String]) {
    use std::fmt::Write;
    let _ = writeln!(s, "  {title}:");
    for a in items {
        let _ = writeln!(s, "    {a}");
    }
}

impl Report {
    // TRLC-LINKS: REQ-TC-110, REQ-TC-111, REQ-TC-112
    /// Text form.
    pub fn text(&self, im: &Image) -> String {
        use std::fmt::Write;
        let mut s = String::new();
        let _ = writeln!(
            s,
            "entry {} ({}) at {:#x}",
            self.name, self.entry, self.addr
        );
        match self.wcet {
            Some(w) => {
                let _ = writeln!(s, "  WCET bound: {w} cycles");
            }
            None => {
                let _ = writeln!(
                    s,
                    "  WCET: UNBOUNDED ({} with unbounded loops taken once, not a bound)",
                    self.partial
                );
                for u in &self.unbounded {
                    let _ = writeln!(s, "    {u}");
                }
            }
        }
        for l in &self.loops {
            let _ = writeln!(
                s,
                "  loop {}: {} -> {} cycles",
                im.name(l.header),
                l.how,
                l.total
            );
        }
        let _ = writeln!(s, "  invocations analysed: {}", self.invocations);
        if !self.guards.is_empty() {
            list(&mut s, "versioning guards", &self.guards);
        }
        list(&mut s, "assumptions", &self.assumptions);
        s
    }
}

// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Annotations: the facts the analysis cannot derive from the image (docs in README.md).
//!
//! ```text
//! # global lines apply to every entry
//! loop SYM+OFF = N            maximum header executions per entry of the loop whose header,
//!                             DO instruction or back-edge branch is at that address
//! total SYM#K = N            that loop's body runs at most N times in all per call of SYM
//! total SYM#K = N in ROOT    ... in all per call of ROOT (the analysed entry)
//! calls SYM = N in ROOT       the function SYM runs at most N times in all per call of ROOT
//!                             (each call charged once at ROOT, at SYM's worst bound)
//! loop SYM#K = N / SYM#* = N  the K-th loop (by header address) / every loop of a function
//!                             (`#*`: an upper bound for all its loops, used where nothing
//!                             better is derived and as a cap on derived bounds)
//! icall SYM+OFF = extern      an indirect call whose time is accounted elsewhere (cost 0)
//! icall SYM+OFF = f g ...     its possible targets (the bound takes the worst)
//! icall SYM.* = ...           the same for every indirect call in the function SYM (direct
//!                             calls, e.g. to the shared save routines, keep their target)
//! mem SYM+OFF = 0..16         every read of that word yields a value in the range
//! unknown any|internal|...    region of addresses the value analysis does not know
//! ddr2opt = M                 DDR2 read optimisation on with DDR2MODIFY M (the image sets
//!                             it before the analysed code runs; ddr2.rs)
//! guard SYM#K / SYM#*         the K-th versioning guard (`.wcet.guards`) / every guard of the
//!                             function SYM holds: its fallback never runs (guards.rs)
//! ring SYM buf=B len=L pos=P [lens=LO..HI]
//!                             at every call of SYM argument B points to L words, P <u L,
//!                             LO <= L <= HI (arguments 0..2; ring.rs)
//! stack block3                region of the stack
//! entry SYM [NAME]            a function to bound, with its own lines up to `end`:
//!   arg K = 32 | 1..8 | obj REGION    argument word K (0-2: R4, R8, R12; 3..: stack words)
//!   mem argK+OFF = RANGE | obj REGION a field of the object argument K points to
//! end
//! ```
//!
//! Every fact is an assumption of the proof and is printed with the result.

use crate::image::{parse_num, Image};
use crate::mem::Region;
use crate::val::{Base, Val};

/// A fact's value: a range or a pointer to a new object in a region.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FactVal {
    Range(i64, i64),
    Obj(Region),
    /// A named object (`obj NAME = REGION`).
    Named(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MemKey {
    Abs(u32),
    /// Field `off` of the object argument `k` points to.
    Arg(u8, i64),
    /// Field `off` of a named object.
    Named(String, i64),
}

#[derive(Clone, Debug, Default)]
pub struct Entry {
    pub sym: String,
    pub name: String,
    pub args: Vec<(u8, FactVal)>,
    pub mem: Vec<(MemKey, FactVal)>,
    pub loops: Vec<(u32, u64)>,
    /// `loop SYM#K = N`: the K-th loop (1-based, by header address) of the function at SYM.
    pub loops_nth: Vec<(u32, usize, u64)>,
    /// `total SYM#K = N`: the K-th loop of the function at SYM runs its body at most N times
    /// in all per call of that function (a flow fact over all entries of the loop).
    pub totals: Vec<(u32, usize, u64)>,
    /// `total SYM#K = N in ROOT`: summed over every call of SYM during one call of ROOT
    /// (a callee's loop, bounded per call of the analysed root).
    pub totals_in: Vec<(u32, usize, u64, u32)>,
    /// `calls SYM = N in ROOT`: (SYM, N, ROOT).
    pub calls_in: Vec<(u32, u64, u32)>,
    /// `guard SYM#K` (K = 0: `SYM#*`): the function at SYM, the guard number.
    pub guards: Vec<(u32, u32)>,
    /// `ring SYM buf=B len=L pos=P lens=LO..HI`: the function at SYM and its fact (ring.rs).
    pub rings: Vec<(u32, crate::ring::RingFact)>,
    pub icalls: Vec<(u32, ICall)>,
    /// Function ranges of `icall SYM.*` lines (their entries in `icalls` carry bit 31).
    pub icall_ranges: Vec<(u32, u32)>,
    pub unknown: Option<Region>,
    pub stack: Option<Region>,
    /// `ddr2opt = M`: DDR2OPT on with DDR2MODIFY M.
    pub ddr2opt: Option<u64>,
    /// Named objects.
    pub objs: Vec<(String, Region)>,
    /// Functions whose calls cost nothing here (accounted elsewhere).
    pub externs: Vec<u32>,
    /// The text lines (for the report's list of assumptions).
    pub lines: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ICall {
    Extern,
    Targets(Vec<u32>),
}

/// All annotations of a run.
#[derive(Clone, Debug, Default)]
pub struct Annotations {
    pub global: Entry,
    pub entries: Vec<Entry>,
}

// TRLC-LINKS: REQ-TC-112
/// A line without its comment: `#` at the start or after white space (`SYM#K` is not one).
pub fn strip_comment(raw: &str) -> &str {
    let b = raw.as_bytes();
    let cut = (0..b.len())
        .find(|&i| b[i] == b'#' && (i == 0 || b[i - 1].is_ascii_whitespace()))
        .unwrap_or(b.len());
    raw[..cut].trim()
}

// TRLC-LINKS: REQ-TC-112
fn parse_range(s: &str) -> Option<(i64, i64)> {
    let s = s.trim();
    match s.split_once("..") {
        Some((a, b)) => Some((parse_num(a)?, parse_num(b)?)),
        None => parse_num(s).map(|v| (v, v)),
    }
}

// TRLC-LINKS: REQ-TC-112
fn parse_val(s: &str, names: &[(String, Region)]) -> Result<FactVal, String> {
    let s = s.trim();
    if names.iter().any(|n| n.0 == s) {
        return Ok(FactVal::Named(s.to_string()));
    }
    if let Some(r) = s.strip_prefix("obj") {
        return Region::parse(r.trim())
            .map(FactVal::Obj)
            .ok_or_else(|| format!("bad region `{}`", r.trim()));
    }
    parse_range(s)
        .map(|(a, b)| FactVal::Range(a, b))
        .ok_or_else(|| format!("bad value `{s}`"))
}

impl Entry {
    // TRLC-LINKS: REQ-TC-112
    /// The lines setting a region or a controller fact: `unknown`, `stack`, `ddr2opt`.
    fn parse_setting(&mut self, kw: &str, rest: &str, rhs: &str) -> Result<(), String> {
        let region = || Region::parse(rest).ok_or_else(|| format!("bad region `{rest}`"));
        match kw {
            "unknown" => self.unknown = Some(region()?),
            "stack" => self.stack = Some(region()?),
            "ddr2opt" => {
                let m = parse_num(rhs).filter(|m| (1..=15).contains(m));
                self.ddr2opt =
                    Some(m.ok_or_else(|| format!("bad DDR2MODIFY `{rhs}` (1..15)"))? as u64);
            }
            _ => return Err(format!("unknown keyword `{kw}`")),
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-112
    /// `cfg` with this entry's controller facts (`ddr2opt`).
    pub fn config(&self, cfg: crate::Config) -> crate::Config {
        let mut c = cfg;
        if let Some(m) = self.ddr2opt {
            c.ddr2 = c.ddr2.with_opt(m);
        }
        c
    }

    // TRLC-LINKS: REQ-TC-112
    /// The annotation of a call at `site`: an `icall SYM+OFF` line for that site, or, if the
    /// branch is `indirect`, an `icall SYM.*` line of the function containing it. A direct
    /// call always goes to its own target: `SYM.*` covers only the indirect calls (code
    /// compiled for size has direct calls to libsharc-rt's save routines in the prologue).
    pub fn icall_at(&self, site: u32, indirect: bool) -> Option<&ICall> {
        if let Some((_, c)) = self.icalls.iter().find(|(a, _)| *a == site) {
            return Some(c);
        }
        if !indirect {
            return None;
        }
        let r = self
            .icall_ranges
            .iter()
            .find(|r| (r.0..r.1).contains(&site))?;
        self.icalls
            .iter()
            .find(|(a, _)| *a == r.0 | 1 << 31)
            .map(|x| &x.1)
    }
}

/// The words of an annotation line: keyword, the rest, and the rest split at `=`.
struct Words<'a> {
    kw: &'a str,
    rest: &'a str,
    lhs: &'a str,
    rhs: &'a str,
}

/// Objects named by `obj` lines, visible to the current lines (global ones, then the entry's).
type Names = Vec<(String, Region)>;

// TRLC-LINKS: REQ-TC-112
/// A loop number `K` of `SYM#K` (`star`: `*` is 0, every loop).
fn loop_number(k: &str, lhs: &str, star: bool) -> Result<usize, String> {
    if star && k.trim() == "*" {
        return Ok(0);
    }
    k.trim()
        .parse()
        .ok()
        .filter(|&k| k >= 1)
        .ok_or_else(|| format!("bad loop number in `{lhs}`"))
}

// TRLC-LINKS: REQ-TC-112
/// A count `N >= 0`.
fn count(s: &str, what: &str) -> Result<u64, String> {
    parse_num(s)
        .filter(|&n| n >= 0)
        .map(|n| n as u64)
        .ok_or_else(|| format!("bad {what} `{s}`"))
}

// TRLC-LINKS: REQ-TC-112
/// A line about a function the image does not have bounds nothing.
fn ignored(e: &mut Entry, sym: &str) {
    e.lines.push(format!("(no symbol {sym}: line ignored)"));
}

// TRLC-LINKS: REQ-TC-112
/// `loop SYM = N`, `loop SYM#K = N`, `loop SYM#* = N`.
fn loop_line(e: &mut Entry, (lhs, rhs): (&str, &str), im: &Image) -> Result<(), String> {
    let n = count(rhs, "loop bound")?;
    let Some((f, k)) = lhs.split_once('#') else {
        let at = im.resolve(lhs)?;
        e.loops.push((at, n));
        return Ok(());
    };
    let Ok(at) = im.resolve(f) else {
        ignored(e, f);
        return Ok(());
    };
    // `SYM#*` (k = 0): every loop of the function without a better bound
    let k = loop_number(k, lhs, true)?;
    e.loops_nth.push((at, k, n));
    Ok(())
}

// TRLC-LINKS: REQ-TC-114
/// `guard SYM#K`, `guard SYM#*`.
fn guard_line(e: &mut Entry, rest: &str, im: &Image) -> Result<(), String> {
    let (f, k) = rest.split_once('#').ok_or("guard needs SYM#K or SYM#*")?;
    let k = loop_number(k, rest, true)?;
    let Ok(at) = im.resolve(f) else {
        ignored(e, f);
        return Ok(());
    };
    e.guards.push((at, k as u32));
    Ok(())
}

// TRLC-LINKS: REQ-TC-112
/// `total SYM#K = N [in ROOT]`.
fn total_line(e: &mut Entry, (lhs, rhs): (&str, &str), im: &Image) -> Result<(), String> {
    let (rhs, root) = match rhs.split_once(" in ") {
        Some((a, b)) => (a.trim(), Some(b.trim())),
        None => (rhs, None),
    };
    let n = count(rhs, "total")?;
    let (f, k) = lhs.split_once('#').ok_or("total needs SYM#K")?;
    let k = loop_number(k, lhs, false)?;
    let Ok(at) = im.resolve(f) else {
        ignored(e, f);
        return Ok(());
    };
    match root {
        Some(r) => {
            let ra = im.resolve(r)?;
            e.totals_in.push((at, k, n, ra));
        }
        None => e.totals.push((at, k, n)),
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-112
/// `calls SYM = N in ROOT`.
fn calls_line(e: &mut Entry, (lhs, rhs): (&str, &str), im: &Image) -> Result<(), String> {
    let (n, root) = rhs
        .split_once(" in ")
        .ok_or("calls needs `SYM = N in ROOT`")?;
    let n = parse_num(n.trim())
        .filter(|&c| c >= 0)
        .ok_or_else(|| format!("bad call count `{n}`"))? as u64;
    let Ok(at) = im.resolve(lhs) else {
        ignored(e, lhs);
        return Ok(());
    };
    let ra = im.resolve(root.trim())?;
    if ra == at {
        return Err("calls: SYM must not be ROOT".into());
    }
    e.calls_in.push((at, n, ra));
    Ok(())
}

// TRLC-LINKS: REQ-TC-112
/// The targets of `icall ... = SYM...` or `extern`.
fn icall_targets(rhs: &str, im: &Image) -> Result<ICall, String> {
    if rhs == "extern" {
        return Ok(ICall::Extern);
    }
    let t = rhs
        .split_whitespace()
        .map(|s| im.resolve(s))
        .collect::<Result<Vec<u32>, String>>()?;
    if t.is_empty() {
        return Err("icall needs targets or extern".into());
    }
    Ok(ICall::Targets(t))
}

// TRLC-LINKS: REQ-TC-112
/// `icall SYM+OFF = ...`, `icall SYM.* = ...` (every indirect call in the function at SYM).
fn icall_line(e: &mut Entry, (lhs, rhs): (&str, &str), im: &Image) -> Result<(), String> {
    let at = match lhs.strip_suffix(".*") {
        Some(f) => {
            let (s0, s1) = im.func_range(im.resolve(f)?);
            e.icall_ranges.push((s0, s1));
            s0 | 1 << 31
        }
        None => im.resolve(lhs)?,
    };
    let c = icall_targets(rhs, im)?;
    e.icalls.push((at, c));
    Ok(())
}

// TRLC-LINKS: REQ-TC-112
/// `argK[+-OFF]`.
fn arg_key(r: &str, lhs: &str) -> Result<MemKey, String> {
    let (k, off) = match r.find(['+', '-']) {
        Some(p) => (&r[..p], parse_num(&r[p..].replace('+', "")).unwrap_or(0)),
        None => (r, 0),
    };
    let k: u8 = k.trim().parse().map_err(|_| format!("bad arg `{lhs}`"))?;
    Ok(MemKey::Arg(k, off))
}

// TRLC-LINKS: REQ-TC-112
/// `NAME[+-OFF]` of a named object.
fn named_key(lhs: &str, names: &Names) -> Option<(String, i64)> {
    names.iter().find_map(|(n, _)| {
        let r = lhs.strip_prefix(n.as_str())?;
        if r.is_empty() {
            Some((n.clone(), 0))
        } else if r.starts_with(['+', '-']) {
            parse_num(&r.replace('+', "")).map(|o| (n.clone(), o))
        } else {
            None
        }
    })
}

// TRLC-LINKS: REQ-TC-112
/// The address of a `mem` line: an argument, a named object or a symbol.
fn mem_key(lhs: &str, (im, names): (&Image, &Names)) -> Result<MemKey, String> {
    if let Some(r) = lhs.strip_prefix("arg") {
        return arg_key(r, lhs);
    }
    if let Some((n, off)) = named_key(lhs, names) {
        return Ok(MemKey::Named(n, off));
    }
    Ok(MemKey::Abs(im.resolve(lhs)?))
}

// TRLC-LINKS: REQ-TC-490
/// `ring SYM buf=B len=L pos=P [lens=LO..HI]` (ring.rs).
fn ring_line(e: &mut Entry, rest: &str, im: &Image) -> Result<(), String> {
    match crate::ring::parse_line(rest, im)? {
        Some(r) => e.rings.push(r),
        None => ignored(e, rest.split_whitespace().next().unwrap_or("")),
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-112, REQ-TC-490
/// `arg`, `obj`, `extern`, `ring` and the settings.
fn other_line(e: &mut Entry, w: &Words, (im, names): (&Image, &mut Names)) -> Result<(), String> {
    let (lhs, rhs) = (w.lhs, w.rhs);
    match w.kw {
        "arg" => {
            let k: u8 = lhs.parse().map_err(|_| format!("bad arg `{lhs}`"))?;
            e.args.push((k, parse_val(rhs, names)?));
        }
        "obj" => {
            let r = Region::parse(rhs).ok_or_else(|| format!("bad region `{rhs}`"))?;
            names.push((lhs.to_string(), r));
            e.objs.push((lhs.to_string(), r));
        }
        "extern" => {
            for s in w.rest.split_whitespace() {
                e.externs.push(im.resolve(s)?);
            }
        }
        "ring" => ring_line(e, w.rest, im)?,
        _ => e.parse_setting(w.kw, w.rest, rhs)?,
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-112
/// A line of an entry (or of the global part).
fn entry_line(e: &mut Entry, w: &Words, (im, names): (&Image, &mut Names)) -> Result<(), String> {
    let lr = (w.lhs, w.rhs);
    match w.kw {
        "loop" => loop_line(e, lr, im),
        "total" => total_line(e, lr, im),
        "calls" => calls_line(e, lr, im),
        "guard" => guard_line(e, w.rest, im),
        "icall" => icall_line(e, lr, im),
        "mem" => {
            let key = mem_key(w.lhs, (im, names))?;
            e.mem.push((key, parse_val(w.rhs, names)?));
            Ok(())
        }
        _ => other_line(e, w, (im, names)),
    }
}

/// The annotations being parsed.
struct AnnotParser<'a> {
    im: &'a Image,
    a: Annotations,
    cur: Option<Entry>,
    names: Names,
}

impl AnnotParser<'_> {
    // TRLC-LINKS: REQ-TC-112
    fn start_entry(&mut self, rest: &str) -> Result<(), String> {
        if self.cur.is_some() {
            return Err("nested entry".into());
        }
        let mut w = rest.split_whitespace();
        let sym = w.next().ok_or("entry needs a symbol")?;
        self.cur = Some(Entry {
            sym: sym.to_string(),
            name: w.next().unwrap_or(sym).to_string(),
            ..Default::default()
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-112
    fn end_entry(&mut self) -> Result<(), String> {
        let global = &self.a.global.objs;
        self.names.retain(|n| global.contains(n));
        let e = self.cur.take().ok_or("end without entry")?;
        self.a.entries.push(e);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-112
    fn line(&mut self, line: &str) -> Result<(), String> {
        let (kw, rest) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
        let rest = rest.trim();
        match kw {
            "entry" => return self.start_entry(rest),
            "end" => return self.end_entry(),
            _ => {}
        }
        let e = match self.cur.as_mut() {
            Some(e) => e,
            None => &mut self.a.global,
        };
        e.lines.push(line.to_string());
        let (lhs, rhs) = rest.split_once('=').unwrap_or((rest, ""));
        let w = Words {
            kw,
            rest,
            lhs: lhs.trim(),
            rhs: rhs.trim(),
        };
        entry_line(e, &w, (self.im, &mut self.names))
    }
}

impl Annotations {
    // ENGMODEL-LINKS: IF-TC-WCET-ANNOT, DO-TC-WCET-FACTS
    // TRLC-LINKS: REQ-TC-112
    pub fn parse(text: &str, im: &Image) -> Result<Annotations, String> {
        let mut p = AnnotParser {
            im,
            a: Annotations::default(),
            cur: None,
            names: vec![],
        };
        for (ln, raw) in text.lines().enumerate() {
            let line = strip_comment(raw);
            if line.is_empty() {
                continue;
            }
            p.line(line)
                .map_err(|m| format!("annotations line {}: {m}", ln + 1))?;
        }
        if p.cur.is_some() {
            return Err("annotations: entry without end".into());
        }
        Ok(p.a)
    }

    // TRLC-LINKS: REQ-TC-112
    /// `cfg` with the global lines' controller facts (`ddr2opt`): for costs charged outside
    /// an entry's analysis (interrupt arrivals, external-port DMA words).
    pub fn config(&self, cfg: &crate::Config) -> crate::Config {
        let mut c = cfg.clone();
        if let Some(m) = self.global.ddr2opt {
            c.ddr2 = c.ddr2.with_opt(m);
        }
        c
    }

    // TRLC-LINKS: REQ-TC-112, REQ-TC-490
    /// The annotations for one entry symbol: its own section plus the global lines.
    pub fn for_entry(&self, sym: &str) -> Entry {
        let mut e = self
            .entries
            .iter()
            .find(|e| e.sym == sym || e.name == sym)
            .cloned()
            .unwrap_or_else(|| Entry {
                sym: sym.to_string(),
                name: sym.to_string(),
                ..Default::default()
            });
        let g = &self.global;
        e.loops.extend(g.loops.iter().cloned());
        e.loops_nth.extend(g.loops_nth.iter().cloned());
        e.totals.extend(g.totals.iter().cloned());
        e.totals_in.extend(g.totals_in.iter().cloned());
        e.calls_in.extend(g.calls_in.iter().cloned());
        e.guards.extend(g.guards.iter().copied());
        e.rings.extend(g.rings.iter().copied());
        e.icalls.extend(g.icalls.iter().cloned());
        e.icall_ranges.extend(g.icall_ranges.iter().copied());
        e.externs.extend(g.externs.iter().copied());
        let mut objs = g.objs.clone();
        objs.extend(e.objs);
        e.objs = objs;
        e.mem.extend(g.mem.iter().cloned());
        e.unknown = e.unknown.or(g.unknown);
        e.stack = e.stack.or(g.stack);
        e.ddr2opt = e.ddr2opt.or(g.ddr2opt);
        let mut lines = g.lines.clone();
        lines.extend(e.lines);
        e.lines = lines;
        e
    }
}

/// An entry's facts in the value domain: object regions and the values of memory words.
#[derive(Clone, Debug, Default)]
pub struct Facts {
    pub regions: Vec<Region>,
    /// Facts at absolute addresses and object fields.
    pub abs: Vec<(u32, Val)>,
    pub fields: Vec<(u16, i64, Val)>,
    pub stack_range: Option<(i64, i64)>,
    /// Allocated data sections [start, end).
    pub secs: Vec<(i64, i64)>,
    /// Named objects and their values.
    pub named: Vec<(String, Val)>,
    /// Read-only data words (crate::rodata).
    pub ro: crate::rodata::RoWords,
}

impl Facts {
    // TRLC-LINKS: REQ-TC-112
    pub fn new_obj(&mut self, r: Region) -> Val {
        self.regions.push(r);
        Val::Rel(Base::Obj((self.regions.len() - 1) as u16), 0, 0)
    }
    // TRLC-LINKS: REQ-TC-112
    pub fn val(&mut self, v: FactVal) -> Val {
        match v {
            FactVal::Range(a, b) => Val::range(a, b),
            FactVal::Obj(r) => self.new_obj(r),
            FactVal::Named(n) => self
                .named
                .iter()
                .find(|x| x.0 == n)
                .map(|x| x.1)
                .unwrap_or(Val::Top),
        }
    }

    // TRLC-LINKS: REQ-TC-114
    /// Whether object `b` lies apart from the analysed call's own frames (the stack words
    /// below the root's frame pointer at entry, free at entry): an annotated object (it exists
    /// at entry), or a data section that misses the stack range (both ends taken as stack
    /// words); a section when the stack range is unknown, the stack or a placeholder: no.
    pub fn apart_from_frames(&self, b: Base) -> bool {
        match b {
            Base::Obj(_) => true,
            Base::Sec(k) => match (self.stack_range, self.secs.get(k as usize)) {
                (Some((lo, hi)), Some(&(s, e))) => e <= lo || s > hi,
                _ => false,
            },
            _ => false,
        }
    }
}

impl crate::state::MemFacts for Facts {
    // TRLC-LINKS: REQ-TC-112
    fn read(&self, a: Val) -> Option<Val> {
        match a {
            Val::Int(x, y) if x == y => self.abs.iter().find(|f| f.0 as i64 == x).map(|f| f.1),
            Val::Rel(Base::Sec(k), o, p) if o == p => {
                let a = self.secs.get(k as usize)?.0 + o;
                self.abs.iter().find(|f| f.0 as i64 == a).map(|f| f.1)
            }
            Val::Rel(Base::Obj(k), o, p) if o == p => self
                .fields
                .iter()
                .find(|f| f.0 == k && f.1 == o)
                .map(|f| f.2),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-112
    fn stack_range(&self) -> Option<(i64, i64)> {
        self.stack_range
    }
    // TRLC-LINKS: REQ-TC-115
    fn const_word(&self, a: Val) -> Option<u32> {
        match a {
            Val::Int(x, y) if x == y => self.ro.word(x),
            Val::Rel(Base::Sec(k), o, p) if o == p => {
                self.ro.word(self.secs.get(k as usize)?.0 + o)
            }
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-112
    fn object_of(&self, a: i64) -> Option<(u16, i64)> {
        self.secs
            .iter()
            .position(|&(s, e)| s <= a && a < e)
            .map(|k| (k as u16, self.secs[k].0))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-114
    #[test]
    fn objects_and_sections_outside_the_stack_are_apart_from_frames() {
        let mut f = Facts {
            secs: vec![(0x100, 0x200), (0x7f0, 0x900)],
            ..Facts::default()
        };
        assert!(f.apart_from_frames(Base::Obj(0)));
        assert!(!f.apart_from_frames(Base::Sec(0)), "stack range unknown");
        f.stack_range = Some((0x800, 0x1000));
        assert!(f.apart_from_frames(Base::Sec(0)));
        assert!(!f.apart_from_frames(Base::Sec(1)), "overlaps the stack");
        assert!(!f.apart_from_frames(Base::Sec(9)));
        assert!(!f.apart_from_frames(Base::Stack));
    }
}

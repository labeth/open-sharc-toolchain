// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! The kernel description of a clocked loop's hot path (docs/design/clocking.md section
//! 4.5, REQ-TC-831): the text the kernel engine reads (docs/design/ksyn.md section 3).
//!
//! The description is a two-lane kernel over the instance as it is laid out:
//!
//! - the instance is a still stream region `INST` (`step=0`), one object per word; a lane
//!   pair reads and writes its own words as one pair access (lane y's word follows lane
//!   x's), a single unit reads a word as a broadcast and stores it with a one-lane store;
//! - what differs between the lanes without being computed in the loop is a table entry
//!   `TAB.tN` with a reference per lane that the caller resolves ([`Ref`]): a constant, a
//!   carried coefficient word, a value from before the loop, an instance word the hot path
//!   never stores (so the instance bus carries only the words that change every sample);
//! - a single unit computes the same in both lanes (broadcast loads, table entries with
//!   one reference), so the guard, which a SIMD call takes only when both lanes agree,
//!   never sees a lane without meaning;
//! - the guard is the proved fold ([`super::fold`]) and stands before every store: when it
//!   fires, nothing of the iteration is stored and the exact iteration runs instead.
//!
//! Anything else declines with a reason, and the loop keeps the code it has.

use super::expr::{Dag, Id, Key, Node};
use super::fold::Fold;
use super::lanes::Lanes;
use super::plan::Plan;
use crate::ir::*;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

thread_local! {
    static SKEW_OVERRIDE: Cell<Option<u8>> = const { Cell::new(None) };
    static SKEW_LAZY_OVERRIDE: Cell<Option<bool>> = const { Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Skew-pair mode: `0` off (default), `1` tail-1 form (no pre-merged `REC.mN`, no `lane=y`
/// record store), `2` tail-2 pre-merged `REC.mN` form (`SIR_CLOCK_SKEW=1|2`).
pub(crate) fn skew_mode() -> u8 {
    SKEW_OVERRIDE.with(|c| {
        c.get()
            .unwrap_or_else(|| match super::settings::value("SIR_CLOCK_SKEW").as_str() {
                "1" => 1,
                "2" => 2,
                _ => 0,
            })
    })
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Whether skew pairs are permitted on plans with lazy counters/latches/budget: thread-local
/// test override, else `SIR_CLOCK_SKEW_LAZY=1` (off by default; measurement setting only).
pub(crate) fn skew_lazy_on() -> bool {
    SKEW_LAZY_OVERRIDE.with(|c| {
        c.get()
            .unwrap_or_else(|| super::settings::on("SIR_CLOCK_SKEW_LAZY"))
    })
}

/// One state word of a leading unit stored in lane y of its skew partner's record object.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct AheadWord {
    /// Home word in the program's instance.
    pub home: Key,
    /// Record object name without `REC.` (lane x holds partner's home word; lane y,
    /// `slot + 1`, holds this word's ahead value for iteration `k + 1`).
    pub obj: String,
    /// Next-value node of `home` in `plan.dag`.
    pub next: Id,
}

/// One private record object (`REC.mN` or `REC.fN`) handing an ahead value from A to C.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SkewObj {
    /// Record object name without `REC.` (e.g. `"m0"` or `"f0"`).
    pub obj: String,
    /// Crossing node of A stored in lane x (`slot + 0`, iteration `k` when entering `k`).
    pub x_node: Id,
    /// Optional read-only stream `(stream_index, sample_type)` whose sample at `k + 1` is
    /// stored in lane y (`slot + 1`) for pre-merged pair loads (`tail = 2`).
    pub y_stream: Option<(usize, Type)>,
}

/// Skew-pair metadata attached to a [`KernelDesc`] for [`super::split`] and
/// [`super::bind`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SkewDesc {
    /// Leading units' state words paired into lane y of their partners' record objects.
    pub ahead_words: Vec<AheadWord>,
    /// Private record objects carrying crossing values (and optional next-sample lane y).
    pub objs: Vec<SkewObj>,
    /// Home `Prev(ka)` nodes of ahead words read directly by C (kept in `Split::frame`).
    pub kept_home_reads: Vec<Id>,
    /// Tail iterations left for the loop after the kernel call (`1`, or `2` when any
    /// [`SkewObj`] pre-loads a next-next sample via `S@1`).
    pub tail: u32,
}

/// What a lane of a table entry holds; the caller of the engine fills the word.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Ref {
    /// The bits of a float constant.
    Bits(u32),
    /// An integer constant.
    Int(i64),
    /// The instance word at this offset, as the kernel is entered.
    Word(i64),
    /// The carried coefficient word with this index ([`super::table`]).
    Coef(u32),
    /// A value defined before the loop.
    Value(Value),
}

impl Ref {
    // TRLC-LINKS: REQ-TC-831
    /// The reference as the description's `x=` / `y=` text.
    pub fn text(&self) -> String {
        match self {
            Ref::Bits(b) => format!("k:{b:08x}"),
            Ref::Int(n) => format!("i:{n}"),
            Ref::Word(o) => format!("w:{o}"),
            Ref::Coef(c) => format!("c:{c}"),
            Ref::Value(v) => format!("v:{}", v.0),
        }
    }

    // TRLC-LINKS: REQ-TC-833
    /// The reference of the text [`Ref::text`] writes.
    pub fn parse(t: &str) -> Option<Ref> {
        let (kind, rest) = t.split_once(':')?;
        Some(match kind {
            "k" => Ref::Bits(u32::from_str_radix(rest, 16).ok()?),
            "i" => Ref::Int(rest.parse().ok()?),
            "w" => Ref::Word(rest.parse().ok()?),
            "c" => Ref::Coef(rest.parse().ok()?),
            "v" => Ref::Value(Value(rest.parse().ok()?)),
            _ => return None,
        })
    }
}

/// A pointer argument of the kernel, in the order of its stream regions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pointer {
    /// The instance (region `INST`).
    Instance,
    /// A sample stream at the induction index (region `S<n>`): its base pointer, and
    /// whether the kernel writes it.
    Stream { base: Value, written: bool },
}

/// A place of the loop's memory that the kernel reaches through an object of its
/// description: an instance word (its offset), or a stream's word of the iteration (the
/// stream's base pointer).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Place {
    Word(i64),
    Stream(Value),
}

/// What the routine of a call guard reads and writes of the loop's memory.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Touched {
    pub reads: BTreeSet<Place>,
    pub writes: BTreeSet<Place>,
    /// It has an access whose place is not known: it may read and write any of it.
    pub all: bool,
}

/// How the description is written.
#[derive(Clone, Debug)]
pub struct Options {
    /// The kernel's name.
    pub name: String,
    /// The symbol of the routine the guard calls.
    pub routine: String,
    /// The guard fires on every iteration (the worst case of a kernel, for measuring and
    /// for tests: every sample runs the exact iteration).
    pub fire: bool,
    /// `Some`: the guard is a call after the stores of its iteration (the routine runs the
    /// rest of the exact iteration, docs/design/clocking.md 4.8) and keeps these instance
    /// words, as the iteration found them, in registers for the routine. `None`: the
    /// guard is an exit before the stores (the routine runs the exact iteration).
    pub old: Option<Vec<i64>>,
    /// For a call guard: what the routine reads and writes; the guard then lists the
    /// objects of those places (`reads`, `writes`: the engine's residual call,
    /// docs/design/ksyn.md 3.7), so only their accesses are ordered against the call.
    /// `None`: no lists beyond the table words (a description nothing is bound to).
    pub rest: Option<Touched>,
    /// The instance words the hot path reads and writes are a record the engine lays out
    /// (region `REC`, object `REC.w<k>` for the words from `k`), not the program's
    /// instance at its own offsets: the engine orders them for its pointers. The caller
    /// copies them in and out ([`KernelDesc::record`]). A description whose words do not
    /// make one object each keeps the instance.
    pub record: bool,
    /// The buses the engine may put the record and the tables on.
    pub buses: Buses,
}

/// The buses a description lets the engine put the words of the kernel's instance on
/// (its record's and its tables'): a PM access goes to the instance's part in program
/// memory, which only a front end's reserve there gives (docs/design/clocking.md 4.18).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Buses {
    /// The record on DM; the tables on either bus (the maker takes a kernel whose table
    /// words are in program memory only where the instance may have a part there).
    #[default]
    Dm,
    /// The record and the tables on either bus, as the engine chooses.
    Either,
    /// The record and the tables on PM (a setting for tests and measurements).
    Pm,
}

impl Buses {
    // TRLC-LINKS: REQ-TC-931
    /// The bus of the record region (`bus=...` of the description).
    fn record(self) -> &'static str {
        match self {
            Buses::Dm => "dm",
            Buses::Either => "any",
            Buses::Pm => "pm",
        }
    }

    // TRLC-LINKS: REQ-TC-931
    /// The bus of the table region.
    fn table(self) -> &'static str {
        match self {
            Buses::Pm => "pm",
            _ => "any",
        }
    }
}

/// The description of one loop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KernelDesc {
    /// The description text.
    pub ksd: String,
    /// The kernel's pointer arguments; the iteration count follows them.
    pub pointers: Vec<Pointer>,
    /// The table entries by object name (`TAB.<name>`): lane x, lane y.
    pub table: Vec<(String, Ref, Ref)>,
    /// Compute statements of the iteration (one per lane pair or single operation).
    pub ops: usize,
    /// The guard is a call after the stores ([`Options::old`]).
    pub after: bool,
    /// The registers the guard keeps for the routine, and per instance word kept as the
    /// iteration found it its place among their words: register `i / 2`, lane `i % 2`.
    pub kept: Vec<String>,
    pub old: BTreeMap<i64, u32>,
    /// The record's objects ([`Options::record`]): the instance word of lane x and of
    /// lane y (`None`: a single word). Empty: the kernel reads the program's instance.
    pub record: Vec<(i64, Option<i64>)>,
    /// Whether the guard tracks `elapsed` (with or without `budget`): the kernel returns
    /// elapsed hot iterations in R0 and passes elapsed to the guard routine (REQ-TC-939).
    pub has_elapsed: bool,
    /// Skew metadata when lane pairs run across iterations (`SIR_CLOCK_SKEW=1`).
    pub(crate) skew: Option<SkewDesc>,
}

impl KernelDesc {
    // TRLC-LINKS: REQ-TC-1130
    /// The description with each pinned constant (REQ-TC-1041) loaded again from the table
    /// entry the pin replaced: each `pin NAME rN CONST` line becomes `NAME = load TAB.<t>`,
    /// `t` the first entry whose two lanes are the constant's bits. The two descriptions
    /// compute the same values (the entry stays in the table either way). `None` when
    /// nothing is pinned or a pin has no such entry.
    pub fn unpinned(&self) -> Option<String> {
        let entry = |c: &str| {
            let bits = c.parse::<f32>().ok()?.to_bits();
            let t = self
                .table
                .iter()
                .find(|t| (&t.1, &t.2) == (&Ref::Bits(bits), &Ref::Bits(bits)))?;
            Some(&t.0)
        };
        let mut pins = 0;
        let mut out = String::with_capacity(self.ksd.len() + 64);
        for l in self.ksd.lines() {
            match l.split_whitespace().collect::<Vec<_>>()[..] {
                ["pin", name, _, c] => {
                    out += &format!("{name} = load TAB.{}\n", entry(c)?);
                    pins += 1;
                }
                _ => out += &format!("{l}\n"),
            }
        }
        (pins > 0).then_some(out)
    }

    // TRLC-LINKS: REQ-TC-1102
    /// Adds `leave TAB.<name>` to the guard for the table entry whose lane x is coefficient
    /// word `coef` (docs/design/ksyn.md 3.6, clocking.md 4.36): the kernel then returns after
    /// a fire that leaves that word's bit 31 set. Only for a tracked guard without skew
    /// pairs; whether it was added.
    pub(crate) fn with_leave(&mut self, coef: u32) -> bool {
        let entry = self.table.iter().find(|t| t.1 == Ref::Coef(coef));
        let (Some((name, ..)), true, None) = (entry, self.has_elapsed, &self.skew) else {
            return false;
        };
        let clause = format!(" leave TAB.{name}");
        let mut added = false;
        let lines: Vec<String> = (self.ksd.lines())
            .map(|l| match l.starts_with("guard ") && !added {
                true => {
                    added = true;
                    format!("{l}{clause}")
                }
                false => l.to_string(),
            })
            .collect();
        if added {
            self.ksd = lines.join("\n") + "\n";
        }
        added
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Runs `f` with skew pairs forced to mode `1` (`on = true`, default tail-1 form) or
    /// `0` (`on = false`) on the current thread (test override for `SIR_CLOCK_SKEW`).
    pub fn with_skew<T>(on: bool, f: impl FnOnce() -> T) -> T {
        Self::with_skew_mode(u8::from(on), f)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Runs `f` with skew-pair mode `mode` (`0` off, `1` tail-1, `2` tail-2 pre-merged)
    /// forced on the current thread.
    pub fn with_skew_mode<T>(mode: u8, f: impl FnOnce() -> T) -> T {
        struct Reset(Option<u8>);
        impl Drop for Reset {
            // TRLC-LINKS: REQ-TC-985
            fn drop(&mut self) {
                SKEW_OVERRIDE.with(|c| c.set(self.0));
            }
        }
        let prev = SKEW_OVERRIDE.with(|c| c.replace(Some(mode)));
        let _reset = Reset(prev);
        f()
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Runs `f` with skew on lazy plans (`SIR_CLOCK_SKEW_LAZY`) forced on or off on the
    /// current thread.
    pub fn with_skew_lazy<T>(on: bool, f: impl FnOnce() -> T) -> T {
        struct Reset(Option<bool>);
        impl Drop for Reset {
            // TRLC-LINKS: REQ-TC-985
            fn drop(&mut self) {
                SKEW_LAZY_OVERRIDE.with(|c| c.set(self.0));
            }
        }
        let prev = SKEW_LAZY_OVERRIDE.with(|c| c.replace(Some(on)));
        let _reset = Reset(prev);
        f()
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Whether this description uses skew pairs across iterations.
    pub fn is_skewed(&self) -> bool {
        self.skew.is_some()
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Tail iterations left for the loop (`0` when unskewed, `1` or `2` when skewed).
    pub fn skew_tail(&self) -> u32 {
        self.skew.as_ref().map_or(0, |s| s.tail)
    }
}

/// Matched state word map for skew pairs: key -> `(own_prev, mate_key, mate_prev, ahead_next)`.
type SkewWordMap = BTreeMap<Key, (Id, Key, Id, Id)>;

/// Skew-pair state while building a skewed description.
struct SkewBuild {
    partner_ops: BTreeSet<Id>,
    ahead_words: SkewWordMap,
    partner_words: SkewWordMap,
    /// Crossing node of A -> private REC object name without `REC.`.
    crossing_obj: BTreeMap<Id, String>,
    /// Mixed `(crossing_x, ro_stream_load_y)` -> private REC object name `"mN"`.
    mix_obj: BTreeMap<(Id, Id), String>,
    /// Private REC objects to declare (`REC.mN`, `REC.fN`) in deterministic order.
    objs: Vec<SkewObj>,
    /// Stream load node already present in lane y of a loaded `REC.mN` register.
    stream_in_mix: BTreeMap<Id, String>,
    /// Pair load `(S[k], S[k+1])` cache when both lanes of a skew pair read the same stream.
    stream_pair_reg: BTreeMap<Id, String>,
    /// `value_ahead` memo: ahead node -> register holding `n(k + 1)` in lane y.
    ahead_reg: BTreeMap<Id, String>,
    /// Home `Prev(ka)` nodes of ahead words read directly by C.
    kept_home_reads: BTreeSet<Id>,
    /// First loaded register per table entry index (for reusing a float constant in `fsel`).
    table_reg: BTreeMap<usize, String>,
    /// Cached `(T_lx, T_ref)` registers for `fsel.ne` lane extraction / merging.
    sel_masks: Option<(String, String)>,
    /// True while evaluating operands of a skew pair's own operation.
    in_skew_pair: bool,
    /// Tail iterations left for the loop (`1`, or `2` with `S@1` pre-merged objects).
    tail: u32,
}

type R<T> = Result<T, String>;

/// A description under construction.
struct Build<'a> {
    plan: &'a Plan,
    dag: &'a Dag,
    opt: &'a Options,
    /// Nodes of paired units (operations, own words): lane x's node and lane y's.
    mate: BTreeMap<Id, (Id, Id)>,
    /// The loop's induction value.
    ind: Value,
    /// Register names by (lane x node, lane y node).
    reg: BTreeMap<(Id, Id), String>,
    tables: Vec<(String, Ref, Ref, bool)>,
    /// Stream regions: base pointer, written, the pointer's memory space.
    streams: Vec<(Value, bool, Space)>,
    stmts: Vec<String>,
    /// Loads so far (for their names).
    loads: usize,
    ops: usize,
    kept: Vec<String>,
    old: BTreeMap<i64, u32>,
    /// The objects of the loop's memory the statements access, with their places.
    objs: Vec<(String, Vec<Place>)>,
    /// Budget table object name (`TAB.tN`) when the plan carries a segment budget.
    budget_obj: Option<String>,
    /// Active skew-pair build state (`None` when skew is inactive).
    skew: Option<SkewBuild>,
}

// TRLC-LINKS: REQ-TC-831
/// The description keyword of SIR operation `op` on type `ty`.
fn keyword(op: Opcode, ty: Type) -> Option<&'static str> {
    const FLOAT: [(Opcode, &str); 6] = [
        (Opcode::Mul, "fmul"),
        (Opcode::Add, "fadd"),
        (Opcode::Sub, "fsub"),
        (Opcode::Min, "fmin"),
        (Opcode::Max, "fmax"),
        (Opcode::Abs, "fabs"),
    ];
    // Integer minimum and maximum are signed.
    const INT: [(Opcode, &str, bool); 6] = [
        (Opcode::Add, "iadd", false),
        (Opcode::Sub, "isub", false),
        (Opcode::And, "iand", false),
        (Opcode::Mul, "imul", false),
        (Opcode::Min, "imin", true),
        (Opcode::Max, "imax", true),
    ];
    match ty {
        Type::F32 => FLOAT.iter().find(|e| e.0 == op).map(|e| e.1),
        Type::I32 => INT.iter().find(|e| e.0 == op).map(|e| e.1),
        Type::U32 => INT.iter().find(|e| e.0 == op && !e.2).map(|e| e.1),
        _ => None,
    }
}

impl Build<'_> {
    // TRLC-LINKS: REQ-TC-831, REQ-TC-939
    /// What node `n` is when no operation of the loop computes it: a constant (also the
    /// conversion of one), a coefficient word, a value from before the loop, or an
    /// instance word the hot path never stores.
    fn fixed(&self, n: Id) -> Option<Ref> {
        match self.dag.node(n) {
            Node::Leaf(v) => (*v != self.ind).then_some(Ref::Value(*v)),
            Node::Word(c) => Some(Ref::Coef(*c)),
            Node::Prev(k) => (!self.plan.is_hot_stored(k)).then_some(Ref::Word(k.1)),
            Node::Op(i, kids) => self.constant(n, (i, kids)),
        }
    }

    // TRLC-LINKS: REQ-TC-831
    /// The constant of operation node `n`: a constant, or a conversion of one (computed
    /// as the interpreter does).
    fn constant(&self, n: Id, (i, kids): (&Inst, &[Id])) -> Option<Ref> {
        let ty = self.dag.ty(n);
        let bits = match i.op {
            Opcode::Const => self.dag.const_of(n)?,
            Opcode::Conv => {
                let from = self.dag.ty(kids[0]);
                let c = self.dag.const_of(kids[0])?;
                let v = crate::interp::Val::W(c as u32);
                crate::interp::eval_pure(i, (&[v], &[from]), ty).w() as i64
            }
            _ => return None,
        };
        Some(if ty == Type::F32 {
            Ref::Bits(bits as u32)
        } else {
            Ref::Int(bits)
        })
    }

    // TRLC-LINKS: REQ-TC-831
    /// Appends a statement that defines `name`.
    fn define(&mut self, name: String, rhs: String) -> String {
        self.stmts.push(format!("{name} = {rhs}"));
        name
    }

    // TRLC-LINKS: REQ-TC-831, REQ-TC-939
    /// Ensures a table entry for (`x`, `y`) exists without emitting a load statement;
    /// returns its index and object name (`tN`).
    fn ensure_table(&mut self, x: Ref, y: Ref, int: bool) -> (usize, String) {
        let at = self.tables.iter().position(|t| (&t.1, &t.2) == (&x, &y));
        let at = at.unwrap_or_else(|| {
            self.tables
                .push((format!("t{}", self.tables.len()), x, y, int));
            self.tables.len() - 1
        });
        (at, self.tables[at].0.clone())
    }

    // TRLC-LINKS: REQ-TC-831, REQ-TC-939
    /// The register with table entry (`x`, `y`): one entry per distinct pair of references.
    fn table(&mut self, x: Ref, y: Ref, int: bool) -> String {
        let (at, name) = self.ensure_table(x, y, int);
        self.loads += 1;
        let reg = self.define(format!("T{at}_{}", self.loads), format!("load TAB.{name}"));
        if let Some(sk) = &mut self.skew {
            sk.table_reg.entry(at).or_insert_with(|| reg.clone());
        }
        reg
    }

    // TRLC-LINKS: REQ-TC-831
    /// The register with instance words `a` (lane x) and `b` (lane y): a broadcast of one
    /// word, or a pair access of two neighbours.
    fn words(&mut self, a: i64, b: i64) -> R<String> {
        let flag = match b - a {
            0 => " bcast",
            1 => "",
            _ => return Err(format!("words {a} and {b} are not neighbours")),
        };
        self.loads += 1;
        let name = format!("w{a}_{}", self.loads);
        self.objs
            .push((format!("INST@{a}"), (a..=b).map(Place::Word).collect()));
        Ok(self.define(name, format!("load INST@{a}{flag}")))
    }

    // TRLC-LINKS: REQ-TC-831
    /// The stream region of the access at address node `addr` (`base + induction`).
    fn stream(&mut self, addr: Id, written: bool) -> R<usize> {
        let leaf = |n: Id| match self.dag.node(n) {
            Node::Leaf(v) => Some(*v),
            _ => None,
        };
        let kids = self.dag.args_of(addr, Opcode::PtrAdd);
        let parts = kids.and_then(|k| Some((leaf(k[0])?, leaf(k[1])?)));
        let Some((base, _)) = parts.filter(|(b, i)| *i == self.ind && *b != self.ind) else {
            return Err("a stream access that is not base + induction".into());
        };
        let Type::Ptr(space) = self.dag.ty(addr) else {
            return Err("a stream address that is no pointer".into());
        };
        let at = self.streams.iter().position(|s| s.0 == base);
        let at = at.unwrap_or_else(|| {
            self.streams.push((base, false, space));
            self.streams.len() - 1
        });
        self.streams[at].1 |= written;
        self.objs
            .push((format!("S{at}@0"), vec![Place::Stream(base)]));
        Ok(at)
    }

    // TRLC-LINKS: REQ-TC-831
    /// The register that holds node `a` in lane x and node `b` in lane y.
    fn value(&mut self, a: Id, b: Id) -> R<String> {
        if let Some(r) = self.try_skew_stream_pair(a, b)? {
            return Ok(r);
        }
        if let Some(r) = self.reg.get(&(a, b)) {
            return Ok(r.clone());
        }
        let r = match (self.fixed(a), self.fixed(b)) {
            (Some(x), Some(y)) => self.table(x, y, self.dag.ty(a) != Type::F32),
            (None, None) => self.value_unfixed(a, b)?,
            _ => self.skew_or_mixed_err(a, b)?,
        };
        self.reg.insert((a, b), r.clone());
        Ok(r)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Pair load `(S[k], S[k + 1])` when both lanes of a skew pair read the same stream.
    fn try_skew_stream_pair(&mut self, a: Id, b: Id) -> R<Option<String>> {
        if a != b || !self.in_skew_pair() {
            return Ok(None);
        }
        if stream_load_addr(self.dag, a).is_none() {
            return Ok(None);
        }
        self.skew_stream_pair(a).map(Some)
    }

    // TRLC-LINKS: REQ-TC-831, REQ-TC-832, REQ-TC-985
    /// Resolves `(a, b)` when neither lane is a fixed table entry: skew path first, else standard.
    fn value_unfixed(&mut self, a: Id, b: Id) -> R<String> {
        match self.skew_value(a, b)? {
            Some(r) => Ok(r),
            None => self.computed(a, b),
        }
    }

    // TRLC-LINKS: REQ-TC-831, REQ-TC-832, REQ-TC-985
    /// Resolves `(a, b)` when one lane is fixed and the other is not: allowed only via skew.
    fn skew_or_mixed_err(&mut self, a: Id, b: Id) -> R<String> {
        match self.skew_value(a, b)? {
            Some(r) => Ok(r),
            None => Err(format!(
                "nodes {a} and {b}: a constant beside a computed value"
            )),
        }
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Pair load `(S[k], S[k + 1])` when both lanes of a skew pair read the same stream.
    fn skew_stream_pair(&mut self, n: Id) -> R<String> {
        if let Some(r) = self
            .skew
            .as_ref()
            .and_then(|s| s.stream_pair_reg.get(&n))
            .cloned()
        {
            return Ok(r);
        }
        let addr = stream_load_addr(self.dag, n).ok_or("expected stream load")?;
        let s = self.stream(addr, false)?;
        self.loads += 1;
        let r = self.define(format!("sp{n}_{}", self.loads), format!("load S{s}@0"));
        if let Some(sk) = &mut self.skew {
            sk.stream_pair_reg.insert(n, r.clone());
        }
        Ok(r)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Finds an already-loaded identical-lane finite float table entry to reuse as `T_ref`.
    fn find_finite_float_table_reg(&self) -> Option<(u32, String)> {
        let sk = self.skew.as_ref()?;
        for (at, (_, x, y, int)) in self.tables.iter().enumerate() {
            if let Some(found) = finite_float_table_entry(sk, at, (x, y, *int)) {
                return Some(found);
            }
        }
        None
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Cached `(T_lx, T_ref)` registers for `fsel.ne`: lane x compares unequal (`diff !=
    /// ref`), lane y compares equal (`ref == ref`). Reuses an already-loaded identical-lane
    /// finite float constant when one exists.
    fn sel_mask_regs(&mut self) -> (String, String) {
        if let Some(pair) = self.skew.as_ref().and_then(|s| s.sel_masks.clone()) {
            return pair;
        }
        let (ref_bits, tref) = match self.find_finite_float_table_reg() {
            Some(found) => found,
            None => (0, self.table(Ref::Bits(0), Ref::Bits(0), false)),
        };
        let one = 1.0f32.to_bits();
        let two = 2.0f32.to_bits();
        let diff = if ref_bits == one { two } else { one };
        let tlx = self.table(Ref::Bits(diff), Ref::Bits(ref_bits), false);
        let pair = (tlx, tref);
        if let Some(sk) = &mut self.skew {
            sk.sel_masks = Some(pair.clone());
        }
        pair
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    fn in_skew_pair(&self) -> bool {
        self.skew.as_ref().is_some_and(|s| s.in_skew_pair)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    fn skew_ref(&self) -> &SkewBuild {
        self.skew.as_ref().expect("skew active")
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    fn skew_mut(&mut self) -> &mut SkewBuild {
        self.skew.as_mut().expect("skew active")
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Skew-specific resolution of `(a, b)`: crossing broadcasts, pre-merged `REC.mN` pair
    /// loads, ahead home reads, skew-pair word loads, partner lane-x broadcast via `fsel.ne`,
    /// and general mixed operands inside a skew pair. Returns `Ok(None)` when standard
    /// resolution applies.
    fn skew_value(&mut self, a: Id, b: Id) -> R<Option<String>> {
        if self.skew.is_none() {
            return Ok(None);
        }
        if a == b {
            return self.skew_same_lane(a);
        }
        self.skew_pair_lanes(a, b)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Skew resolution when both lanes request the same node `a`.
    fn skew_same_lane(&mut self, a: Id) -> R<Option<String>> {
        if let Some(obj) = self.skew_ref().crossing_obj.get(&a).cloned() {
            self.loads += 1;
            let name = format!("{obj}_{}", self.loads);
            return Ok(Some(self.define(name, format!("load REC.{obj} bcast"))));
        }
        if let Node::Prev(k) = self.dag.node(a).clone() {
            if let Some(r) = self.skew_prev_same(a, &k)? {
                return Ok(Some(r));
            }
        }
        if self.skew_ref().partner_ops.contains(&a) {
            return self.skew_partner_bcast(a).map(Some);
        }
        Ok(None)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Broadcast load of an ahead or partner home word read by a single unit.
    fn skew_prev_same(&mut self, a: Id, k: &Key) -> R<Option<String>> {
        if self.skew_ref().ahead_words.contains_key(k) {
            self.skew_mut().kept_home_reads.insert(a);
            return self.words(k.1, k.1).map(Some);
        }
        if self.skew_ref().partner_words.contains_key(k) {
            return self.words(k.1, k.1).map(Some);
        }
        Ok(None)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Broadcasts lane x of skew-partner operation `a` into both lanes via `swap` + `fsel.ne`.
    fn skew_partner_bcast(&mut self, a: Id) -> R<String> {
        let (_, na) = self.mate[&a];
        let prev = self.set_in_skew_pair(false);
        let r = self.value(a, na)?;
        let (tlx, tref) = self.sel_mask_regs();
        let sw = self.define(format!("sx{a}"), format!("swap {r}"));
        self.ops += 1;
        let out = self.define(format!("lx{a}"), format!("fsel.ne {tlx} {tref} {r} {sw}"));
        self.set_in_skew_pair(prev);
        Ok(out)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Skew resolution when lanes request distinct nodes `(a, b)`.
    fn skew_pair_lanes(&mut self, a: Id, b: Id) -> R<Option<String>> {
        if let Some(obj) = self.skew_ref().mix_obj.get(&(a, b)).cloned() {
            return Ok(Some(self.skew_mix_load(b, obj)));
        }
        if self.mate.get(&a).copied() == Some((a, b)) {
            return self.skew_partner_word(a);
        }
        if self.mate.get(&a).copied() == Some((b, a)) {
            return Ok(None);
        }
        if self.in_skew_pair() {
            return self.skew_merge_operand(a, b).map(Some);
        }
        Ok(None)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Loads a pre-merged `REC.mN` pair object and records stream node `b` in `stream_in_mix`.
    fn skew_mix_load(&mut self, b: Id, obj: String) -> String {
        self.loads += 1;
        let name = format!("{obj}_{}", self.loads);
        let r = self.define(name, format!("load REC.{obj}"));
        self.skew_mut()
            .stream_in_mix
            .entry(b)
            .or_insert_with(|| r.clone());
        r
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Pair load `INST@off` for a skew partner's home word paired with its leader's ahead word.
    fn skew_partner_word(&mut self, a: Id) -> R<Option<String>> {
        let Node::Prev(kb) = self.dag.node(a) else {
            return Ok(None);
        };
        if !self.skew_ref().partner_words.contains_key(kb) {
            return Ok(None);
        }
        let off = kb.1;
        self.loads += 1;
        let name = format!("w{off}_{}", self.loads);
        self.objs
            .push((format!("INST@{off}"), vec![Place::Word(off)]));
        Ok(Some(self.define(name, format!("load INST@{off}"))))
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Whether `b` is a fresh stream load whose `load S@1 bcast` can directly feed `fsel.ne`.
    fn is_fresh_ahead_stream(&self, b: Id) -> bool {
        let sk = self.skew_ref();
        stream_load_addr(self.dag, b).is_some()
            && !sk.ahead_reg.contains_key(&b)
            && !sk.stream_in_mix.contains_key(&b)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Merges lane x (`a` at `k`) and lane y (`b` at `k + 1`) inside a skew pair via `fsel.ne`.
    fn skew_merge_operand(&mut self, a: Id, b: Id) -> R<String> {
        let fresh_stream = self.is_fresh_ahead_stream(b);
        let prev = self.set_in_skew_pair(false);
        let rx = self.value(a, a)?;
        let ry = self.value_ahead(b)?;
        let (tlx, tref) = self.sel_mask_regs();
        let else_reg = match fresh_stream {
            true => ry,
            false => self.define(format!("mc{a}_{b}"), format!("copy {ry}")),
        };
        self.ops += 1;
        let out = self.define(
            format!("mx{a}_{b}"),
            format!("fsel.ne {tlx} {tref} {rx} {else_reg}"),
        );
        if fresh_stream {
            self.skew_mut().ahead_reg.insert(b, out.clone());
        }
        self.set_in_skew_pair(prev);
        Ok(out)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    fn set_in_skew_pair(&mut self, v: bool) -> bool {
        match &mut self.skew {
            Some(sk) => std::mem::replace(&mut sk.in_skew_pair, v),
            None => false,
        }
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Register holding ahead node `n` for iteration `k + 1` in lane y (lane x is ignored).
    fn value_ahead(&mut self, n: Id) -> R<String> {
        if let Some(r) = self
            .skew
            .as_ref()
            .and_then(|s| s.ahead_reg.get(&n))
            .cloned()
        {
            return Ok(r);
        }
        let r = self.compute_ahead(n)?;
        if let Some(sk) = &mut self.skew {
            sk.ahead_reg.insert(n, r.clone());
        }
        Ok(r)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Computes uncached ahead node `n` for iteration `k + 1` in lane y.
    fn compute_ahead(&mut self, n: Id) -> R<String> {
        if let Some(f) = self.fixed(n) {
            return Ok(self.table(f.clone(), f, self.dag.ty(n) != Type::F32));
        }
        if let Some(&(x, y)) = self.mate.get(&n) {
            return self.ahead_mate_value(n, (x, y));
        }
        if let Some(addr) = stream_load_addr(self.dag, n) {
            return self.ahead_stream_load(n, addr);
        }
        self.ahead_op(n)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Resolves ahead node `n` belonging to skew pair `(x, y)` (requires `n == y`).
    fn ahead_mate_value(&mut self, n: Id, (x, y): (Id, Id)) -> R<String> {
        if y != n {
            return Err(format!("ahead node {n} is not lane y of its skew pair"));
        }
        self.value(x, y)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Resolves ahead stream load `n` at `addr`: reuses a loaded `REC.mN` register or emits
    /// `load S@1 bcast`.
    fn ahead_stream_load(&mut self, n: Id, addr: Id) -> R<String> {
        if let Some(r) = self
            .skew
            .as_ref()
            .and_then(|s| s.stream_in_mix.get(&n))
            .cloned()
        {
            return Ok(r);
        }
        let s = self.stream(addr, false)?;
        self.loads += 1;
        Ok(self.define(format!("a{n}_{}", self.loads), format!("load S{s}@1 bcast")))
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Evaluates a non-core ahead closure operation `n` in lane y for iteration `k + 1`.
    fn ahead_op(&mut self, n: Id) -> R<String> {
        let Node::Op(i, kids) = self.dag.node(n).clone() else {
            return Err(format!("ahead node {n} cannot be computed"));
        };
        let name = format!("a{n}");
        match i.op {
            Opcode::Select => self.ahead_select(name, &kids),
            Opcode::Conv => {
                if self.dag.ty(n) != Type::F32 || self.dag.ty(kids[0]) != Type::I32 {
                    return Err("an ahead conversion without a kernel form".into());
                }
                let r = self.value_ahead(kids[0])?;
                let zero = self.table(Ref::Int(0), Ref::Int(0), true);
                self.ops += 1;
                Ok(self.define(name, format!("floatby {r} {zero}")))
            }
            op => {
                let Some(word) = keyword(op, self.dag.ty(n)) else {
                    return Err(format!("ahead operation {} has no kernel form", op.name()));
                };
                let mut rhs = word.to_string();
                for k in &kids {
                    rhs = format!("{rhs} {}", self.value_ahead(*k)?);
                }
                self.ops += 1;
                Ok(self.define(name, rhs))
            }
        }
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    fn ahead_select(&mut self, name: String, kids: &[Id]) -> R<String> {
        let Some(la) = self.dag.args_of(kids[0], Opcode::Cmp).map(|k| k.to_vec()) else {
            return Err("an ahead select whose condition is no compare".into());
        };
        let cond = match self.dag.as_op(kids[0]).map(|(i, _)| i.imm.clone()) {
            Some(Imm::Cond(c)) => c,
            _ => return Err("an ahead select without a compare condition".into()),
        };
        let word = match (self.dag.ty(la[0]), cond) {
            (Type::F32, _) => "fsel",
            (Type::I32, _) | (Type::U32, Cond::Eq | Cond::Ne) => "isel",
            _ => return Err("an ahead select on a compare without a kernel form".into()),
        };
        let l = self.value_ahead(la[0])?;
        let r = self.value_ahead(la[1])?;
        let then = self.value_ahead(kids[1])?;
        let other = self.value_ahead(kids[2])?;
        let other = self.define(format!("{name}e"), format!("copy {other}"));
        self.ops += 1;
        Ok(self.define(
            name,
            format!("{word}.{} {l} {r} {then} {other}", cond.name()),
        ))
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Evaluates every crossing node of A for iteration `k + 1` (in lane y) before the guard.
    fn skew_ahead_values(&mut self) -> R<Vec<(String, String, Option<usize>)>> {
        let objs: Vec<SkewObj> = match &self.skew {
            Some(sk) => sk.objs.clone(),
            None => return Ok(Vec::new()),
        };
        let mut out = Vec::with_capacity(objs.len());
        for so in objs {
            let x_reg = self.value_ahead(so.x_node)?;
            out.push((so.obj, x_reg, so.y_stream.map(|(s, _)| s)));
        }
        Ok(out)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Emits post-guard next-next stream pair loads (`load S@1`) for pre-merged objects.
    fn load_skew_streams(
        &mut self,
        priv_regs: &[(String, String, Option<usize>)],
    ) -> BTreeMap<usize, String> {
        let mut stream_regs = BTreeMap::new();
        for &(_, _, y_stream) in priv_regs {
            let Some(s) = y_stream else {
                continue;
            };
            stream_regs.entry(s).or_insert_with(|| {
                self.loads += 1;
                self.define(format!("s{s}_{}", self.loads), format!("load S{s}@1"))
            });
        }
        stream_regs
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Emits post-guard next-next stream pair loads (`load S@1`) and private crossing stores
    /// (`store REC.mN x_reg swap`, plus `store REC.mN s_reg lane=y` for pre-merged objects).
    fn skew_post_stores(&mut self, priv_regs: &[(String, String, Option<usize>)]) {
        let stream_regs = self.load_skew_streams(priv_regs);
        for (obj, x_reg, y_stream) in priv_regs {
            self.stmts.push(format!("store REC.{obj} {x_reg} swap"));
            if let Some(s) = y_stream {
                let s_reg = &stream_regs[s];
                self.stmts.push(format!("store REC.{obj} {s_reg} lane=y"));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-831
    /// [`Build::value`] of nodes the loop computes or stores: a pair of own words, the two
    /// lanes of a pair (exchanged if need be), or a single unit's node for both lanes.
    fn computed(&mut self, a: Id, b: Id) -> R<String> {
        match self.mate.get(&a).copied() {
            Some(m) if m == (a, b) => self.lanes(a, b),
            Some((x, y)) if (y, x) == (a, b) => {
                let r = self.value(x, y)?;
                let name = format!("s{x}_{y}");
                Ok(self.define(name, format!("swap {r}")))
            }
            None if a == b && !self.mate.contains_key(&b) => self.lanes(a, a),
            _ => Err(format!(
                "nodes {a} and {b} are not the lanes of one register"
            )),
        }
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Enters skew-pair operand mode when `(a, b)` is a skew pair's operation, returning the
    /// previous flag to restore.
    fn enter_skew_pair(&mut self, a: Id, b: Id) -> Option<bool> {
        let is_pair = a != b
            && self
                .skew
                .as_ref()
                .is_some_and(|s| s.partner_ops.contains(&a));
        is_pair.then(|| self.set_in_skew_pair(true))
    }

    // TRLC-LINKS: REQ-TC-831
    /// Dispatches operation `op` for lane pair `(a, b)` with operand lists `(ka, kb)`.
    fn emit_lane_op(
        &mut self,
        (a, b): (Id, Id),
        op: Opcode,
        (ka, kb): (&[Id], &[Id]),
    ) -> R<String> {
        let name = format!("n{a}");
        match op {
            Opcode::Load => self.sample(name, a == b, ka[0]),
            Opcode::Select => self.select(name, (ka, kb)),
            Opcode::Conv => self.float(name, a, (ka[0], kb[0])),
            op => self.plain(name, (op, self.dag.ty(a)), (ka, kb)),
        }
    }

    // TRLC-LINKS: REQ-TC-831
    /// The statement that computes node `a` in lane x and its mate `b` in lane y.
    fn lanes(&mut self, a: Id, b: Id) -> R<String> {
        let (i, ka, kb) = match (self.dag.node(a).clone(), self.dag.node(b).clone()) {
            (Node::Prev(x), Node::Prev(y)) => return self.words(x.1, y.1),
            (Node::Op(i, ka), Node::Op(j, kb)) if i.op == j.op && ka.len() == kb.len() => {
                (i, ka, kb)
            }
            _ => return Err(format!("nodes {a} and {b} are not one operation")),
        };
        let prev = self.enter_skew_pair(a, b);
        let res = self.emit_lane_op((a, b), i.op, (&ka, &kb));
        if let Some(p) = prev {
            self.set_in_skew_pair(p);
        }
        res
    }

    // TRLC-LINKS: REQ-TC-831
    /// The statement `name` of operation `op` on type `ty` with operands `ka` (lane x) and
    /// `kb` (lane y): its keyword and the operands' registers.
    fn plain(
        &mut self,
        name: String,
        (op, ty): (Opcode, Type),
        (ka, kb): (&[Id], &[Id]),
    ) -> R<String> {
        let Some(word) = keyword(op, ty) else {
            return Err(format!("operation {} has no kernel form", op.name()));
        };
        let mut rhs = word.to_string();
        for (x, y) in ka.iter().zip(kb) {
            rhs = format!("{rhs} {}", self.value(*x, *y)?);
        }
        self.ops += 1;
        Ok(self.define(name, rhs))
    }

    // TRLC-LINKS: REQ-TC-831
    /// The statement `name` of a load of the stream word at address node `addr`: the
    /// sample of the iteration in both lanes (`same`: the lanes read one node).
    fn sample(&mut self, name: String, same: bool, addr: Id) -> R<String> {
        let s = self.stream(addr, false)?;
        match same {
            true => Ok(self.define(name, format!("load S{s}@0 bcast"))),
            false => Err("a lane pair reads two streams".into()),
        }
    }

    // TRLC-LINKS: REQ-TC-831, REQ-TC-867
    /// The statement `name` of conversion node `n` of `x` (lane x) and `y` (lane y): a
    /// signed integer as a float is the engine's `floatby` with a scale of zero.
    fn float(&mut self, name: String, n: Id, (x, y): (Id, Id)) -> R<String> {
        if self.dag.ty(n) != Type::F32 || self.dag.ty(x) != Type::I32 {
            return Err("a conversion without a kernel form".into());
        }
        let r = self.value(x, y)?;
        let zero = self.table(Ref::Int(0), Ref::Int(0), true);
        self.ops += 1;
        Ok(self.define(name, format!("floatby {r} {zero}")))
    }

    // TRLC-LINKS: REQ-TC-831, REQ-TC-867
    /// The statement `name` of a select with operands `ka` (lane x) and `kb` (lane y): its
    /// condition is a compare (of floats, of signed integers, or for equality), which the
    /// engine's select makes itself. The engine writes the result to the register of the
    /// else operand, so that one is copied first.
    fn select(&mut self, name: String, (ka, kb): (&[Id], &[Id])) -> R<String> {
        let cmp = |n: Id| self.dag.args_of(n, Opcode::Cmp).map(|k| (n, k.to_vec()));
        let (Some((ca, la)), Some((cb, lb))) = (cmp(ka[0]), cmp(kb[0])) else {
            return Err("a select whose condition is no compare".into());
        };
        let cond = |n: Id| match self.dag.as_op(n).map(|(i, _)| i.imm.clone()) {
            Some(Imm::Cond(c)) => Some(c),
            _ => None,
        };
        let (Some(c), ty) = (
            cond(ca).filter(|c| Some(*c) == cond(cb)),
            self.dag.ty(la[0]),
        ) else {
            return Err("the lanes of a select compare differently".into());
        };
        let word = match (ty, c) {
            (Type::F32, _) => "fsel",
            (Type::I32, _) | (Type::U32, Cond::Eq | Cond::Ne) => "isel",
            _ => return Err("a select on a compare without a kernel form".into()),
        };
        let l = self.value(la[0], lb[0])?;
        let r = self.value(la[1], lb[1])?;
        let then = self.value(ka[1], kb[1])?;
        let other = self.value(ka[2], kb[2])?;
        let other = self.define(format!("{name}e"), format!("copy {other}"));
        self.ops += 1;
        let rhs = format!("{word}.{} {l} {r} {then} {other}", c.name());
        Ok(self.define(name, rhs))
    }

    // TRLC-LINKS: REQ-TC-935
    /// The counter register and carried deadline words `(reg, K_x, K_y)` for
    /// `plan.deadline`, or `Ok(None)` when there is no deadline. Picks any stepping
    /// counter that forms a valid lane pair (both lanes in `plan.deadline`) or a
    /// single-lane counter.
    fn deadline_reg(&mut self) -> R<Option<(String, Ref, Ref)>> {
        if self.plan.deadline.is_empty() {
            return Ok(None);
        }
        let by_next: BTreeMap<Id, Id> = self.plan.deadline.iter().copied().collect();
        for &(next, word) in &self.plan.deadline {
            if let Some(&(nx, ny)) = self.mate.get(&next) {
                let (Some(&wx), Some(&wy)) = (by_next.get(&nx), by_next.get(&ny)) else {
                    continue;
                };
                let (Some(kx), Some(ky)) = (self.fixed(wx), self.fixed(wy)) else {
                    continue;
                };
                return Ok(Some((self.value(nx, ny)?, kx, ky)));
            }
            if let Some(k) = self.fixed(word) {
                return Ok(Some((self.value(next, next)?, k.clone(), k)));
            }
        }
        Err("no counter register for the deadline".into())
    }

    // TRLC-LINKS: REQ-TC-939
    /// Emits a constant positive integer guard word (`imin 1 1`, or `isub 1 1` with
    /// `opt.fire`) when every test moved into a carried segment budget.
    fn fold_budget_only(&mut self) {
        let one = self.table(Ref::Int(1), Ref::Int(1), true);
        let op = if self.opt.fire { "isub" } else { "imin" };
        self.define("g".into(), format!("{op} {one} {one}"));
    }

    // TRLC-LINKS: REQ-TC-830, REQ-TC-831
    /// Folds the difference-test registers of `fold` with `fmin`.
    fn fold_tests(&mut self, fold: &Fold) -> R<Option<String>> {
        let tests = &self.plan.test_vals;
        let regs: Vec<String> = fold
            .x
            .iter()
            .zip(&fold.y)
            .map(|(x, y)| self.value(tests[*x], tests[*y]))
            .collect::<R<_>>()?;
        let alone = regs.len() == 1;
        let mut m: Option<String> = None;
        for (k, r) in regs.iter().enumerate() {
            m = Some(match m {
                None if !alone => r.clone(),
                None => self.define("m0".into(), format!("fmin {r} {r}")),
                Some(m) => self.define(format!("m{k}"), format!("fmin {m} {r}")),
            });
        }
        Ok(m)
    }

    // TRLC-LINKS: REQ-TC-830, REQ-TC-831, REQ-TC-865, REQ-TC-935, REQ-TC-939
    /// The guard's word `g`: the fold of the test registers (with the integer deadline
    /// step when present), the same in both lanes. When all tests moved into a carried
    /// segment budget, emits a constant positive integer (`imin 1 1`) so only forced fires
    /// trigger (or `isub 1 1` with `opt.fire`). Every load a test needs is made here,
    /// so this stands before the stores also when the guard's call stands after them: a
    /// test reads its words as the iteration found them.
    fn fold(&mut self, fold: &Fold) -> R<()> {
        let budget_only = self.plan.test_vals.is_empty()
            && self.plan.deadline.is_empty()
            && self.plan.budget.is_some();
        if budget_only {
            self.fold_budget_only();
            return Ok(());
        }
        let m = self.fold_tests(fold)?;
        let m = self.deadline_step(m)?.ok_or("no difference test")?;
        if self.opt.fire {
            // Forced: the word minus itself is zero in both lanes, so `le` always holds.
            self.define("g".into(), format!("isub {m} {m}"));
        } else {
            self.define("ms".into(), format!("swap {m}"));
            self.define("g".into(), format!("imin {m} ms"));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-935
    /// The fold's minimum `m` joined with the counter deadline test `K - n`, when the
    /// plan has one.
    fn deadline_step(&mut self, m: Option<String>) -> R<Option<String>> {
        let Some((cnt, kx, ky)) = self.deadline_reg()? else {
            return Ok(m);
        };
        let kd = self.table(kx, ky, true);
        let d = self.define("dl".into(), format!("isub {kd} {cnt}"));
        Ok(Some(match m {
            Some(m) => self.define("md".into(), format!("imin {m} {d}")),
            None => d,
        }))
    }

    // TRLC-LINKS: REQ-TC-831, REQ-TC-839
    /// The objects with a place in `of` (every object for `all`), each once.
    fn objects(&self, of: &BTreeSet<Place>, all: bool) -> Vec<String> {
        let mut names: Vec<String> = Vec::new();
        let hit = |o: &&(String, Vec<Place>)| all || o.1.iter().any(|p| of.contains(p));
        for (name, _) in self.objs.iter().filter(hit) {
            if !names.contains(name) {
                names.push(name.clone());
            }
        }
        names
    }

    // TRLC-LINKS: REQ-TC-939
    /// Collects lazy-latch carried coefficients not yet present in `self.tables`, bucketed
    /// by `[float, int]`.
    fn pending_lazy_latches(&self) -> R<[Vec<u32>; 2]> {
        let has_coef = |c: u32| {
            let r = Ref::Coef(c);
            self.tables.iter().any(|t| t.1 == r || t.2 == r)
        };
        let mut pending: [Vec<u32>; 2] = [Vec::new(), Vec::new()];
        for &(_, word_id) in &self.plan.lazy_latches {
            let Some(Ref::Coef(c)) = self.fixed(word_id) else {
                return Err("lazy latch is not a carried word".into());
            };
            let bucket = &mut pending[usize::from(self.dag.ty(word_id) != Type::F32)];
            if !has_coef(c) && !bucket.contains(&c) {
                bucket.push(c);
            }
        }
        Ok(pending)
    }

    // TRLC-LINKS: REQ-TC-939
    /// Declares paired unaccessed `TAB` entries for `list` (with scalar kind `int`).
    fn ensure_latch_pairs(&mut self, list: &[u32], int: bool) {
        for pair in list.chunks(2) {
            let x = Ref::Coef(pair[0]);
            let y = Ref::Coef(*pair.get(1).unwrap_or(&pair[0]));
            self.ensure_table(x, y, int);
        }
    }

    // TRLC-LINKS: REQ-TC-939
    /// Declares unaccessed `TAB` entries for the carried segment budget (if any) and any
    /// lazy-latch carried word not already present in `self.tables` (pairing latches of the
    /// same scalar kind to minimize instance words).
    fn lazy_tables(&mut self) -> R<()> {
        if let Some(bnode) = self.plan.budget {
            let Some(Ref::Coef(c)) = self.fixed(bnode) else {
                return Err("budget is not a carried word".into());
            };
            let (_, name) = self.ensure_table(Ref::Coef(c), Ref::Coef(c), true);
            self.budget_obj = Some(format!("TAB.{name}"));
        }
        let [floats, ints] = self.pending_lazy_latches()?;
        self.ensure_latch_pairs(&floats, false);
        self.ensure_latch_pairs(&ints, true);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-831, REQ-TC-839, REQ-TC-862, REQ-TC-939
    /// The guard statement on value `g`: a call or an exit, with the registers it keeps
    /// and the table words its routine may write. A call guard whose routine is known
    /// ([`Options::rest`]) also lists the objects of the loop's memory the routine
    /// writes and those it reads: the engine's residual call. The routine reads no
    /// table word; a routine that reads none of the objects gets every one listed (the
    /// clause marks the form).
    fn call(&self) -> String {
        let tables = self.tables.iter().filter(|t| rewritten(t));
        let mut writes: Vec<String> = tables.map(|t| format!("TAB.{}", t.0)).collect();
        let mut reads = Vec::new();
        if let Some(t) = self.opt.rest.as_ref().filter(|_| self.opt.old.is_some()) {
            writes.extend(self.objects(&t.writes, t.all));
            reads = self.objects(&t.reads, t.all);
            if reads.is_empty() {
                reads = self.objects(&t.reads, true);
            }
        }
        let list = |word: &str, of: &[String]| match of.is_empty() {
            true => String::new(),
            false => format!(" {word} {}", of.join(",")),
        };
        let (keep, writes) = (list("keep", &self.kept), list("writes", &writes));
        let reads = list("reads", &reads);
        let track = match &self.budget_obj {
            Some(obj) => format!(" budget {obj}"),
            None if self.plan.has_lazy() => " elapsed".into(),
            None => String::new(),
        };
        let how = if self.opt.old.is_some() {
            "call"
        } else {
            "exit"
        };
        let routine = &self.opt.routine;
        format!("guard {how} {routine} if le on g{keep}{writes}{reads}{track}")
    }

    // TRLC-LINKS: REQ-TC-839
    /// Finds, for every word the routine needs as the iteration found it, the register the
    /// hot path loaded it to and its lane there, or loads it (with its neighbour if that
    /// is needed too): the guard keeps those registers.
    fn keep(&mut self) -> R<()> {
        let words = self.opt.old.clone().unwrap_or_default();
        for w in &words {
            if self.old.contains_key(w) {
                continue;
            }
            if let Some(found) = self.loaded(*w) {
                self.kept_at(*w, found);
                continue;
            }
            let pair = words.contains(&(w + 1)) && self.loaded(w + 1).is_none();
            let reg = self.words(*w, w + i64::from(pair))?;
            self.kept_at(*w, (reg.clone(), 0));
            if pair {
                self.kept_at(w + 1, (reg, 1));
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-839
    /// The register the hot path loaded instance word `w` to, and the lane.
    fn loaded(&self, w: i64) -> Option<(String, u32)> {
        let is = |n: &Id| matches!(self.dag.node(*n), Node::Prev(k) if k.1 == w);
        let mut regs = self.reg.iter();
        regs.find_map(|((a, b), r)| match (is(a), is(b)) {
            (true, _) => Some((r.clone(), 0)),
            (_, true) => Some((r.clone(), 1)),
            _ => None,
        })
    }

    // TRLC-LINKS: REQ-TC-839
    /// Records that the guard keeps word `w` in lane `lane` of register `reg`.
    fn kept_at(&mut self, w: i64, (reg, lane): (String, u32)) {
        let at = self.kept.iter().position(|k| *k == reg);
        let at = at.unwrap_or_else(|| {
            self.kept.push(reg);
            self.kept.len() - 1
        });
        self.old.insert(w, 2 * at as u32 + lane);
    }

    // TRLC-LINKS: REQ-TC-831
    /// The lane y word of the pair whose lane x word is `k`; `Some(None)` when `k` is a
    /// lane y word itself, `None` when it is no word of a pair.
    fn lane_word(&self, k: &Key) -> Option<Option<Key>> {
        let dag = self.dag;
        let is = |n: &Id, k: &Key| *dag.node(*n) == Node::Prev(k.clone());
        let w = (0..dag.len() as Id).find(|n| is(n, k))?;
        let (x, y) = self.mate.get(&w).copied()?;
        let Node::Prev(ky) = dag.node(y) else {
            return None;
        };
        Some((x == w).then(|| ky.clone()))
    }

    // TRLC-LINKS: REQ-TC-831, REQ-TC-832, REQ-TC-985
    /// The store of word `k` with next value `next`: a pair store with its lane y word, a
    /// one-lane store of a single word, nothing for a lane y word. With skew, an ahead core
    /// word stores its loaded lane y value home via `swap`, and a partner word pair-stores
    /// `(partner_next(k), ahead_next(k + 1))`.
    fn store(&mut self, k: &Key, next: Id) -> R<Option<String>> {
        if let Some(sk) = &self.skew {
            if let Some(&(na, _, nb, _)) = sk.ahead_words.get(k) {
                let prev_r = self.value(nb, na)?;
                self.objs
                    .push((format!("INST@{}", k.1), vec![Place::Word(k.1)]));
                return Ok(Some(format!("store INST@{} {prev_r} swap", k.1)));
            }
            if let Some(&(_, _, _, next_a)) = sk.partner_words.get(k) {
                let val_r = self.value(next, next_a)?;
                self.objs
                    .push((format!("INST@{}", k.1), vec![Place::Word(k.1)]));
                return Ok(Some(format!("store INST@{} {val_r}", k.1)));
            }
        }
        let line = match self.lane_word(k) {
            Some(None) => return Ok(None),
            Some(Some(ky)) if ky.1 != k.1 + 1 => {
                return Err(format!("words {} and {} are not neighbours", k.1, ky.1))
            }
            Some(Some(ky)) => {
                let other = self.plan.stores.get(&ky).copied();
                let r = self.value(next, other.ok_or("a lane word is not stored")?)?;
                self.objs.push((
                    format!("INST@{}", k.1),
                    vec![Place::Word(k.1), Place::Word(ky.1)],
                ));
                format!("store INST@{} {r}", k.1)
            }
            None => {
                self.objs
                    .push((format!("INST@{}", k.1), vec![Place::Word(k.1)]));
                format!("store INST@{} {} lane=x", k.1, self.value(next, next)?)
            }
        };
        Ok(Some(line))
    }

    // TRLC-LINKS: REQ-TC-831
    /// The stores of the instance words: one pair store per lane pair of words, a one-lane
    /// store per single word.
    fn stores(&mut self) -> R<()> {
        for (k, next) in &self.plan.stores {
            let line = self.store(k, *next)?;
            self.stmts.extend(line);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-831
    /// The stores to the output streams (one lane: the sample of this iteration).
    fn outs(&mut self) -> R<()> {
        for (addr, val) in &self.plan.outs {
            let s = self.stream(*addr, true)?;
            let r = self.value(*val, *val)?;
            self.stmts.push(format!("store S{s}@0 {r} lane=x"));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-831
    /// The description's head: the kernel, its regions and the table objects. A stream is
    /// read on the bus of its pointer's type: a caller's buffer is DM unless the program
    /// itself says it lives in PM.
    fn declarations(&self) -> String {
        let bus = |s: Space| if s == Space::Pm { "pm" } else { "dm" };
        let int = |i: bool| if i { " int" } else { "" };
        let streams = self.streams.iter().enumerate();
        let streams =
            streams.map(|(s, st)| format!("region S{s} stream step=1 bus={}\n", bus(st.2)));
        let objs = self.tables.iter();
        let objs = objs
            .map(|(n, x, y, i)| format!("obj TAB.{n} x={} y={}{}\n", x.text(), y.text(), int(*i)));
        let (streams, objs): (String, String) = (streams.collect(), objs.collect());
        format!(
            "kernel {}\nlanes 2\nregion INST stream step=0 bus=dm\n{streams}region TAB table bus={}\n{objs}",
            self.opt.name,
            self.opt.buses.table()
        )
    }

    // TRLC-LINKS: REQ-TC-831, REQ-TC-1041
    /// The statements as text, with constants pinned under `SIR_CLOCK_PIN=1`.
    fn body(&mut self) -> String {
        if super::settings::on("SIR_CLOCK_PIN") {
            pin_constants(&mut self.stmts, &self.tables);
        }
        self.stmts.join("\n")
    }

    // TRLC-LINKS: REQ-TC-831, REQ-TC-832, REQ-TC-939, REQ-TC-985
    /// The description text and what the caller resolves.
    fn finish(mut self) -> R<KernelDesc> {
        let mut t = self.declarations();
        t += &self.body();
        t.push('\n');
        let record = match self.opt.record {
            true => record_of(&self.objs).unwrap_or_default(),
            false => Vec::new(),
        };
        let skew = self.skew.map(|sk| SkewDesc {
            ahead_words: sk
                .ahead_words
                .into_iter()
                .map(|(home, (_, kb, _, next))| AheadWord {
                    home,
                    obj: format!("w{}", kb.1),
                    next,
                })
                .collect(),
            objs: sk.objs,
            kept_home_reads: sk.kept_home_reads.into_iter().collect(),
            tail: sk.tail,
        });
        if skew.is_some() && record.is_empty() {
            return Err("skew requires a record layout".into());
        }
        let extra: Vec<String> = skew
            .as_ref()
            .map(|s| s.objs.iter().map(|o| o.obj.clone()).collect())
            .unwrap_or_default();
        if !record.is_empty() {
            t = as_record(&t, (&record, &extra), self.opt.buses.record());
        }
        let streams = self.streams.into_iter();
        let streams = streams.map(|(base, written, _)| Pointer::Stream { base, written });
        let inst = record.is_empty().then_some(Pointer::Instance);
        let has_elapsed = self.plan.has_lazy();
        Ok(KernelDesc {
            ksd: t,
            pointers: inst.into_iter().chain(streams).collect(),
            table: self.tables.into_iter().map(|t| (t.0, t.1, t.2)).collect(),
            ops: self.ops,
            after: self.opt.old.is_some(),
            kept: self.kept,
            old: self.old,
            record,
            has_elapsed,
            skew,
        })
    }
}

/// Registers a pinned constant takes, in order (the multiplier's second operand group).
const PIN_REGS: [u8; 2] = [7, 6];
/// Fewest statements that read a float constant for it to be pinned.
const PIN_READERS: usize = 4;

// TRLC-LINKS: REQ-TC-1041
/// `SIR_CLOCK_PIN=1`: the loads of the float constants that are the same in both lanes and
/// read by the most statements (at least [`PIN_READERS`], at most one per register of
/// [`PIN_REGS`]) become `pin` declarations: the register holds the constant for the whole
/// kernel and the engine sets it again after a call, so the constant takes no load and no
/// value of the modulo schedule. The table entry stays (the caller fills it as before); its
/// value is the pin's, bit for bit (the shortest text that reads back as the same float).
fn pin_constants(stmts: &mut Vec<String>, tables: &[(String, Ref, Ref, bool)]) {
    let constant = |obj: &str| {
        let t = tables.iter().find(|t| t.0 == obj)?;
        match (&t.1, &t.2, t.3) {
            (Ref::Bits(a), Ref::Bits(b), false) if a == b => Some(f32::from_bits(*a)),
            _ => None,
        }
    };
    let mut found: Vec<(usize, usize, String, f32)> = Vec::new();
    for (k, st) in stmts.iter().enumerate() {
        let w: Vec<&str> = st.split_whitespace().collect();
        let [name, "=", "load", obj] = w[..] else {
            continue;
        };
        let Some(v) = obj.strip_prefix("TAB.").and_then(constant) else {
            continue;
        };
        let reads = |s: &String| s.split_whitespace().skip(1).any(|x| x == name);
        let n = stmts[k + 1..].iter().filter(|s| reads(s)).count();
        if n >= PIN_READERS && v.is_finite() {
            found.push((n, k, name.to_string(), v));
        }
    }
    found.sort_by_key(|f| (std::cmp::Reverse(f.0), f.1));
    found.truncate(PIN_REGS.len());
    let mut at: Vec<usize> = found.iter().map(|f| f.1).collect();
    at.sort_unstable();
    for k in at.into_iter().rev() {
        stmts.remove(k);
    }
    for (f, reg) in found.iter().zip(PIN_REGS).rev() {
        stmts.insert(0, format!("pin {} r{reg} {:?}", f.2, f.3));
    }
}

// TRLC-LINKS: REQ-TC-900
/// The record objects of the instance objects among `objs` (`INST@k`): lane x's word and
/// lane y's. `None` when a word belongs to two objects (a pair and a single word, or two
/// pairs): the record would hold it twice.
fn record_of(objs: &[(String, Vec<Place>)]) -> Option<Vec<(i64, Option<i64>)>> {
    let words = |p: &[Place]| -> Option<Vec<i64>> {
        p.iter()
            .map(|p| match p {
                Place::Word(w) => Some(*w),
                Place::Stream(_) => None,
            })
            .collect()
    };
    let inst = objs.iter().filter(|o| o.0.starts_with("INST@"));
    let mut found: BTreeMap<i64, Vec<i64>> = BTreeMap::new();
    for (_, places) in inst {
        let w = words(places)?;
        match found.get(&w[0]) {
            Some(had) if *had != w => return None,
            _ => _ = found.insert(w[0], w),
        }
    }
    let mut owner: BTreeMap<i64, i64> = BTreeMap::new();
    let mut claim = |x: i64, k: i64| owner.insert(k, x).is_some_and(|o| o != x);
    if found.iter().any(|(x, w)| w.iter().any(|k| claim(*x, *k))) {
        return None;
    }
    Some(
        found
            .into_values()
            .map(|w| (w[0], w.get(1).copied()))
            .collect(),
    )
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Returns `(bits, reg)` if table entry `at` is a loaded identical-lane finite float constant.
fn finite_float_table_entry(
    sk: &SkewBuild,
    at: usize,
    (x, y, int): (&Ref, &Ref, bool),
) -> Option<(u32, String)> {
    if int || x != y {
        return None;
    }
    let Ref::Bits(bits) = *x else {
        return None;
    };
    if f32::from_bits(bits).is_nan() {
        return None;
    }
    sk.table_reg.get(&at).map(|r| (bits, r.clone()))
}

// TRLC-LINKS: REQ-TC-900, REQ-TC-931
/// Description `t` with the instance region replaced by the record of `objs` and any `extra`
/// private record objects: region `REC` on `bus` after `lanes`, one object per entry,
/// `INST@k` named `REC.wk`. The object of a single word is a lane pair whose lane y word
/// nothing reads, so its one-lane store becomes a pair store (one instruction where a
/// one-lane store takes two; a single unit holds the same value in both lanes).
fn as_record(t: &str, (objs, extra): (&[(i64, Option<i64>)], &[String]), bus: &str) -> String {
    let decl = objs
        .iter()
        .map(|(x, _)| format!("obj REC.w{x}\n"))
        .chain(extra.iter().map(|name| format!("obj REC.{name}\n")));
    let region = format!("region REC record bus={bus}\n{}", decl.collect::<String>());
    let t = t.replacen("region INST stream step=0 bus=dm\n", "", 1);
    let single: BTreeSet<i64> = objs.iter().filter(|o| o.1.is_none()).map(|o| o.0).collect();
    let pair_store = |line: &str| {
        let rest = line.strip_prefix("store INST@")?;
        let at: i64 = rest.split(' ').next()?.parse().ok()?;
        let line = line.strip_suffix(" lane=x")?;
        single.contains(&at).then(|| line.to_string())
    };
    let mut out = String::new();
    for line in t.lines() {
        let line = pair_store(line).unwrap_or_else(|| line.to_string());
        out += &line.replace("INST@", "REC.w");
        out.push('\n');
        if line.starts_with("lanes ") {
            out += &region;
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-831
/// Whether the exact iteration may change table entry `t`: it holds a coefficient word or
/// an instance word.
fn rewritten(t: &(String, Ref, Ref, bool)) -> bool {
    let moves = |r: &Ref| matches!(r, Ref::Coef(_) | Ref::Word(_));
    moves(&t.1) || moves(&t.2)
}

// TRLC-LINKS: REQ-TC-831, REQ-TC-832, REQ-TC-985
/// The nodes of the paired units of `lanes` (operations and own words) with their lanes.
/// When `skew` is true, skew pairs `(a, b)` with `a` in `lanes.ahead` are oriented with
/// partner `b` in lane x and leader `a` in lane y.
fn mates(
    lanes: &Lanes,
    (dag, core_of): (&Dag, &BTreeMap<Key, usize>),
    skew: bool,
) -> BTreeMap<Id, (Id, Id)> {
    let own = |n: Id, u: usize| match dag.node(n) {
        Node::Prev(k) => core_of.get(k) == Some(&u),
        _ => lanes.units[u].ops.contains(&n),
    };
    let pairs = lanes.pairs.iter().filter_map(|(x, y)| Some((*x, (*y)?)));
    let nodes = pairs.flat_map(|(x, y)| {
        let flip = skew && lanes.ahead.contains(&x);
        let all = lanes.lane_nodes((x, y)).into_iter();
        all.filter(move |(_, a, b)| own(*a, x) && own(*b, y))
            .map(move |(_, a, b)| if flip { (b, a) } else { (a, b) })
    });
    nodes
        .flat_map(|(a, b)| [(a, (a, b)), (b, (a, b))])
        .collect()
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Address child of a stream `Load` node, if `n` is one.
fn stream_load_addr(dag: &Dag, n: Id) -> Option<Id> {
    dag.args_of(n, Opcode::Load).map(|k| k[0])
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// `(base, space)` when `addr` is `PtrAdd(Leaf(base), Leaf(ind))` with `base != ind`.
fn stream_info(dag: &Dag, ind: Value, addr: Id) -> Option<(Value, Space)> {
    let leaf = |n: Id| match dag.node(n) {
        Node::Leaf(v) => Some(*v),
        _ => None,
    };
    let kids = dag.args_of(addr, Opcode::PtrAdd)?;
    let (base, idx) = (leaf(kids[0])?, leaf(kids[1])?);
    if idx != ind || base == ind {
        return None;
    }
    match dag.ty(addr) {
        Type::Ptr(space) => Some((base, space)),
        _ => None,
    }
}

/// Shared read-only inputs for skew preparation helpers.
struct SkewPrepCtx<'a> {
    plan: &'a Plan,
    lanes: &'a Lanes,
    core_of: &'a BTreeMap<Key, usize>,
    ind: Value,
}

/// Validated skew sets derived from `SkewPrepCtx` and `skew_pairs`.
struct SkewSets {
    ahead_units: BTreeSet<usize>,
    ahead_ops: BTreeSet<Id>,
    partner_ops: BTreeSet<Id>,
    written_streams: BTreeSet<Value>,
    ahead_words: SkewWordMap,
    partner_words: SkewWordMap,
}

/// Accumulates one-to-one state word matches across skew pairs.
struct WordMatcher<'a> {
    ctx: &'a SkewPrepCtx<'a>,
    ahead: SkewWordMap,
    partner: SkewWordMap,
}

impl WordMatcher<'_> {
    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Matches every state word of skew pair `(a, b)` one-to-one.
    fn match_pair(&mut self, a: usize, b: usize) -> R<()> {
        let a_len = core_key_count(self.ctx.core_of, a);
        let b_len = core_key_count(self.ctx.core_of, b);
        let mut matched = 0usize;
        for (_, na, nb) in self.ctx.lanes.lane_nodes((a, b)) {
            if self.match_node((a, b), (na, nb))? {
                matched += 1;
            }
        }
        if matched == 0 || matched != a_len || matched != b_len {
            return Err("skew pair words did not match one-to-one".into());
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Records one matched `(Prev(ka), Prev(kb))` pair for units `(a, b)`, if applicable.
    fn match_node(&mut self, (a, b): (usize, usize), (na, nb): (Id, Id)) -> R<bool> {
        let dag = &self.ctx.plan.dag;
        let (Node::Prev(ka), Node::Prev(kb)) = (dag.node(na), dag.node(nb)) else {
            return Ok(false);
        };
        if self.ctx.core_of.get(ka) != Some(&a) || self.ctx.core_of.get(kb) != Some(&b) {
            return Ok(false);
        }
        let next_a = *self
            .ctx
            .plan
            .stores
            .get(ka)
            .ok_or("ahead word not stored")?;
        if !self.ctx.plan.stores.contains_key(kb) {
            return Err("partner word not stored".into());
        }
        self.ahead.insert(ka.clone(), (na, kb.clone(), nb, next_a));
        self.partner
            .insert(kb.clone(), (nb, ka.clone(), na, next_a));
        Ok(true)
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Number of instance keys owned by core unit `u`.
fn core_key_count(core_of: &BTreeMap<Key, usize>, u: usize) -> usize {
    core_of.values().filter(|&&c| c == u).count()
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Matches every state word of each skew pair `(a, b)` one-to-one with `Node::Prev` and
/// `plan.stores` entries, populating `(ahead_words, partner_words)`.
fn match_skew_words(
    ctx: &SkewPrepCtx<'_>,
    skew_pairs: &[(usize, usize)],
) -> R<(SkewWordMap, SkewWordMap)> {
    let mut matcher = WordMatcher {
        ctx,
        ahead: BTreeMap::new(),
        partner: BTreeMap::new(),
    };
    for &(a, b) in skew_pairs {
        matcher.match_pair(a, b)?;
    }
    Ok((matcher.ahead, matcher.partner))
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Whether any test, output, deadline, budget or carried root lies in `ahead_ops` or
/// (for deadlines) `partner_ops`.
fn has_forbidden_skew_root(plan: &Plan, sets: &SkewSets) -> bool {
    let forbidden_ahead = plan
        .test_vals
        .iter()
        .copied()
        .chain(plan.outs.iter().flat_map(|(a, v)| [*a, *v]))
        .chain(plan.deadline.iter().flat_map(|(n, w)| [*n, *w]))
        .chain(plan.budget)
        .chain(plan.carried.iter().copied())
        .any(|n| sets.ahead_ops.contains(&n));
    forbidden_ahead
        || plan
            .deadline
            .iter()
            .any(|(n, _)| sets.partner_ops.contains(n))
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Verifies that a stream `Load` inside the ahead cone reads a non-written stream.
fn check_ahead_stream_load(ctx: &SkewPrepCtx<'_>, sets: &SkewSets, addr: Id) -> R<()> {
    let Some((base, _)) = stream_info(&ctx.plan.dag, ctx.ind, addr) else {
        return Err("ahead unit reads a non-stream load".into());
    };
    if sets.written_streams.contains(&base) {
        return Err("ahead unit reads a written stream".into());
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Verifies one node `n` in the ahead cone reads no coefficient word, non-ahead hot word,
/// or written/non-stream load.
fn check_ahead_cone_node(ctx: &SkewPrepCtx<'_>, sets: &SkewSets, n: Id) -> R<()> {
    match ctx.plan.dag.node(n) {
        Node::Word(_) => Err("ahead unit reads a coefficient word".into()),
        Node::Prev(k) if ctx.plan.is_hot_stored(k) && !sets.ahead_words.contains_key(k) => {
            Err("ahead unit reads a non-ahead hot-stored word".into())
        }
        Node::Op(i, kids) if i.op == Opcode::Load => check_ahead_stream_load(ctx, sets, kids[0]),
        _ => Ok(()),
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Verifies no ahead operation reads the induction value directly.
fn check_no_direct_ind(ctx: &SkewPrepCtx<'_>, ahead_ops: &BTreeSet<Id>) -> R<()> {
    let dag = &ctx.plan.dag;
    for &op in ahead_ops {
        if dag
            .kids(op)
            .iter()
            .any(|k| *dag.node(*k) == Node::Leaf(ctx.ind))
        {
            return Err("ahead op reads induction directly".into());
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Checks that `ahead_ops` are pure over ahead state, fixed values and read-only streams,
/// and never carry tests, outputs, deadlines, budgets or carried values.
fn check_ahead_ops(ctx: &SkewPrepCtx<'_>, sets: &SkewSets) -> R<()> {
    if has_forbidden_skew_root(ctx.plan, sets) {
        return Err("skew unit carries a test, output, deadline or carried value".into());
    }
    let roots: Vec<Id> = sets.ahead_ops.iter().copied().collect();
    for n in ctx.plan.dag.cone(&roots) {
        check_ahead_cone_node(ctx, sets, n)?;
    }
    check_no_direct_ind(ctx, &sets.ahead_ops)
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Adds crossing operands of `ops` (children lying in `ahead_ops`) to `out`.
fn add_op_crossings(dag: &Dag, ahead_ops: &BTreeSet<Id>, (ops, out): (&[Id], &mut BTreeSet<Id>)) {
    for &op in ops {
        out.extend(
            dag.kids(op)
                .iter()
                .copied()
                .filter(|k| ahead_ops.contains(k)),
        );
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Collects crossing nodes read by any non-ahead unit in `ctx.lanes`.
fn collect_unit_crossings(ctx: &SkewPrepCtx<'_>, sets: &SkewSets, out: &mut BTreeSet<Id>) {
    for (u, unit) in ctx.lanes.units.iter().enumerate() {
        if !sets.ahead_units.contains(&u) {
            add_op_crossings(&ctx.plan.dag, &sets.ahead_ops, (&unit.ops, out));
        }
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Collects crossing nodes stored directly into non-ahead instance words.
fn collect_store_crossings(plan: &Plan, sets: &SkewSets, out: &mut BTreeSet<Id>) {
    for (k, &next) in &plan.stores {
        if !sets.ahead_words.contains_key(k) && sets.ahead_ops.contains(&next) {
            out.insert(next);
        }
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Collects crossing nodes consumed directly by outputs, tests, or deadlines.
fn collect_root_crossings(plan: &Plan, sets: &SkewSets, out: &mut BTreeSet<Id>) {
    let c_roots = plan
        .outs
        .iter()
        .map(|(_, v)| *v)
        .chain(plan.test_vals.iter().copied())
        .chain(plan.deadline.iter().map(|(n, _)| *n));
    out.extend(c_roots.filter(|r| sets.ahead_ops.contains(r)));
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Crossing nodes of `ahead_ops` read by any non-ahead unit, store, output, test or deadline.
fn crossing_nodes(ctx: &SkewPrepCtx<'_>, sets: &SkewSets) -> BTreeSet<Id> {
    let mut crossing = BTreeSet::new();
    collect_unit_crossings(ctx, sets, &mut crossing);
    collect_store_crossings(ctx.plan, sets, &mut crossing);
    collect_root_crossings(ctx.plan, sets, &mut crossing);
    crossing
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Computes and validates the ahead/partner unit, op, stream, and state-word sets.
fn collect_skew_sets(ctx: &SkewPrepCtx<'_>, skew_pairs: &[(usize, usize)]) -> R<SkewSets> {
    let ahead_units = ctx.lanes.ahead_closure(ctx.plan, ctx.core_of);
    let ahead_ops: BTreeSet<Id> = ahead_units
        .iter()
        .flat_map(|&u| ctx.lanes.units[u].ops.iter().copied())
        .collect();
    let partner_ops: BTreeSet<Id> = skew_pairs
        .iter()
        .flat_map(|&(_, p)| ctx.lanes.units[p].ops.iter().copied())
        .collect();
    let written_streams: BTreeSet<Value> = ctx
        .plan
        .outs
        .iter()
        .filter_map(|(addr, _)| stream_info(&ctx.plan.dag, ctx.ind, *addr).map(|(base, _)| base))
        .collect();
    let (ahead_words, partner_words) = match_skew_words(ctx, skew_pairs)?;
    let sets = SkewSets {
        ahead_units,
        ahead_ops,
        partner_ops,
        written_streams,
        ahead_words,
        partner_words,
    };
    check_ahead_ops(ctx, &sets)?;
    Ok(sets)
}

/// Allocator for private skew record objects (`REC.mN` and `REC.fN`).
#[derive(Default)]
struct SkewObjAlloc {
    crossing_obj: BTreeMap<Id, String>,
    mix_obj: BTreeMap<(Id, Id), String>,
    objs: Vec<SkewObj>,
    mix_n: usize,
}

impl SkewObjAlloc {
    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Allocates pre-merged `REC.mN` objects for `(crossing, read-only stream)` skew operands.
    fn alloc_pre_merged(
        &mut self,
        b: &mut Build<'_>,
        info: (&SkewPrepCtx<'_>, &SkewSets, &BTreeSet<Id>),
        skew_pairs: &[(usize, usize)],
    ) -> R<()> {
        for &pair in skew_pairs {
            self.alloc_pair_mix(b, info, pair)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Scans paired operations of skew pair `(a, p)` for pre-mergeable mixed operands.
    fn alloc_pair_mix(
        &mut self,
        b: &mut Build<'_>,
        info: (&SkewPrepCtx<'_>, &SkewSets, &BTreeSet<Id>),
        (a, p): (usize, usize),
    ) -> R<()> {
        let (ctx, sets, _) = info;
        for (_, na, nb) in ctx.lanes.lane_nodes((a, p)) {
            if sets.ahead_ops.contains(&na) && sets.partner_ops.contains(&nb) {
                self.alloc_op_mix(b, info, (na, nb))?;
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Scans zipped operand pairs of paired operations `(na, nb)`.
    fn alloc_op_mix(
        &mut self,
        b: &mut Build<'_>,
        info: (&SkewPrepCtx<'_>, &SkewSets, &BTreeSet<Id>),
        (na, nb): (Id, Id),
    ) -> R<()> {
        let dag = &info.0.plan.dag;
        for (&kx, &ky) in dag.kids(nb).iter().zip(dag.kids(na)) {
            self.try_alloc_mix_kid(b, info, (kx, ky))?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Allocates one `REC.mN` object when `(kx, ky)` pairs a crossing node with a read-only stream.
    fn try_alloc_mix_kid(
        &mut self,
        b: &mut Build<'_>,
        (ctx, sets, crossing): (&SkewPrepCtx<'_>, &SkewSets, &BTreeSet<Id>),
        (kx, ky): (Id, Id),
    ) -> R<()> {
        if kx == ky || !crossing.contains(&kx) || self.crossing_obj.contains_key(&kx) {
            return Ok(());
        }
        let dag = &ctx.plan.dag;
        let Some(addr) = stream_load_addr(dag, ky) else {
            return Ok(());
        };
        let ro_stream = stream_info(dag, ctx.ind, addr)
            .is_some_and(|(base, _)| !sets.written_streams.contains(&base));
        if !ro_stream {
            return Ok(());
        }
        let s = b.stream(addr, false)?;
        let obj = format!("m{}", self.mix_n);
        self.mix_n += 1;
        self.crossing_obj.insert(kx, obj.clone());
        self.mix_obj.insert((kx, ky), obj.clone());
        self.objs.push(SkewObj {
            obj,
            x_node: kx,
            y_stream: Some((s, dag.ty(ky))),
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Allocates `REC.fN` objects for crossing nodes not already placed in a `REC.mN` object.
    fn alloc_remaining_frames(&mut self, crossing: &BTreeSet<Id>) {
        let mut frame_n = 0usize;
        for &n in crossing {
            if let std::collections::btree_map::Entry::Vacant(e) = self.crossing_obj.entry(n) {
                let obj = format!("f{frame_n}");
                frame_n += 1;
                e.insert(obj.clone());
                self.objs.push(SkewObj {
                    obj,
                    x_node: n,
                    y_stream: None,
                });
            }
        }
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Finalizes allocated private objects and validated sets into a [`SkewBuild`].
    fn into_skew_build(self, sets: SkewSets) -> SkewBuild {
        let tail = if self.objs.iter().any(|o| o.y_stream.is_some()) {
            2
        } else {
            1
        };
        SkewBuild {
            partner_ops: sets.partner_ops,
            ahead_words: sets.ahead_words,
            partner_words: sets.partner_words,
            crossing_obj: self.crossing_obj,
            mix_obj: self.mix_obj,
            objs: self.objs,
            stream_in_mix: BTreeMap::new(),
            stream_pair_reg: BTreeMap::new(),
            ahead_reg: BTreeMap::new(),
            kept_home_reads: BTreeSet::new(),
            table_reg: BTreeMap::new(),
            sel_masks: None,
            in_skew_pair: false,
            tail,
        }
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Allocates `REC.mN` (when `pre_merge` is set, for `(crossing, read-only stream)` mixed
/// operands of skew pairs) and `REC.fN` (for remaining crossing nodes) on `b`, returning
/// `SkewBuild`.
fn prepare_skew(
    b: &mut Build<'_>,
    (lanes, core_of): (&Lanes, &BTreeMap<Key, usize>),
    pre_merge: bool,
) -> R<SkewBuild> {
    let skew_pairs: Vec<(usize, usize)> = lanes
        .pairs
        .iter()
        .filter_map(|&(a, y)| lanes.ahead.contains(&a).then_some((a, y?)))
        .collect();
    if skew_pairs.is_empty() {
        return Err("no skew pairs".into());
    }
    let ctx = SkewPrepCtx {
        plan: b.plan,
        lanes,
        core_of,
        ind: b.ind,
    };
    let sets = collect_skew_sets(&ctx, &skew_pairs)?;
    let crossing = crossing_nodes(&ctx, &sets);
    let mut alloc = SkewObjAlloc::default();
    if pre_merge {
        alloc.alloc_pre_merged(b, (&ctx, &sets, &crossing), &skew_pairs)?;
    }
    alloc.alloc_remaining_frames(&crossing);
    Ok(alloc.into_skew_build(sets))
}

impl<'a> Build<'a> {
    // TRLC-LINKS: REQ-TC-831, REQ-TC-832, REQ-TC-985
    /// Initializes an empty description builder for `(plan, opt, ind)` and `lanes`.
    fn new(
        (plan, opt, ind): (&'a Plan, &'a Options, Value),
        (lanes, core_of): (&Lanes, &BTreeMap<Key, usize>),
        skew: bool,
    ) -> Self {
        Self {
            plan,
            dag: &plan.dag,
            opt,
            mate: mates(lanes, (&plan.dag, core_of), skew),
            ind,
            reg: BTreeMap::new(),
            tables: Vec::new(),
            streams: Vec::new(),
            stmts: Vec::new(),
            loads: 0,
            ops: 0,
            kept: Vec::new(),
            old: BTreeMap::new(),
            objs: Vec::new(),
            budget_obj: None,
            skew: None,
        }
    }
}

// TRLC-LINKS: REQ-TC-831, REQ-TC-832, REQ-TC-936, REQ-TC-939, REQ-TC-985
/// Runs [`Build`] for `lanes` (with optional skew state) and returns the finished
/// [`KernelDesc`].
fn build_desc(
    (plan, opt, ind): (&Plan, &Options, Value),
    (lanes, core_of, fold): (&Lanes, &BTreeMap<Key, usize>, &Fold),
    mode: u8,
) -> R<KernelDesc> {
    let mut b = Build::new((plan, opt, ind), (lanes, core_of), mode != 0);
    if mode != 0 {
        b.skew = Some(prepare_skew(&mut b, (lanes, core_of), mode == 2)?);
    }
    // Every value first, then the stores: a load never follows a store. An exit guard
    // stands before the stores, a call guard after them.
    b.stores()?;
    b.outs()?;
    let priv_regs = b.skew_ahead_values()?;
    let is_store = |s: &String| s.starts_with("store ");
    let (stores, values) = std::mem::take(&mut b.stmts).into_iter().partition(is_store);
    b.stmts = values;
    if plan.hoisted {
        // The tests' loads first: a word the routine needs that a test loads is kept
        // from that load, not loaded again.
        b.fold(fold)?;
        b.keep()?;
    } else {
        b.keep()?;
        b.fold(fold)?;
    }
    b.lazy_tables()?;
    let call = b.call();
    if opt.old.is_some() {
        b.stmts.extend::<Vec<String>>(stores);
        b.stmts.push(call);
    } else {
        b.stmts.push(call);
        b.stmts.extend::<Vec<String>>(stores);
        b.skew_post_stores(&priv_regs);
    }
    b.finish()
}

// TRLC-LINKS: REQ-TC-831
/// The loop's induction value: the one value the back edge carries, stepping by one.
/// `params` are the header's parameters.
fn induction(plan: &Plan, params: &[Value]) -> R<Value> {
    let dag = &plan.dag;
    let ([p], [c]) = (params, plan.carried.as_slice()) else {
        return Err("the loop carries more than its induction value".into());
    };
    let step = dag.args_of(*c, Opcode::Add).filter(|a| {
        let one = dag.const_of(a[1]) == Some(1);
        one && *dag.node(a[0]) == Node::Leaf(*p)
    });
    step.map(|_| *p)
        .ok_or_else(|| "the carried value is no induction".into())
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Returns the active skew mode (`1` or `2`) when skew is enabled and permitted for `plan`/`opt`.
fn allowed_skew_mode(plan: &Plan, opt: &Options) -> Option<u8> {
    let mode = skew_mode();
    if mode == 0 || opt.old.is_some() || !opt.record {
        return None;
    }
    if plan.has_lazy() && !skew_lazy_on() {
        return None;
    }
    Some(mode)
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Attempts a skewed description when skew is allowed and a skew pair exists.
fn try_describe_skew(
    (plan, opt, ind): (&Plan, &Options, Value),
    (settled, core_of, fold): (&Lanes, &BTreeMap<Key, usize>, &Fold),
) -> Option<KernelDesc> {
    let mode = allowed_skew_mode(plan, opt)?;
    let skewed = settled.clone().skewed((&plan.dag, core_of));
    if skewed.ahead.is_empty() {
        return None;
    }
    build_desc((plan, opt, ind), (&skewed, core_of, fold), mode).ok()
}

// TRLC-LINKS: REQ-TC-831, REQ-TC-832, REQ-TC-936, REQ-TC-939, REQ-TC-985
/// The kernel description of the hot path of `plan` (its loop header has parameters
/// `params`), or why there is none.
pub(crate) fn describe(plan: &Plan, params: &[Value], opt: &Options) -> R<KernelDesc> {
    if !plan.rows.is_empty() {
        return Err("guard rows without a difference test".into());
    }
    let ind = induction(plan, params)?;
    let (lanes, core_of) = super::lanes::lanes(plan);
    let settled = lanes.settled((&plan.dag, &core_of));
    let fold = super::fold::proved(plan, &settled).ok_or("no proved fold")?;
    if let Some(desc) = try_describe_skew((plan, opt, ind), (&settled, &core_of, &fold)) {
        return Ok(desc);
    }
    build_desc((plan, opt, ind), (&settled, &core_of, &fold), 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn obj(at: i64, words: &[i64]) -> (String, Vec<Place>) {
        (
            format!("INST@{at}"),
            words.iter().map(|w| Place::Word(*w)).collect(),
        )
    }

    // TRLC-LINKS: REQ-TC-900
    /// One record object per instance object; a word in two objects gives no record.
    #[test]
    fn record_objects_hold_each_word_once() {
        let objs = [obj(4, &[4, 5]), obj(9, &[9]), obj(4, &[4, 5]), obj(9, &[9])];
        assert_eq!(record_of(&objs), Some(vec![(4, Some(5)), (9, None)]));
        assert_eq!(record_of(&[obj(4, &[4, 5]), obj(5, &[5])]), None);
        assert_eq!(record_of(&[obj(4, &[4, 5]), obj(4, &[4])]), None);
    }

    // TRLC-LINKS: REQ-TC-900, REQ-TC-931
    /// The record form of a description: region `REC` with its objects after `lanes`, the
    /// instance's objects renamed, no instance region, a single word stored as a pair.
    #[test]
    fn the_record_form_replaces_the_instance_region() {
        let t =
            "kernel k\nlanes 2\nregion INST stream step=0 bus=dm\nregion S0 stream step=1 bus=dm\n\
                 a = load INST@4\nstore INST@9 a lane=x\n";
        let want = "kernel k\nlanes 2\nregion REC record bus=dm\nobj REC.w4\nobj REC.w9\n\
                    region S0 stream step=1 bus=dm\na = load REC.w4\nstore REC.w9 a\n";
        assert_eq!(as_record(t, (&[(4, Some(5)), (9, None)], &[]), "dm"), want);
        let any = want.replace("record bus=dm", "record bus=any");
        assert_eq!(as_record(t, (&[(4, Some(5)), (9, None)], &[]), "any"), any);
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Thread-local overrides toggle skew modes (0/1/2) and lazy gate cleanly and restore.
    #[test]
    fn with_skew_overrides_and_restores() {
        let before = skew_mode();
        let before_lazy = skew_lazy_on();
        KernelDesc::with_skew(true, || {
            assert_eq!(skew_mode(), 1);
            KernelDesc::with_skew_mode(2, || assert_eq!(skew_mode(), 2));
            KernelDesc::with_skew(false, || assert_eq!(skew_mode(), 0));
            assert_eq!(skew_mode(), 1);
        });
        KernelDesc::with_skew_lazy(true, || {
            assert!(skew_lazy_on());
            KernelDesc::with_skew_lazy(false, || assert!(!skew_lazy_on()));
            assert!(skew_lazy_on());
        });
        assert_eq!(skew_mode(), before);
        assert_eq!(skew_lazy_on(), before_lazy);
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-900, REQ-TC-985
    /// Extra skew record objects are declared in `REC` and `swap` / `lane=y` stores stay
    /// untouched when rewriting `INST@` to `REC.w`.
    #[test]
    fn as_record_declares_extra_skew_objects_and_keeps_swap() {
        let t = "kernel k\nlanes 2\nregion INST stream step=0 bus=dm\n\
                 region S0 stream step=1 bus=dm\n\
                 a = load INST@198\nstore INST@11 a swap\nstore INST@198 a\n\
                 store REC.m0 a swap\nstore REC.m0 a lane=y\n";
        let got = as_record(t, (&[(11, None), (198, None)], &["m0".into()]), "dm");
        assert!(
            got.contains("obj REC.w11\nobj REC.w198\nobj REC.m0\n"),
            "{got}"
        );
        assert!(got.contains("store REC.w11 a swap\n"), "{got}");
        assert!(got.contains("store REC.w198 a\n"), "{got}");
        assert!(
            got.contains("store REC.m0 a swap\nstore REC.m0 a lane=y\n"),
            "{got}"
        );
    }

    // TRLC-LINKS: REQ-TC-1041
    /// The constant the same in both lanes and read by four statements is pinned with its
    /// exact value; one read by three, one that differs by lane and an integer stay loads.
    #[test]
    fn constants_read_often_are_pinned() {
        let two = Ref::Bits(2.0f32.to_bits());
        let tables = vec![
            ("t0".to_string(), two.clone(), two.clone(), false),
            (
                "t1".to_string(),
                Ref::Bits(0x3fb6_db6e),
                Ref::Bits(0x3fb6_db6e),
                false,
            ),
            (
                "t2".to_string(),
                two.clone(),
                Ref::Bits(1.0f32.to_bits()),
                false,
            ),
            ("t3".to_string(), Ref::Int(7), Ref::Int(7), true),
        ];
        let mut stmts: Vec<String> = [
            "a = load TAB.t0",
            "b = load TAB.t1",
            "c = load TAB.t2",
            "d = load TAB.t3",
            "x = fmul a b",
            "y = fmul a x",
            "z = fmul y a",
            "w = fadd a b",
            "v = fmul b c",
            "u = fmul c c",
            "q = fmul c u",
            "r = fmul c q",
        ]
        .map(String::from)
        .to_vec();
        pin_constants(&mut stmts, &tables);
        assert_eq!(stmts[0], "pin a r7 2.0");
        assert!(!stmts.iter().any(|s| s == "a = load TAB.t0"));
        for kept in ["b = load TAB.t1", "c = load TAB.t2", "d = load TAB.t3"] {
            assert!(stmts.iter().any(|s| s == kept), "{kept}: {stmts:?}");
        }
        assert_eq!(stmts.iter().filter(|s| s.starts_with("pin")).count(), 1);
    }

    /// A description of `ksd` with table entries `table` (nothing else set).
    fn desc_with(ksd: &str, table: Vec<(String, Ref, Ref)>) -> KernelDesc {
        KernelDesc {
            ksd: ksd.to_string(),
            pointers: Vec::new(),
            table,
            ops: 0,
            after: false,
            kept: Vec::new(),
            old: BTreeMap::new(),
            record: Vec::new(),
            has_elapsed: false,
            skew: None,
        }
    }

    // TRLC-LINKS: REQ-TC-1130
    /// The unpinned description loads each pinned constant from the first table entry with
    /// its bits in both lanes, where the pin stood; one without a pin has none.
    #[test]
    fn pins_load_their_entry_again() {
        let two = Ref::Bits(2.0f32.to_bits());
        let table = vec![
            ("t0".to_string(), Ref::Bits(0), two.clone()),
            ("t1".to_string(), two.clone(), two.clone()),
            ("t2".to_string(), two.clone(), two),
        ];
        let pinned = "kernel k\nlanes 2\npin a r7 2.0\nb = load TAB.t0\nx = fmul a b\n";
        let d = desc_with(pinned, table.clone());
        let want = "kernel k\nlanes 2\na = load TAB.t1\nb = load TAB.t0\nx = fmul a b\n";
        assert_eq!(d.unpinned().as_deref(), Some(want));
        let plain = desc_with(want, table);
        assert_eq!(plain.unpinned(), None);
    }

    // TRLC-LINKS: REQ-TC-1130
    /// Mutation: a pin whose constant no entry holds in both lanes (one lane changed, or
    /// the bits of another float) gives no unpinned description rather than a load of a
    /// different value.
    #[test]
    fn a_pin_without_its_entry_stays() {
        let two = Ref::Bits(2.0f32.to_bits());
        let next = Ref::Bits(2.0f32.to_bits() + 1);
        let pinned = "kernel k\nlanes 2\npin a r7 2.0\nx = fmul a a\n";
        for table in [
            vec![("t0".to_string(), two.clone(), next.clone())],
            vec![("t0".to_string(), next.clone(), next)],
            vec![("t0".to_string(), Ref::Int(2), Ref::Int(2))],
        ] {
            assert_eq!(desc_with(pinned, table).unpinned(), None);
        }
        let ok = vec![("t0".to_string(), two.clone(), two)];
        assert!(desc_with(pinned, ok).unpinned().is_some());
    }
}

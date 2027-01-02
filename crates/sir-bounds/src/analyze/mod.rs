// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! The interprocedural value-range analysis and the per-access bounds check.
//!
//! Abstract interpretation over `sir` (SSA with block parameters):
//!
//! * per function and call context (the abstract arguments; at most [`MAX_CTX`] per
//!   function, further calls are merged into the last one with widening), a worklist over
//!   the blocks in reverse post-order; block parameters are joined from the incoming edges
//!   and widened at loop headers (exact small sets first, then interval widening to the
//!   constants of the function as thresholds);
//! * branch conditions refine the compared values on each edge (also through `conv`,
//!   `add`/`sub` of a constant), including symbolic bounds (`i < n`);
//! * calls analyse the callee in the context of the arguments (top-down, so constant
//!   arguments such as the block length flow into the callees); a function's result is the
//!   join over its returns; the heap ([`crate::mem`]) is global and flow-insensitive, and the
//!   whole program is iterated until neither the heap nor any result changes; a final pass
//!   records the verdict of every access in every context.
//!
//! Every load and store, every call of an assembly function with a contract, and every
//! access of a contract is checked: the pointer must point into known regions only, with an
//! offset range inside each region (or, for unknown-size regions reached through unknown
//! arguments, the needed size is stated as an assumption).
//!
//! The parts: `setup` (regions, entries, block classes), `fixpoint` (contexts and the
//! per-function worklist), `memfacts` (facts about memory words along a path, write sets),
//! `refine` (branch conditions), `eval` and `calls` (transfer functions), `stride` (places in the records of a table), `check` (the
//! verdicts), `intops` (integer arithmetic), `graph` (control-flow helpers).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use sir::{Imm, Inst, Module, Space, Type, Value};

use crate::config::Config;
use crate::dom::*;
use crate::mem::{Regions, ABS_DM, ABS_PM};

mod calls;
mod check;
mod eval;
mod exact;
mod fixpoint;
mod graph;
mod intops;
mod memfacts;
mod refine;
mod setup;
mod stopped;
mod stride;

/// Contexts per function before calls are merged, unless the configuration gives a number.
pub const MAX_CTX: usize = 12;
/// So many facts of a path count as one step more: each instruction goes over all of them.
const FACTS_PER_STEP: u64 = 16;
/// Steps before the check gives up, unless the configuration gives a number. It is a
/// count and not a time, so that the verdict is the same on every machine. Three times what the dearest
/// sound of the library takes.
pub const MAX_STEPS: u64 = 4_500_000;
/// Block visits in one function analysis before its loops are forced to the type limits.
const MAX_VISITS: u32 = 400;
/// Visits of a loop after which its bounds move to the constants the function compares with and
/// the powers of two, not to every constant: a large function has hundreds of them in a row.
const DENSE_VISITS: u32 = 100;

/// The verdict of one access.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Verdict {
    Proven,
    /// In bounds if the stated assumptions hold.
    Needs(BTreeSet<String>),
    /// May be out of bounds: why, and the call path of the context that shows it.
    Oob(String, String),
}

impl Verdict {
    // TRLC-LINKS: REQ-TC-120
    fn rank(&self) -> u8 {
        match self {
            Verdict::Proven => 0,
            Verdict::Needs(_) => 1,
            Verdict::Oob(..) => 2,
        }
    }
    // TRLC-LINKS: REQ-TC-120
    pub fn combine(self, o: Verdict) -> Verdict {
        match (self, o) {
            (Verdict::Needs(mut a), Verdict::Needs(b)) => {
                a.extend(b);
                Verdict::Needs(a)
            }
            (a, b) => {
                if b.rank() > a.rank() {
                    b
                } else {
                    a
                }
            }
        }
    }
}

/// What an access site is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum AccessKind {
    Load,
    Store,
    /// A call of an assembly function whose contract reads or writes memory.
    AsmCall,
    /// A call of a function without a definition or contract (or inline assembly).
    Unmodelled,
    /// A DMA transfer (buffer base and extent from its index, count and modifier).
    Dma,
    /// An access that may leave an array inside an object (a member, a row of a table) but not the
    /// object. What it may overwrite there is not trusted afterwards, as after any store.
    Array,
    /// An ordered compare of a value computed by an addition, multiplication or shift that
    /// may wrap (a length check that overflow can defeat).
    WrapCompare,
}

#[derive(Clone, Debug)]
pub struct Access {
    pub func: String,
    pub loc: String,
    pub kind: AccessKind,
    pub words: u32,
    pub verdict: Verdict,
    /// Pointer value (for the report).
    pub detail: String,
    pub contexts: u32,
}

#[derive(Debug)]
struct Ctx {
    args: Vec<AbsVal>,
    ret: AbsVal,
    done: u32,
    parent: Option<(usize, usize)>,
    entry: String,
    /// Call sites (caller, block, instruction, caller context) that use this context: a site
    /// whose arguments grow updates its context instead of creating new ones.
    sites: Vec<(usize, usize, usize, usize)>,
    /// How often each argument grew: an argument is widened once it alone has grown more
    /// than the limit (a context reached with alternating values of one argument does not
    /// widen the others).
    updates: Vec<u32>,
    /// Postconditions: for each group of return values, the facts about words reached
    /// through the parameters (or globals) that hold at those returns.
    posts: Vec<(Int, Vec<(PostKey, AbsVal)>)>,
}

/// A postcondition group in the caller's words: return values, facts by memory-word key.
type CondGroup = (Int, Vec<(Value, AbsVal)>);

/// A word a postcondition talks about: parameter k plus an offset, or a global's word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PostKey {
    Param(usize, i128),
    Glob(RegionId, i128),
}

#[derive(Debug)]
pub struct Analyzer<'m> {
    pub m: &'m Module,
    pub cfg: &'m Config,
    pub syms: Syms,
    pub regions: Regions,
    fidx: HashMap<String, usize>,
    ctxs: Vec<Vec<Ctx>>,
    pass: u32,
    stack: Vec<(usize, usize)>,
    record: bool,
    ret_changed: bool,
    pub results: BTreeMap<(usize, usize, usize, usize), Access>,
    /// Block-class methods (analysed as entries; indirect calls to them are the contract
    /// boundary).
    pub class_methods: HashSet<String>,
    pub entries: Vec<(usize, Vec<AbsVal>, String)>,
    pub notes: BTreeSet<String>,
    defs: Vec<Vec<Option<(usize, usize)>>>,
    thresholds: Vec<Vec<i128>>,
    pub passes: u32,
    /// Steps so far: one for each instruction evaluated, and more for the facts it goes over.
    pub steps: u64,
    pub converged: bool,
    /// Where the steps went, for a check that does not finish.
    course: stopped::Course,
    /// Functions whose address is taken (targets of unresolved indirect calls).
    addr_taken: Vec<usize>,
    trace: bool,
    debug: bool,
    pub dump: Option<String>,
    dma_addrs: HashSet<u64>,
    /// Per function: symbols for 32-bit integer values defined outside every loop (they keep
    /// one value per activation, so `x <= y + c` facts about them stay true).
    lsyms: Vec<HashMap<u32, Sym>>,
    /// Memory words with facts along a path (refinement keys from MEMKEY up).
    memkeys: std::cell::RefCell<(HashMap<MemKey, u32>, Vec<MemKey>)>,
    /// Per function: the regions and offset ranges it (or a callee) may write; `None` when
    /// it may write anything (an unknown pointer, an unmodelled call).
    writes: Vec<Option<HashMap<RegionId, Ivs>>>,
    /// Per function: heap widening thresholds (its compare constants, 2^k - 1).
    cmp_th: Vec<std::rc::Rc<Vec<i128>>>,
    /// Values (function, value) computed by an add/mul/shl that may wrap (recording pass).
    wraps: HashSet<(usize, u32)>,
    /// The context the last `call` used (for its postconditions).
    last_ctx: Option<(usize, usize)>,
    /// Per (function, call result): the callee's postcondition groups translated to the
    /// caller's memory-word keys, applied when a branch tests the result.
    conds: std::cell::RefCell<HashMap<(usize, u32), Vec<CondGroup>>>,
    /// The call site of the next `call` (set by the caller).
    /// What may only be read.
    fixed: HashSet<RegionId>,
    cur_site: Option<(usize, usize, usize, usize)>,
    /// Symbols that are local (stripped at calls, returns and stores).
    local: HashSet<Sym>,
    pub dma_stores: HashMap<u64, AbsVal>,
    /// Per function and value: the blocks that use it.
    users: std::rc::Rc<Vec<Vec<Vec<usize>>>>,
    rels: std::rc::Rc<Vec<crate::linrel::Rel>>,
    orders: std::rc::Rc<Vec<crate::order::Order>>,
}

/// The path facts at a program point: refined values and memory-word facts by key.
type St = BTreeMap<Value, AbsVal>;

/// An instruction in one analysis context: function, context, block, instruction.
#[derive(Clone, Copy, Debug)]
struct At {
    fi: usize,
    ci: usize,
    b: usize,
    ii: usize,
}

/// The values at a program point: the function's values and the facts along the path.
#[derive(Clone, Copy)]
struct Vals<'a> {
    env: &'a [AbsVal],
    st: &'a St,
}

impl Vals<'_> {
    // TRLC-LINKS: REQ-TC-120
    fn get(&self, v: Value) -> AbsVal {
        lookv(self.env, self.st, v)
    }
}

// TRLC-LINKS: REQ-TC-120
/// The signedness-aware type of an integer value (for compares, `i1`).
fn is_intlike(t: Type) -> bool {
    let small = t.is_int() && !t.is_64();
    small || matches!(t, Type::I64 | Type::U64)
}

/// Disjoint written ranges of one object (at most MAX_IVS; the closest merge beyond).
type Ivs = Vec<(i128, i128)>;
const MAX_IVS: usize = 16;

// TRLC-LINKS: REQ-TC-120
/// Adds [lo, hi] to a range list; true if the list grew.
fn add_iv(v: &mut Ivs, lo: i128, hi: i128) -> bool {
    if v.iter().any(|(a, b)| *a <= lo && hi <= *b) {
        return false;
    }
    let (mut nlo, mut nhi) = (lo, hi);
    v.retain(|(a, b)| {
        let touches = *a <= nhi + 1 && nlo <= *b + 1;
        if touches {
            nlo = nlo.min(*a);
            nhi = nhi.max(*b);
        }
        !touches
    });
    v.push((nlo, nhi));
    if v.len() > MAX_IVS {
        v.sort_unstable();
        let k = (0..v.len() - 1)
            .min_by_key(|&k| v[k + 1].0 - v[k].1)
            .unwrap();
        let b = v.remove(k + 1);
        v[k].1 = v[k].1.max(b.1);
    }
    true
}

// TRLC-LINKS: REQ-TC-120
/// Adds every range of `ivs` to `e`; true if it grew.
fn add_ivs(e: &mut Ivs, ivs: &[(i128, i128)]) -> bool {
    let mut grew = false;
    for &(lo, hi) in ivs {
        grew |= add_iv(e, lo, hi);
    }
    grew
}

// TRLC-LINKS: REQ-TC-120
/// The facts that hold on either of two paths: keys in both, values joined.
fn meet_facts(
    a: &[(PostKey, AbsVal)],
    b: &[(PostKey, AbsVal)],
    syms: &Syms,
) -> Vec<(PostKey, AbsVal)> {
    a.iter()
        .filter_map(|(k, v)| {
            b.iter()
                .find(|(k2, _)| k2 == k)
                .map(|(_, w)| (*k, v.join(w, syms)))
        })
        .collect()
}

/// Refinement keys at and above this name memory words (see `Analyzer::mem_key`).
const MEMKEY: u32 = 0x8000_0000;
/// Refinement keys from this up to MEMKEY hold the range a branch established for an entry
/// symbol (a value equal to the symbol was tested).
const SYMKEY: u32 = 0x4000_0000;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum MemKey {
    Glob(RegionId, i128),
    Base(Value, i128),
    /// The word an SSA pointer value names (one value, one word, while it lives).
    Val(Value),
    /// `object + off + k * var`: the object a global's region (any `addr` of it) or a base
    /// value; the same word however often the address is recomputed.
    Lin(Option<RegionId>, Value, i128, Value, i128),
}

// TRLC-LINKS: REQ-TC-120
fn lookv(env: &[AbsVal], st: &St, v: Value) -> AbsVal {
    st.get(&v)
        .cloned()
        .unwrap_or_else(|| env[v.0 as usize].clone())
}

// TRLC-LINKS: REQ-TC-120
/// `k * i` over an integer range (exact on small sets).
fn scale(i: &Int, k: i128) -> Int {
    match i.map_set(|z| z * k) {
        Some(r) => r,
        None => i.times(k),
    }
}

// TRLC-LINKS: REQ-TC-120
/// The pointer an absolute address names (null for 0).
fn abs_ptr(s: Space, addr: &Int) -> AbsVal {
    if addr.as_const() == Some(0) {
        return AbsVal::Ptr(Ptr::null());
    }
    let r = if s == Space::Dm { ABS_DM } else { ABS_PM };
    let mut p = Ptr::to(r, addr.clone());
    if addr.contains(0) {
        p.null = true;
    }
    AbsVal::Ptr(p)
}

// TRLC-LINKS: REQ-TC-120
/// A circular buffer of unknown base, length and position.
fn any_circ() -> AbsVal {
    AbsVal::Circ(Box::new(Circ {
        base: Ptr::any(),
        len: int_top(Type::U32),
        inside: false,
        cur: Ptr::any(),
    }))
}

// TRLC-LINKS: REQ-TC-120
/// The addresses of a pointer into absolute memory only, as an integer.
fn abs_int(p: &Ptr, syms: &Syms) -> Int {
    let mut i = if p.null { Int::konst(0) } else { Int::bot() };
    for o in p.targets.values() {
        i = i.join(o, syms);
    }
    i
}

// TRLC-LINKS: REQ-TC-120
/// A value seen as a pointer into space `s` (an integer is an absolute address).
fn to_ptr(v: AbsVal, s: Space) -> AbsVal {
    match v {
        AbsVal::Int(i) => abs_ptr(s, &reinterpret(&i, Type::U32)),
        AbsVal::Ptr(_) | AbsVal::Bot => v,
        _ => AbsVal::Ptr(Ptr::any()),
    }
}

// TRLC-LINKS: REQ-TC-120
/// A value loaded or returned, seen as type `t`.
fn coerce(v: AbsVal, t: Type) -> AbsVal {
    match t {
        Type::Ptr(s) => to_ptr(v, s),
        t if is_intlike(t) => coerce_int(v, t),
        Type::Circ(_) => match v {
            AbsVal::Circ(_) | AbsVal::Bot => v,
            _ => any_circ(),
        },
        _ => match v {
            AbsVal::Bot => AbsVal::Bot,
            _ => AbsVal::Data,
        },
    }
}

// TRLC-LINKS: REQ-TC-120
/// A value loaded or returned, seen as integer type `t`.
fn coerce_int(v: AbsVal, t: Type) -> AbsVal {
    match v {
        AbsVal::Int(i) => AbsVal::Int(reinterpret(&i, t)),
        AbsVal::Bot => AbsVal::Bot,
        AbsVal::Ptr(p) if !p.any && p.targets.keys().all(|r| *r <= ABS_PM) => {
            AbsVal::Int(fit(abs_int(&p, &Syms::default()), t))
        }
        // a pointer word read as a 32-bit integer (a struct copy) keeps its provenance,
        // as a cast does; arithmetic on it gives any integer
        AbsVal::Ptr(p) if !p.any && matches!(t, Type::U32 | Type::I32) => AbsVal::Ptr(p),
        _ => AbsVal::Int(int_top(t)),
    }
}

// TRLC-LINKS: REQ-TC-120
/// The text of an inline-assembly intrinsic.
fn asm_text(i: &Inst) -> Option<&str> {
    match &i.imm {
        Imm::Name(n) if n.starts_with("asm") => Some(n),
        _ => None,
    }
}

/// Whether `SIR_BOUNDS_KILL` asks why facts are dropped.
fn kill_debug() -> bool {
    std::env::var_os("SIR_BOUNDS_KILL").is_some()
}

impl Analyzer<'_> {
    // TRLC-LINKS: REQ-TC-120
    /// The instruction that defines `v` in function `fi`.
    fn def_of(&self, fi: usize, v: Value) -> Option<&Inst> {
        let (b, i) = self.defs[fi][v.0 as usize]?;
        Some(&self.m.funcs[fi].blocks[b].insts[i])
    }

    // TRLC-LINKS: REQ-TC-120
    /// The pointer `v` was cast from (`bitcast`/`conv` of a pointer), if any; not that of the
    /// start of an array, which knows less than `v`.
    fn ptr_cast_source(&self, fi: usize, v: Value) -> Option<Value> {
        let d = self.def_of(fi, v)?;
        let cast = matches!(d.op, sir::Opcode::Bitcast | sir::Opcode::Conv) && d.imm == Imm::None;
        (cast && matches!(self.m.funcs[fi].ty(d.args[0]), Type::Ptr(_))).then(|| d.args[0])
    }

    // TRLC-LINKS: REQ-TC-120
    /// The entry symbol an integer is exactly equal to (not a local symbol).
    fn exact_sym(&self, i: &Int) -> Option<Sym> {
        let (Some((s1, 0)), Some((s2, 0))) = (i.ub, i.lb) else {
            return None;
        };
        (s1 == s2 && !self.syms.is_local(s1)).then_some(s1)
    }

    // TRLC-LINKS: REQ-TC-120
    /// The top value of type `t`, or nothing for no type.
    fn top_or_bot(&self, t: Option<Type>) -> AbsVal {
        match t {
            Some(t) => self.top_of_plain(t),
            None => AbsVal::Bot,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn top_of_plain(&self, t: Type) -> AbsVal {
        match t {
            Type::Ptr(_) => AbsVal::Ptr(Ptr::any()),
            Type::Circ(_) => any_circ(),
            t if is_intlike(t) => AbsVal::Int(int_top(t)),
            _ => AbsVal::Data,
        }
    }
}

// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! Setting up an analysis: per-function tables, the regions of the globals and functions,
//! the configured entries with their argument contracts, and the block-class methods.

use std::collections::{BTreeSet, HashMap, HashSet};

use sir::{Function, Imm, Inst, Module, Opcode, Space, Type, Value};

use super::graph::{blocks_in_loops, users_of};
use super::{Analyzer, MemKey, St};
use crate::config::{BlockClass, Bound, Config};
use crate::dom::*;
use crate::link::c_name;
use crate::mem::{Init, Kind, Region, Regions};

// TRLC-LINKS: REQ-TC-120
/// The value of an integer constant instruction.
fn int_const(i: &Inst) -> Option<i64> {
    let int_ty = i.op == Opcode::Const && i.ty.is_some_and(|t| t.is_int());
    match i.imm {
        Imm::Int(n) if int_ty => Some(n),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-120
/// Adds `c - 1`, `c` and `c + 1`, also of `c` as an unsigned word, to a threshold set.
fn add_near(th: &mut BTreeSet<i128>, c: i128) {
    for k in [-1i128, 0, 1] {
        th.insert(c + k);
        th.insert((c as u32) as i128 + k);
    }
}

// TRLC-LINKS: REQ-TC-120
/// Every instruction of a function with its block and index.
pub(super) fn insts_of(f: &Function) -> impl Iterator<Item = (usize, usize, &Inst)> {
    f.blocks
        .iter()
        .enumerate()
        .flat_map(|(bi, b)| b.insts.iter().enumerate().map(move |(ii, i)| (bi, ii, i)))
}

// TRLC-LINKS: REQ-TC-120
/// The defining instruction of each value, and the widening thresholds of the function
/// (its integer constants and their neighbours, then the powers of two).
fn defs_and_thresholds(f: &Function) -> (Vec<Option<(usize, usize)>>, Vec<i128>) {
    let mut d = vec![None; f.values.len()];
    let mut th = BTreeSet::new();
    for (bi, ii, i) in insts_of(f) {
        if let Some(r) = i.result {
            d[r.0 as usize] = Some((bi, ii));
        }
        if let Some(n) = int_const(i) {
            add_near(&mut th, n as i128);
        }
    }
    th.extend(Int::pow_thresholds());
    (d, th.into_iter().collect())
}

// TRLC-LINKS: REQ-TC-120
/// The symbol an `addr` instruction takes the address of.
fn addr_sym(i: &Inst) -> Option<String> {
    match (&i.op, &i.imm) {
        (Opcode::Addr, Imm::Sym(s, _)) => Some(s.clone()),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-120
/// The functions whose address is taken (by code or by an initialised global).
fn addr_taken_funcs(m: &Module) -> Vec<usize> {
    let mut names = BTreeSet::new();
    for f in &m.funcs {
        names.extend(insts_of(f).filter_map(|(_, _, i)| addr_sym(i)));
    }
    let words = m.globals.iter().flat_map(|g| g.init.iter().flatten());
    names.extend(words.filter_map(|w| match w {
        sir::InitWord::Addr(s, _) => Some(s.clone()),
        _ => None,
    }));
    m.funcs
        .iter()
        .enumerate()
        .filter(|(_, f)| names.contains(&f.name))
        .map(|(i, _)| i)
        .collect()
}

/// An initialised table of more words, or with larger numbers, is no list of limits.
const LIMITS_MAX: (usize, u32) = (32, 1 << 20);

// TRLC-LINKS: REQ-TC-120
/// The numbers in the small initialised tables that a function uses: they can be limits of places
/// (where each of some delay lines ends).
fn table_limits(m: &Module, f: &Function) -> Vec<i128> {
    let used: BTreeSet<String> = insts_of(f).filter_map(|(_, _, i)| addr_sym(i)).collect();
    let tables = m.globals.iter().filter(|g| used.contains(&g.name));
    tables
        .filter_map(|g| g.init.as_ref())
        .filter(|w| w.len() <= LIMITS_MAX.0)
        .flatten()
        .filter_map(|w| match w {
            sir::InitWord::Word(n) if *n < LIMITS_MAX.1 => Some(*n as i128),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-120
/// The heap widening thresholds of a function: the constants it compares against (the
/// bound of a counter kept in memory, like a node count tested against its maximum) or multiplies
/// by (a remainder `x - (x / n) * n`), not every constant of the program: those would take one step
/// each.
fn cmp_thresholds(m: &Module, f: &Function) -> Vec<i128> {
    let consts: HashMap<u32, i128> = insts_of(f)
        .filter_map(|(_, _, i)| Some((i.result?.0, int_const(i)? as i128)))
        .collect();
    let mut th: BTreeSet<i128> = Int::pow_thresholds().into_iter().collect();
    let cmp_args = insts_of(f)
        .filter(|(_, _, i)| matches!(i.op, Opcode::Cmp | Opcode::Mul))
        .flat_map(|(_, _, i)| i.args.iter());
    for c in cmp_args.filter_map(|v| consts.get(&v.0)) {
        add_near(&mut th, *c);
    }
    for limit in table_limits(m, f) {
        add_near(&mut th, limit);
    }
    th.into_iter().collect()
}

// TRLC-LINKS: REQ-TC-120
/// The values a block defines other than constants: its parameters, then its results.
fn block_vals(b: &sir::BlockData) -> impl Iterator<Item = Value> + '_ {
    let results = b.insts.iter().filter(|i| i.op != Opcode::Const);
    b.params
        .iter()
        .copied()
        .chain(results.filter_map(|i| i.result))
}

// TRLC-LINKS: REQ-TC-120
/// The region of a function (or an external function): no data.
fn func_region(n: &str) -> Region {
    Region {
        kind: Kind::Func,
        name: c_name(n),
        space: Space::Pm,
        size: Some(Int::konst(0)),
        init: Init::None,
    }
}

// TRLC-LINKS: REQ-TC-120
/// The region of a global variable.
fn global_region(g: &sir::Global) -> Region {
    Region {
        kind: Kind::Global {
            readonly: g.readonly,
        },
        name: c_name(&g.name),
        space: g.space,
        size: Some(Int::konst(g.words as i128)),
        init: match &g.init {
            None => Init::Zero,
            Some(w) => Init::Words(w.clone()),
        },
    }
}

// TRLC-LINKS: REQ-TC-120
/// A contract object of the analysis (initialised as given).
fn contract(name: String, size: Int, init: Init) -> Region {
    Region {
        kind: Kind::Contract,
        name,
        space: Space::Dm,
        size: Some(size),
        init,
    }
}

/// One pointer argument of an entry with argument contracts.
struct SizedArg<'a> {
    /// The entry's name as configured, and its C name.
    name: &'a str,
    cn: &'a str,
    k: usize,
    /// The object shared by several entries, if it is one.
    shared: &'a Option<String>,
}

impl SizedArg<'_> {
    // TRLC-LINKS: REQ-TC-120
    /// The key and region of the argument's object.
    fn region(&self, space: Space, size: Int) -> (String, Region) {
        let (key, name, init) = match self.shared {
            Some(sn) => (
                format!("e:shared:{}", sn),
                format!("{} ({} words)", sn, size),
                Init::None,
            ),
            None => (
                format!("e:{}:{}", self.name, self.k),
                format!("arg {} of {} ({} words)", self.k, self.cn, size),
                Init::Unknown,
            ),
        };
        let mut r = contract(name, size, init);
        r.space = space;
        (key, r)
    }
}

/// The methods and sizes of one block class (a global laid out as `blk_class`).
struct ClassOf<'a> {
    g: &'a sir::Global,
    process: String,
    init: Option<String>,
    param: Option<String>,
    event: Option<String>,
    reset: Option<String>,
    idle: Option<String>,
    st: u32,
    nin: u32,
    nout: u32,
    np: u32,
}

// TRLC-LINKS: REQ-TC-120
/// The event kinds of a block class with their word counts (one of any kind if none).
fn event_kinds(bc: &BlockClass) -> Vec<(Option<u32>, Option<u32>)> {
    if bc.event_kinds.is_empty() {
        vec![(None, None)]
    } else {
        bc.event_kinds.iter().map(|(k, n)| (Some(*k), *n)).collect()
    }
}

// TRLC-LINKS: REQ-TC-120
/// The parameter index of a block class with `np` parameters.
fn param_index(np: u32) -> Int {
    if np == 0 {
        Int::bot()
    } else {
        Int::range(0, np as i128 - 1)
    }
}

// TRLC-LINKS: REQ-TC-120
/// The functions by name.
fn numbers_of(m: &Module) -> HashMap<String, usize> {
    let names = m.funcs.iter().enumerate();
    names.map(|(i, f)| (f.name.clone(), i)).collect()
}

// TRLC-LINKS: REQ-TC-120
/// Whether the environment has the variable `name`.
fn asked(name: &str) -> bool {
    std::env::var_os(name).is_some()
}

// TRLC-LINKS: REQ-TC-120
/// The relations of two values, per function.
fn orders_of(m: &Module) -> std::rc::Rc<Vec<crate::order::Order>> {
    std::rc::Rc::new(m.funcs.iter().map(crate::order::compute).collect())
}

impl<'m> Analyzer<'m> {
    // TRLC-LINKS: REQ-TC-120
    pub fn new(m: &'m Module, cfg: &'m Config) -> Analyzer<'m> {
        let mut a = Self::blank(m, cfg);
        a.cmp_th = m
            .funcs
            .iter()
            .map(|f| std::rc::Rc::new(cmp_thresholds(m, f)))
            .collect();
        for f in &m.funcs {
            let h = a.loop_free_syms(f);
            a.lsyms.push(h);
        }
        if a.trace {
            a.regions.trace = Some(Vec::new());
            a.regions.trace_only = a.dump.clone();
        }
        a.add_globals();
        a
    }

    // TRLC-LINKS: REQ-TC-120
    /// The analyser before the per-function symbols and the regions of the program.
    fn blank(m: &'m Module, cfg: &'m Config) -> Analyzer<'m> {
        let (defs, thresholds) = m.funcs.iter().map(defs_and_thresholds).unzip();
        Analyzer {
            m,
            cfg,
            syms: Syms::default(),
            regions: Regions::new(),
            fidx: numbers_of(m),
            ctxs: m.funcs.iter().map(|_| Vec::new()).collect(),
            pass: 0,
            stack: Vec::new(),
            record: false,
            ret_changed: false,
            results: Default::default(),
            class_methods: HashSet::new(),
            entries: Vec::new(),
            notes: BTreeSet::new(),
            defs,
            thresholds,
            passes: 0,
            steps: 0,
            converged: false,
            course: Default::default(),
            addr_taken: addr_taken_funcs(m),
            trace: asked("SIR_BOUNDS_TRACE"),
            debug: asked("SIR_BOUNDS_DEBUG"),
            dump: std::env::var("SIR_BOUNDS_DUMP").ok(),
            dma_addrs: Self::dma_addrs(cfg),
            dma_stores: HashMap::new(),
            lsyms: Vec::new(),
            memkeys: Default::default(),
            writes: m.funcs.iter().map(|_| Some(HashMap::new())).collect(),
            fixed: HashSet::new(),
            cur_site: None,
            last_ctx: None,
            conds: Default::default(),
            wraps: HashSet::new(),
            cmp_th: Vec::new(),
            local: HashSet::new(),
            users: std::rc::Rc::new(m.funcs.iter().map(users_of).collect()),
            rels: std::rc::Rc::new(m.funcs.iter().map(crate::linrel::compute).collect()),
            orders: orders_of(m),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The addresses of the DMA registers of the configuration.
    fn dma_addrs(cfg: &Config) -> HashSet<u64> {
        cfg.dma_regs
            .iter()
            .flat_map(|(_, a, b, c)| [Some(*a), Some(*b), *c])
            .flatten()
            .collect()
    }

    // TRLC-LINKS: REQ-TC-120
    /// Symbols for the 32-bit integer values of `f` defined outside every loop.
    fn loop_free_syms(&mut self, f: &Function) -> HashMap<u32, Sym> {
        let inloop = blocks_in_loops(f);
        let blocks = f.blocks.iter().enumerate().filter(|(bi, _)| !inloop[*bi]);
        let vals = blocks.flat_map(|(_, b)| block_vals(b));
        let mut h = HashMap::new();
        for v in vals.filter(|v| matches!(f.ty(*v), Type::I32 | Type::U32)) {
            let (lo, hi) = type_range(f.ty(v));
            let s = self
                .syms
                .add_local(&format!("{}:{}", c_name(&f.name), v), lo, hi);
            self.local.insert(s);
            h.insert(v.0, s);
        }
        h
    }

    // TRLC-LINKS: REQ-TC-120
    fn add_globals(&mut self) {
        let m = self.m;
        for g in &m.globals {
            self.regions.add(&format!("g:{}", g.name), global_region(g));
        }
        for f in &m.funcs {
            self.regions
                .add(&format!("g:{}", f.name), func_region(&f.name));
        }
        for e in &m.externs {
            self.add_extern(e);
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn is_read_only(&self, name: &str) -> bool {
        self.cfg.read_only.iter().any(|n| n == name)
    }

    // TRLC-LINKS: REQ-TC-120
    fn add_extern(&mut self, e: &sir::Extern) {
        match e {
            sir::Extern::Data(n, s) => {
                let size = self
                    .cfg
                    .extern_data
                    .iter()
                    .find(|(x, _)| *x == c_name(n) || x == n)
                    .map(|(_, w)| Int::konst(*w as i128));
                let r = Region {
                    kind: Kind::Global { readonly: false },
                    name: c_name(n),
                    space: *s,
                    size,
                    init: Init::Unknown,
                };
                let r = self.regions.add(&format!("g:{}", n), r);
                if self.is_read_only(c_name(n).as_str()) {
                    self.fixed.insert(r);
                }
            }
            sir::Extern::Func(n, _) => {
                self.regions.add(&format!("g:{}", n), func_region(n));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    pub fn func_index(&self, name: &str) -> Option<usize> {
        self.fidx
            .get(name)
            .or_else(|| self.fidx.get(&format!("_{}", name)))
            .copied()
    }

    // TRLC-LINKS: REQ-TC-120
    /// Arguments of an entry whose callers are unknown: pointers to regions of unknown
    /// size and contents, integers of any value.
    pub fn unknown_args(&mut self, fi: usize) -> Vec<AbsVal> {
        let f = &self.m.funcs[fi];
        let name = c_name(&f.name);
        let tys: Vec<Type> = f.sig.params.clone();
        tys.iter()
            .enumerate()
            .map(|(i, t)| self.top_of(*t, &format!("arg {} of {}", i, name)))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-120
    fn top_of(&mut self, t: Type, what: &str) -> AbsVal {
        match t {
            Type::Ptr(s) => {
                let r = self.regions.add(
                    &format!("u:{}", what),
                    Region {
                        kind: Kind::Unknown,
                        name: what.to_string(),
                        space: s,
                        size: None,
                        init: Init::Unknown,
                    },
                );
                AbsVal::Ptr(Ptr::to(r, Int::konst(0)))
            }
            Type::Circ(s) => {
                let p = self.top_of(Type::Ptr(s), what);
                let AbsVal::Ptr(p) = p else { unreachable!() };
                AbsVal::Circ(Box::new(Circ {
                    base: p.clone(),
                    len: int_top(Type::U32),
                    inside: false,
                    cur: p,
                }))
            }
            t if t.is_int() => AbsVal::Int(int_top(t)),
            _ => AbsVal::Data,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Sets up the configured entries and the block-class contracts.
    pub fn setup_entries(&mut self) -> Result<(), String> {
        let cfg = self.cfg;
        for (name, any) in &cfg.entries {
            let fi = self.entry_index(name)?;
            let args = if *any || !self.m.funcs[fi].sig.params.is_empty() {
                self.unknown_args(fi)
            } else {
                Vec::new()
            };
            self.entries.push((fi, args, c_name(name)));
        }
        for e in &cfg.entries_with {
            self.add_sized_entry(e)?;
        }
        if let Some(bc) = cfg.blockclass.clone() {
            self.setup_classes(&bc);
        }
        self.add_handlers();
        for name in &cfg.havoc {
            self.havoc(name)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    fn entry_index(&self, name: &str) -> Result<usize, String> {
        self.func_index(name)
            .ok_or_else(|| format!("entry {} not defined", name))
    }

    // TRLC-LINKS: REQ-TC-120
    /// An entry with argument contracts: symbols for the size arguments, an object of the
    /// given size for each pointer argument.
    fn add_sized_entry(&mut self, e: &crate::config::EntryWith) -> Result<(), String> {
        let (name, sizes, max) = e;
        let fi = self.entry_index(name)?;
        let mut args = self.unknown_args(fi);
        let cn = c_name(name);
        let symv = self.size_syms(&cn, *max, sizes);
        for (j, s) in &symv {
            args[*j] = AbsVal::Int(Int::sym(*s, &self.syms));
        }
        for (k, b, shared) in sizes {
            let space = match self.m.funcs[fi].sig.params.get(*k) {
                Some(Type::Ptr(s)) => *s,
                _ => return Err(format!("{}: argument {} is not a pointer", name, k)),
            };
            let size = self.entry_size(name, b, &symv)?;
            let arg = SizedArg {
                name,
                cn: &cn,
                k: *k,
                shared,
            };
            let (key, region) = arg.region(space, size);
            let r = self.regions.add(&key, region);
            args[*k] = AbsVal::Ptr(Ptr::to(r, Int::konst(0)));
        }
        self.entries.push((fi, args, cn));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    /// Symbols for the integer arguments that give sizes (at most `max`).
    fn size_syms(
        &mut self,
        cn: &str,
        max: u64,
        sizes: &[(usize, Bound, Option<String>)],
    ) -> HashMap<usize, Sym> {
        let mut symv: HashMap<usize, Sym> = HashMap::new();
        for (_, b, _) in sizes {
            let Bound::Arg(j, _) = b else { continue };
            if let std::collections::hash_map::Entry::Vacant(e) = symv.entry(*j) {
                let s = self
                    .syms
                    .add(&format!("arg {} of {}", j, cn), 0, max as i128);
                e.insert(s);
            }
        }
        symv
    }

    // TRLC-LINKS: REQ-TC-120
    /// The size an entry's argument contract gives: a constant or `aN + c`.
    fn entry_size(&self, name: &str, b: &Bound, symv: &HashMap<usize, Sym>) -> Result<Int, String> {
        match b {
            Bound::Const(c) => Ok(Int::konst(*c as i128)),
            Bound::Arg(j, c) => Ok(add_int(
                &Int::sym(symv[j], &self.syms),
                &Int::konst(*c as i128),
                &self.syms,
            )),
            Bound::ArgMul(..) => Err(format!("{}: argument sizes take aN+c, not m*aN", name)),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Functions whose address is taken and that take no arguments: interrupt handlers
    /// (installed through a table) run between any two instructions; analysed as entries
    /// of the fixpoint so their stores reach the heap.
    fn add_handlers(&mut self) {
        for k in self.addr_taken.clone() {
            let f = &self.m.funcs[k];
            let entry = self.entries.iter().any(|e| e.0 == k);
            if f.sig.params.is_empty() && !self.class_methods.contains(&f.name) && !entry {
                self.entries.push((
                    k,
                    Vec::new(),
                    format!("{} (address taken: handler)", c_name(&f.name)),
                ));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// An object whose words may hold anything at any time (written behind the program).
    fn havoc(&mut self, name: &str) -> Result<(), String> {
        let key = self
            .m
            .globals
            .iter()
            .find(|g| c_name(&g.name) == *name || g.name == *name)
            .map(|g| format!("g:{}", g.name))
            .or_else(|| {
                self.regions
                    .get(&format!("g:_{}", name))
                    .map(|_| format!("g:_{}", name))
            })
            .ok_or_else(|| format!("havoc {}: no such object", name))?;
        let r = self.regions.get(&key).unwrap();
        self.regions.info_mut(r).init = Init::Fill(AbsVal::Top);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-120
    fn setup_classes(&mut self, bc: &BlockClass) {
        let mut buffer = |what: &str| {
            let words = Int::konst(bc.buf as i128);
            let audio = contract(what.into(), words, Init::Fill(AbsVal::Data));
            self.regions.add(&format!("c:{what}"), audio)
        };
        let buf = (buffer("input samples"), buffer("audio buffer"));
        let nsym = self.syms.add("event word count n", 0, bc.event_max as i128);
        let m = self.m;
        for g in &m.globals {
            if let Some(c) = self.class_of(g, bc) {
                self.add_class(&c, bc, (buf, nsym));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The block class a global describes, if it is one with its process method.
    fn class_of<'g>(&self, g: &'g sir::Global, bc: &BlockClass) -> Option<ClassOf<'g>> {
        let init = g.init.as_ref()?;
        if g.words != bc.words {
            return None;
        }
        let fun = |k: usize| -> Option<String> {
            match init.get(k) {
                Some(sir::InitWord::Addr(s, 0)) if self.fidx.contains_key(s) => Some(s.clone()),
                _ => None,
            }
        };
        let word = |k: usize| -> Option<u32> {
            match init.get(k) {
                Some(sir::InitWord::Word(w)) => Some(*w),
                _ => None,
            }
        };
        Some(ClassOf {
            g,
            process: fun(bc.process)?,
            init: fun(bc.init),
            param: fun(bc.param),
            event: fun(bc.event),
            reset: fun(bc.reset),
            idle: fun(bc.idle),
            st: word(bc.state)?,
            nin: word(bc.n_in)?,
            nout: word(bc.n_out)?,
            np: word(bc.n_params)?,
        })
    }

    // TRLC-LINKS: REQ-TC-120
    /// The contract regions of one block class and its methods as entries.
    fn add_class(
        &mut self,
        c: &ClassOf,
        bc: &BlockClass,
        (buf, nsym): ((RegionId, RegionId), Sym),
    ) {
        let cname = c_name(&c.g.name);
        let state = self.regions.add(
            &format!("c:state:{}", c.g.name),
            contract(
                format!("state of {}", cname),
                Int::konst(c.st as i128),
                Init::Zero,
            ),
        );
        let rin = self.channels(c.g, ("inputs", c.nin), buf.0);
        let rout = self.channels(c.g, ("outputs", c.nout), buf.1);
        let ev: Vec<(Int, RegionId, Int)> = event_kinds(bc)
            .into_iter()
            .map(|kn| self.event_region(c.g, kn, nsym))
            .collect();
        if self.is_read_only("inputs") {
            self.fixed.extend([rin, rout, buf.0]);
            self.fixed.extend(ev.iter().map(|(_, r, _)| *r));
        }
        let sp = AbsVal::Ptr(Ptr::to(state, Int::konst(0)));
        let ptr = |r: RegionId| AbsVal::Ptr(Ptr::to(r, Int::konst(0)));
        self.add_method(&c.init, vec![sp.clone()], format!("{}.init", cname));
        let param_args = vec![sp.clone(), AbsVal::Int(param_index(c.np)), AbsVal::Data];
        self.add_method(&c.param, param_args, format!("{}.param", cname));
        let n = AbsVal::Int(Int::konst(bc.n as i128));
        let process_args = vec![sp.clone(), ptr(rin), ptr(rout), n];
        self.add_method(
            &Some(c.process.clone()),
            process_args,
            format!("{}.process", cname),
        );
        for (kind, r, size) in ev {
            let args = vec![sp.clone(), AbsVal::Int(kind), ptr(r), AbsVal::Int(size)];
            self.add_method(&c.event, args, format!("{}.event", cname));
        }
        self.add_method(&c.reset, vec![sp.clone()], format!("{}.reset", cname));
        self.add_method(&c.idle, vec![sp.clone()], format!("{}.idle", cname));
    }

    // TRLC-LINKS: REQ-TC-120
    /// The channel table of a block class: `n` pointers into the audio buffer.
    fn channels(&mut self, g: &sir::Global, (what, n): (&str, u32), buf: RegionId) -> RegionId {
        self.regions.add(
            &format!("c:{}:{}", what, g.name),
            contract(
                format!("{} of {}", what, c_name(&g.name)),
                Int::konst(n as i128),
                Init::Fill(AbsVal::Ptr(Ptr::to(buf, Int::konst(0)))),
            ),
        )
    }

    // TRLC-LINKS: REQ-TC-120
    /// The event words of one event kind: (kind, region, word count).
    fn event_region(
        &mut self,
        g: &sir::Global,
        (k, n): (Option<u32>, Option<u32>),
        nsym: Sym,
    ) -> (Int, RegionId, Int) {
        let size = match n {
            Some(n) => Int::konst(n as i128),
            None => Int::sym(nsym, &self.syms),
        };
        let kind_text = k.map(|k| format!(" (kind {})", k)).unwrap_or_default();
        let name = format!("event words of {}{}", c_name(&g.name), kind_text);
        let r = self.regions.add(
            &format!("c:event:{}:{:?}", g.name, k),
            contract(name, size.clone(), Init::Fill(AbsVal::Top)),
        );
        let kind = k
            .map(|k| Int::konst(k as i128))
            .unwrap_or_else(|| int_top(Type::U32));
        (kind, r, size)
    }

    // TRLC-LINKS: REQ-TC-120
    /// A block-class method as an entry with its contract arguments.
    fn add_method(&mut self, f: &Option<String>, args: Vec<AbsVal>, what: String) {
        if let Some(f) = f {
            let fi = self.fidx[f];
            self.class_methods.insert(f.clone());
            self.entries.push((fi, args, what));
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Interns a memory-word key as a refinement key.
    pub(super) fn intern(&self, key: MemKey) -> Value {
        let mut t = self.memkeys.borrow_mut();
        let n = t.1.len() as u32;
        let id = *t.0.entry(key).or_insert(n);
        if id == n {
            t.1.push(key);
        }
        Value(super::MEMKEY | id)
    }

    // TRLC-LINKS: REQ-TC-120
    /// The facts at the entry of a context: an argument equal to an entry symbol carries
    /// that symbol's range into the body.
    pub(super) fn entry_facts(&self, fi: usize, ci: usize) -> St {
        let mut facts = St::new();
        for a in &self.ctxs[fi][ci].args {
            let AbsVal::Int(i) = a else { continue };
            if let Some(s) = self.exact_sym(i) {
                facts.insert(Value(super::SYMKEY | s), a.clone());
            }
        }
        facts
    }
}

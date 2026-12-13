// ENGMODEL-OWNER-UNIT: FU-TC-SIR-EGRAPH
//! `sir-egraph`: equality saturation on `sir` with z3-proven rewrite rules.
//!
//! The pass works per basic block on the pure instructions (everything without side
//! effects except `load`, `stack` and `const`): it builds an e-graph ([`egg`]) of their
//! data flow, saturates it with the rules of [`rules`] (each proven sound by z3 in the
//! `proofs` test), and extracts the cheapest equivalent instructions under a cost model for
//! size (`-Os`) or cycles (`-O2`, see [`cost`]). Loads, stores, calls and intrinsics are not
//! moved; block parameters and terminators stay; a block is rewritten only when the
//! extracted code is strictly cheaper than the original under the same cost model.
//!
//! Extraction is position-aware: an expression may only use a value of the block (a load
//! result, a call result) after its definition. Ties are broken towards the original
//! instructions, then by symbol name, so the output is deterministic (egg is built with its
//! `deterministic` feature and saturation stops on iteration and node limits only).

pub mod cost;
pub mod lang;
pub mod proof;
pub mod rules;
pub mod smt;

use cost::{CostModel, Costs};
use egg::{
    Applier, EGraph, Id, Language, Pattern, PatternAst, Rewrite, Runner, Subst, Symbol, SymbolLang,
    Var,
};
use lang::{const_sym, imm_of_word, model_inst, op_sym, parse_sym, ConstFold, Sym};
use sir::{BlockData, Function, Imm, Inst, Module, Opcode, Type, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

type EG = EGraph<SymbolLang, ConstFold>;

/// Constant definitions by (type code, word): (block, index, value).
type ConstDefs = BTreeMap<(String, u32), Vec<(usize, usize, Value)>>;

/// Pass options.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// Optimise for size (otherwise cycles).
    pub size: bool,
    /// Saturation limits (deterministic: no time limit).
    pub iter_limit: usize,
    pub node_limit: usize,
}

impl Default for Config {
    // TRLC-LINKS: REQ-TC-105
    fn default() -> Config {
        Config {
            size: false,
            iter_limit: 8,
            node_limit: 20_000,
        }
    }
}

/// What the pass did.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Report {
    pub blocks: usize,
    pub blocks_changed: usize,
    /// Cost-model totals (in [`cost`] units) of the rewritten blocks before and after.
    pub cost_before: u64,
    pub cost_after: u64,
}

impl Report {
    // TRLC-LINKS: REQ-TC-105
    fn add(&mut self, o: &Report) {
        self.blocks += o.blocks;
        self.blocks_changed += o.blocks_changed;
        self.cost_before += o.cost_before;
        self.cost_after += o.cost_after;
    }
}

// ENGMODEL-LINKS: IF-TC-EGRAPH-API, FLOW-TC-PROVE-RULES, DO-TC-SIR-MODULE
// TRLC-LINKS: REQ-TC-105, REQ-TC-052
/// Runs the pass on every function: for size where `attrs.opt_size`, for cycles otherwise.
pub fn optimize_module(m: &mut Module) -> Report {
    let mut r = Report::default();
    for f in &mut m.funcs {
        let cfg = Config {
            size: f.attrs.opt_size,
            ..Config::default()
        };
        r.add(&optimize_function(f, &cfg));
    }
    r
}

/// The guarded rule applier: constant variables must be constant classes, the guard must
/// hold, computed constants are added before the right side is instantiated.
struct Guarded {
    rhs: Pattern<SymbolLang>,
    consts: Vec<(String, Var)>,
    guard: Option<rules::CExpr>,
    computed: Vec<(Var, Type, rules::CExpr)>,
    vars: Vec<Var>,
}

impl Applier<SymbolLang, ConstFold> for Guarded {
    // TRLC-LINKS: REQ-TC-104
    fn apply_one(
        &self,
        eg: &mut EG,
        eclass: Id,
        subst: &Subst,
        ast: Option<&PatternAst<SymbolLang>>,
        rule_name: Symbol,
    ) -> Vec<Id> {
        match self.instantiate(eg, subst) {
            Some(s) => self.rhs.apply_one(eg, eclass, &s, ast, rule_name),
            None => vec![],
        }
    }

    // TRLC-LINKS: REQ-TC-104
    fn vars(&self) -> Vec<Var> {
        self.vars.clone()
    }
}

impl Guarded {
    // TRLC-LINKS: REQ-TC-104
    /// The words of the constant variables, None when one of them is not a constant class.
    fn env(&self, eg: &EG, subst: &Subst) -> Option<BTreeMap<&str, u32>> {
        self.consts
            .iter()
            .map(|(n, v)| eg[subst[*v]].data.konst.map(|k| (n.as_str(), k)))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-104
    /// The substitution for the right side: None when the guard does not hold or a computed
    /// constant is undefined (the computed constants before it stay added).
    fn instantiate(&self, eg: &mut EG, subst: &Subst) -> Option<Subst> {
        let env = self.env(eg, subst)?;
        let look = |n: &str| env.get(n).copied();
        if self
            .guard
            .as_ref()
            .is_some_and(|g| g.eval(&look) != Some(1))
        {
            return None;
        }
        let mut s = subst.clone();
        for (v, t, e) in &self.computed {
            let w = e.eval(&look)?;
            let id = eg.add(SymbolLang::leaf(const_sym(w, *t)));
            s.insert(*v, id);
        }
        Some(s)
    }
}

// TRLC-LINKS: REQ-TC-104
/// Builds an egg rewrite from a rule.
pub fn rewrite(r: &rules::Rule) -> Result<Rewrite<SymbolLang, ConstFold>, String> {
    let lhs: Pattern<SymbolLang> = r.lhs.parse().map_err(|e| format!("{}: {:?}", r.name, e))?;
    let rhs: Pattern<SymbolLang> = r.rhs.parse().map_err(|e| format!("{}: {:?}", r.name, e))?;
    let var = |n: &str| -> Result<Var, String> {
        format!("?{}", n)
            .parse()
            .map_err(|e| format!("{}: {:?}", r.name, e))
    };
    let computed: Vec<(Var, Type, rules::CExpr)> = r
        .computed
        .iter()
        .map(|(n, t, e)| Ok((var(n)?, *t, e.clone())))
        .collect::<Result<_, String>>()?;
    let cvars: BTreeSet<Var> = computed.iter().map(|c| c.0).collect();
    let vars = rhs
        .vars()
        .into_iter()
        .filter(|v| !cvars.contains(v))
        .collect();
    let app = Guarded {
        rhs,
        consts: r
            .consts
            .iter()
            .map(|n| Ok((n.clone(), var(n)?)))
            .collect::<Result<_, String>>()?,
        guard: r.guard.clone(),
        computed,
        vars,
    };
    Rewrite::new(r.name.clone(), lhs, app)
}

// TRLC-LINKS: REQ-TC-104
fn rewrites() -> &'static [Rewrite<SymbolLang, ConstFold>] {
    static R: OnceLock<Vec<Rewrite<SymbolLang, ConstFold>>> = OnceLock::new();
    R.get_or_init(|| {
        // Diagnostics: `SIR_EGRAPH_SKIP=name,prefix,...` leaves out the rules whose names
        // start with one of the prefixes (measuring which family helps or hurts).
        let skip: Vec<String> = std::env::var("SIR_EGRAPH_SKIP")
            .map(|s| {
                s.split(',')
                    .filter(|x| !x.is_empty())
                    .map(String::from)
                    .collect()
            })
            .unwrap_or_default();
        rules::all()
            .iter()
            .filter(|r| !skip.iter().any(|p| r.name.starts_with(p.as_str())))
            .map(|r| rewrite(r).expect("rule"))
            .collect()
    })
}

// TRLC-LINKS: REQ-TC-052
/// True for instructions that enter the e-graph (as modelled or opaque nodes).
pub fn graphable(i: &Inst) -> bool {
    i.result.is_some()
        && !i.op.has_side_effects()
        && !matches!(i.op, Opcode::Load | Opcode::Stack | Opcode::Const)
}

/// Function-wide facts used by every block.
struct FnInfo {
    /// Constant words: value -> (type, word).
    consts: BTreeMap<Value, (Type, u32)>,
    /// (type, word) -> defining (block, index, value), for reuse.
    const_defs: ConstDefs,
    /// Values used in each block (instruction arguments and terminator).
    uses_in: Vec<BTreeSet<Value>>,
    /// Immediate dominators by block index.
    idom: Vec<Option<usize>>,
}

// TRLC-LINKS: REQ-TC-052
/// The constant word a `const` instruction defines: (value, type, word; i1 masked to 1 bit).
fn const_word_of(i: &Inst) -> Option<(Value, Type, u32)> {
    let (Opcode::Const, Some(r), Some(t), Imm::Int(n)) = (i.op, i.result, i.ty, &i.imm) else {
        return None;
    };
    if !lang::const_word(t) {
        return None;
    }
    let w = *n as u32;
    Some((r, t, if t == Type::I1 { w & 1 } else { w }))
}

// TRLC-LINKS: REQ-TC-052
/// Values used in a block: instruction arguments and the terminator.
fn block_uses(b: &BlockData) -> BTreeSet<Value> {
    let mut u: BTreeSet<Value> = b
        .insts
        .iter()
        .flat_map(|i| i.args.iter().copied())
        .collect();
    u.extend(b.term.uses());
    u
}

// TRLC-LINKS: REQ-TC-052
fn fn_info(f: &Function) -> FnInfo {
    let mut consts = BTreeMap::new();
    let mut const_defs: ConstDefs = BTreeMap::new();
    let defs = f.blocks.iter().enumerate().flat_map(|(bi, b)| {
        b.insts
            .iter()
            .enumerate()
            .filter_map(move |(k, i)| const_word_of(i).map(|c| (bi, k, c)))
    });
    for (bi, k, (r, t, w)) in defs {
        consts.insert(r, (t, w));
        const_defs
            .entry((lang::ty_code(t), w))
            .or_default()
            .push((bi, k, r));
    }
    let idom = sir::verify::idoms(f)
        .into_iter()
        .map(|d| d.map(|b| b.0 as usize))
        .collect();
    FnInfo {
        consts,
        const_defs,
        uses_in: f.blocks.iter().map(block_uses).collect(),
        idom,
    }
}

impl FnInfo {
    // TRLC-LINKS: REQ-TC-052
    fn dominates(&self, a: usize, mut b: usize) -> bool {
        loop {
            if a == b {
                return true;
            }
            match self.idom.get(b).copied().flatten() {
                Some(d) if d != b => b = d,
                _ => return false,
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-105, REQ-TC-052
/// Runs the pass on one function.
pub fn optimize_function(f: &mut Function, cfg: &Config) -> Report {
    let info = fn_info(f);
    let (rep, subst) = rewrite_blocks(f, &info, cfg);
    if rep.blocks_changed > 0 {
        apply_subst(f, &subst);
        sir::opt::dce(f);
        sir::opt::hoist_loop_constants(f);
    }
    rep
}

// TRLC-LINKS: REQ-TC-105
/// Rewrites every block that gets cheaper: the report and the value substitution of the
/// rewritten blocks.
fn rewrite_blocks(
    f: &mut Function,
    info: &FnInfo,
    cfg: &Config,
) -> (Report, BTreeMap<Value, Value>) {
    let mut rep = Report::default();
    let mut subst: BTreeMap<Value, Value> = BTreeMap::new();
    for bi in 0..f.blocks.len() {
        rep.blocks += 1;
        let Some((insts, map, before, after)) = block_pass(f, bi, (info, cfg)) else {
            continue;
        };
        if !bisect_allows(&f.name, bi) {
            continue;
        }
        f.blocks[bi].insts = insts;
        subst.extend(map);
        rep.blocks_changed += 1;
        rep.cost_before += before;
        rep.cost_after += after;
    }
    (rep, subst)
}

// TRLC-LINKS: REQ-TC-052
/// The end of the substitution chain of `v`.
fn resolve(subst: &BTreeMap<Value, Value>, mut v: Value) -> Value {
    while let Some(n) = subst.get(&v) {
        v = *n;
    }
    v
}

// TRLC-LINKS: REQ-TC-052
fn apply_subst(f: &mut Function, subst: &BTreeMap<Value, Value>) {
    let get = |v: Value| -> Value { resolve(subst, v) };
    for b in &mut f.blocks {
        for a in b.insts.iter_mut().flat_map(|i| i.args.iter_mut()) {
            *a = get(*a);
        }
        subst_term(b, &get);
    }
}

/// Diagnostics for finding a rewrite that costs cycles: `SIR_EGRAPH_FN=a,b` rewrites only
/// those functions, `SIR_EGRAPH_BLOCKS=i,j,...` only those block indices.
fn bisect_allows(func: &str, block: usize) -> bool {
    if let Ok(f) = std::env::var("SIR_EGRAPH_FN") {
        if !f.split(',').any(|x| x == func) {
            return false;
        }
    }
    match std::env::var("SIR_EGRAPH_BLOCKS") {
        Ok(b) => b
            .split(',')
            .any(|x| x.trim().parse::<usize>().ok() == Some(block)),
        Err(_) => true,
    }
}

// TRLC-LINKS: REQ-TC-052
fn subst_term(b: &mut BlockData, get: &dyn Fn(Value) -> Value) {
    match &mut b.term {
        sir::Term::CondBr(c, ..) | sir::Term::Switch(c, ..) => *c = get(*c),
        sir::Term::Ret(Some(r)) => *r = get(*r),
        _ => {}
    }
    for t in b.term.targets_mut() {
        for a in &mut t.args {
            *a = get(*a);
        }
    }
}

/// The e-graph of one block.
struct BlockGraph {
    eg: EG,
    /// Class of each value defined by a graphable instruction of the block.
    class_of: BTreeMap<Value, Id>,
    /// Original (class, node) pairs: preferred on equal cost.
    original: Vec<(Id, SymbolLang)>,
    /// Leaf value -> first position at which it is available (0: everywhere).
    avail: BTreeMap<u32, usize>,
}

/// What building the graph of a block reads: the function, its facts and the position of
/// each value defined in the block.
struct BlockCx<'a> {
    f: &'a Function,
    info: &'a FnInfo,
    def_pos: BTreeMap<Value, usize>,
}

impl BlockGraph {
    // TRLC-LINKS: REQ-TC-052
    /// The class of argument `a`: its instruction's class, a constant or a leaf.
    fn arg_class(&mut self, cx: &BlockCx, a: &Value) -> Id {
        if let Some(c) = self.class_of.get(a) {
            return *c;
        }
        if let Some((t, w)) = cx.info.consts.get(a) {
            return self.eg.add(SymbolLang::leaf(const_sym(*w, *t)));
        }
        // Leaves defined in this block (loads, calls) are usable after them.
        let pos = cx.def_pos.get(a).map_or(0, |k| k + 1);
        self.avail.insert(a.0, pos);
        self.eg.add(SymbolLang::leaf(format!(
            "v{}:{}",
            a.0,
            lang::ty_code(cx.f.ty(*a))
        )))
    }

    // TRLC-LINKS: REQ-TC-052
    /// Adds graphable instruction `i` at position `k`.
    fn add_inst(&mut self, cx: &BlockCx, k: usize, i: &Inst) {
        let kids: Vec<Id> = i.args.iter().map(|a| self.arg_class(cx, a)).collect();
        let at: Vec<Type> = i.args.iter().map(|a| cx.f.ty(*a)).collect();
        let sym = match model_inst(i, &at) {
            Some(o) => op_sym(&o),
            None => format!("x{}:{}", k, lang::ty_code(i.ty.unwrap())),
        };
        let node = SymbolLang::new(sym, kids);
        let id = self.eg.add(node.clone());
        self.original.push((id, node));
        self.class_of.insert(i.result.unwrap(), id);
    }
}

// TRLC-LINKS: REQ-TC-052
fn build_graph(f: &Function, bi: usize, info: &FnInfo) -> BlockGraph {
    let b = &f.blocks[bi];
    let def_pos = b
        .insts
        .iter()
        .enumerate()
        .filter_map(|(k, i)| i.result.map(|r| (r, k)))
        .collect();
    let cx = BlockCx { f, info, def_pos };
    let mut g = BlockGraph {
        eg: EG::new(ConstFold),
        class_of: BTreeMap::new(),
        original: Vec::new(),
        avail: BTreeMap::new(),
    };
    for (k, i) in b.insts.iter().enumerate().filter(|(_, i)| graphable(i)) {
        g.add_inst(&cx, k, i);
    }
    g.eg.rebuild();
    g
}

const INF: u64 = u64::MAX / 4;

/// Best node per class when leaves are available up to position `deadline`.
struct Choice {
    best: BTreeMap<Id, (u64, SymbolLang)>,
}

/// The fixpoint of [`choose`].
struct Chooser<'a> {
    g: &'a BlockGraph,
    costs: &'a Costs,
    deadline: usize,
    /// Original (canonical class, canonical node) pairs.
    originals: BTreeSet<(Id, SymbolLang)>,
    best: BTreeMap<Id, (u64, SymbolLang)>,
}

impl Chooser<'_> {
    // TRLC-LINKS: REQ-TC-105
    /// The cheapest node of class `id` (ties: original nodes first, then by symbol).
    fn candidate(&self, id: Id) -> Option<(u64, SymbolLang)> {
        let mut cand: Option<(u64, bool, String, SymbolLang)> = None;
        for n in &self.g.eg[id].nodes {
            let Some(c) = self.node_cost(n) else {
                continue;
            };
            let not_orig = !self.originals.contains(&(id, n.clone()));
            let better = cand
                .as_ref()
                .is_none_or(|b| (c, not_orig, n.op.as_str()) < (b.0, b.1, b.2.as_str()));
            if better {
                cand = Some((c, not_orig, n.op.as_str().to_string(), n.clone()));
            }
        }
        cand.map(|(c, _, _, n)| (c, n))
    }

    // TRLC-LINKS: REQ-TC-105
    /// One sweep over the classes (in `ids` order); true if a best node changed.
    fn relax(&mut self, ids: &[Id]) -> bool {
        let mut changed = false;
        for &id in ids {
            let Some((c, n)) = self.candidate(id) else {
                continue;
            };
            if self.best.get(&id).is_none_or(|(bc, _)| c < *bc) {
                self.best.insert(id, (c, n));
                changed = true;
            }
        }
        changed
    }

    // TRLC-LINKS: REQ-TC-105
    fn node_cost(&self, n: &SymbolLang) -> Option<u64> {
        let sym = parse_sym(n.op.as_str())?;
        match &sym {
            Sym::Leaf(v, _) => {
                (self.g.avail.get(v).copied().unwrap_or(0) <= self.deadline).then_some(0)
            }
            Sym::Const(..) => Some(self.costs.konst),
            _ => self.op_cost(&sym, n),
        }
    }

    // TRLC-LINKS: REQ-TC-105
    /// Whether child `pos` (class `c`) of `sym` is an immediate operand.
    fn immediate_kid(&self, sym: &Sym, pos: usize, c: Id) -> bool {
        self.g.eg[c]
            .data
            .konst
            .is_some_and(|k| self.costs.immediate(sym, pos, k))
    }

    // TRLC-LINKS: REQ-TC-105
    fn op_cost(&self, sym: &Sym, n: &SymbolLang) -> Option<u64> {
        let eg = &self.g.eg;
        let (ks, ts) = kid_info(eg, n);
        let mut total = self.costs.node(sym, &ks, &ts);
        for (pos, c) in n.children().iter().enumerate() {
            let c = eg.find(*c);
            if self.immediate_kid(sym, pos, c) {
                continue;
            }
            total = total.saturating_add(self.best.get(&c)?.0);
            if total >= INF {
                return None;
            }
        }
        Some(total)
    }
}

// TRLC-LINKS: REQ-TC-105
fn choose(g: &BlockGraph, costs: &Costs, deadline: usize) -> Choice {
    let eg = &g.eg;
    let mut ids: Vec<Id> = eg.classes().map(|c| c.id).collect();
    ids.sort();
    let originals = g
        .original
        .iter()
        .map(|(c, n)| (eg.find(*c), n.clone().map_children(|x| eg.find(x))))
        .collect();
    let mut ch = Chooser {
        g,
        costs,
        deadline,
        originals,
        best: BTreeMap::new(),
    };
    while ch.relax(&ids) {}
    Choice { best: ch.best }
}

// TRLC-LINKS: REQ-TC-105
fn kid_info(eg: &EG, n: &SymbolLang) -> (Vec<Option<u32>>, Vec<Type>) {
    (
        n.children().iter().map(|c| eg[*c].data.konst).collect(),
        n.children().iter().map(|c| eg[*c].data.ty).collect(),
    )
}

/// Emission state for one block.
struct Emit<'a> {
    f: &'a mut Function,
    g: &'a BlockGraph,
    info: &'a FnInfo,
    bi: usize,
    orig: Vec<Inst>,
    costs: Costs,
    out: Vec<Inst>,
    memo: BTreeMap<Id, Value>,
    /// Values of the block's graphable instructions used outside the graph.
    used_outside: BTreeSet<Value>,
    /// Root values (used outside the graph) by canonical class.
    root_ids: BTreeMap<Id, Vec<Value>>,
    bound: BTreeSet<Value>,
    subst: BTreeMap<Value, Value>,
    choices: BTreeMap<usize, Choice>,
    /// Constants emitted in this block: (type code, word) -> value.
    new_consts: BTreeMap<(String, u32), Value>,
    /// Constants emitted in this block that some use needs in a register.
    reg_consts: BTreeSet<Value>,
    cost: u64,
}

// TRLC-LINKS: REQ-TC-052
/// Values used outside the graph of block `bi`: in other blocks, by its terminator and by its
/// instructions that are not in the graph.
fn used_outside(b: &BlockData, bi: usize, info: &FnInfo) -> BTreeSet<Value> {
    let mut used: BTreeSet<Value> = info
        .uses_in
        .iter()
        .enumerate()
        .filter(|(bj, _)| *bj != bi)
        .flat_map(|(_, u)| u.iter().copied())
        .collect();
    used.extend(b.term.uses());
    used.extend(
        b.insts
            .iter()
            .filter(|i| !graphable(i))
            .flat_map(|i| i.args.iter().copied()),
    );
    used
}

// TRLC-LINKS: REQ-TC-052
/// The root values by canonical class.
fn root_ids(g: &BlockGraph, used: &BTreeSet<Value>) -> BTreeMap<Id, Vec<Value>> {
    let mut roots: BTreeMap<Id, Vec<Value>> = BTreeMap::new();
    for (v, c) in g.class_of.iter().filter(|(v, _)| used.contains(v)) {
        roots.entry(g.eg.find(*c)).or_default().push(*v);
    }
    roots
}

impl<'a> Emit<'a> {
    // TRLC-LINKS: REQ-TC-052
    fn new(
        f: &'a mut Function,
        g: &'a BlockGraph,
        (info, bi, costs): (&'a FnInfo, usize, Costs),
    ) -> Emit<'a> {
        let b = &f.blocks[bi];
        let used = used_outside(b, bi, info);
        let orig = b.insts.clone();
        Emit {
            f,
            g,
            info,
            bi,
            orig,
            costs,
            out: Vec::new(),
            memo: BTreeMap::new(),
            root_ids: root_ids(g, &used),
            used_outside: used,
            bound: BTreeSet::new(),
            subst: BTreeMap::new(),
            choices: BTreeMap::new(),
            new_consts: BTreeMap::new(),
            reg_consts: BTreeSet::new(),
            cost: 0,
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Emits the block in its original order.
    fn run(&mut self) {
        let insts = self.orig.clone();
        for (k, i) in insts.iter().enumerate() {
            if graphable(i) {
                self.demand_root(k, i);
            } else {
                self.copy_inst(k, i);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Graphable instruction `i` at `k`: emitted there if its value is used outside the graph.
    fn demand_root(&mut self, k: usize, i: &Inst) {
        let g = self.g;
        let r = i.result.unwrap();
        if self.used_outside.contains(&r) {
            self.demand(g.class_of[&r], k, true);
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Other instruction `i` at `k`: kept, its graph arguments emitted before it.
    fn copy_inst(&mut self, k: usize, i: &Inst) {
        let g = self.g;
        let mut i = i.clone();
        for a in &mut i.args {
            if let Some(c) = g.class_of.get(a) {
                *a = self.demand(*c, k, false);
            }
        }
        self.out.push(i);
    }

    // TRLC-LINKS: REQ-TC-052
    fn ensure_choice(&mut self, deadline: usize) {
        if !self.choices.contains_key(&deadline) {
            let c = choose(self.g, &self.costs, deadline);
            self.choices.insert(deadline, c);
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// A definition of the constant usable at `pos`: an original one of this block before
    /// `pos` or of a dominating block.
    fn existing_const(&self, key: &(String, u32), pos: usize) -> Option<Value> {
        let defs = self.info.const_defs.get(key)?;
        defs.iter()
            .find(|&&(b, k, _)| {
                if b == self.bi {
                    k < pos
                } else {
                    self.info.dominates(b, self.bi)
                }
            })
            .map(|d| d.2)
    }

    // TRLC-LINKS: REQ-TC-052
    /// The constant emitted in this block for `key`, emitting it on first use.
    fn block_const(&mut self, (t, w): (Type, u32), key: (String, u32)) -> Value {
        if let Some(v) = self.new_consts.get(&key) {
            return *v;
        }
        let v = self.f.new_value(t);
        self.out.push(Inst {
            result: Some(v),
            ty: Some(t),
            op: Opcode::Const,
            flags: Default::default(),
            imm: Imm::Int(imm_of_word(w, t)),
            args: vec![],
        });
        self.new_consts.insert(key, v);
        v
    }

    // TRLC-LINKS: REQ-TC-052
    fn konst(&mut self, (t, w): (Type, u32), pos: usize, as_imm: bool) -> Value {
        let key = (lang::ty_code(t), w);
        if let Some(v) = self.existing_const(&key, pos) {
            return v;
        }
        let v = self.block_const((t, w), key);
        if !as_imm && self.reg_consts.insert(v) {
            self.cost += self.costs.konst;
        }
        v
    }

    // TRLC-LINKS: REQ-TC-052
    fn pick(&mut self, id: Id, pos: usize) -> SymbolLang {
        self.ensure_choice(usize::MAX);
        let n = self.choices[&usize::MAX].best.get(&id).map(|x| x.1.clone());
        if let Some(n) = n {
            if self.available(&n, pos) {
                return n;
            }
        }
        self.ensure_choice(pos);
        self.choices[&pos]
            .best
            .get(&id)
            .expect("an expression available at its original position")
            .1
            .clone()
    }

    // TRLC-LINKS: REQ-TC-052
    /// Whether `n` is a leaf defined after `pos`.
    fn leaf_late(&self, n: &SymbolLang, pos: usize) -> bool {
        matches!(parse_sym(n.op.as_str()), Some(Sym::Leaf(v, _))
            if self.g.avail.get(&v).copied().unwrap_or(0) > pos)
    }

    // TRLC-LINKS: REQ-TC-052
    /// Whether the walk of [`Emit::available`] stops at class `c` (emitted, constant or seen).
    fn skip_kid(&self, c: Id, seen: &mut BTreeSet<Id>) -> bool {
        self.memo.contains_key(&c) || self.g.eg[c].data.konst.is_some() || !seen.insert(c)
    }

    // TRLC-LINKS: REQ-TC-052
    /// Pushes the full-availability choices of the children of `n` still to walk; false when
    /// a child has none.
    fn push_kids(
        &self,
        n: &SymbolLang,
        stack: &mut Vec<SymbolLang>,
        seen: &mut BTreeSet<Id>,
    ) -> bool {
        let full = &self.choices[&usize::MAX];
        for c in n.children() {
            let c = self.g.eg.find(*c);
            if self.skip_kid(c, seen) {
                continue;
            }
            let Some((_, m)) = full.best.get(&c) else {
                return false;
            };
            stack.push(m.clone());
        }
        true
    }

    // TRLC-LINKS: REQ-TC-052
    /// Whether every leaf of the full-availability choice below `n` (stopping at classes
    /// already emitted) is defined before `pos`.
    fn available(&self, n: &SymbolLang, pos: usize) -> bool {
        let mut stack: Vec<SymbolLang> = vec![n.clone()];
        let mut seen: BTreeSet<Id> = BTreeSet::new();
        while let Some(n) = stack.pop() {
            if self.leaf_late(&n, pos) || !self.push_kids(&n, &mut stack, &mut seen) {
                return false;
            }
        }
        true
    }

    // TRLC-LINKS: REQ-TC-052
    /// Whether root `r` is still free to name a class.
    fn free_root(&self, r: &Value) -> bool {
        !self.subst.contains_key(r) && !self.bound.contains(r)
    }

    // TRLC-LINKS: REQ-TC-052
    /// Emits class `id` for use at original position `pos`; `root` lets the result take an
    /// original root id of the class.
    fn demand(&mut self, id: Id, pos: usize, root: bool) -> Value {
        let id = self.g.eg.find(id);
        let v = match self.memo.get(&id) {
            Some(v) => *v,
            None => self.emit_class(id, pos, root),
        };
        self.alias_roots(id, v);
        v
    }

    // TRLC-LINKS: REQ-TC-052
    /// The free root values of class `id` other than `v` become `v`.
    fn alias_roots(&mut self, id: Id, v: Value) {
        let Some(rs) = self.root_ids.get(&id) else {
            return;
        };
        for r in rs.clone() {
            if r != v && self.free_root(&r) {
                self.subst.insert(r, v);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Class `id` when it is a constant word: its constant.
    fn const_class(&mut self, id: Id, pos: usize) -> Option<Value> {
        let g = self.g;
        let d = &g.eg[id].data;
        let k = d.konst?;
        lang::const_word(d.ty).then(|| self.konst((d.ty, k), pos, false))
    }

    // TRLC-LINKS: REQ-TC-052
    fn emit_class(&mut self, id: Id, pos: usize, root: bool) -> Value {
        if let Some(v) = self.const_class(id, pos) {
            return v;
        }
        let node = self.pick(id, pos);
        let sym = parse_sym(node.op.as_str()).expect("symbol");
        let v = match &sym {
            Sym::Leaf(v, _) => Value(*v),
            Sym::Const(w, t) => self.konst((*t, *w), pos, false),
            Sym::Op(_) | Sym::Opaque(..) => self.emit_op((id, pos, root), &sym, &node),
        };
        if !self.remat(&sym, &node) || root {
            self.memo.insert(id, v);
        }
        v
    }

    // TRLC-LINKS: REQ-TC-052
    /// Emits operation `node` of class `id` at `pos`.
    fn emit_op(
        &mut self,
        (id, pos, root): (Id, usize, bool),
        sym: &Sym,
        node: &SymbolLang,
    ) -> Value {
        let g = self.g;
        let kids = self.kids(sym, node, pos);
        let r = self.result(id, g.eg[id].data.ty, root);
        let mut i = match sym {
            Sym::Op(o) => lang::inst_of(o),
            Sym::Opaque(k, _) => self.orig[*k as usize].clone(),
            _ => unreachable!(),
        };
        i.result = Some(r);
        i.args = kids;
        let (ks, ts) = kid_info(&g.eg, node);
        self.cost += self.costs.node(sym, &ks, &ts);
        self.out.push(i);
        r
    }

    // TRLC-LINKS: REQ-TC-105
    /// Compares are re-emitted next to each use, so the backend can fuse each into its
    /// select or branch (sharc-cc isel defers single-use compares). Constant pointer
    /// offsets are re-emitted too: they fold into the address of each access (`DM(k,
    /// Ix)`), and sharing one would keep an extra pointer register live.
    fn remat(&self, sym: &Sym, node: &SymbolLang) -> bool {
        match sym {
            Sym::Op(o) if o.op == Opcode::Cmp => true,
            Sym::Op(o) if o.op == Opcode::PtrAdd => node
                .children()
                .get(1)
                .is_some_and(|c| self.g.eg[*c].data.konst.is_some()),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn kids(&mut self, sym: &Sym, node: &SymbolLang, pos: usize) -> Vec<Value> {
        let mut out = Vec::new();
        for (p, c) in node.children().iter().enumerate() {
            let c = self.g.eg.find(*c);
            let d = self.g.eg[c].data.clone();
            match d.konst {
                Some(k) if lang::const_word(d.ty) => {
                    let imm = self.costs.immediate(sym, p, k);
                    out.push(self.konst((d.ty, k), pos, imm));
                }
                _ => out.push(self.demand(c, pos, false)),
            }
        }
        out
    }

    // TRLC-LINKS: REQ-TC-052
    /// The value for class `id`: a free root of the class when `root`, otherwise a new one.
    fn result(&mut self, id: Id, t: Type, root: bool) -> Value {
        let free = self
            .root_ids
            .get(&id)
            .and_then(|rs| rs.iter().copied().find(|r| self.free_root(r)));
        match free {
            Some(r) if root => {
                self.bound.insert(r);
                r
            }
            _ => self.f.new_value(t),
        }
    }
}

type BlockResult = (Vec<Inst>, BTreeMap<Value, Value>, u64, u64);

// TRLC-LINKS: REQ-TC-105
/// The cost of the original nodes of the block (None if a node has no symbol).
fn original_cost(g0: &BlockGraph, costs: &Costs) -> Option<u64> {
    let mut before = 0u64;
    for (_, n) in &g0.original {
        let sym = parse_sym(n.op.as_str())?;
        let (ks, ts) = kid_info(&g0.eg, n);
        before += costs.node(&sym, &ks, &ts);
    }
    Some(before)
}

// TRLC-LINKS: REQ-TC-104, REQ-TC-105
/// Saturates the graph of a block with the rules.
fn saturate(g0: BlockGraph, cfg: &Config) -> BlockGraph {
    let nodes = g0.eg.total_number_of_nodes();
    let runner = Runner::<SymbolLang, ConstFold>::new(ConstFold)
        .with_egraph(g0.eg)
        .with_iter_limit(cfg.iter_limit)
        .with_node_limit(cfg.node_limit.max(nodes * 4))
        .with_time_limit(std::time::Duration::from_secs(1 << 30))
        .run(rewrites());
    let mut eg = runner.egraph;
    eg.rebuild();
    BlockGraph {
        eg,
        class_of: g0.class_of,
        original: g0.original,
        avail: g0.avail,
    }
}

// TRLC-LINKS: REQ-TC-105, REQ-TC-052
fn block_pass(f: &mut Function, bi: usize, (info, cfg): (&FnInfo, &Config)) -> Option<BlockResult> {
    if !f.blocks[bi].insts.iter().any(graphable) {
        return None;
    }
    let costs = Costs::new(if cfg.size {
        CostModel::Size
    } else {
        CostModel::Cycles
    });
    let g0 = build_graph(f, bi, info);
    let before = original_cost(&g0, &costs)?;
    let g = saturate(g0, cfg);
    let mut e = Emit::new(f, &g, (info, bi, costs));
    e.run();
    let after = e.cost;
    if after >= before {
        return None;
    }
    let out = std::mem::take(&mut e.out);
    Some((out, e.subst, before, after))
}

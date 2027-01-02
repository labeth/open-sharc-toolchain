// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! The whole-program fixpoint, call contexts, and the worklist analysis of one function
//! in one context.

use std::collections::{BTreeMap, BTreeSet};

use sir::{Function, Target, Term, Type, Value};

use super::graph::block_order;
use super::{
    lookv, meet_facts, Analyzer, At, Ctx, MemKey, PostKey, St, Vals, DENSE_VISITS, FACTS_PER_STEP,
    MAX_CTX, MAX_STEPS, MAX_VISITS, MEMKEY, SYMKEY,
};
use crate::dom::*;
use crate::link::c_name;

/// One function analysis: values, path facts at block entries, the worklist.
struct FnRun<'f> {
    f: &'f Function,
    fi: usize,
    ci: usize,
    env: Vec<AbsVal>,
    order: Vec<usize>,
    header: Vec<bool>,
    inref: Vec<Option<St>>,
    visits: Vec<u32>,
    users: std::rc::Rc<Vec<Vec<Vec<usize>>>>,
    wl: BTreeSet<(usize, usize)>,
    ret: AbsVal,
    gave_up: bool,
    ret_posts: BTreeMap<usize, (Int, Vec<(PostKey, AbsVal)>)>,
}

impl FnRun<'_> {
    // TRLC-LINKS: REQ-TC-120
    /// Queues the visited blocks that use `x` (other than `skip`).
    fn queue_users(&mut self, x: Value, skip: Option<usize>) {
        let users = self.users.clone();
        for u in &users[self.fi][x.0 as usize] {
            if Some(*u) != skip && self.visits[*u] > 0 {
                self.wl.insert((self.order[*u], *u));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Joins `v` into value `x`; true if it grew.
    fn join_value(&mut self, x: Value, v: &AbsVal, syms: &Syms) -> bool {
        let old = &self.env[x.0 as usize];
        let j = old.join(v, syms);
        if j == *old {
            return false;
        }
        self.env[x.0 as usize] = j;
        true
    }

    // TRLC-LINKS: REQ-TC-120
    /// Queues every visited block again.
    fn requeue_visited(&mut self) {
        for (bi, v) in self.visits.iter().enumerate() {
            if *v > 0 {
                self.wl.insert((self.order[bi], bi));
            }
        }
    }
}

/// A successor edge with the facts along it.
type Edge = (Target, St);

// TRLC-LINKS: REQ-TC-120
/// Whether a refinement emptied a value passed on an edge (an infeasible edge).
fn emptied(vals: &[Value], args: &[AbsVal], env: &[AbsVal]) -> bool {
    vals.iter()
        .zip(args)
        .any(|(v, a)| matches!(a, AbsVal::Bot) && !matches!(env[v.0 as usize], AbsVal::Bot))
}

// TRLC-LINKS: REQ-TC-120
/// The postcondition key of a memory-word key, if it names a parameter's or global's word.
fn post_key(mk: MemKey, params: &[Value]) -> Option<PostKey> {
    match mk {
        MemKey::Glob(r, o) => Some(PostKey::Glob(r, o)),
        MemKey::Base(bv, o) => params
            .iter()
            .position(|p| *p == bv)
            .map(|j| PostKey::Param(j, o)),
        MemKey::Val(_) | MemKey::Lin(..) => None,
    }
}

// TRLC-LINKS: REQ-TC-120
/// Whether a switch case `k` is possible for the switched value's range `xi`.
fn case_feasible(xi: Option<&Int>, k: i128) -> bool {
    let Some(xi) = xi else { return true };
    let excluded = !xi.contains(k) && xi.values().is_some();
    !excluded && k >= xi.lo && k <= xi.hi
}

// TRLC-LINKS: REQ-TC-120
/// The facts on the default edge of a switch: the values no case takes.
fn default_facts(st: &St, (v, xi): (Value, Option<&Int>), cases: &[(i64, Target)]) -> St {
    let mut s2 = st.clone();
    let Some(vals) = xi.and_then(|x| x.values()) else {
        return s2;
    };
    let rest: Vec<i128> = vals
        .iter()
        .copied()
        .filter(|x| !cases.iter().any(|(k, _)| *k as i128 == *x))
        .collect();
    if rest.is_empty() {
        s2.clear();
        s2.insert(v, AbsVal::Bot);
    } else {
        s2.insert(v, AbsVal::Int(Int::from_set(rest)));
    }
    s2
}

// TRLC-LINKS: REQ-TC-120
/// The edges of a switch, each case with the switched value known.
fn switch_edges(v: Value, (d, cases): (&Target, &[(i64, Target)]), vals: Vals) -> Vec<Edge> {
    let xi = vals.get(v).as_int().cloned();
    let mut edges: Vec<Edge> = cases
        .iter()
        .filter(|(k, _)| case_feasible(xi.as_ref(), *k as i128))
        .map(|(k, tg)| {
            let mut s2 = vals.st.clone();
            s2.insert(v, AbsVal::Int(Int::konst(*k as i128)));
            (tg.clone(), s2)
        })
        .collect();
    let s2 = default_facts(vals.st, (v, xi.as_ref()), cases);
    if !matches!(s2.get(&v), Some(AbsVal::Bot)) {
        edges.push((d.clone(), s2));
    }
    edges
}

// TRLC-LINKS: REQ-TC-120
/// The type a fact key is widened in (entry-symbol facts are 64-bit).
fn fact_ty(f: &Function, k: Value) -> Type {
    if k.0 >= SYMKEY {
        Type::I64
    } else {
        f.ty(k)
    }
}

impl<'m> Analyzer<'m> {
    // ENGMODEL-LINKS: STATE-BOUNDS-FIXPOINT, TR-BOUNDS-PASS, TR-BOUNDS-CONVERGED, EVT-SM-BOUNDS-PASS-CHANGED, EVT-SM-BOUNDS-PASS-STABLE
    // TRLC-LINKS: REQ-TC-120
    /// Runs the whole-program fixpoint, then the recording pass.
    pub fn run(&mut self) {
        while !self.fixpoint_pass() && !self.spent() {}
        self.passes = self.pass;
        self.record_pass(0);
        self.converged = !self.spent();
    }

    // ENGMODEL-LINKS: TR-BOUNDS-STEP-LIMIT, TR-BOUNDS-FROZEN-LIMIT, EVT-SM-BOUNDS-STEPS-SPENT
    // TRLC-LINKS: REQ-TC-1610
    /// Whether the check has used up its steps: it then ends at once, and proves nothing.
    fn spent(&self) -> bool {
        self.steps > self.cfg.steps.unwrap_or(MAX_STEPS)
    }

    // TRLC-LINKS: REQ-TC-1610
    fn step(&mut self, fi: usize, n: u64) {
        self.steps += n;
        self.course.count(fi, n);
    }

    // TRLC-LINKS: REQ-TC-1610
    fn next_pass(&mut self) {
        self.pass += 1;
        self.regions.pass = self.pass;
    }

    // TRLC-LINKS: REQ-TC-120
    /// One pass over the entries; true when neither the heap nor any result changed.
    fn fixpoint_pass(&mut self) -> bool {
        self.next_pass();
        self.regions.changed = false;
        self.ret_changed = false;
        self.call_entries(0);
        if self.trace {
            eprintln!(
                "trace: pass {} heap changed {} results changed {}",
                self.pass, self.regions.changed, self.ret_changed
            );
            for l in self.regions.trace.replace(Vec::new()).unwrap_or_default() {
                eprintln!("trace:   heap {}", l);
            }
        }
        !self.regions.changed && !self.ret_changed
    }

    // TRLC-LINKS: REQ-TC-120
    fn call_entries(&mut self, first: usize) {
        for k in first..self.entries.len() {
            let (fi, args, name) = self.entries[k].clone();
            self.call(fi, args, (None, &name));
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The pass that records the verdicts, over the entries from `first`.
    fn record_pass(&mut self, first: usize) {
        self.next_pass();
        self.record = true;
        self.call_entries(first);
        self.record = false;
    }

    // ENGMODEL-LINKS: STATE-BOUNDS-FROZEN, TR-BOUNDS-FROZEN-DONE, EVT-SM-BOUNDS-FROZEN-DONE
    // TRLC-LINKS: REQ-TC-120
    /// Analyses further entries against the heap of the finished fixpoint: their stores
    /// are not propagated (functions without a caller: dead in the image unless called from
    /// assembly, in which case they must be listed as entries).
    pub fn run_frozen(&mut self, extra: Vec<(usize, Vec<AbsVal>, String)>) {
        self.regions.frozen = true;
        let first = self.entries.len();
        self.entries.extend(extra);
        self.ret_changed = true;
        while self.ret_changed && !self.spent() {
            self.next_pass();
            self.ret_changed = false;
            self.call_entries(first);
        }
        self.record_pass(first);
        self.converged = !self.spent();
    }

    // TRLC-LINKS: REQ-TC-120
    /// Calls `fi` with `args` from a caller context (or an entry named `from.1`): finds or
    /// creates the context and analyses it once per pass.
    pub(super) fn call(
        &mut self,
        fi: usize,
        args: Vec<AbsVal>,
        from: (Option<(usize, usize)>, &str),
    ) -> AbsVal {
        let ci = self.context_for(fi, args, from);
        self.last_ctx = Some((fi, ci));
        if self.ctxs[fi][ci].done == self.pass || self.stack.contains(&(fi, ci)) {
            return self.ctxs[fi][ci].ret.clone();
        }
        if self.stack.len() > 48 {
            self.notes.insert(format!(
                "call depth limit reached at {}",
                c_name(&self.m.funcs[fi].name)
            ));
            return self.top_ret(fi);
        }
        let r = self.analyze_ctx(fi, ci);
        let old = &self.ctxs[fi][ci].ret;
        let j = old.join(&r, &self.syms);
        if j != *old {
            self.ctxs[fi][ci].ret = j.clone();
            self.ret_changed = true;
            self.course.result_grew(self.pass, fi);
        }
        j
    }

    // TRLC-LINKS: REQ-TC-120
    /// The context of a call: an equal or wider one, the one of the same call site grown,
    /// a new one, or (beyond the limit of the configuration) the last one grown.
    fn context_for(
        &mut self,
        fi: usize,
        args: Vec<AbsVal>,
        from: (Option<(usize, usize)>, &str),
    ) -> usize {
        let site = self.cur_site.take();
        let mut args = args;
        args.resize(self.m.funcs[fi].sig.params.len(), AbsVal::Bot);
        let args: Vec<AbsVal> = args.iter().map(|a| self.strip(a)).collect();
        let th = self.size_th(&self.ctx_thresholds(fi), &args);
        if let Some(c) = self.ctx_matching(fi, &args) {
            self.add_site((fi, c), site);
            return c;
        }
        // the context of the same call site, grown (join, then widening to the callee's
        // thresholds after a few updates)
        let cs = &self.ctxs[fi];
        if let Some(k) = site.and_then(|s| cs.iter().position(|c| c.sites.contains(&s))) {
            self.grow_ctx((fi, k), &args, (&th, 3));
            return k;
        }
        if cs.len() < self.cfg.contexts.unwrap_or(MAX_CTX) {
            let (parent, entry) = from;
            self.ctxs[fi].push(Ctx {
                args,
                ret: AbsVal::Bot,
                done: 0,
                parent,
                entry: entry.to_string(),
                sites: site.into_iter().collect(),
                updates: Vec::new(),
                posts: Vec::new(),
            });
            return self.ctxs[fi].len() - 1;
        }
        let last = cs.len() - 1;
        self.grow_ctx((fi, last), &args, (&th, 8));
        self.add_site((fi, last), site);
        last
    }

    // TRLC-LINKS: REQ-TC-120
    /// The widening thresholds of a context: the callee's constants and those of the
    /// functions on the call stack (whose bounds, such as `n < 251 ? n : 251`, are what the
    /// arguments carry).
    fn ctx_thresholds(&self, fi: usize) -> Vec<i128> {
        let callers = self.stack.iter().map(|(f, _)| &self.thresholds[*f]);
        let mut t: Vec<i128> = self.thresholds[fi]
            .iter()
            .chain(callers.flatten())
            .copied()
            .collect();
        t.sort_unstable();
        t.dedup();
        t
    }

    // TRLC-LINKS: REQ-TC-120
    /// A context whose arguments equal `args`, else one that already covers them.
    fn ctx_matching(&self, fi: usize, args: &[AbsVal]) -> Option<usize> {
        let cs = &self.ctxs[fi];
        cs.iter().position(|c| c.args == args).or_else(|| {
            cs.iter().position(|c| {
                c.args
                    .iter()
                    .zip(args)
                    .all(|(a, b)| a.join(b, &self.syms) == *a)
            })
        })
    }

    // TRLC-LINKS: REQ-TC-120
    fn add_site(&mut self, (fi, c): (usize, usize), site: Option<(usize, usize, usize, usize)>) {
        let cx = &mut self.ctxs[fi][c];
        if let Some(st) = site.filter(|s| !cx.sites.contains(s)) {
            cx.sites.push(st);
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Joins `args` into a context, widening once it has grown more than `limit` times.
    fn grow_ctx(&mut self, (fi, k): (usize, usize), args: &[AbsVal], (th, limit): (&[i128], u32)) {
        let m = self.m;
        let tys = &m.funcs[fi].sig.params;
        let syms = &self.syms;
        let c = &mut self.ctxs[fi][k];
        c.updates.resize(c.args.len(), 0);
        let ups = &mut c.updates;
        c.args = c
            .args
            .iter()
            .zip(args)
            .enumerate()
            .map(|(j, (a, b))| {
                let jn = a.join(b, syms);
                if jn == *a {
                    return jn;
                }
                ups[j] += 1;
                if ups[j] > limit {
                    a.widen_th(&jn, (tys.get(j).copied(), th), syms)
                } else {
                    jn
                }
            })
            .collect();
        c.done = 0;
        self.ret_changed = true;
        self.course.arguments_grew(self.pass, fi);
    }

    // TRLC-LINKS: REQ-TC-120
    /// Analyses a context (once per pass) and returns its result without local facts.
    fn analyze_ctx(&mut self, fi: usize, ci: usize) -> AbsVal {
        self.ctxs[fi][ci].done = self.pass;
        self.stack.push((fi, ci));
        let t0 = self.trace.then(std::time::Instant::now);
        let r = self.analyze_fn(fi, ci);
        self.last_ctx = Some((fi, ci));
        let r = self.strip(&r);
        if let Some(t0) = t0 {
            self.trace_time((fi, ci), t0);
        }
        self.stack.pop();
        r
    }

    fn trace_time(&self, (fi, ci): (usize, usize), t0: std::time::Instant) {
        let ms = t0.elapsed().as_millis();
        if ms >= 50 {
            eprintln!(
                "trace: pass {} {} ctx {} {} ms",
                self.pass,
                c_name(&self.m.funcs[fi].name),
                ci,
                ms
            );
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn top_ret(&mut self, fi: usize) -> AbsVal {
        match self.m.funcs[fi].sig.ret {
            Some(Type::Ptr(_)) => AbsVal::Ptr(Ptr::any()),
            Some(t) if t.is_int() => AbsVal::Int(int_top(t)),
            Some(_) => AbsVal::Data,
            None => AbsVal::Bot,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The worklist analysis of one function in one context; sets the context's
    /// postconditions and returns the join of its returns.
    fn analyze_fn(&mut self, fi: usize, ci: usize) -> AbsVal {
        let mut r = self.fn_run(fi, ci);
        let mut heap = (self.regions.version, 0);
        loop {
            if self.spent() || r.wl.is_empty() && !self.rerun_after_heap_change(&mut r, &mut heap) {
                break;
            }
            let Some((_, b)) = r.wl.pop_first() else {
                break;
            };
            self.visit_block(&mut r, b);
        }
        let posts = std::mem::take(&mut r.ret_posts);
        self.ctxs[fi][ci].posts = self.post_groups(posts);
        r.ret
    }

    // TRLC-LINKS: REQ-TC-120
    fn fn_run(&self, fi: usize, ci: usize) -> FnRun<'m> {
        let f = &self.m.funcs[fi];
        let nb = f.blocks.len();
        let mut env = vec![AbsVal::Bot; f.values.len()];
        for (k, p) in f.params().iter().enumerate() {
            env[p.0 as usize] = self.ctxs[fi][ci].args[k].clone();
        }
        let (order, header) = block_order(f);
        let mut inref = vec![None; nb];
        inref[0] = Some(self.entry_facts(fi, ci));
        FnRun {
            f,
            fi,
            ci,
            env,
            order,
            header,
            inref,
            visits: vec![0u32; nb],
            users: self.users.clone(),
            wl: [(0, 0)].into_iter().collect(),
            ret: AbsVal::Bot,
            gave_up: false,
            ret_posts: BTreeMap::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The heap changed while this function ran: its loops may read what they stored, so
    /// run every visited block again (a few rounds; the whole-program iteration does the
    /// rest). False when there is nothing more to do.
    fn rerun_after_heap_change(&self, r: &mut FnRun, heap: &mut (u64, u32)) -> bool {
        if self.regions.version == heap.0 || heap.1 >= 4 {
            return false;
        }
        heap.0 = self.regions.version;
        heap.1 += 1;
        r.requeue_visited();
        true
    }

    // TRLC-LINKS: REQ-TC-120
    fn visit_block(&mut self, r: &mut FnRun<'m>, b: usize) {
        r.visits[b] += 1;
        if r.visits[b] > MAX_VISITS && !r.gave_up {
            r.gave_up = true;
            self.notes.insert(format!(
                "{}: loop analysis did not settle; values forced to their type range",
                c_name(&r.f.name)
            ));
        }
        let mut st = r.inref[b].clone().unwrap_or_default();
        if self.debug {
            self.debug_visit(r, b, &st);
        }
        self.run_insts(r, b, &mut st);
        for (tg, s2) in self.term_edges(r, b, &st) {
            self.flow_edge(r, tg, s2);
        }
    }

    fn debug_visit(&self, r: &FnRun, b: usize, st: &St) {
        let ps: Vec<String> = r.f.blocks[b]
            .params
            .iter()
            .map(|p| format!("{}={}", p, self.show(&r.env[p.0 as usize])))
            .collect();
        eprintln!(
            "debug: {} bb{} visit {} params [{}] refined {}",
            c_name(&r.f.name),
            b,
            r.visits[b],
            ps.join(", "),
            st.len()
        );
    }

    // TRLC-LINKS: REQ-TC-120
    /// Evaluates the instructions of block `b`, updating the values and the path facts.
    fn run_insts(&mut self, r: &mut FnRun<'m>, b: usize, st: &mut St) {
        let f = r.f;
        self.step(r.fi, 1);
        for (ii, inst) in f.blocks[b].insts.iter().enumerate() {
            let at = At {
                fi: r.fi,
                ci: r.ci,
                b,
                ii,
            };
            self.step(r.fi, 1 + st.len() as u64 / FACTS_PER_STEP);
            if self.spent() {
                return;
            }
            let v = self.eval(at, inst, Vals { env: &r.env, st });
            self.mem_effects((r.fi, b), inst, (&r.env, &mut *st));
            let Some(res) = inst.result else { continue };
            st.remove(&res);
            self.drop_base(st, &[res]);
            if r.join_value(res, &v, &self.syms) {
                r.queue_users(res, Some(b));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The successor edges of block `b` with their facts (a return joins the result).
    fn term_edges(&self, r: &mut FnRun, b: usize, st: &St) -> Vec<Edge> {
        let f = r.f;
        let vals = Vals { env: &r.env, st };
        match &f.blocks[b].term {
            Term::Ret(Some(v)) => {
                self.note_return(r, (b, *v), st);
                Vec::new()
            }
            Term::Ret(None) | Term::Unreachable | Term::Open => Vec::new(),
            Term::Br(t) => vec![(t.clone(), st.clone())],
            Term::CondBr(c, t, e) => self.cond_edges(r.fi, (*c, t, e), vals),
            Term::Switch(v, d, cases) => switch_edges(*v, (d, cases), vals),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The two edges of a conditional branch, each refined by its condition (an edge the
    /// condition rules out is dropped).
    fn cond_edges(&self, fi: usize, (c, t, e): (Value, &Target, &Target), vals: Vals) -> Vec<Edge> {
        let k = vals.get(c).as_int().and_then(|i| i.as_const());
        let mut edges = Vec::new();
        for (truth, tg) in [(true, t), (false, e)] {
            if k == Some(!truth as i128) {
                continue;
            }
            let mut s2 = vals.st.clone();
            if self.refine_cond((fi, c, truth), vals.env, &mut s2) {
                edges.push((tg.clone(), s2));
            }
        }
        edges
    }

    // TRLC-LINKS: REQ-TC-120
    /// A return of `v` from block `b`: joins the result; an integer result records the
    /// facts about the parameters' and globals' words that hold there.
    fn note_return(&self, r: &mut FnRun, (b, v): (usize, Value), st: &St) {
        let rv = lookv(&r.env, st, v);
        r.ret = r.ret.join(&rv, &self.syms);
        if let AbsVal::Int(ri) = &rv {
            let facts = self.return_facts(r.f, st);
            r.ret_posts.insert(b, (ri.clone(), facts));
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn return_facts(&self, f: &Function, st: &St) -> Vec<(PostKey, AbsVal)> {
        let tbl = self.memkeys.borrow();
        let params = f.params();
        st.range(Value(MEMKEY)..)
            .filter_map(|(k, val)| {
                let key = post_key(tbl.1[(k.0 & !MEMKEY) as usize], params)?;
                Some((key, self.strip(val)))
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-120
    /// Passes the facts of an edge into its target block (block parameters joined, and
    /// widened at loop headers); queues the target if anything grew.
    fn flow_edge(&mut self, r: &mut FnRun<'m>, tg: Target, mut s2: St) {
        let s = tg.block.0 as usize;
        let args: Vec<AbsVal> = tg.args.iter().map(|a| lookv(&r.env, &s2, *a)).collect();
        if emptied(&tg.args, &args, &r.env) {
            return; // infeasible edge (a refinement emptied a value)
        }
        let f = r.f;
        let params = &f.blocks[s].params;
        let mut changed = self.join_params(r, s, &args);
        s2.retain(|k, _| !params.contains(k));
        self.drop_base(&mut s2, params);
        changed |= self.merge_inref(r, s, s2);
        if changed {
            r.wl.insert((r.order[s], s));
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Joins the arguments of an edge into the parameters of block `s`.
    fn join_params(&self, r: &mut FnRun, s: usize, args: &[AbsVal]) -> bool {
        let f = r.f;
        let mut changed = false;
        let all = || f.blocks[s].params.iter().zip(args);
        let is_ptr = |p: &Value| matches!(f.ty(*p), Type::Ptr(_));
        // (the counters first: a pointer may move with one)
        let counters = all().filter(|(p, _)| !is_ptr(p));
        for (p, a) in counters.chain(all().filter(|(p, _)| is_ptr(p))) {
            let old = r.env[p.0 as usize].clone();
            let mut new = old.join(a, &self.syms);
            if r.header[s] && r.visits[s] > 0 {
                new = self.widened_param(r, (s, *p), (&old, &new));
            }
            if new != old {
                r.env[p.0 as usize] = new;
                r.queue_users(*p, None);
                changed = true;
            }
        }
        changed
    }

    // TRLC-LINKS: REQ-TC-120
    /// The parameter `p` of loop header `s`, once `old`, for which `new` came.
    fn widened_param(
        &self,
        r: &FnRun,
        (s, p): (usize, Value),
        (old, new): (&AbsVal, &AbsVal),
    ) -> AbsVal {
        let mut v = self.widen(old, new, (r.f.ty(p), self.loop_thresholds(r, s)));
        if r.visits[s] <= DENSE_VISITS {
            self.keep_to_counter(r, (s, p), (old, &mut v));
        }
        v
    }

    // TRLC-LINKS: REQ-TC-120
    /// Keeps the pointer `p` of a loop header, once `old` and now `new`, to the offsets that its
    /// relation to a counter gives. (The counter was joined first, so it covers this edge.) Not
    /// for ever: where the counter's own start moves in an outer loop, the limit moves with it.
    fn keep_to_counter(
        &self,
        r: &FnRun,
        (s, p): (usize, Value),
        (old, new): (&AbsVal, &mut AbsVal),
    ) {
        let (AbsVal::Ptr(old), AbsVal::Ptr(new)) = (old, new) else {
            return;
        };
        let (env, st) = (&r.env[..], &St::new());
        if let Some(lin) = self.lin_ptr((r.fi, s), p, Vals { env, st }) {
            new.limit(old, &lin, &self.syms);
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Merges an edge's facts into the facts at the entry of block `s` (the facts on every
    /// incoming path); true if they changed.
    fn merge_inref(&self, r: &mut FnRun, s: usize, s2: St) -> bool {
        if r.inref[s].is_none() {
            r.inref[s] = Some(s2);
            return true;
        }
        let old = r.inref[s].as_ref().unwrap();
        let merged = self.merge_facts(r, (s, old), &s2);
        let changed = merged != *old;
        if changed {
            r.inref[s] = Some(merged);
        }
        changed
    }

    // TRLC-LINKS: REQ-TC-120
    fn merge_facts(&self, r: &FnRun, (s, old): (usize, &St), s2: &St) -> St {
        let mut merged = BTreeMap::new();
        for (k, v) in old {
            let Some(w) = s2.get(k) else { continue };
            let mut j = v.join(w, &self.syms);
            if r.header[s] {
                j = self.widen(v, &j, (fact_ty(r.f, *k), self.loop_thresholds(r, s)));
            }
            merged.insert(*k, j);
        }
        merged
    }

    // TRLC-LINKS: REQ-TC-120
    /// The postcondition groups: returns with equal values together (at most 4 groups).
    fn post_groups(
        &self,
        ret_posts: BTreeMap<usize, (Int, Vec<(PostKey, AbsVal)>)>,
    ) -> Vec<(Int, Vec<(PostKey, AbsVal)>)> {
        let mut groups: Vec<(Int, Vec<(PostKey, AbsVal)>)> = Vec::new();
        for (_, (ri, facts)) in ret_posts {
            match groups.iter_mut().find(|g| g.0 == ri) {
                Some(g) => g.1 = meet_facts(&g.1, &facts, &self.syms),
                None => groups.push((ri, facts)),
            }
        }
        if groups.len() > 4 {
            groups = vec![self.join_groups(&groups)];
        }
        groups
    }

    // TRLC-LINKS: REQ-TC-120
    /// One group for all returns: values joined, the facts common to all.
    fn join_groups(
        &self,
        groups: &[(Int, Vec<(PostKey, AbsVal)>)],
    ) -> (Int, Vec<(PostKey, AbsVal)>) {
        let mut all = groups[0].clone();
        for g in &groups[1..] {
            all.0 = all.0.join(&g.0, &self.syms);
            all.1 = meet_facts(&all.1, &g.1, &self.syms);
        }
        all
    }

    // TRLC-LINKS: REQ-TC-120
    /// Where the bounds of loop header `s` move to; `None`: to the type's range, as the loop
    /// analysis gave up.
    fn loop_thresholds(&self, r: &FnRun, s: usize) -> Option<&[i128]> {
        if r.gave_up {
            None
        } else if r.visits[s] > DENSE_VISITS {
            Some(&self.cmp_th[r.fi])
        } else {
            Some(&self.thresholds[r.fi])
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Widens `old` to `new` in type `ty`, to the thresholds or, without them, to the type's
    /// range.
    fn widen(&self, old: &AbsVal, new: &AbsVal, (ty, th): (Type, Option<&[i128]>)) -> AbsVal {
        if old == new {
            return new.clone();
        }
        match (old, new, th) {
            (AbsVal::Int(_), AbsVal::Int(_), None) => AbsVal::Int(int_top(ty)),
            (AbsVal::Int(a), AbsVal::Int(b), Some(th)) => {
                AbsVal::Int(self.widen_int((a, b), ty, th))
            }
            (_, _, None) => old.widen(&AbsVal::Top, Some(ty), &self.syms),
            (_, _, Some(th)) => old.widen_th(
                new,
                (Some(ty), &self.size_th(th, std::slice::from_ref(new))),
                &self.syms,
            ),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Interval widening to the thresholds: the next constant of the function beyond the
    /// new bound.
    fn widen_int(&self, (a, b): (&Int, &Int), ty: Type, th: &[i128]) -> Int {
        let (t_lo, t_hi) = type_range(ty);
        let w = a.widen(b, (t_lo, t_hi), &self.syms);
        if w.set.is_some() || (w.lo == b.lo && w.hi == b.hi) {
            return w;
        }
        a.widen_th(b, (t_lo, t_hi, th), &self.syms)
    }
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! The guarded body of a clocked loop (docs/design/clocking.md section 1).
//!
//! ```text
//!   header -> hot:   the hot values and the guard        cbr guard -> body | fast
//!             body:  the original body, unchanged but for values the hot block already
//!                    holds (the cold path: the exact iteration)
//!             fast:  the stores of the hot values; br header(hot back-edge arguments)
//!   exit:     if the loop ran: each shadow word = its home word
//! ```

use super::expr::{Id, Key, Node};
use super::lift::Lifted;
use super::plan::{Plan, Test};
use super::table::{self, Sink};
use crate::ir::*;
use crate::opt::{apply_subst, Root};
use std::collections::BTreeMap;

/// Thousandths of the iterations expected to take the cold path (a hint for layout).
const COLD_PROB: u16 = 50;

/// Builds instructions for nodes into one block.
pub(super) struct Builder<'a> {
    pub(super) f: &'a mut Function,
    lf: &'a Lifted,
    plan: &'a Plan,
    pub(super) insts: Vec<Inst>,
    val: BTreeMap<Id, Value>,
    /// The carried coefficient words of the difference tests (header parameters).
    coefs: Vec<Value>,
    /// Elapsed hot iterations since entry or last cold iteration (header parameter when
    /// `plan.has_lazy()`).
    elapsed: Option<Value>,
    /// Building on an edge into the header: addresses are built from the instance.
    edge: bool,
    /// Words of object `.0` whose values live at other offsets of it (`.1`: from, to),
    /// for addresses built from the instance (clocking.md 4.31: a record kept in the
    /// kernel's instance).
    pub(super) moved: Option<(Value, BTreeMap<i64, i64>)>,
}

impl Sink for Builder<'_> {
    type V = Value;

    // TRLC-LINKS: REQ-TC-796
    fn push(&mut self, head: (Opcode, Type), imm: Imm, args: Vec<Value>) -> Value {
        Builder::push(self, head, imm, args)
    }

    // TRLC-LINKS: REQ-TC-796
    /// The value of node `n`: one built before, or a word, constant or outside value
    /// built here.
    fn node(&mut self, n: Id) -> Value {
        if !self.val.contains_key(&n) {
            for k in self.plan.dag.kids(n).to_vec() {
                Sink::node(self, k);
            }
            Builder::node(self, n);
        }
        self.val[&n]
    }

    // TRLC-LINKS: REQ-TC-796
    fn node_ty(&self, n: Id) -> Type {
        self.plan.dag.ty(n)
    }
}

// TRLC-LINKS: REQ-TC-793
/// `SIR_CLOCK_FIRE=1`: the difference tests always fire (every iteration computes the hot
/// values and then runs the original body): the cost of a guard that fires on every sample,
/// for the worst-case rule of firmware builds. A measuring aid; the results do not change.
fn always_fire() -> bool {
    super::settings::on("SIR_CLOCK_FIRE")
}

// TRLC-LINKS: REQ-TC-793
/// Whether the hot path may compute every node of `roots` on every iteration: no integer
/// division (it traps on zero where the original was guarded by a branch).
fn speculable(plan: &Plan, roots: &[Id]) -> bool {
    let dag = &plan.dag;
    dag.cone(roots).into_iter().all(|n| {
        let int = dag.ty(n) != Type::F32;
        !dag.as_op(n)
            .is_some_and(|(i, _)| int && matches!(i.op, Opcode::Div | Opcode::Rem))
    })
}

// TRLC-LINKS: REQ-TC-793, REQ-TC-935, REQ-TC-942
/// The nodes the hot and fast blocks need.
fn hot_roots(plan: &Plan) -> Vec<Id> {
    let mut roots: Vec<Id> = plan.stores.values().chain(&plan.carried).copied().collect();
    roots.extend(plan.outs.iter().flat_map(|(a, v)| [*a, *v]));
    let tests = plan.rows.iter().flatten();
    roots.extend(tests.map(|t| match t {
        Test::Mode(n, _) | Test::Cmp(n) => *n,
    }));
    roots.extend(&plan.test_vals);
    if let Some(&(next, bound)) = plan.deadline.first() {
        roots.push(next);
        roots.push(bound);
    }
    if let Some(budget) = plan.budget {
        roots.push(budget);
    }
    roots
}

// TRLC-LINKS: REQ-TC-942
/// Wraps `to_body` in a [`commit_gate`] when `elapsed` is tracked and lazy words need
/// committing before entering the original body.
fn wrap_lazy_entry(
    (f, lf, plan): (&mut Function, &Lifted, &Plan),
    (elapsed, coefs): (Option<Value>, &[Value]),
    to_body: Target,
) -> Target {
    let has_words = !plan.lazy_counters.is_empty() || !plan.lazy_latches.is_empty();
    let Some(el) = elapsed.filter(|_| has_words) else {
        return to_body;
    };
    let gate = commit_gate((f, lf, plan), (el, coefs), to_body);
    Target {
        block: gate,
        args: Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-793, REQ-TC-942
/// Inserts shadow fixups and lazy-word exit commits on the loop header's exit edge.
fn wire_exits(
    (f, lf, plan): (&mut Function, &Lifted, &Plan),
    (elapsed, coefs): (Option<Value>, &[Value]),
    ran: Option<(Value, bool)>,
) {
    let exit_target = ran
        .and_then(|r| fix_shadows(f, lf, (plan, r)))
        .unwrap_or(Block(lf.l.exit.1 as u32));
    let has_words = !plan.lazy_counters.is_empty() || !plan.lazy_latches.is_empty();
    if let Some(el) = elapsed.filter(|_| has_words) {
        commit_on_exit((f, lf, plan), (el, coefs), exit_target);
    }
}

// TRLC-LINKS: REQ-TC-793, REQ-TC-942
/// Rewrites the loop of `lf` in `f` after `plan`; false (and `f` unchanged) when the hot
/// path cannot be computed unconditionally.
pub(crate) fn emit(f: &mut Function, lf: &Lifted, plan: &Plan) -> bool {
    let roots = hot_roots(plan);
    if !speculable(plan, &roots) {
        return false;
    }
    let ran = shadow_exit_test(f, lf, plan);
    let mut b = Builder::new(f, lf, plan);
    let (guard, stores, back) = b.hot(&roots);
    let (hot_insts, val, coefs, elapsed) = (b.insts, b.val, b.coefs, b.elapsed);
    let fast = f.add_block();
    let hot = f.add_block();
    let blk = f.block_mut(fast);
    (blk.insts, blk.term) = (stores, Term::Br(back));
    enter_through(f, lf, hot);
    let entry = Block(lf.entry as u32);
    let to_body = entry_target(f, lf, hot);
    let to_body = wrap_lazy_entry((f, lf, plan), (elapsed, &coefs), to_body);
    let to_fast = Target {
        block: fast,
        args: Vec::new(),
    };
    let count = f.block_mut(entry).loop_count.take();
    let blk = f.block_mut(hot);
    (blk.insts, blk.term) = (hot_insts, Term::CondBr(guard, to_body, to_fast));
    (blk.prob, blk.loop_count) = (Some(COLD_PROB), count);
    reuse_hot_values(f, lf, (&val, hot));
    wire_exits((f, lf, plan), (elapsed, &coefs), ran);
    true
}

// TRLC-LINKS: REQ-TC-793
/// The header's test on the entry values, computed in the preheader, when there are shadow
/// words: (condition, whether the loop runs when it is true).
fn shadow_exit_test(f: &mut Function, lf: &Lifted, plan: &Plan) -> Option<(Value, bool)> {
    if plan.shadows.is_empty() {
        return None;
    }
    let rp = crate::latch::ran_parts(f, &lf.l)?;
    Some((
        crate::latch::ran_in_preheader(f, &lf.l, &rp),
        rp.enter_on_true,
    ))
}

// TRLC-LINKS: REQ-TC-793
/// An instruction with default flags.
fn plain((op, ty): (Opcode, Type), imm: Imm, (r, args): (Value, Vec<Value>)) -> Inst {
    Inst {
        result: Some(r),
        ty: Some(ty),
        op,
        flags: Flags::default(),
        imm,
        args,
    }
}

// TRLC-LINKS: REQ-TC-793
/// The header's edge into the body, as the hot block's edge to the body.
fn entry_target(f: &Function, lf: &Lifted, hot: Block) -> Target {
    let ts = f.blocks[lf.l.header].term.targets();
    let t = ts.into_iter().find(|t| t.block == hot);
    Target {
        block: Block(lf.entry as u32),
        args: t.map(|t| t.args.clone()).unwrap_or_default(),
    }
}

// TRLC-LINKS: REQ-TC-793
/// Makes the header enter `hot` instead of the body (the edge keeps its arguments for
/// [`entry_target`]; they are cleared once read).
fn enter_through(f: &mut Function, lf: &Lifted, hot: Block) {
    let entry = Block(lf.entry as u32);
    for t in f.blocks[lf.l.header].term.targets_mut() {
        if t.block == entry {
            t.block = hot;
        }
    }
}

// TRLC-LINKS: REQ-TC-793
/// In the original body, every value whose node the hot block computed becomes the hot
/// block's value (the hot block dominates the body), and the header's edge to the hot
/// block loses the arguments that now travel on the hot block's edge to the body.
fn reuse_hot_values(f: &mut Function, lf: &Lifted, (val, hot): (&BTreeMap<Id, Value>, Block)) {
    let same = lf.node_of.iter().filter_map(|(v, n)| {
        let h = *val.get(n)?;
        (h != *v && f.ty(h) == f.ty(*v)).then_some((*v, h))
    });
    let map: BTreeMap<Value, Value> = same.collect();
    apply_subst(f, &map);
    for t in f.blocks[lf.l.header].term.targets_mut() {
        if t.block == hot {
            t.args.clear();
        }
    }
}

// TRLC-LINKS: REQ-TC-793
/// Redirects the header's edge to `out` to go to `gate`, returning the original target.
fn redirect_exit(f: &mut Function, (header, out, gate): (usize, Block, Block)) -> Option<Target> {
    let mut leave = None;
    for t in f.blocks[header].term.targets_mut() {
        if t.block == out {
            leave = Some(std::mem::replace(
                t,
                Target {
                    block: gate,
                    args: Vec::new(),
                },
            ));
        }
    }
    leave
}

// TRLC-LINKS: REQ-TC-793, REQ-TC-942
/// After the loop, if it ran: every shadow word gets its home word's value; returns the
/// gate block inserted on the exit edge (if any).
fn fix_shadows(
    f: &mut Function,
    lf: &Lifted,
    (plan, ran): (&Plan, (Value, bool)),
) -> Option<Block> {
    let (gate, fix) = (f.add_block(), f.add_block());
    let out = Block(lf.l.exit.1 as u32);
    let leave = redirect_exit(f, (lf.l.header, out, gate))?;
    let mut b = Builder::new(f, lf, plan);
    for (shadow, home) in &plan.shadows {
        let ty = lf.word_ty[home];
        let (from, to) = (b.address(home), b.address(shadow));
        let v = b.push((Opcode::Load, ty), Imm::None, vec![from]);
        b.store(to, v);
    }
    let insts = b.insts;
    f.block_mut(fix).insts = insts;
    f.block_mut(fix).term = Term::Br(leave.clone());
    let to_fix = Target {
        block: fix,
        args: Vec::new(),
    };
    f.block_mut(gate).term = if ran.1 {
        Term::CondBr(ran.0, to_fix, leave)
    } else {
        Term::CondBr(ran.0, leave, to_fix)
    };
    Some(gate)
}

// TRLC-LINKS: REQ-TC-942
/// Builds a two-block commit guard (`if elapsed > 0 { commit lazy words }`) branching to
/// `cont`; returns the entry gate block.
fn commit_gate(
    (f, lf, plan): (&mut Function, &Lifted, &Plan),
    (elapsed, coefs): (Value, &[Value]),
    cont: Target,
) -> Block {
    let (gate, body) = (f.add_block(), f.add_block());
    let mut b = Builder {
        f,
        lf,
        plan,
        insts: Vec::new(),
        val: BTreeMap::new(),
        coefs: coefs.to_vec(),
        elapsed: Some(elapsed),
        edge: true,
        moved: None,
    };
    let zero = b.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
    let gt = b.push(
        (Opcode::Cmp, Type::I1),
        Imm::Cond(Cond::Gt),
        vec![elapsed, zero],
    );
    let gate_insts = std::mem::take(&mut b.insts);
    for k in &plan.lazy_counters {
        let a = b.address(k);
        let cur = b.push((Opcode::Load, Type::I32), Imm::None, vec![a]);
        let next = b.push((Opcode::Add, Type::I32), Imm::None, vec![cur, elapsed]);
        b.store(a, next);
    }
    for &(ref k, word_id) in &plan.lazy_latches {
        if let Node::Word(ix) = *plan.dag.node(word_id) {
            let a = b.address(k);
            b.store(a, coefs[ix as usize]);
        }
    }
    let body_insts = b.insts;
    let to_body = Target {
        block: body,
        args: Vec::new(),
    };
    f.block_mut(gate).insts = gate_insts;
    f.block_mut(gate).term = Term::CondBr(gt, to_body, cont.clone());
    f.block_mut(body).insts = body_insts;
    f.block_mut(body).term = Term::Br(cont);
    gate
}

// TRLC-LINKS: REQ-TC-942
/// Inserts [`commit_gate`] on the header's edge to `exit_target` so lazy counters and
/// latches are committed before shadow fixups and loop exit.
fn commit_on_exit(
    (f, lf, plan): (&mut Function, &Lifted, &Plan),
    (elapsed, coefs): (Value, &[Value]),
    exit_target: Block,
) {
    let leave = f.blocks[lf.l.header]
        .term
        .targets()
        .into_iter()
        .find(|t| t.block == exit_target)
        .cloned();
    let Some(leave) = leave else { return };
    let gate = commit_gate((f, lf, plan), (elapsed, coefs), leave);
    redirect_exit(f, (lf.l.header, exit_target, gate));
}

impl<'a> Builder<'a> {
    // TRLC-LINKS: REQ-TC-793
    /// A builder for code inside the loop body (reusing lifted addresses).
    fn new(f: &'a mut Function, lf: &'a Lifted, plan: &'a Plan) -> Builder<'a> {
        Builder {
            f,
            lf,
            plan,
            insts: Vec::new(),
            val: BTreeMap::new(),
            coefs: Vec::new(),
            elapsed: None,
            edge: false,
            moved: None,
        }
    }
    // TRLC-LINKS: REQ-TC-833, REQ-TC-942
    /// A builder for code outside the loop body (before the loop, or after an exact
    /// iteration): every address is built from the instance pointer, every word is read
    /// from memory as it is there.
    pub(super) fn outside(f: &'a mut Function, lf: &'a Lifted, plan: &'a Plan) -> Builder<'a> {
        Builder {
            f,
            lf,
            plan,
            insts: Vec::new(),
            val: BTreeMap::new(),
            coefs: Vec::new(),
            elapsed: None,
            edge: true,
            moved: None,
        }
    }

    // TRLC-LINKS: REQ-TC-1030
    /// Forgets the values built so far: the code that follows is in a block they do not
    /// dominate.
    pub(super) fn forget(&mut self) {
        self.val.clear();
    }

    // TRLC-LINKS: REQ-TC-793
    /// Appends an instruction and returns its result.
    pub(super) fn push(&mut self, (op, ty): (Opcode, Type), imm: Imm, args: Vec<Value>) -> Value {
        let r = self.f.new_value(ty);
        self.insts.push(plain((op, ty), imm, (r, args)));
        r
    }

    // TRLC-LINKS: REQ-TC-793
    pub(super) fn store(&mut self, addr: Value, v: Value) {
        self.insts.push(Inst {
            result: None,
            ty: None,
            op: Opcode::Store,
            flags: Flags::default(),
            imm: Imm::None,
            args: vec![addr, v],
        });
    }

    // TRLC-LINKS: REQ-TC-793
    /// An address of private word `k`: one from outside the body, or built here.
    pub(super) fn address(&mut self, k: &Key) -> Value {
        if let Some(a) = self.lf.addr.get(k).filter(|_| !self.edge) {
            return *a;
        }
        let Root::Val(base) = k.0 else {
            unreachable!("clock: a private word's root is a parameter");
        };
        let at = match &self.moved {
            Some((m, to)) if *m == base => to.get(&k.1).copied().unwrap_or(k.1),
            _ => k.1,
        };
        let off = self.push((Opcode::Const, Type::I32), Imm::Int(at), vec![]);
        let ty = self.f.ty(base);
        self.push((Opcode::PtrAdd, ty), Imm::None, vec![base, off])
    }

    // TRLC-LINKS: REQ-TC-793
    /// The value of node `n` (its operands have values: nodes are built in id order).
    fn node(&mut self, n: Id) {
        let v = match self.plan.dag.node(n).clone() {
            Node::Leaf(v) => v,
            Node::Word(ix) => self.coefs[ix as usize],
            Node::Prev(k) => {
                let a = self.address(&k);
                self.push((Opcode::Load, self.plan.dag.ty(n)), Imm::None, vec![a])
            }
            Node::Op(i, args) => {
                let r = self.f.new_value(self.plan.dag.ty(n));
                let args = args.iter().map(|a| self.val[a]).collect();
                self.insts.push(Inst {
                    result: Some(r),
                    args,
                    ..i
                });
                r
            }
        };
        self.val.insert(n, v);
    }

    // TRLC-LINKS: REQ-TC-792, REQ-TC-935, REQ-TC-942
    /// The guard: some row's tests all hold, a difference test fires, or the counter
    /// deadline fires.
    fn guard(&mut self) -> Value {
        let plan = self.plan;
        let mut any: Option<Value> = None;
        for row in &plan.rows {
            let all = self.row(row);
            any = self.join(Opcode::Or, (any, all));
        }
        let fires = self.difference_tests();
        any = self.join(Opcode::Or, (any, fires));
        let due = self.deadline_test();
        any = self.join(Opcode::Or, (any, due));
        let over = self.budget_test();
        any = self.join(Opcode::Or, (any, over));
        any.unwrap_or_else(|| self.push((Opcode::Const, Type::I1), Imm::Int(0), vec![]))
    }

    // TRLC-LINKS: REQ-TC-793, REQ-TC-942
    /// Builds the hot block's instructions for `roots`: the guard, the fast block's stores
    /// and its edge back to the header.
    fn hot(&mut self, roots: &[Id]) -> (Value, Vec<Inst>, Target) {
        self.coefs = self.carry_coefs();
        for n in self.plan.dag.cone(roots) {
            self.node(n);
        }
        let guard = self.guard();
        let mut stores = self.stores();
        let mut back_args: Vec<Value> = self
            .plan
            .carried
            .iter()
            .map(|n| self.val[n])
            .chain(self.coefs.iter().copied())
            .collect();
        if let Some(el) = self.elapsed {
            let hot = std::mem::take(&mut self.insts);
            let one = self.push((Opcode::Const, Type::I32), Imm::Int(1), vec![]);
            let next = self.push((Opcode::Add, Type::I32), Imm::None, vec![el, one]);
            stores.extend(std::mem::replace(&mut self.insts, hot));
            back_args.push(next);
        }
        let back = Target {
            block: Block(self.lf.l.header as u32),
            args: back_args,
        };
        (guard, stores, back)
    }

    // TRLC-LINKS: REQ-TC-796, REQ-TC-942
    /// One header parameter per coefficient word of the difference tests (plus one `i32`
    /// `elapsed` parameter when `plan.has_lazy()`); every edge into the header that exists
    /// now (from before the loop and from the original body, the cold path) gets the words'
    /// values for the mode words as they are at its source's end (and `0` for `elapsed`).
    fn carry_coefs(&mut self) -> Vec<Value> {
        let plan = self.plan;
        let words: Vec<(&table::Coef, Type)> = plan.coefs().collect();
        let has_lazy = plan.has_lazy();
        if words.is_empty() && !has_lazy {
            return Vec::new();
        }
        let header = Block(self.lf.l.header as u32);
        let enters = |b: &BlockData| b.term.targets().iter().any(|t| t.block == header);
        let sources: Vec<usize> = (0..self.f.blocks.len())
            .filter(|b| enters(&self.f.blocks[*b]))
            .collect();
        self.edge = true;
        for b in sources {
            let mut vals: Vec<Value> = words
                .iter()
                .map(|(c, _)| table::coef_value(self, c))
                .collect();
            if has_lazy {
                vals.push(self.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]));
            }
            self.val.clear();
            self.f.blocks[b].insts.append(&mut self.insts);
            let ts = self.f.blocks[b].term.targets_mut();
            let to_header = ts.into_iter().filter(|t| t.block == header);
            to_header.for_each(|t| t.args.extend(&vals));
        }
        self.edge = false;
        let tys: Vec<Type> = words.iter().map(|w| w.1).collect();
        let coefs = tys
            .into_iter()
            .map(|ty| self.f.add_param(header, ty))
            .collect();
        if has_lazy {
            self.elapsed = Some(self.f.add_param(header, Type::I32));
        }
        coefs
    }

    // TRLC-LINKS: REQ-TC-796
    /// Whether a difference test fires: the least difference is not above zero.
    fn difference_tests(&mut self) -> Option<Value> {
        let ds: Vec<Value> = self.plan.test_vals.iter().map(|n| self.val[n]).collect();
        if ds.is_empty() {
            return None;
        }
        let mut quiet = table::quiet(self, &ds);
        if always_fire() {
            // Never quiet: nothing is above infinity. (Not a constant: the passes after
            // this one would remove the hot path.)
            let inf = self.push((Opcode::Const, Type::F32), Imm::Int(0x7F80_0000), vec![]);
            let gt = Imm::Cond(Cond::Gt);
            quiet = self.push((Opcode::Cmp, Type::I1), gt, vec![ds[0], inf]);
        }
        Some(self.push((Opcode::Not, Type::I1), Imm::None, vec![quiet]))
    }

    // TRLC-LINKS: REQ-TC-935
    /// Whether the counter deadline fires: `K - next <= 0` (signed `i32`) for one
    /// stepping counter. With `SIR_CLOCK_FIRE=1` and no difference tests, fires on every
    /// iteration (`d <= d`).
    fn deadline_test(&mut self) -> Option<Value> {
        let &(next, bound) = self.plan.deadline.first()?;
        let (k, n) = (self.val[&bound], self.val[&next]);
        let d = self.push((Opcode::Sub, Type::I32), Imm::None, vec![k, n]);
        if always_fire() && self.plan.test_vals.is_empty() {
            return Some(self.push((Opcode::Cmp, Type::I1), Imm::Cond(Cond::Le), vec![d, d]));
        }
        let zero = self.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
        Some(self.push((Opcode::Cmp, Type::I1), Imm::Cond(Cond::Le), vec![d, zero]))
    }

    // TRLC-LINKS: REQ-TC-942
    /// Whether the carried segment budget has expired (`elapsed >= budget`).
    fn budget_test(&mut self) -> Option<Value> {
        let bnode = self.plan.budget?;
        let el = self.elapsed?;
        let bval = self.val[&bnode];
        if always_fire() && self.plan.test_vals.is_empty() {
            return Some(self.push((Opcode::Cmp, Type::I1), Imm::Cond(Cond::Le), vec![el, el]));
        }
        Some(self.push((Opcode::Cmp, Type::I1), Imm::Cond(Cond::Ge), vec![el, bval]))
    }

    // TRLC-LINKS: REQ-TC-792
    /// The conjunction of a row's tests (`None` for a row without tests).
    fn row(&mut self, row: &[Test]) -> Option<Value> {
        let mut all: Option<Value> = None;
        for t in row {
            let v = self.test(*t);
            all = self.join(Opcode::And, (all, Some(v)));
        }
        all
    }

    // TRLC-LINKS: REQ-TC-792
    /// `a op b` on `i1` values, where a missing side is the other one.
    fn join(&mut self, op: Opcode, (a, b): (Option<Value>, Option<Value>)) -> Option<Value> {
        match (a, b) {
            (Some(a), Some(b)) => Some(self.push((op, Type::I1), Imm::None, vec![a, b])),
            (a, b) => a.or(b),
        }
    }

    // TRLC-LINKS: REQ-TC-792
    /// One test of a row as an `i1` value.
    fn test(&mut self, t: Test) -> Value {
        match t {
            Test::Cmp(n) => self.val[&n],
            Test::Mode(n, pos) => {
                let ty = self.plan.dag.ty(n);
                let zero = self.push((Opcode::Const, ty), Imm::Int(0), vec![]);
                let c = if pos { Cond::Ne } else { Cond::Eq };
                let w = self.val[&n];
                self.push((Opcode::Cmp, Type::I1), Imm::Cond(c), vec![w, zero])
            }
        }
    }

    // TRLC-LINKS: REQ-TC-793
    /// The fast block's stores: the hot values of the private words, then the other
    /// stores in their order.
    fn stores(&mut self) -> Vec<Inst> {
        let hot = std::mem::take(&mut self.insts);
        for (k, n) in &self.plan.stores {
            let a = self.address(k);
            self.store(a, self.val[n]);
        }
        for (o, (a, v)) in self.lf.outs.iter().zip(&self.plan.outs) {
            self.insts.push(Inst {
                args: vec![self.val[a], self.val[v]],
                ..o.store.clone()
            });
        }
        std::mem::replace(&mut self.insts, hot)
    }
}

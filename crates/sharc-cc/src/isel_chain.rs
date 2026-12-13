// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Flag chains: an `i1` tree of `and` and `not` over compares (sir `boolarith` turns the
//! 0/1 products of generated C into such trees) is computed into one register with a
//! compare and one conditional instruction per term, instead of materialising every
//! compare (`d = 0; COMP; IF cc d = d + 1`) and combining the 0/1 values:
//!
//! ```text
//! d = 0;  COMP(x1, y1);  IF cc1 d = d + 1;     first compare
//!         COMP(x2, y2);  IF NOT cc2 d = d - d; every further compare (and)
//! ```
//!
//! `not c` of a compare uses the complementary condition (SHARC conditions come in exact
//! complementary pairs, PGR table 4-37, also after an unordered float compare). Other `i1`
//! terms of the tree start the register (`d = t`) or are combined with `AND`.

use super::*;

/// A term of a chain.
#[derive(Clone, Debug)]
pub(super) enum Leaf {
    /// A compare (condition, operands), negated if the flag is set.
    Cmp(Cond, Value, Value, bool),
    /// Any other `i1` value, already in a register.
    Reg(Value),
}

/// The chains of the block being selected.
#[derive(Default)]
pub(super) struct Chains {
    /// Root value -> its terms in order.
    roots: BTreeMap<Value, Vec<Leaf>>,
    /// Compares, `and`s and `not`s folded into a root: not selected on their own.
    inner: BTreeSet<Value>,
}

/// A walk over one chain: the block, its absorbable values (value -> index: used once, by
/// a chain node, not deferred, a compare or a node itself) and what the walk found.
struct Walk<'b> {
    bd: &'b sir::BlockData,
    abs: BTreeMap<Value, usize>,
    leaves: Vec<Leaf>,
    inner: Vec<Value>,
}

// TRLC-LINKS: REQ-TC-134
/// An `and` or `not` of `i1` values.
fn is_node(i: &Inst) -> bool {
    matches!(i.op, Opcode::And | Opcode::Not) && i.ty == Some(Type::I1)
}

impl<'b> Walk<'b> {
    // TRLC-LINKS: REQ-TC-134
    /// The instruction defining an absorbable `v`.
    fn absorbed(&self, v: Value) -> Option<&'b Inst> {
        let bd = self.bd;
        self.abs.get(&v).map(|k| &bd.insts[*k])
    }

    // TRLC-LINKS: REQ-TC-134
    /// The compare defining an absorbable `v`.
    fn cmp_of(&self, v: Value) -> Option<&'b Inst> {
        self.absorbed(v).filter(|j| j.op == Opcode::Cmp)
    }

    // TRLC-LINKS: REQ-TC-134
    /// The terms of node `i`, and the values folded into it.
    fn node(&mut self, i: &'b Inst) {
        if i.op == Opcode::Not {
            // not (cmp): the complementary condition.
            if let Some(j) = self.cmp_of(i.args[0]) {
                self.inner.push(i.args[0]);
                self.leaves.push(cmp_leaf(j, true));
            }
            return;
        }
        for a in &i.args {
            self.arg(*a);
        }
    }

    // TRLC-LINKS: REQ-TC-134
    /// One operand `a` of an `and`: a term, or a node folded in.
    fn arg(&mut self, a: Value) {
        let Some(j) = self.absorbed(a) else {
            self.leaves.push(Leaf::Reg(a));
            return;
        };
        let not_cmp = j.op == Opcode::Not && self.cmp_of(j.args[0]).is_some();
        match j.op {
            Opcode::Cmp => {
                self.inner.push(a);
                self.leaves.push(cmp_leaf(j, false));
            }
            Opcode::And => {
                self.inner.push(a);
                self.node(j);
            }
            _ if not_cmp => {
                self.inner.push(a);
                self.node(j);
            }
            _ => self.leaves.push(Leaf::Reg(a)),
        }
    }
}

impl Sel<'_> {
    // TRLC-LINKS: REQ-TC-134
    /// Finds the chains of block `bd`: roots are `and`/`not` of `i1` values that are not
    /// themselves the only operand use of another chain node of this block; a node or
    /// compare joins its user's chain when its only use is there (same block, earlier).
    pub(super) fn find_chains(&mut self, bd: &sir::BlockData) {
        self.chains = Chains::default();
        let mut w = Walk {
            bd,
            abs: self.absorbable(bd),
            leaves: Vec::new(),
            inner: Vec::new(),
        };
        let mut taken: BTreeSet<Value> = BTreeSet::new();
        for i in bd.insts.iter().rev() {
            let Some(r) = i.result.filter(|r| is_node(i) && !taken.contains(r)) else {
                continue;
            };
            w.node(i);
            let (leaves, inner) = (std::mem::take(&mut w.leaves), std::mem::take(&mut w.inner));
            if leaves.iter().any(|l| matches!(l, Leaf::Cmp(..))) {
                taken.extend(inner.iter().copied());
                self.chains.inner.extend(inner);
                self.chains.roots.insert(r, leaves);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-134
    /// The values of `bd` a chain may absorb: compares and chain nodes used once and not
    /// deferred to a select or branch.
    fn absorbable(&self, bd: &sir::BlockData) -> BTreeMap<Value, usize> {
        bd.insts
            .iter()
            .enumerate()
            .filter(|(_, i)| is_node(i) || i.op == Opcode::Cmp)
            .filter_map(|(k, i)| Some((i.result?, k)))
            .filter(|(v, _)| self.uses.get(v) == Some(&1) && !self.deferred.contains_key(v))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-134
    /// Whether `v` is computed by a chain (selected by [`Sel::chain`]) or folded into one.
    pub(super) fn chain_inner(&self, v: Value) -> bool {
        self.chains.inner.contains(&v)
    }

    // TRLC-LINKS: REQ-TC-134
    /// Selects the chain rooted at `r`, if there is one.
    pub(super) fn chain(&mut self, r: Value) -> bool {
        let Some(leaves) = self.chains.roots.get(&r).cloned() else {
            return false;
        };
        let d = self.r();
        // Register terms first (no flags involved), then the compares.
        let (regs, cmps): (Vec<Leaf>, Vec<Leaf>) =
            leaves.into_iter().partition(|l| matches!(l, Leaf::Reg(_)));
        for (n, l) in regs.into_iter().chain(cmps).enumerate() {
            self.chain_term(d, l, n > 0);
        }
        self.set(r, VR::One(d));
        true
    }

    // TRLC-LINKS: REQ-TC-134
    /// One term of chain `d` (`started`: not the first).
    fn chain_term(&mut self, d: Reg, l: Leaf, started: bool) {
        match l {
            Leaf::Reg(v) => self.chain_reg(d, v, started),
            Leaf::Cmp(c, a, b, neg) => self.chain_cmp(d, (c, a, b, neg), started),
        }
    }

    // TRLC-LINKS: REQ-TC-134
    /// A register term of chain `d`: its start (`d = v`) or `d = d AND v`.
    fn chain_reg(&mut self, d: Reg, v: Value, started: bool) {
        let x = self.one(v);
        if started {
            self.comp(Comp::Op2(Op2::And, d, d, x));
        } else {
            self.emit(MI::Mov(None, d, x));
        }
    }

    // TRLC-LINKS: REQ-TC-134
    /// A compare term of chain `d`: its start (`d = 0; COMP; IF cc d = d + 1`) or
    /// `COMP; IF NOT cc d = d - d`.
    fn chain_cmp(&mut self, d: Reg, (c, a, b, neg): (Cond, Value, Value, bool), started: bool) {
        if !started {
            self.emit(MI::Li(d, mir::Imm::Num(0)));
        }
        let cc = self.compare(c, a, b);
        // The condition under which the term holds.
        let holds = if neg { cc.invert() } else { cc };
        if started {
            self.emit(MI::Comp(Some(holds.invert()), Comp::Op2(Op2::Sub, d, d, d)));
        } else {
            self.emit(MI::Comp(Some(holds), Comp::Op1(Op1::Inc, d, d)));
        }
    }
}

// TRLC-LINKS: REQ-TC-134
fn cmp_leaf(i: &Inst, neg: bool) -> Leaf {
    let sir::Imm::Cond(c) = i.imm else {
        unreachable!("compare without condition")
    };
    Leaf::Cmp(c, i.args[0], i.args[1], neg)
}

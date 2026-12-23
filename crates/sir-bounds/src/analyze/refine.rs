// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! Refinement: what a branch condition tells about the compared values on each edge, and
//! the decision of a compare when the ranges settle it.

use sir::{Cond, Imm, Inst, Opcode, Type, Value};

use super::intops::int_op;
use super::{is_intlike, lookv, Analyzer, St, Vals, SYMKEY};
use crate::dom::*;

/// A compare a branch tests: operands, the condition on the edge, the compare's block.
#[derive(Clone, Copy)]
struct Test {
    fi: usize,
    x: Value,
    y: Value,
    cond: Cond,
    b: usize,
}

// TRLC-LINKS: REQ-TC-120
/// The pointer after a null test: non-null on the `!=` edge, null on the `==` edge;
/// `None` when the edge is infeasible.
fn null_tested(mut q: Ptr, nonnull: bool) -> Option<Ptr> {
    if nonnull {
        q.null = false;
        return (!q.is_bot()).then_some(q);
    }
    if !q.null && !q.any {
        return None;
    }
    Some(Ptr::null())
}

// TRLC-LINKS: REQ-TC-120
fn set_ub(i: &mut Int, s: Option<Sym>, c: i128) {
    if let (None, Some(s)) = (i.ub, s) {
        i.ub = Some((s, c));
    }
}

// TRLC-LINKS: REQ-TC-120
fn set_lb(i: &mut Int, s: Option<Sym>, c: i128) {
    if let (None, Some(s)) = (i.lb, s) {
        i.lb = Some((s, c));
    }
}

// TRLC-LINKS: REQ-TC-120
/// The single target of a pointer that is neither null nor of unknown origin.
fn single_offset(p: &Ptr) -> Option<(RegionId, &Int)> {
    if p.targets.len() != 1 || p.null || p.any {
        return None;
    }
    p.targets.iter().next().map(|(r, o)| (*r, o))
}

// TRLC-LINKS: REQ-TC-120
/// Two pointers compared: offsets refined in one region, or a test against null.
fn refine_ptrs(t: &Test, (p, q): (&Ptr, &Ptr), st: &mut St) -> bool {
    match (single_offset(p), single_offset(q)) {
        (Some(a), Some(b)) => same_region_offsets(t, ((p, a), (q, b)), st),
        _ if q.targets.is_empty() && q.null && !q.any => null_compare(t, p, st),
        _ => true,
    }
}

/// A pointer with its only region and the offset there.
type Placed<'a> = (&'a Ptr, (RegionId, &'a Int));

// TRLC-LINKS: REQ-TC-120
/// Two pointers into the same single region: their offsets compared.
fn same_region_offsets(
    t: &Test,
    ((p, (rp, op)), (q, (rq, oq))): (Placed, Placed),
    st: &mut St,
) -> bool {
    if rp != rq {
        return true;
    }
    let (na, nb) = refine_pair(op, oq, t.cond);
    if na.is_bot() || nb.is_bot() {
        return false;
    }
    let (mut np, mut nq) = (p.clone(), q.clone());
    np.targets.insert(rp, na);
    nq.targets.insert(rq, nb);
    st.insert(t.x, AbsVal::Ptr(np));
    st.insert(t.y, AbsVal::Ptr(nq));
    true
}

// TRLC-LINKS: REQ-TC-120
/// `p ==/!= null`.
fn null_compare(t: &Test, p: &Ptr, st: &mut St) -> bool {
    match t.cond {
        Cond::Ne => {
            let mut np = p.clone();
            np.null = false;
            if np.is_bot() {
                return false;
            }
            st.insert(t.x, AbsVal::Ptr(np));
        }
        Cond::Eq => {
            if !p.null && !p.any {
                return false;
            }
            st.insert(t.x, AbsVal::Ptr(Ptr::null()));
        }
        _ => {}
    }
    true
}

// TRLC-LINKS: REQ-TC-120
/// Whether two instructions are the same side-effect-free integer operation (opcode, type,
/// immediate and arity; the operands are compared by the caller).
fn same_operation(x: &Inst, y: &Inst) -> bool {
    let pure = matches!(
        x.op,
        Opcode::Const
            | Opcode::Add
            | Opcode::Sub
            | Opcode::Mul
            | Opcode::And
            | Opcode::Or
            | Opcode::Shl
            | Opcode::Shr
            | Opcode::Conv
    );
    pure && (x.op, x.ty, &x.imm, x.args.len()) == (y.op, y.ty, &y.imm, y.args.len())
}

impl Analyzer<'_> {
    // TRLC-LINKS: REQ-TC-120
    /// The compare that defines branch condition `c`, with the condition on the edge where
    /// `c == truth` (integers and pointers only).
    fn test_of(&self, fi: usize, c: Value, truth: bool) -> Option<Test> {
        let (b, i) = self.defs[fi][c.0 as usize]?;
        let f = &self.m.funcs[fi];
        let inst = &f.blocks[b].insts[i];
        if inst.op != Opcode::Cmp {
            return None;
        }
        let Imm::Cond(cond) = inst.imm else {
            return None;
        };
        let (x, y) = (inst.args[0], inst.args[1]);
        let ty = f.ty(x);
        if ty.is_float() || !(is_intlike(ty) || matches!(ty, Type::Ptr(_))) {
            return None;
        }
        let cond = if truth { cond } else { cond.invert() };
        Some(Test { fi, x, y, cond, b })
    }

    // TRLC-LINKS: REQ-TC-120
    /// Refines the values compared by condition `c` for the edge where `c == truth`.
    /// Returns false if the edge is infeasible.
    pub(super) fn refine_cond(
        &self,
        (fi, c, truth): (usize, Value, bool),
        env: &[AbsVal],
        st: &mut St,
    ) -> bool {
        let Some(t) = self.test_of(fi, c, truth) else {
            return true;
        };
        let (vx, vy) = (lookv(env, st, t.x), lookv(env, st, t.y));
        if let Some(ok) = self.refine_null(&t, (&vx, &vy), (env, &mut *st)) {
            return ok;
        }
        match (&vx, &vy) {
            (AbsVal::Int(a), AbsVal::Int(bb)) => self.refine_ints(&t, (a, bb), (env, st)),
            (AbsVal::Ptr(p), AbsVal::Ptr(q)) => refine_ptrs(&t, (p, q), st),
            _ => true,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The value of arm `v` of a select on condition `c`, where `c == truth`: refined when
    /// `v` is an integer operand of the compare that defines `c`; bottom when the arm is
    /// infeasible.
    pub(super) fn select_arm(
        &self,
        (fi, c, truth): (usize, Value, bool),
        v: Value,
        vals: Vals,
    ) -> AbsVal {
        let val = vals.get(v);
        let Some(t) = self.test_of(fi, c, truth) else {
            return val;
        };
        let (AbsVal::Int(a), AbsVal::Int(b)) = (vals.get(t.x), vals.get(t.y)) else {
            return val;
        };
        let (na, nb) = refine_pair(&a, &b, t.cond);
        if na.is_bot() || nb.is_bot() {
            return AbsVal::Bot;
        }
        let of = |w: Value| match () {
            _ if self.same_value((fi, 4), (w, t.x)) => Some(&na),
            _ if self.same_value((fi, 4), (w, t.y)) => Some(&nb),
            _ => None,
        };
        if let Some(r) = of(v) {
            return AbsVal::Int(r.clone());
        }
        self.shifted_arm((fi, v), vals, &of).unwrap_or(val)
    }

    // TRLC-LINKS: REQ-TC-120
    /// Arm `v = w + c` or `w - c` of a select, `w` a compared value with refined range
    /// `of(w)`: the refined range moved by `c`.
    fn shifted_arm<'r>(
        &self,
        (fi, v): (usize, Value),
        vals: Vals,
        of: &dyn Fn(Value) -> Option<&'r Int>,
    ) -> Option<AbsVal> {
        let d = self.def_of(fi, v)?;
        if !matches!(d.op, Opcode::Add | Opcode::Sub) {
            return None;
        }
        let w = of(d.args[0])?;
        let c = vals.get(d.args[1]).as_int()?.as_const()?;
        let r = int_op((d.op, d.ty?), &[w.clone(), Int::konst(c)], &self.syms);
        Some(AbsVal::Int(r))
    }

    // TRLC-LINKS: REQ-TC-120
    /// Whether `a` and `b` are the same value: one value, or the same pure integer operation
    /// of the same values (`x + 1` computed twice, as a select's arm and in its compare), up
    /// to `depth` operations deep.
    fn same_value(&self, (fi, depth): (usize, u32), (a, b): (Value, Value)) -> bool {
        if a == b {
            return true;
        }
        let (Some(x), Some(y)) = (self.def_of(fi, a), self.def_of(fi, b)) else {
            return false;
        };
        if depth == 0 || !same_operation(x, y) {
            return false;
        }
        let mut pairs = x.args.iter().zip(&y.args);
        pairs.all(|(p, q)| self.same_value((fi, depth - 1), (*p, *q)))
    }

    // TRLC-LINKS: REQ-TC-120
    /// A pointer (or a pointer cast to an integer, which keeps its provenance) compared
    /// with 0: the null test. `None` when the compare is no null test.
    fn refine_null(
        &self,
        t: &Test,
        (vx, vy): (&AbsVal, &AbsVal),
        (env, st): (&[AbsVal], &mut St),
    ) -> Option<bool> {
        if !matches!(t.cond, Cond::Eq | Cond::Ne) {
            return None;
        }
        let zero = |v: &AbsVal| match v {
            AbsVal::Int(i) => i.as_const() == Some(0),
            AbsVal::Ptr(p) => p.only_null(),
            _ => false,
        };
        let (pv, _, _) = [(t.x, vx, vy), (t.y, vy, vx)]
            .into_iter()
            .find(|(_, pval, other)| matches!(pval, AbsVal::Ptr(_)) && zero(other))?;
        Some(self.null_test(t, pv, (env, st)))
    }

    // TRLC-LINKS: REQ-TC-120
    /// The value tested and the pointer it was cast from: non-null or null on the edge,
    /// and so is the word the pointer was loaded from.
    fn null_test(&self, t: &Test, pv: Value, (env, st): (&[AbsVal], &mut St)) -> bool {
        let mut vals = vec![pv];
        vals.extend(self.ptr_cast_source(t.fi, pv));
        let nonnull = t.cond == Cond::Ne;
        for v in vals {
            let AbsVal::Ptr(q) = lookv(env, st, v) else {
                continue;
            };
            let Some(q) = null_tested(q, nonnull) else {
                return false;
            };
            if let Some(key) = self.loaded_key(t.fi, v, Vals { env, st }) {
                st.insert(key, AbsVal::Ptr(q.clone()));
            }
            st.insert(v, AbsVal::Ptr(q));
        }
        true
    }

    // TRLC-LINKS: REQ-TC-120
    /// The memory word `v` was loaded from (a non-volatile load), as a refinement key.
    fn loaded_key(&self, fi: usize, v: Value, vals: Vals) -> Option<Value> {
        let d = self.def_of(fi, v)?;
        if d.op != Opcode::Load || d.flags.vol {
            return None;
        }
        self.mem_key(fi, d.args[0], vals)
    }

    // TRLC-LINKS: REQ-TC-120
    /// Two integers compared: both refined (also relationally, against values that keep
    /// one value per activation), and the facts that follow from them.
    fn refine_ints(
        &self,
        t: &Test,
        (a, bb): (&Int, &Int),
        (env, st): (&[AbsVal], &mut St),
    ) -> bool {
        let (mut na, mut nb) = refine_pair(a, bb, t.cond);
        if na.is_bot() || nb.is_bot() {
            return false;
        }
        self.relate(t, (&mut na, &mut nb));
        for (orig, new) in [(a, &na), (bb, &nb)] {
            self.note_sym_range(orig, new, st);
        }
        self.apply_conds((t.fi, t.b), (t.x, &na), st);
        self.apply_conds((t.fi, t.b), (t.y, &nb), st);
        self.set_refined((t.fi, t.x, 0), AbsVal::Int(na), (env, &mut *st));
        self.set_refined((t.fi, t.y, 0), AbsVal::Int(nb), (env, st));
        true
    }

    // TRLC-LINKS: REQ-TC-120
    /// Relational facts: `x < y` bounds x by y's symbol and y by x's.
    fn relate(&self, t: &Test, (na, nb): (&mut Int, &mut Int)) {
        let sx = self.lsyms[t.fi].get(&t.x.0).copied();
        let sy = self.lsyms[t.fi].get(&t.y.0).copied();
        let (k_lt, k_le) = (1i128, 0i128);
        match t.cond {
            Cond::Lt => {
                set_ub(na, sy, -k_lt);
                set_lb(nb, sx, k_lt);
            }
            Cond::Le => {
                set_ub(na, sy, k_le);
                set_lb(nb, sx, k_le);
            }
            Cond::Gt => {
                set_lb(na, sy, k_lt);
                set_ub(nb, sx, -k_lt);
            }
            Cond::Ge => {
                set_lb(na, sy, k_le);
                set_ub(nb, sx, k_le);
            }
            _ => {}
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// A value equal to an entry symbol was refined: the symbol's range on this path.
    fn note_sym_range(&self, orig: &Int, new: &Int, st: &mut St) {
        let Some(s) = self.exact_sym(orig) else {
            return;
        };
        let k = Value(SYMKEY | s);
        let mut r = new.clone();
        if let Some(AbsVal::Int(old)) = st.get(&k) {
            r = r.clamp(old.lo, old.hi);
        }
        st.insert(k, AbsVal::Int(r));
    }

    // TRLC-LINKS: REQ-TC-120
    /// Records a refined value and pushes it back through simple definitions
    /// (`conv`/`bitcast` between integers, `add`/`sub` of a constant).
    fn set_refined(
        &self,
        (fi, v, depth): (usize, Value, u32),
        val: AbsVal,
        (env, st): (&[AbsVal], &mut St),
    ) {
        st.insert(v, val.clone());
        if depth > 3 {
            return;
        }
        let Some(inst) = self.def_of(fi, v) else {
            return;
        };
        let AbsVal::Int(r) = &val else { return };
        let vals = Vals { env, st };
        let back = match inst.op {
            Opcode::Load => {
                if let Some(k) = self.loaded_key(fi, v, vals) {
                    st.insert(k, val.clone());
                }
                None
            }
            Opcode::Conv | Opcode::Bitcast if inst.args.len() == 1 => {
                self.conv_back((fi, v), (inst, r), vals)
            }
            Opcode::Add | Opcode::Sub if inst.ty.is_some_and(is_intlike) => {
                offset_back(inst, r, vals)
            }
            _ => None,
        };
        if let Some((x, n)) = back {
            self.set_refined((fi, x, depth + 1), AbsVal::Int(n), (env, st));
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// `v = conv x`: x refined when its whole range converts without wrapping.
    fn conv_back(
        &self,
        (fi, v): (usize, Value),
        (inst, r): (&Inst, &Int),
        vals: Vals,
    ) -> Option<(Value, Int)> {
        let f = &self.m.funcs[fi];
        let x = inst.args[0];
        if !is_intlike(f.ty(x)) {
            return None;
        }
        let AbsVal::Int(xi) = vals.get(x) else {
            return None;
        };
        let (lo, hi) = type_range(f.ty(v));
        if xi.lo < lo || xi.hi > hi {
            return None;
        }
        let mut n = xi.clamp(r.lo, r.hi);
        n.ub = n.ub.or(r.ub);
        n.lb = n.lb.or(r.lb);
        Some((x, n))
    }
}

// TRLC-LINKS: REQ-TC-120
/// `r = x + k` exactly (no wrap) when x + k stays in the type: x refined to `r - k`.
fn offset_back(inst: &Inst, r: &Int, vals: Vals) -> Option<(Value, Int)> {
    let (x, y) = (inst.args[0], inst.args[1]);
    let (AbsVal::Int(xi), AbsVal::Int(yi)) = (vals.get(x), vals.get(y)) else {
        return None;
    };
    let k = yi.as_const()?;
    let k = if inst.op == Opcode::Sub { -k } else { k };
    let (lo, hi) = type_range(inst.ty.unwrap());
    if xi.lo + k < lo || xi.hi + k > hi {
        return None;
    }
    let mut n = xi.clamp(r.lo - k, r.hi - k);
    n.ub = r.ub.map(|(s, c)| (s, c - k)).or(n.ub);
    n.lb = r.lb.map(|(s, c)| (s, c - k)).or(n.lb);
    Some((x, n))
}

// TRLC-LINKS: REQ-TC-120
/// `a < b` (`k = 1`) or `a <= b` (`k = 0`): both refined, with symbolic bounds.
fn refine_le(a: &Int, b: &Int, k: i128) -> (Int, Int) {
    (below(a, b, k), above(a, b, k))
}

// TRLC-LINKS: REQ-TC-120
/// `a` where `a < b` (`k = 1`) or `a <= b` (`k = 0`).
fn below(a: &Int, b: &Int, k: i128) -> Int {
    let mut na = a.clamp(i128::MIN, b.hi - k);
    if let (false, Some((s, d))) = (na.is_bot(), b.ub) {
        na.ub = Some(match na.ub {
            Some((t, e)) if t == s => (s, e.min(d - k)),
            _ => (s, d - k),
        });
    }
    na
}

// TRLC-LINKS: REQ-TC-120
/// `b` where `a < b` (`k = 1`) or `a <= b` (`k = 0`).
fn above(a: &Int, b: &Int, k: i128) -> Int {
    let mut nb = b.clamp(a.lo + k, i128::MAX);
    if let (false, Some((s, d))) = (nb.is_bot(), a.lb) {
        nb.lb = Some(match nb.lb {
            Some((t, e)) if t == s => (s, e.max(d + k)),
            _ => (s, d + k),
        });
    }
    nb
}

// TRLC-LINKS: REQ-TC-120
/// `x` where `x == y`.
fn meet_eq(x: &Int, y: &Int) -> Int {
    let mut r = x.clamp(x.lo.max(y.lo), x.hi.min(y.hi));
    if let (Some(xs), Some(ys)) = (x.values(), y.values()) {
        r = Int::from_set(xs.iter().copied().filter(|v| ys.contains(v)).collect());
    }
    if !r.is_bot() {
        r.ub = x.ub.or(y.ub);
        r.lb = x.lb.or(y.lb);
    }
    r
}

// TRLC-LINKS: REQ-TC-120
/// `x` where `x != k` (only at an end of the range or in a set).
fn drop_value(x: &Int, k: Option<i128>) -> Int {
    let Some(k) = k else { return x.clone() };
    let mut r = if let Some(v) = x.values() {
        Int::from_set(v.iter().copied().filter(|z| *z != k).collect())
    } else if x.lo == k {
        x.clamp(k + 1, x.hi)
    } else if x.hi == k {
        x.clamp(x.lo, k - 1)
    } else {
        return x.clone();
    };
    if !r.is_bot() {
        r.ub = x.ub;
        r.lb = x.lb;
    }
    r
}

// TRLC-LINKS: REQ-TC-120
/// Refines `a` and `b` under `a cond b`.
pub(super) fn refine_pair(a: &Int, b: &Int, c: Cond) -> (Int, Int) {
    match c {
        Cond::Lt => refine_le(a, b, 1),
        Cond::Le => refine_le(a, b, 0),
        Cond::Gt | Cond::Ge => {
            let (nb, na) = refine_pair(b, a, c.swap());
            (na, nb)
        }
        Cond::Eq => (meet_eq(a, b), meet_eq(b, a)),
        Cond::Ne => (drop_value(a, b.as_const()), drop_value(b, a.as_const())),
    }
}

// TRLC-LINKS: REQ-TC-120
/// Whether `a < b` is settled by the ranges (or a symbolic bound).
fn less(a: &Int, b: &Int) -> Option<bool> {
    if a.hi < b.lo {
        return Some(true);
    }
    if a.lo >= b.hi {
        return Some(false);
    }
    let (Some((s, c1)), Some((u, d))) = (a.ub, b.lb) else {
        return None;
    };
    (s == u && c1 < d).then_some(true)
}

// TRLC-LINKS: REQ-TC-120
/// Whether `x == y` is settled by the ranges or sets.
fn equal(x: &Int, y: &Int) -> Option<bool> {
    if x.as_const().is_some() && x.as_const() == y.as_const() {
        return Some(true);
    }
    if x.hi < y.lo || y.hi < x.lo {
        return Some(false);
    }
    let (Some(a), Some(b)) = (x.values(), y.values()) else {
        return None;
    };
    (!a.iter().any(|v| b.contains(v))).then_some(false)
}

// TRLC-LINKS: REQ-TC-120
/// The result of a compare when decidable.
pub(super) fn decide(x: &Int, y: &Int, c: Cond) -> Int {
    let r = match c {
        Cond::Lt => less(x, y),
        Cond::Gt => less(y, x),
        Cond::Le => less(y, x).map(|b| !b),
        Cond::Ge => less(x, y).map(|b| !b),
        Cond::Eq => equal(x, y),
        Cond::Ne => equal(x, y).map(|b| !b),
    };
    truth(r)
}

// TRLC-LINKS: REQ-TC-120
/// A settled compare as 1 or 0, else either.
fn truth(r: Option<bool>) -> Int {
    match r {
        Some(true) => Int::konst(1),
        Some(false) => Int::konst(0),
        None => Int::range(0, 1),
    }
}

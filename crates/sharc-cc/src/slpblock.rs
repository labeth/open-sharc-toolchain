// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Lane pairing of straight-line code (superword-level parallelism inside a block, Larsen and
//! Amarasinghe, PLDI 2000): where a run of straight-line operations computes two isomorphic,
//! independent results, for example two bands of a Faust filter bank whose state words lie
//! side by side (the Faust SIR backend's interleaved lane pairs, `lanes .. stride 2`), lane 0
//! runs in PEx on the R registers and lane 1 in PEy on the S registers (PGR 3-40..3-42) inside
//! a SIMD region of the run, while the rest of the run stays SISD.
//!
//! Unlike [`crate::slp`], which needs a whole hardware-loop body of lanes and shared
//! operations, only the paired operations move: the run is reordered into the operations that
//! do not depend on the region, the region, then the operations that do (convexity in the
//! run's dependence graph,
//! [`crate::sched::straight_deps`]). Each lane executes exactly its own operations in their
//! original order, so the result is bit-exact without `-ffast-math`.
//!
//! ```text
//!     v = a (a pair input (a, b) whose lane 0 register pairs with others too)
//!     SimdOn: Sv = Rb, Sc = Rc (shared inputs);  BIT SET MODE1 PEYEN;  NOP
//!     lane 0 operations on the pair registers (lane 1's removed; a load or store at word o
//!     moves word o + 1 for PEy, PGR table 6-4)
//!     BIT CLR MODE1 PEYEN;  NOP
//!     x1 = Sx0 (lane 1 values used outside the region)
//! ```
//!
//! PEy values live only between the region's `SimdOn` and its read-backs, so no S half
//! crosses SISD code, a spill or a call. Every region is checked by translation validation
//! ([`crate::slp_tv::check_straight`]) before it replaces the run.
//!
//! Research note: compiler-ideas/faustsimd/DESIGN.md (agent/faustsimd).

use crate::mir::{Addr, Class, Comp, MFunc, Op2, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

mod bdcst;
mod cond;
mod deps;
pub(crate) mod fuse;
mod gather;
pub(crate) mod memo;
mod order;
pub(crate) use order::{note_press_used, press_on, recording_press, without_press, PRESS_OFF};
mod press;
mod prune;
mod split;
mod stage;
mod transpose;

/// Identifiers of region candidates in [`crate::simd::vectorize`]'s list (loops use their end
/// label): this bit, the last label before the run shifted by 10, the run's number after it
/// shifted by 4, the stage of the run's pairing ([`stage`]).
pub const REGION: u32 = 1 << 31;

/// The stage bits of a region identifier ([`REGION`]).
const STAGE_MASK: u32 = 0xF;

/// Shortest run worth a look (instructions).
const MIN_RUN: usize = 8;

/// Smallest estimated pairing a value seed must promise ([`Run::value_seeds`]).
const MIN_VALUE_SEED: usize = 6;
/// Most value seeds tried per run.
const MAX_VALUE_SEEDS: usize = 48;
/// Operations [`Run::iso_size`] looks at per seed.
const ISO_BUDGET: usize = 96;

/// Fixed cost of a region: BIT SET MODE1 + NOP, BIT CLR MODE1 + NOP (PGR 3-41).
const ENTRY_EXIT: usize = 4;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Role {
    Lane0(usize),
    Lane1(usize),
}

/// A word access of the run: pointer, offset, store, PM space.
#[derive(Clone, Copy, Debug)]
struct Access {
    ptr: Reg,
    off: i32,
    store: bool,
    pm: bool,
}

/// The run under analysis: its operations, single definitions, accesses and dependences.
struct Run<'a> {
    mf: &'a MFunc,
    /// Where the run starts in `mf`.
    at: usize,
    ops: &'a [MI],
    /// Registers defined exactly once in the run, and not read in it before that definition.
    def: BTreeMap<Reg, usize>,
    mem: Vec<Option<Access>>,
    /// Gathers ([`gather`]) and the words every load or store can touch ([`deps`]).
    gather: Vec<Option<gather::Gather>>,
    span: Vec<Option<deps::Span>>,
    spans: deps::RunSpans<'a>,
    pairable: Vec<bool>,
    succ: Vec<Vec<usize>>,
    pred: Vec<Vec<usize>>,
    /// The last writer of each flag group when the instruction after the run reads the flags
    /// (a region must not hold one: its flags would come from lane 0's operation).
    flag_last: Vec<usize>,
    /// Atomic 3-instruction conditional select groups keyed by their conditional op index `k`.
    selects: BTreeMap<usize, cond::Select>,
}

type SeedEntry = ((bool, usize, usize), usize, usize);
type RegPair = (Reg, Reg);
type InputMap = BTreeMap<RegPair, Reg>;
type OutMap = BTreeMap<Reg, Reg>;

/// A pairing: the roles of operations, absorbed load-transpose indices, and pair inputs.
#[derive(Clone, Default)]
struct Pairing {
    role: BTreeMap<usize, Role>,
    inputs: BTreeSet<(Reg, Reg)>,
    /// Lane 0 operations whose lane 1 partner has its two operands the other way round (a
    /// commutative operation, [`commutes`]).
    swapped: BTreeSet<usize>,
    /// Extra SISD operations absorbed into this region (2x2 load transposes, [`transpose`]).
    absorbed: BTreeSet<usize>,
}

impl Pairing {
    // TRLC-LINKS: REQ-TC-175
    /// Every run index belonging to this region (paired ops and absorbed transposes).
    fn all_ops(&self) -> impl Iterator<Item = usize> + '_ {
        self.role
            .keys()
            .copied()
            .chain(self.absorbed.iter().copied())
    }
}

// TRLC-LINKS: REQ-TC-175
/// Operations whose result is the same word for either operand order on the SHARC (a NaN
/// operand gives the all-ones NaN either way, PGR 11-8).
pub(crate) fn commutes(op: &Op2) -> bool {
    matches!(
        op,
        Op2::Add | Op2::And | Op2::Or | Op2::Xor | Op2::FAdd | Op2::FMul | Op2::Min | Op2::Max
    )
}

// TRLC-LINKS: REQ-TC-175
fn is_rv(mf: &MFunc, r: Reg) -> bool {
    mf.class_of(r) == Some(Class::R) && r.is_virtual()
}

// TRLC-LINKS: REQ-TC-1609
/// Whether an access of the virtual data register `r` may be a lane. A 40-bit register moves a
/// native 40-bit word (REQ-TC-1527): in such a block a SIMD access makes the explicit access
/// only (PGR 6-18), so it never is.
fn is_lane_word(mf: &MFunc, r: Reg) -> bool {
    is_rv(mf, r) && !mf.is_wide(r)
}

// TRLC-LINKS: REQ-TC-175
/// The access of `mi` if it is a data-register load or store through a virtual pointer at a
/// constant offset (the only accesses a region pairs).
fn access(mf: &MFunc, mi: &MI) -> Option<Access> {
    let (MI::Ld(r, pm, Addr::Off(p, o)) | MI::St(r, pm, Addr::Off(p, o))) = mi else {
        return None;
    };
    (is_lane_word(mf, *r) && p.is_virtual() && !crate::extmem::barred(mf, p)).then_some(Access {
        ptr: *p,
        off: *o,
        store: matches!(mi, MI::St(..)),
        pm: *pm,
    })
}

// TRLC-LINKS: REQ-TC-175
/// Whether a region may hold `mi`: an unconditional computation or move on virtual data
/// registers, a pairable access, a gather or the move of its index ([`gather`]).
fn pairable(mf: &MFunc, mi: &MI, g: Option<gather::Gather>) -> bool {
    match mi {
        MI::Comp(None, c) => pairable_comp(mf, c),
        MI::Mov(None, x, a) => (is_rv(mf, *x) && is_rv(mf, *a)) || gather::is_dag_move(mf, mi),
        _ => access(mf, mi).is_some() || g.is_some(),
    }
}

// TRLC-LINKS: REQ-TC-175
/// An unconditional computation a region may hold: on virtual data registers, without carry.
fn pairable_comp(mf: &MFunc, c: &Comp) -> bool {
    match c {
        Comp::Op2(op, x, a, b) => {
            !matches!(op, Op2::AddCi | Op2::SubCi) && [x, a, b].iter().all(|r| is_rv(mf, **r))
        }
        Comp::Op1(_, x, a) => is_rv(mf, *x) && is_rv(mf, *a),
        _ => false,
    }
}

impl<'a> Run<'a> {
    // TRLC-LINKS: REQ-TC-175, REQ-TC-540
    /// The run of the `n` instructions of `mf` from `at`; `spans`: the address spans of `mf`
    /// (computed once and shared by the runs of a function that does not change). `fused`: the
    /// run is fused ([`fused`]); its flag readers then count only for the groups they test
    /// ([`precise_fusion`]), so a multiplier operation is free to move past an ALU compare and
    /// its conditional code.
    fn new(
        mf: &'a MFunc,
        (at, n, fused): (usize, usize, bool),
        spans: deps::RunSpans<'a>,
    ) -> Run<'a> {
        let precise = fused && precise_fusion();
        let ops = &mf.insts[at..at + n];
        let next = mf.insts.get(at + n);
        let read = flags_after(next, precise);
        let fl = crate::blockdeps::FlagsAfter {
            read: &read,
            precise,
        };
        let span = spans.run_spans(ops);
        let (succ, pred) = build_dep_lists(ops, fl, (&spans, &span));
        let orig = spans.orig_spans();
        let gathers: Vec<Option<gather::Gather>> = ops
            .iter()
            .zip(&span)
            .map(|(mi, sp)| gather::gather_of(mf, mi, (*sp, &orig)))
            .collect();
        let selects = cond::find_selects(mf, ops);
        let mut def = single_defs(ops);
        let mut pairable: Vec<bool> = ops
            .iter()
            .zip(gathers.iter().copied())
            .map(|(mi, g)| pairable(mf, mi, g))
            .collect();
        apply_selects(&selects, &mut def, &mut pairable);
        Run {
            mf,
            at,
            ops,
            def,
            mem: ops.iter().map(|mi| access(mf, mi)).collect(),
            gather: gathers,
            span,
            pairable,
            spans,
            succ,
            pred,
            flag_last: flag_last_writers(ops, &read),
            selects,
        }
    }

    // TRLC-LINKS: REQ-TC-175
    /// The pairable single definition of `r` in the run.
    fn pdef(&self, r: Reg) -> Option<usize> {
        self.def.get(&r).copied().filter(|k| self.pairable[*k])
    }

    // TRLC-LINKS: REQ-TC-175
    /// Pairs the values `a` (lane 0) and `b` (lane 1): their definitions if both are pairable
    /// operations of the run that pair, else a region input. A 40-bit value pairs with a
    /// 40-bit value only: the pair is one register, of one width.
    fn pair_regs(&self, p: &mut Pairing, a: Reg, b: Reg) -> bool {
        if self.mf.is_wide(a) != self.mf.is_wide(b) {
            return false;
        }
        if !self.pair_defs(p, a, b) {
            p.inputs.insert((a, b));
        }
        true
    }

    // TRLC-LINKS: REQ-TC-175
    /// Pairs the definitions of `a` and `b`, if both are pairable operations that pair.
    fn pair_defs(&self, p: &mut Pairing, a: Reg, b: Reg) -> bool {
        let (Some(x), Some(y)) = (self.pdef(a), self.pdef(b)) else {
            return false;
        };
        let mut t = p.clone();
        let ok = self.pair_ops(&mut t, x, y);
        if ok {
            *p = t;
        }
        ok
    }

    // TRLC-LINKS: REQ-TC-175
    /// Pairs operation `x` (lane 0) with `y` (lane 1): the same operation (or matching
    /// 3-instruction conditional select group), operands paired.
    fn pair_ops(&self, p: &mut Pairing, x: usize, y: usize) -> bool {
        if let Some(done) = settled(p, x, y) {
            return done;
        }
        if self.selects.contains_key(&x) || self.selects.contains_key(&y) {
            return self.pair_selects(p, x, y);
        }
        p.role.insert(x, Role::Lane0(y));
        p.role.insert(y, Role::Lane1(x));
        self.mem_pair(x, y) && self.pair_operands(p, x, y)
    }

    // TRLC-LINKS: REQ-TC-597
    /// Pairs two atomic 3-instruction conditional select groups `[x - 2..=x]` and
    /// `[y - 2..=y]` with matching [`cond::SelectKey`].
    fn pair_selects(&self, p: &mut Pairing, x: usize, y: usize) -> bool {
        let (Some(sx), Some(sy)) = (self.selects.get(&x), self.selects.get(&y)) else {
            return false;
        };
        if sx.key != sy.key || x.abs_diff(y) < 3 || select_busy(p, x, y) {
            return false;
        }
        insert_select_roles(p, x, y);
        self.pair_regs(p, sx.init_src, sy.init_src)
            && self.pair_opt_regs(p, sx.flag_ops, sy.flag_ops)
            && self.pair_select_upd(p, x, (sx, sy))
    }

    // TRLC-LINKS: REQ-TC-597
    fn pair_opt_regs(&self, p: &mut Pairing, a: [Option<Reg>; 2], b: [Option<Reg>; 2]) -> bool {
        a.into_iter().zip(b).all(|pair| match pair {
            (Some(r0), Some(r1)) => self.pair_regs(p, r0, r1),
            (None, None) => true,
            _ => false,
        })
    }

    // TRLC-LINKS: REQ-TC-597
    fn pair_select_upd(
        &self,
        p: &mut Pairing,
        x: usize,
        (sx, sy): (&cond::Select, &cond::Select),
    ) -> bool {
        match (sx.upd_ops, sy.upd_ops) {
            ([Some(a0), Some(a1)], [Some(b0), Some(b1)]) => {
                self.pair_two(p, (x, sx.upd_comm), ([a0, a1], [b0, b1]))
            }
            (us, vs) => self.pair_opt_regs(p, us, vs),
        }
    }

    // TRLC-LINKS: REQ-TC-175
    /// Both operations access memory at words o and o + 1 of one pointer, or are a gather
    /// pair ([`gather`]), or neither accesses memory.
    fn mem_pair(&self, x: usize, y: usize) -> bool {
        if self.gather[x].is_some() || self.gather[y].is_some() {
            return gather::pairs(self, x, y);
        }
        match (self.mem[x], self.mem[y]) {
            (Some(a), Some(b)) => adjacent(&a, &b),
            (a, b) => a.is_none() && b.is_none(),
        }
    }

    // TRLC-LINKS: REQ-TC-175
    fn pair_operands(&self, p: &mut Pairing, x: usize, y: usize) -> bool {
        let (Some((k0, a, comm)), Some((k1, b, _))) = (shape(&self.ops[x]), shape(&self.ops[y]))
        else {
            return false;
        };
        let dag = |k: usize| gather::is_dag_move(self.mf, &self.ops[k]);
        if k0 != k1 || dag(x) != dag(y) {
            return false;
        }
        if let (Some(i0), Some(i1)) = (gather::index(self, x), gather::index(self, y)) {
            // A gather pair needs its indices computed by a pair (lane 1's from PEy).
            return self.pair_defs(p, i0, i1);
        }
        if let (&[a0, a1], &[b0, b1]) = (&a[..], &b[..]) {
            return self.pair_two(p, (x, comm), ([a0, a1], [b0, b1]));
        }
        a.iter().zip(&b).all(|(r0, r1)| self.pair_regs(p, *r0, *r1))
    }

    // TRLC-LINKS: REQ-TC-175
    /// Pairs the operands `l0` of lane 0's operation `x` with `l1`: in order, or (`comm`)
    /// the other way round when that pairs more operations.
    fn pair_two(&self, p: &mut Pairing, (x, comm): (usize, bool), l: ([Reg; 2], [Reg; 2])) -> bool {
        let orders: &[bool] = if comm { &[false, true] } else { &[false] };
        let best = orders
            .iter()
            .filter_map(|swap| self.in_order(p, (x, *swap), l))
            .min_by_key(|t| std::cmp::Reverse(t.role.len()));
        best.map(|t| *p = t).is_some()
    }

    // TRLC-LINKS: REQ-TC-175
    /// Pairing `p` extended by the operands `l.0` with `l.1` (`swap`: the other way round).
    fn in_order(
        &self,
        p: &Pairing,
        (x, swap): (usize, bool),
        (l0, l1): ([Reg; 2], [Reg; 2]),
    ) -> Option<Pairing> {
        let b = if swap { [l1[1], l1[0]] } else { l1 };
        let mut t = p.clone();
        let ok = self.pair_regs(&mut t, l0[0], b[0]) && self.pair_regs(&mut t, l0[1], b[1]);
        if swap {
            t.swapped.insert(x);
        }
        ok.then_some(t)
    }

    // TRLC-LINKS: REQ-TC-175
    /// The store pairs that may seed a region: word o and word o + 1 of one pointer.
    fn seeds(&self) -> Vec<(usize, usize)> {
        let stores: Vec<(usize, Access)> = (0..self.ops.len())
            .filter_map(|k| self.mem[k].filter(|a| a.store).map(|a| (k, a)))
            .collect();
        let mut out = Vec::new();
        for (k, a) in &stores {
            let partner = stores
                .iter()
                .find(|(_, b)| b.ptr == a.ptr && b.pm == a.pm && b.off == a.off + 1);
            if let Some((j, _)) = partner {
                out.push((*k, *j));
            }
        }
        out.extend(self.value_seeds());
        out
    }

    // TRLC-LINKS: REQ-TC-351, REQ-TC-598
    /// Further seeds: pairs of stored values and pairs of operands of binary reductions
    /// (`a + b`, `a - b`, optionally through a gain `FMul`) whose expression trees have the same
    /// shape, prioritizing local pairs (`dist <= 96`) and high pairing density to keep live
    /// ranges short and avoid register spills.
    fn value_seeds(&self) -> Vec<(usize, usize)> {
        let mut seen = BTreeSet::new();
        let mut cands = Vec::new();
        self.add_store_seeds(&mut seen, &mut cands);
        self.add_reduction_seeds(&mut seen, &mut cands);
        cands.sort_by_key(|c| std::cmp::Reverse(c.0));
        cands
            .into_iter()
            .take(MAX_VALUE_SEEDS)
            .map(|(_, x, y)| (x, y))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-351, REQ-TC-598
    fn consider_seed(
        &self,
        (x, y): (usize, usize),
        (seen, cands): (&mut BTreeSet<(usize, usize)>, &mut Vec<SeedEntry>),
    ) {
        let (lo, hi) = (x.min(y), x.max(y));
        if lo == hi || !seen.insert((lo, hi)) {
            return;
        }
        let sz = self.iso_size((lo, hi), &mut ISO_BUDGET.clone());
        if sz >= MIN_VALUE_SEED {
            let dist = hi - lo;
            let density = sz * 100 / (dist + 16);
            cands.push(((dist <= 96, density, sz), lo, hi));
        }
    }

    // TRLC-LINKS: REQ-TC-351, REQ-TC-598
    fn add_store_seeds(&self, seen: &mut BTreeSet<(usize, usize)>, cands: &mut Vec<SeedEntry>) {
        let defs: Vec<usize> = (0..self.ops.len())
            .filter_map(|k| match &self.ops[k] {
                MI::St(v, ..) if self.mem[k].is_some() => self.pdef(*v),
                _ => None,
            })
            .collect();
        for (i, &x) in defs.iter().enumerate() {
            defs[i + 1..]
                .iter()
                .for_each(|&y| self.consider_seed((x, y), (seen, cands)));
        }
    }

    // TRLC-LINKS: REQ-TC-351, REQ-TC-598
    fn add_reduction_seeds(&self, seen: &mut BTreeSet<(usize, usize)>, cands: &mut Vec<SeedEntry>) {
        for (op, a, b) in self.ops.iter().filter_map(reduction_operands) {
            let leaves = self.reduction_leaves(op, (a, b));
            self.seed_leaf_pairs(&leaves, (seen, cands));
        }
    }

    // TRLC-LINKS: REQ-TC-351, REQ-TC-598
    fn seed_leaf_pairs(
        &self,
        leaves: &[Reg],
        (seen, cands): (&mut BTreeSet<(usize, usize)>, &mut Vec<SeedEntry>),
    ) {
        for (i, &la) in leaves.iter().enumerate() {
            let xs = self.mul_peel(la);
            for &lb in &leaves[i + 1..] {
                self.seed_peel_cross(&xs, &self.mul_peel(lb), (seen, cands));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-351, REQ-TC-598
    fn seed_peel_cross(
        &self,
        xs: &[usize],
        ys: &[usize],
        (seen, cands): (&mut BTreeSet<(usize, usize)>, &mut Vec<SeedEntry>),
    ) {
        for &dx in xs {
            ys.iter()
                .for_each(|&dy| self.consider_seed((dx, dy), (seen, cands)));
        }
    }

    // TRLC-LINKS: REQ-TC-351, REQ-TC-598
    /// Collects up to 8 leaves of a bitwise associative reduction chain (`Or`/`And`/`Xor`)
    /// so left-nested multi-band flag reductions `(((a0 | a1) | a2) | a3)` seed `(a0, a1)` and
    /// `(a2, a3)`.
    fn reduction_leaves(&self, op: Op2, (a, b): (Reg, Reg)) -> Vec<Reg> {
        if !matches!(op, Op2::Or | Op2::And | Op2::Xor) {
            return vec![a, b];
        }
        let mut out = Vec::new();
        let mut work = vec![b, a];
        while let Some(r) = work.pop() {
            match self.expand_reduction_leaf(op, r, out.len() + work.len()) {
                Some((x, y)) => work.extend([y, x]),
                None => out.push(r),
            }
        }
        out
    }

    // TRLC-LINKS: REQ-TC-351, REQ-TC-598
    fn expand_reduction_leaf(&self, op: Op2, r: Reg, cur: usize) -> Option<(Reg, Reg)> {
        if cur >= 8 {
            return None;
        }
        let d = self.pdef(r)?;
        match self.ops[d] {
            MI::Comp(None, Comp::Op2(k, _, x, y)) if k == op => Some((x, y)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-351, REQ-TC-598
    /// Pairable definition of `r`, plus (when `r` is an `FMul`) the pairable definitions of its
    /// operands so `(a * g1) + ((gain * b) * g2)` still seeds `(a, b)`.
    fn mul_peel(&self, r: Reg) -> Vec<usize> {
        let Some(d) = self.pdef(r) else {
            return Vec::new();
        };
        let mut out = vec![d];
        if let MI::Comp(None, Comp::Op2(Op2::FMul, _, a, b)) = self.ops[d] {
            out.extend(self.pdef(a));
            out.extend(self.pdef(b));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-351, REQ-TC-597
    /// An estimate of how many operations pair when `x` pairs with `y` (the same operation,
    /// trying swapped order on commutative operations, down to `budget` operations).
    fn iso_size(&self, (x, y): (usize, usize), budget: &mut usize) -> usize {
        if *budget == 0 || x == y {
            return 0;
        }
        if let Some(n) = self.iso_select((x, y), budget) {
            return n;
        }
        let (Some((k0, a, comm)), Some((k1, b, _))) = (shape(&self.ops[x]), shape(&self.ops[y]))
        else {
            return 0;
        };
        if k0 != k1 {
            return 0;
        }
        *budget -= 1;
        let straight = self.iso_children(&a, &b, budget);
        let swapped = self.iso_swapped((comm, straight), (&a, &b), budget);
        1 + straight.max(swapped)
    }

    // TRLC-LINKS: REQ-TC-597
    fn iso_select(&self, (x, y): (usize, usize), budget: &mut usize) -> Option<usize> {
        let (sx, sy) = (self.selects.get(&x)?, self.selects.get(&y)?);
        if sx.key != sy.key || x.abs_diff(y) < 3 {
            return Some(0);
        }
        *budget = budget.saturating_sub(3);
        let (a, b) = (sx.all_inputs(), sy.all_inputs());
        Some(3 + self.iso_children(&a, &b, budget))
    }

    // TRLC-LINKS: REQ-TC-351
    fn iso_swapped(
        &self,
        (comm, straight): (bool, usize),
        (a, b): (&[Reg], &[Reg]),
        budget: &mut usize,
    ) -> usize {
        if !comm || *budget == 0 {
            return 0;
        }
        if a.len() != 2 || b.len() != 2 {
            return 0;
        }
        let mut sb = *budget;
        let n = self.iso_children(a, &[b[1], b[0]], &mut sb);
        if n > straight {
            *budget = sb;
        }
        n
    }

    // TRLC-LINKS: REQ-TC-351
    fn iso_children(&self, a: &[Reg], b: &[Reg], budget: &mut usize) -> usize {
        a.iter()
            .zip(b)
            .filter_map(|(r0, r1)| Some((self.pdef(*r0)?, self.pdef(*r1)?)))
            .map(|xy| self.iso_size(xy, budget))
            .sum()
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-470
    /// The pairing grown from the seeds ([`Run::grow_fresh`]), or its copy from an equal run
    /// of the same function's allocations ([`memo`]).
    fn grow(&self) -> Pairing {
        memo::grown(self, || self.grow_fresh())
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-470
    /// The pairing grown from the seeds one by one, each kept only if the region stays valid
    /// ([`Run::valid`]); a seed whose operations already have roles changes nothing.
    fn grow_fresh(&self) -> Pairing {
        let mut p = Pairing::default();
        for (x, y) in self.seeds() {
            if let Some(t) = self.try_seed(&p, (x, y)) {
                p = t;
            }
        }
        p
    }

    // TRLC-LINKS: REQ-TC-175
    fn try_seed(&self, p: &Pairing, (x, y): (usize, usize)) -> Option<Pairing> {
        if settled(p, x, y).is_some() {
            return None;
        }
        let mut t = p.clone();
        if !self.pair_ops(&mut t, x, y) || self.lone_store_pair(x, (p, &t)) {
            return None;
        }
        self.valid(p, &t).then_some(t)
    }

    // TRLC-LINKS: REQ-TC-175
    /// A lone store pair whose values did not pair costs more in SimdOn copy than it saves.
    fn lone_store_pair(&self, x: usize, (p, t): (&Pairing, &Pairing)) -> bool {
        let added = t.role.len() - p.role.len();
        let added_in = t.inputs.len().saturating_sub(p.inputs.len());
        self.mem[x].is_some_and(|a| a.store) && added == 2 && added_in > 0
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-542
    /// No input is defined by a region operation, no region operation leaves the run's last
    /// flags, memory order holds, and the region is convex in the run's dependence graph:
    /// `p` grown from the valid pairing `base` (whose roles it keeps).
    fn valid(&self, base: &Pairing, p: &Pairing) -> bool {
        self.flags_outside(p) && self.order_kept(base, p) && stage::stages(self, p).is_some()
    }

    // TRLC-LINKS: REQ-TC-175
    /// No region operation is the last writer of flags read after the run.
    fn flags_outside(&self, p: &Pairing) -> bool {
        !self.flag_last.iter().any(|k| p.role.contains_key(k))
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-542
    /// Memory order inside the region: lane 1's accesses take their partner's place; every
    /// pair of accesses whose order changes is two loads or provably different words. Only
    /// the pairs with an access new in `p` are checked: `base` keeps its order, and the roles
    /// of its operations (all an access pair's verdict depends on) are the same in `p`.
    fn order_kept(&self, base: &Pairing, p: &Pairing) -> bool {
        let acc: Vec<usize> = p
            .role
            .keys()
            .copied()
            .filter(|k| self.mem[*k].is_some() || self.gather[*k].is_some())
            .collect();
        let mut new = acc.iter().filter(|k| !base.role.contains_key(k));
        new.all(|&n| {
            acc.iter().all(|&a| match a.cmp(&n) {
                std::cmp::Ordering::Less => self.order_ok(p, a, n),
                std::cmp::Ordering::Greater => self.order_ok(p, n, a),
                std::cmp::Ordering::Equal => true,
            })
        })
    }

    // TRLC-LINKS: REQ-TC-175
    /// Accesses `x` before `y` (both in the region) keep their order or may swap.
    fn order_ok(&self, p: &Pairing, x: usize, y: usize) -> bool {
        let partners = p.role.get(&y) == Some(&Role::Lane1(x));
        if partners || place(p, x) < place(p, y) {
            return true;
        }
        let loads = [x, y].iter().all(|k| matches!(self.ops[*k], MI::Ld(..)));
        let spans_apart = match (deps::addr_of(&self.ops[x]), deps::addr_of(&self.ops[y])) {
            (Some((ax, _)), Some((ay, _))) => self
                .spans
                .apart_access((ax, self.span[x]), (ay, self.span[y])),
            _ => false,
        };
        let words = match (self.mem[x], self.mem[y]) {
            (Some(a), Some(c)) => other_word(&a, &c),
            _ => false,
        };
        loads || words || spans_apart
    }
}

// TRLC-LINKS: REQ-TC-595
fn build_dep_lists(
    ops: &[MI],
    fl: crate::blockdeps::FlagsAfter,
    (spans, span): (&deps::RunSpans, &[Option<deps::Span>]),
) -> (Vec<Vec<usize>>, Vec<Vec<usize>>) {
    let mut succ = vec![Vec::new(); ops.len()];
    let mut pred = vec![Vec::new(); ops.len()];
    for (a, b) in deps::deps((ops, fl), spans, span) {
        succ[a].push(b);
        pred[b].push(a);
    }
    (succ, pred)
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-356
/// The flag groups the instruction `next` after a run reads: the groups it tests when
/// `precise`, every group when it reads flags at all otherwise.
fn flags_after(next: Option<&MI>, precise: bool) -> Vec<u8> {
    match next {
        Some(mi) if precise => crate::blockdeps::flag_groups_read(mi),
        Some(mi) if crate::blockdeps::reads_flags(mi) => crate::sched::FLAG_ALL.to_vec(),
        _ => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-175
/// The last writer in `ops` of each flag group in `read`.
fn flag_last_writers(ops: &[MI], read: &[u8]) -> Vec<usize> {
    read.iter()
        .filter_map(|g| {
            (0..ops.len())
                .rev()
                .find(|&k| crate::sched::flags_written(&ops[k]).contains(g))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-597
fn apply_selects(
    selects: &BTreeMap<usize, cond::Select>,
    def: &mut BTreeMap<Reg, usize>,
    pairable: &mut [bool],
) {
    for (&k, sel) in selects {
        def.insert(sel.dst, k);
        pairable[k] = true;
        pairable[k - 1] = false;
        pairable[k - 2] = false;
    }
}

// TRLC-LINKS: REQ-TC-597
fn select_busy(p: &Pairing, x: usize, y: usize) -> bool {
    (0..3).any(|d| settled(p, x - d, y - d).is_some())
}

// TRLC-LINKS: REQ-TC-597
fn insert_select_roles(p: &mut Pairing, x: usize, y: usize) {
    for d in 0..3 {
        p.role.insert(x - d, Role::Lane0(y - d));
        p.role.insert(y - d, Role::Lane1(x - d));
    }
}

// TRLC-LINKS: REQ-TC-598
fn reduction_operands(mi: &MI) -> Option<(Op2, Reg, Reg)> {
    match mi {
        MI::Comp(
            None,
            Comp::Op2(
                op @ (Op2::FAdd | Op2::FSub | Op2::Add | Op2::Sub | Op2::Or | Op2::And | Op2::Xor),
                _,
                a,
                b,
            ),
        ) => Some((*op, *a, *b)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-175
/// `Some(answer)` when the roles of `x` and `y` already decide whether they pair (paired with
/// each other: yes; any other role, or the same operation: no); `None` when both are free.
fn settled(p: &Pairing, x: usize, y: usize) -> Option<bool> {
    match (p.role.get(&x), p.role.get(&y)) {
        (Some(Role::Lane0(q)), Some(Role::Lane1(r))) => Some(*q == y && *r == x),
        (None, None) if x != y => None,
        _ => Some(false),
    }
}

// TRLC-LINKS: REQ-TC-175
/// Where operation `k` executes in the region: lane 1's at its partner's place.
fn place(p: &Pairing, k: usize) -> usize {
    match p.role.get(&k) {
        Some(Role::Lane1(q)) => *q,
        _ => k,
    }
}

// TRLC-LINKS: REQ-TC-175
/// `b` is the word after `a` through the same pointer and space.
fn adjacent(a: &Access, b: &Access) -> bool {
    (a.ptr, a.pm, a.off + 1) == (b.ptr, b.pm, b.off)
}

// TRLC-LINKS: REQ-TC-175
/// `a` and `c` certainly touch different words (same pointer and space, other offsets).
fn other_word(a: &Access, c: &Access) -> bool {
    (a.ptr, a.pm) == (c.ptr, c.pm) && a.off != c.off
}

/// The kind of a pairable operation: two operations pair only if their kinds are equal.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Op2(Op2),
    Op1(crate::mir::Op1),
    Mov,
    Gather,
    Ld,
    St,
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-470
/// The operation kind, data operands and commutativity of a pairable operation.
fn shape(mi: &MI) -> Option<(Kind, Vec<Reg>, bool)> {
    match mi {
        MI::Comp(_, Comp::Op2(o, _, a, b)) => Some((Kind::Op2(*o), vec![*a, *b], commutes(o))),
        MI::Comp(_, Comp::Op1(o, _, a)) => Some((Kind::Op1(*o), vec![*a], false)),
        MI::Mov(_, _, a) => Some((Kind::Mov, vec![*a], false)),
        MI::Ld(_, _, Addr::PreM(..)) => Some((Kind::Gather, Vec::new(), false)),
        MI::Ld(..) => Some((Kind::Ld, Vec::new(), false)),
        MI::St(v, ..) => Some((Kind::St, vec![*v], false)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-175
/// Registers defined exactly once in `ops` and not read there before that definition.
fn single_defs(ops: &[MI]) -> BTreeMap<Reg, usize> {
    let mut def: BTreeMap<Reg, usize> = BTreeMap::new();
    let mut bad: BTreeSet<Reg> = BTreeSet::new();
    let mut read: BTreeSet<Reg> = BTreeSet::new();
    for (k, mi) in ops.iter().enumerate() {
        let (d, u) = mi.defs_uses();
        read.extend(u);
        let again: Vec<Reg> = d
            .into_iter()
            .filter(|r| def.insert(*r, k).is_some() || read.contains(r))
            .collect();
        bad.extend(again);
    }
    def.retain(|r, _| !bad.contains(r));
    def
}

/// The rewritten region: the instructions replacing the region's operations, and its cost
/// and saving in instructions.
struct Region {
    code: Vec<MI>,
    cost: usize,
    saved: usize,
    absorbed: BTreeSet<usize>,
}

// TRLC-LINKS: REQ-TC-175
/// The register each non-transposed pair input uses in the region and how many extra copies
/// were needed because a lane-0 register paired with multiple lane-1 partners.
fn input_regs(
    mf: &mut MFunc,
    (p, iso, skip): (&Pairing, bool, &BTreeSet<(Reg, Reg)>),
    pre: &mut Vec<MI>,
) -> (BTreeMap<(Reg, Reg), Reg>, usize) {
    let partners = partner_counts(p, skip);
    let mut map = BTreeMap::new();
    let mut non_iso_fresh = 0usize;
    for &(a, b) in p.inputs.iter().filter(|ab| !skip.contains(*ab)) {
        let (r, extra) = alloc_input_reg(mf, (a, partners[&a] != 1, iso), pre);
        non_iso_fresh += extra;
        map.insert((a, b), r);
    }
    (map, non_iso_fresh)
}

// TRLC-LINKS: REQ-TC-175
fn partner_counts(p: &Pairing, skip: &BTreeSet<(Reg, Reg)>) -> BTreeMap<Reg, usize> {
    let mut partners = BTreeMap::new();
    for (a, _) in p.inputs.iter().filter(|ab| !skip.contains(*ab)) {
        *partners.entry(*a).or_insert(0) += 1;
    }
    partners
}

// TRLC-LINKS: REQ-TC-175
fn alloc_input_reg(
    mf: &mut MFunc,
    (a, multi, iso): (Reg, bool, bool),
    pre: &mut Vec<MI>,
) -> (Reg, usize) {
    if !multi && !iso {
        return (a, 0);
    }
    let v = mf.vreg_like(a);
    pre.push(MI::Mov(None, v, a));
    (v, usize::from(multi))
}

// TRLC-LINKS: REQ-TC-175
/// The virtual data-register operands of `mi` in [`MI::map_regs`] order.
fn data_operands(mf: &MFunc, mi: &MI) -> Vec<Reg> {
    let mut v = Vec::new();
    mi.clone().map_regs(&mut |r, _| {
        if is_rv(mf, r) {
            v.push(r);
        }
        r
    });
    v
}

// TRLC-LINKS: REQ-TC-175
/// Lane 0's operation `x` on the pair registers: inputs renamed, its own values kept.
fn lane0_op(run: &Run, (n, p): (&Names, &Pairing), (x, y): (usize, usize)) -> MI {
    let mut theirs = data_operands(run.mf, &run.ops[y]);
    if p.swapped.contains(&x) {
        theirs.swap(0, 1);
    }
    let mut i = 0;
    let mut m = run.ops[x].clone();
    m.map_regs(&mut |r, def| {
        if !is_rv(run.mf, r) {
            return r;
        }
        let r1 = theirs[i];
        i += 1;
        if let Some(t) = n.outs.get(&r) {
            return *t;
        }
        if def {
            return r;
        }
        n.inputs.get(&(r, r1)).copied().unwrap_or(r)
    });
    m
}

/// The registers of a region: of each pair input, and (isolated region) the region-local
/// register of each lane 0 value read after it.
struct Names {
    inputs: BTreeMap<(Reg, Reg), Reg>,
    outs: BTreeMap<Reg, Reg>,
    /// Each gather base and the register holding it minus one ([`gather`]).
    lows: BTreeMap<Reg, Reg>,
}

// TRLC-LINKS: REQ-TC-175
/// The registers defined in region `p` and read outside it (`at`: index of the run).
fn used_outside(run: &Run, p: &Pairing, at: usize) -> BTreeSet<Reg> {
    let region: BTreeSet<usize> = p.all_ops().map(|k| k + at).collect();
    let defs: BTreeSet<Reg> = p.all_ops().filter_map(|k| first_def(&run.ops[k])).collect();
    let mut out = BTreeSet::new();
    for (i, mi) in run.mf.insts.iter().enumerate() {
        if !region.contains(&i) {
            out.extend(mi.defs_uses().1.into_iter().filter(|r| defs.contains(r)));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-175
/// An isolated region's lane 0 results read after it: each defined in a region-local
/// register, copied out after SimdOff, so no value live across the region is defined or read
/// inside it (its spill code then stays outside, [`crate::simd::regions_clean`]).
fn isolated_outs(
    mf: &mut MFunc,
    run: &Run,
    (p, live): (&Pairing, &BTreeSet<Reg>),
) -> BTreeMap<Reg, Reg> {
    let defs: BTreeSet<Reg> = lane0_ops(p)
        .filter_map(|(x, _)| first_def(&run.ops[x]).filter(|r| live.contains(r)))
        .filter(|r| is_rv(run.mf, *r))
        .collect();
    defs.into_iter().map(|r0| (r0, mf.vreg_like(r0))).collect()
}

// TRLC-LINKS: REQ-TC-175
/// The lane 0 operations of `p` with their partners, in program order.
fn lane0_ops(p: &Pairing) -> impl Iterator<Item = (usize, usize)> + '_ {
    p.role.iter().filter_map(|(&x, r)| match r {
        Role::Lane0(y) => Some((x, *y)),
        Role::Lane1(_) => None,
    })
}

struct PreparedExtras {
    quads: Vec<transpose::Quad>,
    bd: bdcst::Plan,
    skip: BTreeSet<(Reg, Reg)>,
    absorbed: BTreeSet<usize>,
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-596
fn prepare_extras(run: &Run, p: &Pairing, claimed: &BTreeSet<usize>) -> PreparedExtras {
    let quads = transpose::find(run, p, claimed);
    let mut skip: BTreeSet<(Reg, Reg)> = quads.iter().flat_map(|q| [q.pair0, q.pair1]).collect();
    let bd = bdcst::find(run, p, (claimed, &skip));
    skip.extend(bd.pairs());
    let mut absorbed: BTreeSet<usize> = quads.iter().flat_map(|q| q.ops).collect();
    absorbed.extend(bd.absorbed());
    PreparedExtras {
        quads,
        bd,
        skip,
        absorbed,
    }
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-596, REQ-TC-598
/// The region's code for pairing `p` of `run`, whose operations are `run.ops[k]` of `mf` at
/// `at + k`: input copies, SimdOn, lane 0's operations, SimdOff, read-backs of the lane 1
/// values used outside.
fn region(
    mf: &mut MFunc,
    run: &Run,
    (p, at, iso, claimed): (&Pairing, usize, bool, &BTreeSet<usize>),
) -> Region {
    let ex = prepare_extras(run, p, claimed);
    let mut full = p.clone();
    full.absorbed = ex.absorbed.clone();
    let mut code = Vec::new();
    let (mut inputs, non_iso_fresh) = input_regs(mf, (p, iso, &ex.skip), &mut code);
    let live = used_outside(run, &full, at);
    let mut outs = if iso {
        isolated_outs(mf, run, (p, &live))
    } else {
        BTreeMap::new()
    };
    let copies: Vec<(Reg, Reg)> = inputs.iter().map(|((_, b), r)| (*r, *b)).collect();
    let quad_regs = bind_quads(mf, (&ex.quads, &live, iso), (&mut inputs, &mut outs));
    let bd_regs = bdcst::bind(mf, (&ex.bd, &live, iso), (&mut inputs, &mut outs));
    let lows = gather_lows(mf, (run, p), &mut code);
    let lows_n = lows.len() + ex.bd.setup_cost();
    let names = Names { inputs, outs, lows };
    emit_region_body(
        (mf, &mut code),
        (run, p, &names),
        BodyExtras::new(&ex, (&copies, &quad_regs, &bd_regs)),
    );
    let (reads, from_s_n) = read_backs(run, p, (&live, &names.outs, &ex.quads));
    let nquads = ex.quads.len();
    let cost = region_cost(
        run,
        p,
        (copies.len(), non_iso_fresh, lows_n, from_s_n, nquads),
    );
    code.extend(reads);
    Region {
        code,
        cost,
        saved: saving(run, p) + nquads,
        absorbed: ex.absorbed,
    }
}

/// Prepared region attachments passed into [`emit_region_body`].
struct BodyExtras<'a> {
    copies: &'a [RegPair],
    quads: &'a [transpose::Quad],
    quad_regs: &'a [RegPair],
    bd: &'a bdcst::Plan,
    bd_regs: &'a bdcst::BoundBdcst,
}

impl<'a> BodyExtras<'a> {
    // TRLC-LINKS: REQ-TC-175
    fn new(
        ex: &'a PreparedExtras,
        (copies, quad_regs, bd_regs): (&'a [RegPair], &'a [RegPair], &'a bdcst::BoundBdcst),
    ) -> Self {
        Self {
            copies,
            quads: &ex.quads,
            quad_regs,
            bd: &ex.bd,
            bd_regs,
        }
    }
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-596, REQ-TC-631
fn emit_region_body(
    (mf, code): (&mut MFunc, &mut Vec<MI>),
    (run, p, names): (&Run, &Pairing, &Names),
    ex: BodyExtras,
) {
    let ops = order::region_ops(run, p);
    let qsteps = transpose::emit_steps((run, p), (ex.quads, &ops));
    let (imm_steps, ld_steps) = bdcst::emit_steps((run, p), (ex.bd, &ops));
    if let Some(base) = ex.bd.base {
        code.push(MI::Mov(None, Reg::I(1), base));
    }
    let mask = ex.bd.mode_bits();
    code.push(MI::SimdOn(ex.copies.to_vec(), mask));
    for (step, &xy) in ops.iter().enumerate() {
        emit_quads_at(code, (ex.quads, ex.quad_regs, &qsteps), |qs| qs == step);
        bdcst::emit_at(
            code,
            ((&ex.bd_regs.0, &imm_steps), (&ex.bd_regs.1, &ld_steps)),
            |s| s == step,
        );
        code.extend(lane0_code(mf, (run, (names, p)), xy));
    }
    emit_quads_at(code, (ex.quads, ex.quad_regs, &qsteps), |qs| {
        qs >= ops.len()
    });
    bdcst::emit_at(
        code,
        ((&ex.bd_regs.0, &imm_steps), (&ex.bd_regs.1, &ld_steps)),
        |s| s >= ops.len(),
    );
    if ex.bd.base.is_some() {
        code.push(MI::Use(vec![Reg::I(1)]));
    }
    code.push(MI::SimdOff(mask));
}

// TRLC-LINKS: REQ-TC-596, REQ-TC-631
fn emit_quads_at(
    code: &mut Vec<MI>,
    (quads, quad_regs, qsteps): (&[transpose::Quad], &[RegPair], &[usize]),
    pred: impl Fn(usize) -> bool,
) {
    for ((q, &(r0, r1)), &qs) in quads.iter().zip(quad_regs).zip(qsteps) {
        if pred(qs) {
            code.extend(q.code(r0, r1));
        }
    }
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-598
/// Estimated cycle cost of a SIMD region (shared by [`region`] and [`prune`]).
fn region_cost(
    run: &Run,
    p: &Pairing,
    (copies, extra_fresh, lows, from_s, nquads): (usize, usize, usize, usize, usize),
) -> usize {
    // a two-cycle result stall at the entry and at the exit (sharc_isa::machine)
    let entry_exit = ENTRY_EXIT + 2 * two_cycle_stall();
    let stalls = if plus_float_lat() {
        plus_chain_stalls(run, p, nquads)
    } else {
        0
    };
    let pressure = copies.saturating_sub(9) * 7;
    entry_exit + copies + extra_fresh + lows + from_s + stalls + pressure
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-175
/// The stall of a two-cycle result read by the next instruction (SHARC+ 1, 2146x 0).
fn two_cycle_stall() -> usize {
    crate::target::machine().stall(sharc_isa::machine::Hazard::TwoCycleResult, 1) as usize
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-175
/// Whether the current target has 2-cycle float-to-compute RAW latency (SHARC+).
fn plus_float_lat() -> bool {
    two_cycle_stall() > 0
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-598
/// Greedy list-schedule stall cycles a SIMD region incurs on SHARC+ under 2-cycle float-to-
/// compute RAW latency, plus the lost 2-way SISD float-ILP opportunity cost (~0.25 cyc/float).
fn plus_chain_stalls(run: &Run, p: &Pairing, _nquads: usize) -> usize {
    let ops: Vec<usize> = lane0_ops(p).map(|(x, _)| x).collect();
    if ops.is_empty() {
        return 0;
    }
    let (succ, indeg) = stall_dag(run, &ops);
    let m = crate::target::machine();
    let dep = |x: usize| match is_float_comp(&run.ops[x]) {
        true => sharc_isa::machine::Dep::TwoCycleResult,
        false => sharc_isa::machine::Dep::True,
    };
    let lat: Vec<usize> = ops.iter().map(|&x| m.latency(dep(x)) as usize).collect();
    let height = backward_heights(&succ, &lat);
    let stalls = simulate_stalls((&succ, &lat, &height), indeg);
    let float_pairs = ops.iter().filter(|&&x| is_float_comp(&run.ops[x])).count();
    stalls + float_pairs.div_ceil(4)
}

// TRLC-LINKS: REQ-TC-598
fn stall_dag(run: &Run, ops: &[usize]) -> (Vec<Vec<usize>>, Vec<usize>) {
    let idx: BTreeMap<usize, usize> = ops.iter().enumerate().map(|(i, &x)| (x, i)).collect();
    let mut succ = vec![Vec::new(); ops.len()];
    let mut indeg = vec![0usize; ops.len()];
    for (i, &x) in ops.iter().enumerate() {
        for j in run.succ[x]
            .iter()
            .filter_map(|s| idx.get(s).copied())
            .filter(|&j| j != i)
        {
            succ[i].push(j);
            indeg[j] += 1;
        }
    }
    (succ, indeg)
}

// TRLC-LINKS: REQ-TC-598
fn backward_heights(succ: &[Vec<usize>], lat: &[usize]) -> Vec<usize> {
    let mut height = vec![0usize; succ.len()];
    for i in (0..succ.len()).rev() {
        let best = succ[i].iter().map(|&j| height[j]).max().unwrap_or(0);
        height[i] = lat[i] + best;
    }
    height
}

// TRLC-LINKS: REQ-TC-598
fn simulate_stalls(
    (succ, lat, height): (&[Vec<usize>], &[usize], &[usize]),
    mut indeg: Vec<usize>,
) -> usize {
    let n = succ.len();
    let mut ready_at = vec![0usize; n];
    let mut done = vec![false; n];
    let (mut scheduled, mut t, mut stalls) = (0usize, 0usize, 0usize);
    while scheduled < n {
        if let Some(i) = pick_ready((&done, &indeg, &ready_at), height, t) {
            issue_op(
                i,
                (t, lat[i], &succ[i]),
                (&mut done, &mut indeg, &mut ready_at),
            );
            scheduled += 1;
            t += 1;
        } else {
            let wait = next_ready_wait((&done, &indeg, &ready_at), t);
            stalls += wait;
            t += wait;
        }
    }
    stalls
}

// TRLC-LINKS: REQ-TC-598
fn pick_ready(
    (done, indeg, ready_at): (&[bool], &[usize], &[usize]),
    height: &[usize],
    t: usize,
) -> Option<usize> {
    (0..done.len())
        .filter(|&i| !done[i] && indeg[i] == 0 && ready_at[i] <= t)
        .max_by_key(|&i| (height[i], std::cmp::Reverse(i)))
}

// TRLC-LINKS: REQ-TC-598
fn issue_op(
    i: usize,
    (t, lat_i, targets): (usize, usize, &[usize]),
    (done, indeg, ready_at): (&mut [bool], &mut [usize], &mut [usize]),
) {
    done[i] = true;
    for &j in targets {
        indeg[j] -= 1;
        ready_at[j] = ready_at[j].max(t + lat_i);
    }
}

// TRLC-LINKS: REQ-TC-598
fn next_ready_wait((done, indeg, ready_at): (&[bool], &[usize], &[usize]), t: usize) -> usize {
    let next_t = (0..done.len())
        .filter(|&i| !done[i] && indeg[i] == 0)
        .map(|i| ready_at[i])
        .min()
        .unwrap_or(t + 1);
    next_t.saturating_sub(t).max(1)
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-175
fn is_float_comp(mi: &MI) -> bool {
    use crate::mir::Op1;
    match mi {
        MI::Comp(_, Comp::Op2(op, ..)) => matches!(
            op,
            Op2::FAdd
                | Op2::FSub
                | Op2::FMul
                | Op2::FMin
                | Op2::FMax
                | Op2::FCopysign
                | Op2::FClip
                | Op2::FloatBy
                | Op2::FixBy
                | Op2::TruncBy
                | Op2::Scalb
        ),
        MI::Comp(_, Comp::Op1(op, ..)) => matches!(
            op,
            Op1::FPass
                | Op1::FNeg
                | Op1::FAbs
                | Op1::Float
                | Op1::Fix
                | Op1::Trunc
                | Op1::Rnd
                | Op1::Recips
                | Op1::Rsqrts
                | Op1::Mant
                | Op1::Logb
        ),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-596
/// Allocates or reuses region registers for each 2x2 load transpose quad.
fn bind_quads(
    mf: &mut MFunc,
    (quads, live, iso): (&[transpose::Quad], &BTreeSet<Reg>, bool),
    (inputs, outs): (&mut InputMap, &mut OutMap),
) -> Vec<RegPair> {
    let mut out = Vec::with_capacity(quads.len());
    for q in quads {
        let mut reg_for = |ab: (Reg, Reg)| {
            let r = if iso && live.contains(&ab.0) {
                let t = mf.vreg_like(ab.0);
                outs.insert(ab.0, t);
                t
            } else {
                ab.0
            };
            inputs.insert(ab, r);
            r
        };
        out.push((reg_for(q.pair0), reg_for(q.pair1)));
    }
    out
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-353
/// The instructions pairing `p` saves: a removed lane 1 computation one, an access about half
/// of one (it shares an instruction with a computation where it can), an index move pair
/// none, a gather pair minus one ([`gather`]).
fn saving(run: &Run, p: &Pairing) -> usize {
    let half: i64 = lane0_ops(p)
        .map(|(x, y)| {
            if gather::is_dag_move(run.mf, &run.ops[x]) {
                0
            } else if run.gather[y].is_some() {
                -2
            } else if run.mem[y].is_some() {
                1
            } else {
                2
            }
        })
        .sum();
    (half.max(0) / 2) as usize
}

// TRLC-LINKS: REQ-TC-353
/// `low = base - 1` before the region for every gather base of `p` (one instruction each).
fn gather_lows(
    mf: &mut MFunc,
    (run, p): (&Run, &Pairing),
    pre: &mut Vec<MI>,
) -> BTreeMap<Reg, Reg> {
    let bases: BTreeSet<Reg> = lane0_ops(p)
        .filter_map(|(x, _)| gather::base(run, x))
        .collect();
    let mut lows = BTreeMap::new();
    for b in bases {
        let low = mf.vreg(run.mf.class_of(b).unwrap_or(Class::I1));
        pre.push(MI::Modify(low, b, -1));
        lows.insert(b, low);
    }
    lows
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-353
/// Lane 0's operation `x` with its partner `y` as region code: the renamed operation, or the
/// sequences of an index move pair and a gather pair ([`gather`]).
fn lane0_code(
    mf: &mut MFunc,
    (run, np): (&Run, (&Names, &Pairing)),
    (x, y): (usize, usize),
) -> Vec<MI> {
    let m = lane0_op(run, np, (x, y));
    match (&m, gather::base(run, x)) {
        (MI::Mov(None, _, src), _) if gather::is_dag_move(run.mf, &run.ops[x]) => {
            gather::move_code(run, (x, y), *src)
        }
        (MI::Ld(r0, ..), Some(b)) => {
            let u = mf.vreg(Class::R);
            gather::code(run, (x, y), (*r0, np.0.lows[&b], u))
        }
        _ => vec![m],
    }
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-596, REQ-TC-597
/// `x1 = S(x0)` for every lane 1 value read outside the region (`live`), and the copies out
/// of an isolated region's lane 0 results (`outs`).
fn read_backs(
    run: &Run,
    p: &Pairing,
    (live, outs, quads): (&BTreeSet<Reg>, &BTreeMap<Reg, Reg>, &[transpose::Quad]),
) -> (Vec<MI>, usize) {
    let mut out: Vec<MI> = outs.iter().map(|(r0, t)| MI::Mov(None, *r0, *t)).collect();
    if crate::hooks::inject::on("slpblock_no_read_back") {
        return (out, 0);
    }
    let mut emitted = BTreeSet::new();
    let mut from_s = 0usize;
    for (r0, r1) in read_back_pairs(run, p, quads) {
        if live.contains(&r1) && emitted.insert(r1) {
            out.push(MI::FromS(r1, outs.get(&r0).copied().unwrap_or(r0)));
            from_s += 1;
        }
    }
    (out, from_s)
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-596
fn read_back_pairs(run: &Run, p: &Pairing, quads: &[transpose::Quad]) -> Vec<(Reg, Reg)> {
    let mut pairs: Vec<(Reg, Reg)> = quads.iter().flat_map(|q| [q.pair0, q.pair1]).collect();
    let lane1 = lane0_ops(p)
        .filter(|&(_, y)| !gather::is_dag_move(run.mf, &run.ops[y]))
        .filter_map(|(x, y)| Some((first_def(&run.ops[x])?, first_def(&run.ops[y])?)));
    pairs.extend(lane1);
    pairs
}

// TRLC-LINKS: REQ-TC-175
fn first_def(mi: &MI) -> Option<Reg> {
    mi.defs_uses().0.first().copied()
}

// TRLC-LINKS: REQ-TC-149
fn note(mf: &MFunc, id: u32, why: &str) {
    if crate::slp::debug_on() {
        eprintln!("slpblock {} run {:#x}: {}", mf.name, id & !REGION, why);
    }
}

// TRLC-LINKS: REQ-TC-175
/// The independent parts of pairing `p`: its operations joined by partners and by the run's
/// dependences between them (each band pair of a filter bank apart), each with its inputs.
/// Every part becomes a region of its own, so only one part's values are live in a region.
fn parts(run: &Run, p: &Pairing) -> Vec<Pairing> {
    let mut sets = linked(run, p);
    let mut by: BTreeMap<usize, Pairing> = BTreeMap::new();
    for (&x, role) in &p.role {
        let c = by.entry(sets.find(x)).or_default();
        c.role.insert(x, *role);
        c.swapped.extend(p.swapped.get(&x));
    }
    by.into_values().map(|c| with_inputs(run, p, c)).collect()
}

// TRLC-LINKS: REQ-TC-175
/// The operations of `p` joined with their partners and the region operations they feed.
fn linked(run: &Run, p: &Pairing) -> Sets {
    let mut sets = Sets::new(p.role.keys().copied());
    for (&x, role) in &p.role {
        let (Role::Lane0(y) | Role::Lane1(y)) = *role;
        let fed = run.succ[x].iter().filter(|z| p.role.contains_key(z));
        for z in fed.chain([&y]) {
            sets.join(x, *z);
        }
    }
    sets
}

/// Disjoint sets of operations (union-find with path halving).
struct Sets(BTreeMap<usize, usize>);

impl Sets {
    // TRLC-LINKS: REQ-TC-175
    fn new(items: impl Iterator<Item = usize>) -> Sets {
        Sets(items.map(|k| (k, k)).collect())
    }

    // TRLC-LINKS: REQ-TC-175
    fn find(&mut self, mut k: usize) -> usize {
        while self.0[&k] != k {
            let up = self.0[&self.0[&k]];
            self.0.insert(k, up);
            k = up;
        }
        k
    }

    // TRLC-LINKS: REQ-TC-175
    fn join(&mut self, a: usize, b: usize) {
        let (a, b) = (self.find(a), self.find(b));
        self.0.insert(a.max(b), a.min(b));
    }
}

// TRLC-LINKS: REQ-TC-175
/// The data operands of lane 0's operation `x` with those of its partner `y` they pair with.
fn operand_pairs(run: &Run, p: &Pairing, (x, y): (usize, usize)) -> Vec<(Reg, Reg)> {
    let mut theirs = data_operands(run.mf, &run.ops[y]);
    if p.swapped.contains(&x) {
        theirs.swap(0, 1);
    }
    let mine = data_operands(run.mf, &run.ops[x]);
    mine.into_iter().zip(theirs).collect()
}

// TRLC-LINKS: REQ-TC-175
/// Part `c` of pairing `p` with the inputs its lane 0 operations read.
fn with_inputs(run: &Run, p: &Pairing, mut c: Pairing) -> Pairing {
    let pairs: Vec<(usize, usize)> = lane0_ops(&c).collect();
    for xy in pairs {
        let used = operand_pairs(run, &c, xy).into_iter();
        c.inputs.extend(used.filter(|r| p.inputs.contains(r)));
    }
    c
}

// TRLC-LINKS: REQ-TC-175
/// Pairing `a` with part `b` added.
fn join(a: &mut Pairing, b: Pairing) {
    a.role.extend(b.role);
    a.swapped.extend(b.swapped);
    a.inputs.extend(b.inputs);
}

// TRLC-LINKS: REQ-TC-175
/// Whether region `c` saves more than it costs (the estimate of [`region`]: shared inputs
/// counted once, without the isolated mode's copies).
fn pays(run: &Run, c: &Pairing, at: usize) -> bool {
    let saved = 2 * saving(run, c);
    let live = used_outside(run, c, at);
    let reads: BTreeSet<Reg> = lane0_ops(c)
        .filter_map(|(_, y)| first_def(&run.ops[y]))
        .filter(|r| live.contains(r))
        .collect();
    saved / 2 >= ENTRY_EXIT + c.inputs.len() + reads.len() + 2
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-596, REQ-TC-598
/// Region code for part `c` if it pays and is validated (`id`: the run, for diagnostics).
fn checked_region(
    mf: &mut MFunc,
    run: &Run,
    (c, at, id, claimed): (&Pairing, usize, u32, &BTreeSet<usize>),
) -> Option<(Pairing, Vec<MI>)> {
    let reg = region(mf, run, (c, at, mode(id) & ISOLATED != 0, claimed));
    if reg.saved < reg.cost + 2 {
        note(
            mf,
            id,
            &format!("not paid: saves {}, costs {}", reg.saved, reg.cost),
        );
        return None;
    }
    let mut full = c.clone();
    full.absorbed = reg.absorbed;
    let mut idxs: Vec<usize> = full.all_ops().collect();
    idxs.sort_unstable();
    let before: Vec<MI> = idxs.iter().map(|&k| run.ops[k].clone()).collect();
    let live = used_outside(run, &full, at);
    let code = crate::slp_tv::StraightCode {
        before: &before,
        after: &reg.code,
    };
    if let Err(why) = crate::slp_tv::check_straight(mf, &code, &live) {
        assert!(
            std::env::var_os("SHARC_CC_SLP_TV_STRICT").is_none(),
            "slpblock: {} run {:#x}: not validated: {}",
            mf.name,
            id,
            why
        );
        note(mf, id, &format!("translation validation failed: {why}"));
        return None;
    }
    let msg = format!(
        "paired {} operations (+{} transposed), saves {}, costs {}",
        c.role.len(),
        full.absorbed.len(),
        reg.saved,
        reg.cost
    );
    note(mf, id, &msg);
    Some((full, reg.code))
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-598, REQ-TC-631
/// The validated regions of stage `p` in the mode of run `id`, split to stay within the data
/// register budget. Unpaid regions exceeding [`split::MAX_COPIES`] retry after splitting by
/// entry-copy count, and unpaid SHARC+ regions retry paired for 4-way latency hiding.
fn build(
    mf: &mut MFunc,
    run: &Run,
    (p, at, id, claimed): (Pairing, usize, u32, &mut BTreeSet<usize>),
) -> Vec<(Pairing, Vec<MI>)> {
    let force_split = mode(id) & SPLIT != 0;
    let cap = match (force_split, fused(id)) {
        (true, _) => split::SPLIT_CAP,
        (false, true) => split::fused_cap(),
        (false, false) => split::default_cap(),
    };
    let regions = split::split_stage(run, p, (at, cap, force_split, fused(id), claimed));
    let mut out = Vec::new();
    let mut failed_plus = Vec::new();
    for c in regions {
        let c = prune::prune_roots(run, c, (at, claimed));
        if let Some((full, code)) = checked_region(mf, run, (&c, at, id, claimed)) {
            claimed.extend(full.absorbed.iter().copied());
            out.push((full, code));
            continue;
        }
        try_copy_split(
            (mf, run),
            (c, at, cap, id, claimed),
            (&mut out, &mut failed_plus),
        );
    }
    if plus_float_lat() && failed_plus.len() >= 2 {
        merge_failed_plus((mf, run), (&failed_plus, at, cap, id, claimed), &mut out);
    }
    out
}

// TRLC-LINKS: REQ-TC-631
const MIN_PLUS_MERGE_OPS: usize = 12;

// TRLC-LINKS: REQ-TC-631
fn record_unpaid_plus(c: Pairing, failed_plus: &mut Vec<Pairing>) {
    if plus_float_lat() && c.role.len() >= MIN_PLUS_MERGE_OPS {
        failed_plus.push(c);
    }
}

// TRLC-LINKS: REQ-TC-631
fn try_copy_split(
    (mf, run): (&mut MFunc, &Run),
    (c, at, cap, id, claimed): (Pairing, usize, usize, u32, &mut BTreeSet<usize>),
    (out, failed_plus): (&mut Vec<(Pairing, Vec<MI>)>, &mut Vec<Pairing>),
) {
    if split::non_quad_copies(run, &c, claimed) <= split::MAX_COPIES {
        record_unpaid_plus(c, failed_plus);
        return;
    }
    for sub in split::split_by_copies(run, c, (at, cap, claimed)) {
        try_emit_sub((mf, run), (sub, at, id, claimed), (out, failed_plus));
    }
}

// TRLC-LINKS: REQ-TC-631
fn try_emit_sub(
    (mf, run): (&mut MFunc, &Run),
    (sub, at, id, claimed): (Pairing, usize, u32, &mut BTreeSet<usize>),
    (out, failed_plus): (&mut Vec<(Pairing, Vec<MI>)>, &mut Vec<Pairing>),
) {
    let sub = prune::prune_roots(run, sub, (at, claimed));
    if let Some((full, code)) = checked_region(mf, run, (&sub, at, id, claimed)) {
        claimed.extend(full.absorbed.iter().copied());
        out.push((full, code));
    } else {
        record_unpaid_plus(sub, failed_plus);
    }
}

// TRLC-LINKS: REQ-TC-631
fn merge_failed_plus(
    (mf, run): (&mut MFunc, &Run),
    (failed, at, cap, id, claimed): (&[Pairing], usize, usize, u32, &mut BTreeSet<usize>),
    out: &mut Vec<(Pairing, Vec<MI>)>,
) {
    let mut used = vec![false; failed.len()];
    for i in 0..failed.len() {
        if !used[i] {
            try_merge_partner(
                (mf, run),
                (failed, i, at, cap, id, claimed),
                (&mut used, out),
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-631
fn try_merge_partner(
    (mf, run): (&mut MFunc, &Run),
    (failed, i, at, cap, id, claimed): (&[Pairing], usize, usize, usize, u32, &mut BTreeSet<usize>),
    (used, out): (&mut [bool], &mut Vec<(Pairing, Vec<MI>)>),
) {
    for j in (i + 1)..failed.len() {
        if used[j] {
            continue;
        }
        let merged = split::can_merge_plus(run, (&failed[i], &failed[j]), (at, cap, claimed));
        if let Some((full, code)) = merged
            .as_ref()
            .and_then(|m| checked_region(mf, run, (m, at, id, claimed)))
        {
            claimed.extend(full.absorbed.iter().copied());
            out.push((full, code));
            used[i] = true;
            used[j] = true;
            return;
        }
    }
}

/// What [`transform`] works on: the run `insts[at..at + n]`, its identifier, the stages the
/// caller wants, and where to record the stages it changed.
struct Job<'w> {
    at: usize,
    n: usize,
    id: u32,
    want: &'w dyn Fn(u32) -> bool,
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-350, REQ-TC-540
/// Pairs the lanes of the run of `job`, one stage ([`stage`]) at a time: the identifiers of the
/// stages it rewrote (none when the regions kept cannot be ordered; `mf`'s instructions are
/// then unchanged). `defs`: the definitions of `mf` (crate::addrspan::defs_of).
fn transform(mf: &mut MFunc, job: &Job, defs: crate::addrspan::Defs) -> Vec<u32> {
    // A run none of whose stages is wanted keeps its code: no pairing to grow.
    if !(0..=STAGE_MASK).any(|s| (job.want)(job.id | s)) {
        return Vec::new();
    }
    let snap = mf.clone();
    let spans = deps::RunSpans::with_defs(&snap, defs);
    let run = Run::new(&snap, (job.at, job.n, fused(job.id)), spans);
    let grown = run.grow();
    let mut claimed: BTreeSet<usize> = grown.role.keys().copied().collect();
    let mut kept: Vec<((Pairing, Vec<MI>), u32)> = Vec::new();
    for (s, c) in stage::split(&run, &grown).into_iter().enumerate() {
        let id = job.id | s as u32;
        if !(job.want)(id) {
            continue;
        }
        for piece in build(mf, &run, (c, job.at, id, &mut claimed)) {
            kept.push((piece, id));
        }
    }
    // A region ending a DO body gets a NOP after it there (peep::finish_loops).
    let (new, ids) = orderable(&run, kept);
    match new {
        Some(new) if !ids.is_empty() => {
            mf.insts.splice(job.at..job.at + job.n, new);
            ids
        }
        _ => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-350
/// The run re-ordered around the regions `kept` (with their identifiers), or, when they cannot
/// all be ordered (pieces of a stage whose lane 1 operations feed an earlier piece), around
/// those kept one by one while the order still exists; the identifiers of the regions used.
fn orderable(run: &Run, kept: Vec<((Pairing, Vec<MI>), u32)>) -> (Option<Vec<MI>>, Vec<u32>) {
    let unique = |v: &Vec<((Pairing, Vec<MI>), u32)>| -> Vec<u32> {
        let mut seen = BTreeSet::new();
        v.iter()
            .map(|(_, id)| *id)
            .filter(|id| seen.insert(*id))
            .collect()
    };
    let all: Vec<(Pairing, Vec<MI>)> = kept.iter().map(|(r, _)| r.clone()).collect();
    if let Some(new) = stage::schedule(run, all) {
        return (Some(new), unique(&kept));
    }
    let mut ok: Vec<((Pairing, Vec<MI>), u32)> = Vec::new();
    for r in kept {
        ok.push(r);
        let trial: Vec<(Pairing, Vec<MI>)> = ok.iter().map(|(r, _)| r.clone()).collect();
        if stage::schedule(run, trial).is_none() {
            ok.pop();
        }
    }
    let ids = unique(&ok);
    (
        stage::schedule(run, ok.into_iter().map(|(r, _)| r).collect()),
        ids,
    )
}

// TRLC-LINKS: REQ-TC-175
/// The straight-line runs of `mf` outside SIMD regions, at least [`MIN_RUN`] long: (start,
/// length, identifier).
fn runs(mf: &MFunc) -> Vec<(usize, usize, u32)> {
    let (simd, _) = crate::simd::simd_states(mf);
    let mut out = Vec::new();
    let (mut label, mut nth, mut k) = (0u32, 0u32, 0);
    while k < mf.insts.len() {
        if let MI::Label(l) = mf.insts[k] {
            (label, nth) = (l, 0);
        }
        let n = mf.insts[k..]
            .iter()
            .take_while(|mi| crate::sched::straight_op(mi))
            .count();
        if n >= MIN_RUN && simd[k] != Some(true) {
            out.push((k, n, REGION | (label << 10) | (nth.min(63) << 4)));
            nth += 1;
        }
        k += n.max(1);
    }
    out
}

/// [`set_mode`] bit: inputs and results through region-local registers.
pub(crate) const ISOLATED: u8 = 1;
/// [`set_mode`] bit: one region per group of independent parts ([`groups`]), not one for the
/// whole pairing of the run.
pub(crate) const SPLIT: u8 = 2;
/// [`set_mode`] bit (on any stage of a run): the run takes no lane work of later runs
/// ([`fuse`]).
pub(crate) const NOFUSE: u8 = 4;

thread_local! {
    /// Run fusion ([`fuse`]) is off ([`without_fusion`]).
    pub(crate) static NO_FUSION: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The runs (first-stage identifiers) that took lane work of a later run ([`fuse`]) in some
    /// build since [`clear_modes`].
    static FUSED: std::cell::RefCell<BTreeSet<u32>> = const { std::cell::RefCell::new(BTreeSet::new()) };
    /// The modes of regions (identifiers) other than 0 ([`set_mode`]).
    static MODES: std::cell::RefCell<BTreeMap<u32, u8>> = const { std::cell::RefCell::new(BTreeMap::new()) };
}

// TRLC-LINKS: REQ-TC-175
/// The build mode of region `id`: [`ISOLATED`] (its inputs copied into region-local registers
/// before SimdOn and its lane 0 results copied out after SimdOff, so the allocator's spill code
/// for values live across a region stays outside it) and [`SPLIT`] (fewer values live in each
/// region). The allocation driver sets them for a region whose allocation put stack accesses
/// into it or failed (lib.rs); 0 is the default.
pub(crate) fn set_mode(id: u32, m: u8) {
    MODES.with(|s| {
        let mut s = s.borrow_mut();
        if m == 0 {
            s.remove(&id);
        } else {
            s.insert(id, m);
        }
    });
}

// TRLC-LINKS: REQ-TC-175
/// Every region back to mode 0.
pub(crate) fn clear_modes() {
    MODES.with(|s| s.borrow_mut().clear());
    FUSED.with(|f| f.borrow_mut().clear());
}

// TRLC-LINKS: REQ-TC-356
/// `f` run with run fusion ([`fuse`]) off.
pub(crate) fn without_fusion<T>(f: impl FnOnce() -> T) -> T {
    let was = NO_FUSION.with(|c| c.replace(true));
    let out = f();
    NO_FUSION.with(|c| c.set(was));
    out
}

// TRLC-LINKS: REQ-TC-470
/// The state the region builds depend on besides the function and the wanted candidates:
/// whether fusion is off ([`without_fusion`]) and the build modes ([`set_mode`]).
pub(crate) fn build_state() -> (bool, Vec<(u32, u8)>) {
    let modes = MODES.with(|s| s.borrow().iter().map(|(k, m)| (*k, *m)).collect());
    (NO_FUSION.with(std::cell::Cell::get), modes)
}

// TRLC-LINKS: REQ-TC-470
/// `f` run with the runs it records as fused ([`fused`]) returned apart; they are recorded
/// as well.
pub(crate) fn recording_fused<T>(f: impl FnOnce() -> T) -> (T, BTreeSet<u32>) {
    let before = FUSED.with(|s| std::mem::take(&mut *s.borrow_mut()));
    let out = f();
    let grown = FUSED.with(|s| std::mem::replace(&mut *s.borrow_mut(), before));
    add_fused(&grown);
    (out, grown)
}

// TRLC-LINKS: REQ-TC-470
/// Records the runs `grown` as fused ([`fused`]), as the build that fused them did.
pub(crate) fn add_fused(grown: &BTreeSet<u32>) {
    FUSED.with(|s| s.borrow_mut().extend(grown.iter().copied()));
}

// TRLC-LINKS: REQ-TC-356
/// Whether the run of region `id` took lane work of a later run in some build ([`fuse`]).
pub(crate) fn fused(id: u32) -> bool {
    FUSED.with(|f| f.borrow().contains(&(id & !STAGE_MASK)))
}

// TRLC-LINKS: REQ-TC-356
/// Whether flag readers count only for the groups they test in fused runs (default on;
/// `SHARC_CC_FUSE_PRECISE=0` counts them for every group, as in runs not fused).
pub(super) fn precise_fusion() -> bool {
    std::env::var("SHARC_CC_FUSE_PRECISE").map_or(true, |v| v != "0")
}

// TRLC-LINKS: REQ-TC-356
/// Whether some stage of the run with first-stage identifier `id` is in a build mode without
/// fusion ([`NOFUSE`]).
fn no_fusion(id: u32) -> bool {
    (0..=STAGE_MASK).any(|s| mode(id | s) & NOFUSE != 0)
}

// TRLC-LINKS: REQ-TC-175
fn mode(id: u32) -> u8 {
    MODES.with(|s| s.borrow().get(&id).copied().unwrap_or(0))
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-540
/// Pairs the lanes of every straight-line run `want` accepts (identifiers in [`REGION`]
/// form), appending the identifiers of the runs it changed to `changed`.
pub(crate) fn pair_runs(mf: &mut MFunc, want: &dyn Fn(u32) -> bool, changed: &mut Vec<u32>) {
    // Code in external memory runs once per call setup at most (the SIMD regions' single NOP
    // of MODE1 effect latency would not do there either, PGR table A-11).
    if std::env::var_os("SHARC_CC_NOSLPBLOCK").is_some() || mf.external_code {
        return;
    }
    if !NO_FUSION.with(|c| c.get()) {
        let grown = fuse::fuse(mf, want);
        FUSED.with(|f| f.borrow_mut().extend(grown));
    }
    // Last run first: a rewrite changes only the indices after it. The definitions of the
    // address analysis are found again only after a run was rewritten.
    let mut defs = None;
    for (at, n, id) in runs(mf).into_iter().rev() {
        let job = Job { at, n, id, want };
        let d = defs.take().unwrap_or_else(|| crate::addrspan::defs_of(mf));
        let ids = transform(mf, &job, d.clone());
        if ids.is_empty() {
            defs = Some(d);
        }
        changed.extend(ids);
    }
}

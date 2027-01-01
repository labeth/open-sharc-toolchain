// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Lane pairing (superword-level parallelism, Larsen and Amarasinghe, PLDI 2000) for the two
//! processing elements: a hardware-loop body that computes two independent results side by
//! side, for example two output channels, runs each result in its own processing element,
//! the first ("lane 0") in PEx on the R registers and the second ("lane 1") in PEy on the
//! complementary S registers (PGR 3-40..3-42).
//!
//! Unlike [`crate::simd`], which runs iterations 2k and 2k + 1 together, each iteration stays
//! one iteration, and every lane executes exactly the operations of its result in their
//! original order. So the transformation is bit-exact for any operation, float additions
//! included, without `-ffast-math`; there is no odd-count tail and no fallback loop.
//!
//! The body is split into two isomorphic lanes plus shared operations:
//!
//! - the seeds are the loop-carried registers (accumulators, paired by definition order) and
//!   the stores (a store to word `o` of a pointer pairs with the store to word `o + 1`);
//! - from a pair of operations, the operands are paired: two values defined in the body pair
//!   their definitions (same operation, operands paired in turn); two loop invariants become
//!   one register holding the lane 0 value in R and the lane 1 value in S; the same value in
//!   both lanes makes its definition shared (computed identically in both processing
//!   elements, from shared inputs only);
//! - a pair of loads (or stores) goes through one pointer, lane 1 at the next word: the
//!   SIMD access moves the implicit word at address + 1 for PEy (PGR table 6-4);
//! - a shared load is a broadcast load: through I1 from DM with MODE1 BDCST1, or through I9
//!   from PM with BDCST9, both processing elements receive the same word (PGR 6-28). At most
//!   one pointer per space, used only by shared loads.
//!
//! Memory order: lane 1's accesses move to their partner's place; every pair of word
//! accesses whose order changes must be two loads or provably different words (the same
//! pointer at different offsets). Values of lane 1 must not be used after the loop, except
//! the carried ones, which are read back from PEy (`FromS`).
//!
//! ```text
//!     v = a (lane 0 invariant of a pair (a, b));  I1 = p (DM broadcast);  I9 = q (PM)
//!     SimdOn: Sv = Rb, Sx0 = Rx1 (carried pairs), Sc = Rc (shared invariants);
//!             BIT SET MODE1 PEYEN [| BDCST1 | BDCST9];  NOP
//!     LCNTR = n, DO body: lane 0 and shared operations (lane 1 removed; its pointer
//!                         updates kept as MODIFY)
//!     BIT CLR MODE1 PEYEN [| BDCST1 | BDCST9];  NOP
//!     p = I1;  q = I9;  x1 = Sx0 (carried pairs)
//! ```

use crate::mir::{Addr, Class, Comp, MFunc, Op2, Reg, BDCST1, BDCST9, MI};
use std::collections::{BTreeMap, BTreeSet};

mod lanes40;

pub(crate) use lanes40::{always as lanes40_always, FORM as LANES40};

/// The instruction span and end label of a hardware loop (`DO` at `d`, `LoopEnd` at `e`).
#[derive(Clone, Copy, Debug)]
pub struct LoopSpan {
    pub d: usize,
    pub e: usize,
    pub end: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Role {
    /// Lane 0, with the index of its lane 1 partner.
    Lane0(usize),
    /// Lane 1, with the index of its lane 0 partner.
    Lane1(usize),
    Shared,
}

/// What one access moves (PGR 7-44, 7-48).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// A 32-bit word: in SIMD mode the access also moves the next word for PEy.
    Word,
    /// A native 40-bit word: only the explicit access, in either mode ([`lanes40`]).
    Wide,
    /// The long word of a 40-bit value in the default form, through PX ([`lanes40`]).
    Long,
}

/// A body memory access: pointer, word offset from the pointer's value at the start of the
/// iteration, store, PM space, and what it moves.
#[derive(Clone, Copy, Debug)]
struct Access {
    ptr: Reg,
    off: i64,
    store: bool,
    pm: bool,
    kind: Kind,
}

struct Body<'a> {
    mf: &'a MFunc,
    ops: Vec<MI>,
    /// Definition position of every R-class register defined in the body (once each).
    def: BTreeMap<Reg, usize>,
    /// Registers used at or before their definition: carried around the loop.
    carried: BTreeSet<Reg>,
    mem: Vec<Option<Access>>,
}

#[derive(Clone, Default)]
struct State {
    role: BTreeMap<usize, Role>,
    /// Invariant pairs (lane 0 register, lane 1 register), different registers.
    inv: BTreeSet<(Reg, Reg)>,
    /// Invariants used identically by both lanes.
    shared_inv: BTreeSet<Reg>,
}

/// Refusal: an access whose address is not a constant step of a virtual pointer (lanes at
/// computed addresses, a gather: PEy only reaches address + 1, PGR table 6-4, and a DAG
/// register cannot be written from PEy, PGR 6-28; such reads stay SISD).
const GATHER: &str = "gather: an access at a computed address (never paired)";
/// Refusal: an operation lane pairing does not handle (conditional, flags, carry, a non-data
/// register).
const UNSUPPORTED: &str = "unsupported operation (conditional, carry, or non-data register)";

// TRLC-LINKS: REQ-TC-148
/// Whether some access of the body goes through a pointer the body computes (other than by
/// stepping it with MODIFY or a post-modify): a gather.
fn has_gather(ops: &[MI]) -> bool {
    let computed: BTreeSet<Reg> = ops
        .iter()
        .filter(|mi| !matches!(mi, MI::Modify(..) | MI::Ld(..) | MI::St(..)))
        .flat_map(|mi| mi.defs_uses().0)
        .collect();
    ops.iter().any(|mi| match mi {
        MI::Ld(_, _, a) | MI::St(_, _, a) | MI::LdC(_, _, a) | MI::StC(_, _, a) => {
            let regs = match a {
                Addr::Off(p, _) | Addr::PostImm(p, _) => vec![*p],
                Addr::Post(p, m) | Addr::PreM(p, m) => vec![*p, *m],
                _ => Vec::new(),
            };
            regs.iter().any(|r| computed.contains(r))
        }
        _ => false,
    })
}

fn is_rv(mf: &MFunc, r: Reg) -> bool {
    mf.class_of(r) == Some(Class::R) && r.is_virtual()
}

fn mconst(m: &Reg) -> Option<i64> {
    match m {
        Reg::M(6 | 14) => Some(1),
        Reg::M(5 | 13) => Some(0),
        Reg::M(7 | 15) => Some(-1),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-148
/// Returns the offset of `p` before adding `delta`, and advances its running offset in `cum`.
fn step_cum(cum: &mut BTreeMap<Reg, i64>, p: Reg, delta: i64) -> (Reg, i64) {
    let o = *cum.get(&p).unwrap_or(&0);
    *cum.entry(p).or_insert(0) += delta;
    (p, o)
}

// TRLC-LINKS: REQ-TC-148
/// Resolves `(pointer, offset)` for an offset or constant-step post-modify address.
fn access_step(a: &Addr, cum: &mut BTreeMap<Reg, i64>) -> Result<(Reg, i64), &'static str> {
    let (p, off) = match a {
        Addr::Off(p, o) => (*p, *cum.get(p).unwrap_or(&0) + *o as i64),
        Addr::PostImm(p, c) => step_cum(cum, *p, *c as i64),
        Addr::Post(p, m) => step_cum(cum, *p, mconst(m).ok_or(GATHER)?),
        _ => return Err(GATHER),
    };
    if !p.is_virtual() {
        return Err(GATHER);
    }
    Ok((p, off))
}

// TRLC-LINKS: REQ-TC-148, REQ-TC-382
/// Validates a compute operation: unconditional unary or non-carry binary on virtual R regs.
fn check_comp(mf: &MFunc, comp: &Comp) -> Result<(), &'static str> {
    match comp {
        Comp::Op2(op, x, a, b)
            if !matches!(op, Op2::AddCi | Op2::SubCi)
                && [*x, *a, *b].iter().all(|r| is_rv(mf, *r)) =>
        {
            Ok(())
        }
        Comp::Op1(_, x, a) if [*x, *a].iter().all(|r| is_rv(mf, *r)) => Ok(()),
        _ => Err(UNSUPPORTED),
    }
}

// TRLC-LINKS: REQ-TC-148
/// Validates a memory instruction and computes its [`Access`].
fn check_mem_inst(
    mf: &MFunc,
    mi: &MI,
    cum: &mut BTreeMap<Reg, i64>,
) -> Result<Access, &'static str> {
    let (MI::Ld(r, pm, a) | MI::St(r, pm, a)) = mi else {
        return Err(GATHER);
    };
    // A 40-bit register moves a native 40-bit word (REQ-TC-1527): in such a block a SIMD
    // access makes the explicit access only (PGR 6-18), so it is never a lane.
    if !is_rv(mf, *r) || mf.is_wide(*r) {
        return Err(GATHER);
    }
    let (ptr, off) = access_step(a, cum)?;
    Ok(Access {
        ptr,
        off,
        store: matches!(mi, MI::St(..)),
        pm: *pm,
        kind: Kind::Word,
    })
}

// TRLC-LINKS: REQ-TC-148, REQ-TC-382
/// Validates one instruction of a loop body, updating `cum` and returning its access if any.
fn check_body_inst(
    mf: &MFunc,
    mi: &MI,
    cum: &mut BTreeMap<Reg, i64>,
) -> Result<Option<Access>, &'static str> {
    match mi {
        MI::Ld(..) | MI::St(..) | MI::LdC(..) | MI::StC(..) => {
            check_mem_inst(mf, mi, cum).map(Some)
        }
        MI::Modify(p, q, c) if p == q && p.is_virtual() => {
            *cum.entry(*p).or_insert(0) += *c as i64;
            Ok(None)
        }
        MI::Comp(None, c) => check_comp(mf, c).map(|()| None),
        MI::Mov(None, x, a) if is_rv(mf, *x) && is_rv(mf, *a) => Ok(None),
        _ => Err(UNSUPPORTED),
    }
}

// TRLC-LINKS: REQ-TC-148
/// Records every virtual R-register defined by `mi` at position `k`, rejecting redefinitions.
fn record_defs(
    mf: &MFunc,
    def: &mut BTreeMap<Reg, usize>,
    (k, mi): (usize, &MI),
) -> Result<(), &'static str> {
    for r in mi.defs_uses().0 {
        if is_rv(mf, r) && def.insert(r, k).is_some() {
            return Err("a register defined twice in the body");
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-148
/// Registers used at or before their definition (later in the body): carried around the loop.
fn find_carried(ops: &[MI], def: &BTreeMap<Reg, usize>) -> BTreeSet<Reg> {
    ops.iter()
        .enumerate()
        .flat_map(|(k, mi)| {
            mi.defs_uses()
                .1
                .into_iter()
                .filter(move |r| def.get(r).is_some_and(|dk| *dk >= k))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-054
/// Whether `b` accesses word + 1 of `a` through the same pointer and memory space.
fn adjacent_access(a: Access, b: Access) -> bool {
    (a.ptr, a.pm, a.off + 1) == (b.ptr, b.pm, b.off)
}

impl<'a> Body<'a> {
    // TRLC-LINKS: REQ-TC-148
    /// The body's operations, if every one is supported: data-register loads and stores
    /// through virtual pointers (offset, or post-modify by a constant), pointer MODIFYs,
    /// unconditional computations and moves on virtual data registers, each register
    /// defined at most once.
    fn new(mf: &'a MFunc, ops: Vec<MI>) -> Result<Body<'a>, &'static str> {
        if has_gather(&ops) {
            return Err(GATHER);
        }
        let mut def = BTreeMap::new();
        let mut mem = Vec::with_capacity(ops.len());
        let mut cum: BTreeMap<Reg, i64> = BTreeMap::new();
        for (k, mi) in ops.iter().enumerate() {
            mem.push(check_body_inst(mf, mi, &mut cum)?);
            record_defs(mf, &mut def, (k, mi))?;
        }
        let carried = find_carried(&ops, &def);
        Ok(Body {
            mf,
            ops,
            def,
            carried,
            mem,
        })
    }

    /// Pairs the values `a` (lane 0) and `b` (lane 1). A 40-bit value pairs with a 40-bit value
    /// only: the pair is one register, of one width.
    fn pair_regs(&self, st: &mut State, a: Reg, b: Reg) -> bool {
        if self.mf.is_wide(a) != self.mf.is_wide(b) {
            return false;
        }
        if a == b {
            return self.share_reg(st, a);
        }
        match (self.def.get(&a), self.def.get(&b)) {
            (Some(x), Some(y)) => {
                self.carried.contains(&a) == self.carried.contains(&b) && self.pair_ops(st, *x, *y)
            }
            (None, None) => {
                st.inv.insert((a, b));
                true
            }
            _ => false,
        }
    }

    fn share_reg(&self, st: &mut State, a: Reg) -> bool {
        match self.def.get(&a) {
            Some(k) => self.share_op(st, *k),
            None => {
                st.shared_inv.insert(a);
                true
            }
        }
    }

    fn share_op(&self, st: &mut State, k: usize) -> bool {
        match st.role.get(&k) {
            Some(Role::Shared) => return true,
            Some(_) => return false,
            None => {}
        }
        st.role.insert(k, Role::Shared);
        match &self.ops[k] {
            MI::Ld(..) => true,
            MI::St(..) => false,
            mi => mi.defs_uses().1.into_iter().all(|u| self.share_reg(st, u)),
        }
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-1600
    /// Whether the accesses `x` and `y` can be the two lanes of one operation: 32-bit words
    /// next to each other (one access moves both), or two 40-bit values of one kind, each
    /// moved by an access of its own wherever it is ([`lanes40`]).
    fn mem_adjacent(&self, x: usize, y: usize) -> bool {
        match (self.mem[x], self.mem[y]) {
            (Some(a), Some(b)) if a.kind != b.kind => false,
            (Some(a), Some(b)) => a.kind != Kind::Word || adjacent_access(a, b),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-054
    fn pair_comp_inputs(&self, st: &mut State, a: &Comp, b: &Comp) -> bool {
        match (a, b) {
            (Comp::Op2(o0, _, a0, b0), Comp::Op2(o1, _, a1, b1)) if o0 == o1 => {
                self.pair_regs(st, *a0, *a1) && self.pair_regs(st, *b0, *b1)
            }
            (Comp::Op1(o0, _, a0), Comp::Op1(o1, _, a1)) if o0 == o1 => {
                self.pair_regs(st, *a0, *a1)
            }
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-054
    fn pair_op_inputs(&self, st: &mut State, (x, y): (usize, usize)) -> bool {
        match (&self.ops[x], &self.ops[y]) {
            (MI::Comp(None, c0), MI::Comp(None, c1)) => self.pair_comp_inputs(st, c0, c1),
            (MI::Mov(None, _, a0), MI::Mov(None, _, a1)) => self.pair_regs(st, *a0, *a1),
            (MI::Ld(..), MI::Ld(..)) => self.mem_adjacent(x, y),
            (MI::St(v0, ..), MI::St(v1, ..)) => {
                self.mem_adjacent(x, y) && self.pair_regs(st, *v0, *v1)
            }
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-054
    fn pair_ops(&self, st: &mut State, x: usize, y: usize) -> bool {
        match (st.role.get(&x), st.role.get(&y)) {
            (Some(Role::Lane0(p)), Some(Role::Lane1(q))) => return *p == y && *q == x,
            (None, None) if x != y => {}
            _ => return false,
        }
        st.role.insert(x, Role::Lane0(y));
        st.role.insert(y, Role::Lane1(x));
        self.pair_op_inputs(st, (x, y))
    }

    // TRLC-LINKS: REQ-TC-054
    /// Tries pairing `(a, b)` in either lane orientation on a copy of `st`.
    fn try_pair_either(&self, st: &State, (a, b): (Reg, Reg)) -> Option<State> {
        for (x, y) in [(a, b), (b, a)] {
            let mut t = st.clone();
            if self.pair_regs(&mut t, x, y) {
                return Some(t);
            }
        }
        None
    }

    // TRLC-LINKS: REQ-TC-054
    /// Pairs carried register `a` with the first unpaired partner in `rest`, or marks it shared.
    fn pair_carried_with(&self, st: &mut State, a: Reg, rest: &[Reg]) -> bool {
        let partner = rest
            .iter()
            .copied()
            .filter(|b| !st.role.contains_key(&self.def[b]))
            .find_map(|b| self.try_pair_either(st, (a, b)));
        match partner {
            Some(next) => {
                *st = next;
                true
            }
            None => self.share_reg(st, a),
        }
    }

    // TRLC-LINKS: REQ-TC-054
    /// Seeds pairing from loop-carried registers in definition order.
    fn seed_carried(&self, st: &mut State) -> bool {
        let mut carried: Vec<Reg> = self.carried.iter().copied().collect();
        carried.sort_by_key(|r| self.def[r]);
        for (i, &a) in carried.iter().enumerate() {
            if st.role.contains_key(&self.def[&a]) {
                continue;
            }
            if !self.pair_carried_with(st, a, &carried[i + 1..]) {
                return false;
            }
        }
        true
    }

    // TRLC-LINKS: REQ-TC-054
    /// Finds an unpaired store adjacent to `a` (word `a.off + 1` of the same pointer).
    fn find_store_partner(&self, st: &State, a: Access) -> Option<usize> {
        (0..self.ops.len()).find(|j| {
            !st.role.contains_key(j)
                && self.mem[*j].is_some_and(|b| b.store && adjacent_access(a, b))
        })
    }

    // TRLC-LINKS: REQ-TC-054
    /// Seeds pairing from stores (word `o` paired with word `o + 1` of the same pointer).
    fn seed_stores(&self, st: &mut State) -> bool {
        for k in 0..self.ops.len() {
            let Some(a) = self.mem[k].filter(|a| a.store && !st.role.contains_key(&k)) else {
                continue;
            };
            let Some(j) = self.find_store_partner(st, a) else {
                return false;
            };
            if !self.pair_ops(st, k, j) {
                return false;
            }
        }
        true
    }

    // TRLC-LINKS: REQ-TC-054
    /// Pairs the seeds: carried registers (in definition order, each with the first later
    /// one it pairs with, in either orientation; a carried register that pairs with none
    /// must be shared), then stores (word `o` with word `o + 1` of the same pointer).
    fn seed(&self) -> Option<State> {
        let mut st = State::default();
        (self.seed_carried(&mut st) && self.seed_stores(&mut st)).then_some(st)
    }
}

// TRLC-LINKS: REQ-TC-149
/// Whether `SHARC_CC_SLP_DEBUG` asks for the reasons loops are not paired (stderr).
pub(crate) fn debug_on() -> bool {
    std::env::var_os("SHARC_CC_SLP_DEBUG").is_some()
}

// TRLC-LINKS: REQ-TC-149
/// Reports why the loop ending at `end` of `mf` is not lane-paired (with `SHARC_CC_SLP_DEBUG`);
/// always `None`.
pub(crate) fn refuse<T>(mf: &MFunc, end: u32, why: &str) -> Option<T> {
    let msg = format!("slp {} loop {}: not paired: {}", mf.name, end, why);
    if debug_on() {
        eprintln!("{msg}");
    }
    REFUSALS.with(|r| {
        let mut r = r.borrow_mut();
        if r.len() < 256 {
            r.push(msg);
        }
    });
    None
}

thread_local! {
    /// The last refusals of [`refuse`] on this thread (at most 256), for [`take_refusals`].
    pub(crate) static REFUSALS: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

// TRLC-LINKS: REQ-TC-149
/// The reasons recorded since the last call: why loops were not lane-paired (the
/// `SHARC_CC_SLP_DEBUG` lines), on this thread.
pub fn take_refusals() -> Vec<String> {
    REFUSALS.with(|r| std::mem::take(&mut *r.borrow_mut()))
}

/// The broadcast pointers (DM, PM) and the carried pairs (lane 0, lane 1) of a pairing.
type Checked = ([Option<Reg>; 2], Vec<(Reg, Reg)>);

// TRLC-LINKS: REQ-TC-054
/// The checks of a pairing `st` of the body `b` of the loop `(d, e, end)`
/// ([`roles_complete`], [`broadcast_ptrs`], [`order_kept`], [`carried_pairs`], no
/// enclosing SIMD region). Returns the broadcast pointers and the carried pairs, or the
/// refusal.
fn checked(
    mf: &MFunc,
    (b, st): (&Body, &State),
    (d, e, end): (usize, usize, u32),
) -> Option<Checked> {
    if let Err(why) = roles_complete(mf, b, st) {
        return refuse(mf, end, why);
    }
    let bptr = match broadcast_ptrs(b, st) {
        Ok(p) => p,
        Err(why) => return refuse(mf, end, why),
    };
    if !order_kept(b, st) {
        return refuse(
            mf,
            end,
            "memory order: lane 1 access moves past a possibly aliasing store",
        );
    }
    let Some(carried) = carried_pairs(mf, (b, st), (d, e)) else {
        return refuse(mf, end, "a lane 1 value is used after the loop");
    };
    // Is the loop inside a region already (it would be nested)? Then leave it.
    let inside = mf.insts[..d].iter().rev().find_map(|m| match m {
        MI::SimdOn(..) => Some(true),
        MI::SimdOff(_) => Some(false),
        _ => None,
    });
    if inside.unwrap_or(false) {
        return refuse(mf, end, "already inside a SIMD region");
    }
    Some((bptr, carried))
}

// TRLC-LINKS: REQ-TC-054
/// Every value and store belongs to a lane or is shared, and some pair exists.
fn roles_complete(mf: &MFunc, b: &Body, st: &State) -> Result<(), &'static str> {
    for k in 0..b.ops.len() {
        let defines = b.ops[k].defs_uses().0.iter().any(|r| is_rv(mf, *r));
        if (defines || b.mem[k].is_some_and(|a| a.store)) && !st.role.contains_key(&k) {
            return Err("an operation belongs to no lane and is not shared");
        }
    }
    if !st.role.values().any(|r| matches!(r, Role::Lane0(_))) {
        return Err("no lane pair (all shared)");
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-054
/// The broadcast pointers: one per space, used only by shared loads (and their MODIFYs),
/// and not in the other space.
fn broadcast_ptrs(b: &Body, st: &State) -> Result<[Option<Reg>; 2], &'static str> {
    let mut bptr: [Option<Reg>; 2] = [None, None];
    let shared = (0..b.ops.len()).filter(|k| st.role.get(k) == Some(&Role::Shared));
    for a in shared.filter_map(|k| b.mem[k]) {
        let s = &mut bptr[a.pm as usize];
        if s.is_some_and(|p| p != a.ptr) {
            return Err("shared loads through two pointers of one space");
        }
        *s = Some(a.ptr);
    }
    (0..b.ops.len()).try_for_each(|k| broadcast_use_ok((b, st), &bptr, k))?;
    Ok(bptr)
}

// TRLC-LINKS: REQ-TC-420
/// The broadcast pointers with a DM one moved to PM (I9 with BDCST9, PGR 6-28) when the
/// lanes access DM and never PM: the broadcast load then shares an instruction with a lane
/// load (type 1, one DM and one PM access, PGR 9-7) instead of queueing on the DM bus.
/// Internal memory is one address space for both buses (crate::regalloc::flip_spaces makes
/// the same assumption). The flag says whether it moved.
fn pm_broadcast(b: &Body, st: &State, bptr: [Option<Reg>; 2]) -> ([Option<Reg>; 2], bool) {
    let lane = |k: &usize| matches!(st.role.get(k), Some(Role::Lane0(_)));
    let lane_mem: Vec<Access> = (0..b.ops.len())
        .filter(lane)
        .filter_map(|k| b.mem[k])
        .collect();
    let dm_bound = lane_mem.iter().any(|a| !a.pm) && lane_mem.iter().all(|a| !a.pm);
    match bptr {
        [Some(p), None] if dm_bound => ([None, Some(p)], true),
        _ => (bptr, false),
    }
}

// TRLC-LINKS: REQ-TC-420
/// A shared load through the broadcast pointer (already renamed to I9) as a PM access: the
/// space flag, and a modify register of DAG2 (M4-M7 -> M12-M15).
fn to_pm_space(mi: &mut MI) {
    let MI::Ld(_, pm, a) = mi else { return };
    let base = match a {
        Addr::Off(p, _) | Addr::PostImm(p, _) | Addr::Post(p, _) | Addr::PreM(p, _) => *p,
        _ => return,
    };
    if base != Reg::I(9) {
        return;
    }
    *pm = true;
    if let Addr::Post(_, Reg::M(m)) | Addr::PreM(_, Reg::M(m)) = a {
        if *m < 8 {
            *m += 8;
        }
    }
}

// TRLC-LINKS: REQ-TC-054
/// Access `k` does not use a broadcast pointer unless it is a shared load in its space.
fn broadcast_use_ok(
    (b, st): (&Body, &State),
    bptr: &[Option<Reg>; 2],
    k: usize,
) -> Result<(), &'static str> {
    let Some(a) = b.mem[k] else { return Ok(()) };
    if bptr[a.pm as usize] == Some(a.ptr) && st.role.get(&k) != Some(&Role::Shared) {
        return Err("broadcast pointer also used by a lane access");
    }
    if bptr[!a.pm as usize] == Some(a.ptr) {
        return Err("broadcast pointer used in both spaces");
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-241
/// Two accesses certainly touch different words: one pointer at different offsets, or
/// pointers into different globals ([`crate::ptr_roots`]).
fn words_apart(mf: &MFunc, a: &Access, c: &Access) -> bool {
    if a.ptr == c.ptr {
        return a.pm == c.pm && a.off != c.off;
    }
    crate::ptr_roots::apart(mf, a.ptr, c.ptr)
}

// TRLC-LINKS: REQ-TC-054
/// Memory order: lane 1 accesses take their partner's place; every pair of accesses whose
/// order changes is two loads or provably different words.
fn order_kept(b: &Body, st: &State) -> bool {
    let newpos = |k: usize| match st.role.get(&k) {
        Some(Role::Lane1(p)) => *p,
        _ => k,
    };
    let n = b.ops.len();
    let swapped = |x: usize, y: usize| {
        newpos(x) >= newpos(y)
            && st.role.get(&x) != Some(&Role::Lane1(y))
            && st.role.get(&y) != Some(&Role::Lane1(x))
    };
    (0..n).all(|x| {
        (x + 1..n).all(|y| match (b.mem[x], b.mem[y]) {
            (Some(a), Some(c)) if swapped(x, y) => {
                !(a.store || c.store) || words_apart(b.mf, &a, &c)
            }
            _ => true,
        })
    })
}

// TRLC-LINKS: REQ-TC-054
/// The carried pairs (lane 0, lane 1 register), read back from PEy after the loop, if no
/// other lane 1 value is used after the loop `d..=e`.
fn carried_pairs(
    mf: &MFunc,
    (b, st): (&Body, &State),
    (d, e): (usize, usize),
) -> Option<Vec<(Reg, Reg)>> {
    let mut carried: Vec<(Reg, Reg)> = Vec::new();
    let mut lane1_local: BTreeSet<Reg> = BTreeSet::new();
    for (k, role) in &st.role {
        let Role::Lane0(p) = role else { continue };
        let (d0, d1) = (b.ops[*k].defs_uses().0, b.ops[*p].defs_uses().0);
        let (Some(x0), Some(x1)) = (d0.first(), d1.first()) else {
            continue;
        };
        if b.carried.contains(x0) {
            carried.push((*x0, *x1));
        } else {
            lane1_local.insert(*x1);
        }
    }
    let used_after = mf.insts.iter().enumerate().any(|(k, mi)| {
        (k < d || k > e) && mi.defs_uses().1.iter().any(|r| lane1_local.contains(r))
    });
    (!used_after).then_some(carried)
}

/// The pool of a loop in pool mode: invariant pair (lane 0, lane 1 register; a shared one
/// twice) -> word offset, and the pool's pointer.
type Pool = (BTreeMap<(Reg, Reg), i32>, Option<Reg>);

// TRLC-LINKS: REQ-TC-147
/// Pool mode ([`set_pooled`]): the invariants re-loaded from
/// a stack pool in every use. Word 2j holds lane 0's value, 2j + 1 lane 1's (the same value
/// twice for a shared one); the stores and the pool's address go to `new`, before the SIMD
/// region. 40-bit values stay in registers: a word of the pool holds 32 bits.
fn make_pool(mf: &mut MFunc, st: &State, new: &mut Vec<MI>) -> Pool {
    let all = st
        .inv
        .iter()
        .copied()
        .chain(st.shared_inv.iter().map(|r| (*r, *r)))
        .filter(|(a, _)| !mf.is_wide(*a));
    let pool: BTreeMap<(Reg, Reg), i32> = all.enumerate().map(|(j, x)| (x, 2 * j as i32)).collect();
    if pool.is_empty() {
        return (pool, None);
    }
    let slot = mf.slot(2 * pool.len() as u32);
    // Test-only: the pool written lane-swapped (the validator must reject it).
    let lane1 = i32::from(!crate::hooks::inject::on("slp_pool_swapped"));
    for ((a, c), o) in &pool {
        new.push(MI::St(*a, false, Addr::Slot(slot, *o)));
        new.push(MI::St(*c, false, Addr::Slot(slot, *o + lane1)));
    }
    let p = mf.vreg(Class::I1);
    new.push(MI::SlotAddr(p, slot, 0));
    (pool, Some(p))
}

/// The rewriting of a paired body's operations: the pairing, the fresh registers of the
/// invariant pairs held in registers, the pool, and the broadcast pointers.
struct Lanes<'b, 'a> {
    b: &'b Body<'a>,
    st: &'b State,
    fresh: BTreeMap<(Reg, Reg), Reg>,
    pool: BTreeMap<(Reg, Reg), i32>,
    pool_ptr: Option<Reg>,
    bptr: [Option<Reg>; 2],
    /// The DM broadcast pointer moved to PM ([`pm_broadcast`]).
    to_pm: bool,
}

impl Lanes<'_, '_> {
    // TRLC-LINKS: REQ-TC-054, REQ-TC-147
    /// Operation `k` of the SIMD body, appended to `new`: lane 1's only as its pointer
    /// update, lane 0's on the pair registers, shared ones as they are (broadcast pointers
    /// renamed); pooled invariants loaded right before their use.
    fn emit(&self, mf: &mut MFunc, k: usize, new: &mut Vec<MI>) {
        let mi = &self.b.ops[k];
        match self.st.role.get(&k) {
            Some(Role::Lane1(_)) => new.extend(lane1_step(mi)),
            Some(Role::Lane0(p)) => {
                let (m, loads) = self.lane0(mf, mi, *p);
                self.pool_loads(new, &loads);
                new.push(m);
            }
            _ => {
                let (m, loads) = self.shared(mf, mi);
                self.pool_loads(new, &loads);
                new.push(m);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-147
    /// The pool loads `t = DM(o, p)` of one operation's pooled invariants, into `new`.
    fn pool_loads(&self, new: &mut Vec<MI>, loads: &BTreeMap<(Reg, Reg), Reg>) {
        let Some(p) = self.pool_ptr else { return };
        new.extend(
            loads
                .iter()
                .map(|(k, t)| MI::Ld(*t, false, Addr::Off(p, self.pool[k]))),
        );
    }

    // TRLC-LINKS: REQ-TC-054
    /// A lane 0 operation on the pair registers (data operands in the same order on both
    /// sides: same operation), with the pool loads it needs.
    fn lane0(&self, mf: &mut MFunc, mi: &MI, partner: usize) -> (MI, BTreeMap<(Reg, Reg), Reg>) {
        let b = self.b;
        let theirs = data_operands(b.mf, &b.ops[partner]);
        let mut i = 0;
        let mut m = mi.clone();
        let mut loads: BTreeMap<(Reg, Reg), Reg> = BTreeMap::new();
        m.map_regs(&mut |r, _| {
            if !is_rv(b.mf, r) {
                return r;
            }
            let r1 = theirs[i];
            i += 1;
            if b.def.contains_key(&r) {
                r
            } else if self.pool.contains_key(&(r, r1)) {
                *loads.entry((r, r1)).or_insert_with(|| mf.vreg(Class::R))
            } else if r == r1 {
                r
            } else {
                self.fresh[&(r, r1)]
            }
        });
        (m, loads)
    }

    // TRLC-LINKS: REQ-TC-054
    /// A shared operation (broadcast pointers renamed), with the pool loads it needs.
    fn shared(&self, mf: &mut MFunc, mi: &MI) -> (MI, BTreeMap<(Reg, Reg), Reg>) {
        let phys = [Reg::I(1), Reg::I(9)];
        let mut m = mi.clone();
        let mut loads: BTreeMap<(Reg, Reg), Reg> = BTreeMap::new();
        m.map_regs(&mut |r, def| {
            if !def && self.pool.contains_key(&(r, r)) && !self.b.def.contains_key(&r) {
                return *loads.entry((r, r)).or_insert_with(|| mf.vreg(Class::R));
            }
            match self.bptr.iter().position(|p| *p == Some(r)) {
                Some(s) => phys[s],
                None => r,
            }
        });
        if self.to_pm {
            to_pm_space(&mut m);
        }
        (m, loads)
    }
}

// TRLC-LINKS: REQ-TC-054
/// Lane 1's access in the SIMD body: the lane 0 access moves both words; only its pointer
/// update stays.
fn lane1_step(mi: &MI) -> Option<MI> {
    match mi {
        MI::Ld(_, _, Addr::PostImm(p, c)) | MI::St(_, _, Addr::PostImm(p, c)) => {
            Some(MI::Modify(*p, *p, *c))
        }
        MI::Ld(_, _, Addr::Post(p, m)) | MI::St(_, _, Addr::Post(p, m)) => {
            let c = mconst(m).unwrap_or(0) as i32;
            (c != 0).then_some(MI::Modify(*p, *p, c))
        }
        _ => None,
    }
}

/// Checked lane-pairing plan for a single hardware loop before rewriting.
struct Plan<'a> {
    cnt: Reg,
    locs: Vec<MI>,
    body: Body<'a>,
    st: State,
    bptr: [Option<Reg>; 2],
    to_pm: bool,
    carried_pairs: Vec<(Reg, Reg)>,
}

const NOT_ISOMORPHIC: &str =
    "not isomorphic: a carried value or store without a partner (lane 1 must be at word + 1 of lane 0's pointer)";

// TRLC-LINKS: REQ-TC-054
/// Analyses loop `span` on snapshot `snap`, returning a validated pairing [`Plan`] or logging
/// the refusal reason.
fn plan_loop<'a>(snap: &'a MFunc, span: LoopSpan) -> Option<Plan<'a>> {
    let MI::Do(cnt, _) = snap.insts[span.d] else {
        return None;
    };
    let Some((mut ops, locs)) = crate::sched::body_ops_pub(snap, span.d, span.e) else {
        return refuse(
            snap,
            span.end,
            "body has control flow or unsupported instructions",
        );
    };
    crate::sched::fold_post_modify_pub(snap, &mut ops);
    let body = match Body::new(snap, ops) {
        Ok(b) => b,
        Err(why) => return refuse(snap, span.end, why),
    };
    let Some(st) = body.seed() else {
        return refuse(snap, span.end, NOT_ISOMORPHIC);
    };
    let (bptr, carried_pairs) = checked(snap, (&body, &st), (span.d, span.e, span.end))?;
    let (bptr, to_pm) = pm_broadcast(&body, &st, bptr);
    Some(Plan {
        cnt,
        locs,
        body,
        st,
        bptr,
        to_pm,
        carried_pairs,
    })
}

/// Invariant-pair register map and `SimdOn` copy list produced by [`build_invariants`].
type InvariantSetup = (BTreeMap<(Reg, Reg), Reg>, Vec<(Reg, Reg)>);

// TRLC-LINKS: REQ-TC-054, REQ-TC-147
/// Allocates pair registers for non-pooled invariants and prepares their `SimdOn` S-copies.
fn build_invariants(
    mf: &mut MFunc,
    st: &State,
    (pool, new): (&BTreeMap<(Reg, Reg), i32>, &mut Vec<MI>),
) -> InvariantSetup {
    let mut fresh: BTreeMap<(Reg, Reg), Reg> = BTreeMap::new();
    let mut copies: Vec<(Reg, Reg)> = Vec::new();
    for &(a, c) in &st.inv {
        if pool.contains_key(&(a, c)) {
            continue;
        }
        let v = mf.vreg_like(a);
        new.push(MI::Mov(None, v, a));
        copies.push((v, c));
        fresh.insert((a, c), v);
    }
    copies.extend(
        st.shared_inv
            .iter()
            .filter(|r| !pool.contains_key(&(**r, **r)))
            .map(|r| (*r, *r)),
    );
    (fresh, copies)
}

// TRLC-LINKS: REQ-TC-054
/// The loop-carried register defined by shared operation `k`, if any.
fn shared_carried_def(plan: &Plan, k: usize) -> Option<Reg> {
    if plan.st.role.get(&k) != Some(&Role::Shared) {
        return None;
    }
    let defs = plan.body.ops[k].defs_uses().0;
    let &x = defs.first()?;
    plan.body.carried.contains(&x).then_some(x)
}

// TRLC-LINKS: REQ-TC-054
/// Appends S-register copies for paired and shared loop-carried registers.
fn append_carried_copies(plan: &Plan, copies: &mut Vec<(Reg, Reg)>) {
    copies.extend(plan.carried_pairs.iter().copied());
    for k in 0..plan.body.ops.len() {
        if let Some(x) = shared_carried_def(plan, k) {
            copies.push((x, x));
        }
    }
}

// TRLC-LINKS: REQ-TC-054
/// Loads broadcast pointers into `I1`/`I9` before `SimdOn` and returns the `MODE1` broadcast mask.
fn setup_broadcasts(bptr: &[Option<Reg>; 2], new: &mut Vec<MI>) -> u32 {
    let phys = [Reg::I(1), Reg::I(9)];
    let bits = [BDCST1, BDCST9];
    let mut mask = 0;
    for (s, p) in bptr.iter().enumerate() {
        let Some(p) = p else { continue };
        new.push(MI::Mov(None, phys[s], *p));
        // Test-only: no broadcast mode (PEy would read the next word).
        if !crate::hooks::inject::on("slp_no_broadcast") {
            mask |= bits[s];
        }
    }
    mask
}

// TRLC-LINKS: REQ-TC-054
/// Modify register for post-modify step `c` on DAG1/DAG2: constant registers for +-1, or
/// M4/M12 for one non-unit step (set before the loop so regalloc::flip_spaces can swap them).
fn post_modify_reg(c: i32, dag2: bool, mstep: &mut Option<i32>) -> Option<Reg> {
    let base = if dag2 { 8 } else { 0 };
    if c == 1 {
        return Some(Reg::M(6 + base));
    }
    if c == -1 {
        return Some(Reg::M(7 + base));
    }
    if mstep.is_some_and(|x| x != c) {
        return None;
    }
    *mstep = Some(c);
    Some(Reg::M(4 + base))
}

// TRLC-LINKS: REQ-TC-054
/// Rewrites a `PostImm` access to `Post(Ia, Mb)` when a modify register is available.
fn rewrite_post_imm(mf: &MFunc, m: &mut MI, mstep: &mut Option<i32>) {
    let (MI::Ld(_, _, a) | MI::St(_, _, a)) = m else {
        return;
    };
    let Addr::PostImm(p, c) = *a else { return };
    let dag2 = mf.class_of(p) == Some(Class::I2);
    if let Some(mr) = post_modify_reg(c, dag2, mstep) {
        *a = Addr::Post(p, mr);
    }
}

// TRLC-LINKS: REQ-TC-054
/// Post-modify by a modify register, so a DM and a PM access can share an instruction
/// (type 1 takes `(Ia, Mb)` forms only, PGR 9-7): the constant registers for +-1, and
/// M4 and M12 together (caller-saved, set before the loop) for one other step. Both get
/// the same value: the allocator may move a pointer to the other DAG, and the access then
/// names the other DAG's register (regalloc::flip_spaces: M4 <-> M12, M6 <-> M14).
fn convert_post_imms(mf: &MFunc, new: &mut Vec<MI>, body_at: usize) {
    // Lane 1's accesses are gone: pointer steps may fold into lane 0's accesses now.
    let mut nb = new.split_off(body_at);
    crate::sched::fold_post_modify_pub(mf, &mut nb);
    new.extend(nb);
    let mut mstep: Option<i32> = None;
    for m in &mut new[body_at..] {
        rewrite_post_imm(mf, m, &mut mstep);
    }
    let Some(c) = mstep else { return };
    let at = new
        .iter()
        .position(|m| matches!(m, MI::SimdOn(..)))
        .unwrap();
    for m in [4, 12] {
        new.insert(at, MI::Li(Reg::M(m), crate::mir::Imm::Num(c as u32)));
    }
}

// TRLC-LINKS: REQ-TC-054
/// Emits `LoopEnd`, `SimdOff`, broadcast pointer write-backs, and `FromS` read-backs.
fn emit_epilogue(plan: &Plan, (end, mask): (u32, u32), new: &mut Vec<MI>) {
    let phys = [Reg::I(1), Reg::I(9)];
    new.push(MI::LoopEnd(end));
    new.push(MI::SimdOff(mask));
    new.extend(
        plan.bptr
            .iter()
            .enumerate()
            .filter_map(|(s, p)| p.map(|p| MI::Mov(None, p, phys[s]))),
    );
    // Test-only: a lost PEy result (the validator must reject it).
    if !crate::hooks::inject::on("slp_no_from_s") {
        new.extend(plan.carried_pairs.iter().map(|&(x0, x1)| MI::FromS(x1, x0)));
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-147
/// Builds the replacement SIMD instruction sequence for `plan`.
fn emit_simd_loop(mf: &mut MFunc, plan: &Plan, end: u32) -> Vec<MI> {
    let mut new: Vec<MI> = plan
        .locs
        .iter()
        .filter(|m| m.wcet_loop().is_none())
        .cloned()
        .collect();
    let marks: Vec<MI> = plan
        .locs
        .iter()
        .filter(|m| m.wcet_loop().is_some())
        .cloned()
        .collect();
    let (pool, pool_ptr) = if pooled(end) {
        make_pool(mf, &plan.st, &mut new)
    } else {
        (BTreeMap::new(), None)
    };
    let (fresh, mut copies) = build_invariants(mf, &plan.st, (&pool, &mut new));
    append_carried_copies(plan, &mut copies);
    let mask = setup_broadcasts(&plan.bptr, &mut new);
    new.push(MI::SimdOn(copies, mask));
    new.push(MI::Do(plan.cnt, end));
    new.extend(marks);
    let lanes = Lanes {
        b: &plan.body,
        st: &plan.st,
        fresh,
        pool,
        pool_ptr,
        bptr: plan.bptr,
        to_pm: plan.to_pm,
    };
    for k in 0..plan.body.ops.len() {
        lanes.emit(mf, k, &mut new);
    }
    let body_at = new.iter().position(|m| matches!(m, MI::Do(..))).unwrap() + 1;
    convert_post_imms(mf, &mut new, body_at);
    emit_epilogue(plan, (end, mask), &mut new);
    new
}

// TRLC-LINKS: REQ-TC-380
/// Translation validation ([`crate::slp_tv`]): the SIMD loop must provably compute what
/// the original one did; otherwise it is left alone.
fn validate_simd_loop(mf: &MFunc, span: LoopSpan, new: &[MI]) -> Option<()> {
    let di = new.iter().position(|m| matches!(m, MI::Do(..))).unwrap();
    let li = new
        .iter()
        .position(|m| matches!(m, MI::LoopEnd(_)))
        .unwrap();
    let (orig, _) = crate::sched::body_ops_pub(mf, span.d, span.e)?;
    let live = crate::slp_tv::live_after(mf, span.e);
    let code = crate::slp_tv::LoopCode {
        before: &orig,
        prologue: &new[..di],
        after: &new[di + 1..li],
        epilogue: &new[li + 1..],
    };
    if let Err(why) = crate::slp_tv::check_loop(mf, &code, &live) {
        assert!(
            std::env::var_os("SHARC_CC_SLP_TV_STRICT").is_none(),
            "slp: {} loop {}: not validated: {}",
            mf.name,
            span.end,
            why
        );
        if std::env::var_os("SHARC_CC_DUMP").is_some() {
            eprintln!("slp {} loop {}: not validated: {}", mf.name, span.end, why);
        }
        return refuse(
            mf,
            span.end,
            &format!("translation validation failed: {why}"),
        );
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-148, REQ-TC-427
/// Jammed columns of a frame-major array: replace `row[channel]` and
/// `row[channel+1]` with offsets 0 and 1 from a single adjusted row cursor.
/// Only the cursor's constant steps may survive between rows. Neither the cursor
/// nor the temporary modify registers may escape the loop.
pub(crate) fn pair_columns(mf: &MFunc, span: LoopSpan) -> Option<MFunc> {
    let base = mf.insts[span.d + 1..span.e]
        .iter()
        .find_map(|mi| match mi {
            MI::Ld(_, _, Addr::PreM(p, _)) => Some(*p),
            _ => None,
        })?;
    let (mut ops, locs) = crate::sched::body_ops_pub(mf, span.d, span.e)?;
    // LoopEnd also has a back edge. Check the exit jump alone for live-outs.
    if !matches!(mf.insts.get(span.e + 1), Some(MI::Jump(None, _, false))) {
        return None;
    }
    let live = crate::slp_tv::live_after(mf, span.e + 1);
    if !base.is_virtual() || live.contains(&base) {
        return None;
    }
    let mut indices = Vec::new();
    let mut temps = BTreeSet::new();
    let mut remove = BTreeSet::new();
    for k in 0..ops.len() {
        match ops[k] {
            MI::Ld(r, _, Addr::PreM(p, m)) | MI::St(r, _, Addr::PreM(p, m))
                if p == base && is_rv(mf, r) =>
            {
                let j = k.checked_sub(1)?;
                let MI::Mov(None, dst, index) = ops[j] else {
                    return None;
                };
                if dst != m
                    || !m.is_virtual()
                    || !is_rv(mf, index)
                    || live.contains(&m)
                    || !temps.insert(m)
                {
                    return None;
                }
                if !indices.contains(&index) {
                    indices.push(index);
                }
                remove.insert(j);
                let off = i32::from(index != indices[0]);
                if let MI::Ld(_, _, a) | MI::St(_, _, a) = &mut ops[k] {
                    *a = Addr::Off(base, off);
                }
            }
            MI::Modify(p, q, _) if p == base && q == base => {}
            _ => {
                let (defs, uses) = ops[k].defs_uses();
                if defs.contains(&base) || uses.contains(&base) {
                    return None;
                }
            }
        }
    }
    let [lo, hi] = indices[..] else { return None };
    if !crate::sched::adjacent_at_entry(mf, span.d, lo, hi) {
        return None;
    }
    let first = ops[*remove.first()?].clone();
    let MI::Mov(_, m, _) = first else { return None };
    let mut body = vec![first, MI::ModifyM(base, base, m), mf.insts[span.d].clone()];
    body.extend(locs);
    for (k, mi) in ops.into_iter().enumerate() {
        if remove.contains(&k) {
            continue;
        }
        let (defs, uses) = mi.defs_uses();
        if defs.contains(&lo)
            || defs.contains(&hi)
            || defs.iter().chain(&uses).any(|r| temps.contains(r))
        {
            return None;
        }
        body.push(mi);
    }
    let mut trial = mf.clone();
    let d = span.d + 2;
    let e = span.d + body.len();
    trial.insts.splice(span.d..span.e, body);
    trial.far = crate::extmem::far_pointers(&trial);
    if crate::extmem::leaves(&trial, &trial.insts[d..=e]) {
        return None;
    }
    transform_loop(&mut trial, LoopSpan { d, e, ..span })?;
    Some(trial)
}

// TRLC-LINKS: REQ-TC-054
/// Lane-pairs the loop `span` (`DO` at `span.d`, its `LoopEnd` at `span.e`); `Some` if it did.
pub fn transform_loop(mf: &mut MFunc, span: LoopSpan) -> Option<()> {
    // A body that moves 40-bit values has rules of its own.
    if lanes40::wanted(mf, span) {
        return lanes40::transform(mf, span);
    }
    // The analysis reads a snapshot; the rewrite below adds registers to `mf`.
    let snap = mf.clone();
    let plan = plan_loop(&snap, span)?;
    let new = emit_simd_loop(mf, &plan, span.end);
    validate_simd_loop(mf, span, &new)?;
    if crate::target::five_stage() && !mf.opt_size {
        mf.prefer_pm.extend(broadcast_object(&plan));
    }
    mf.insts.splice(span.d..=span.e, new);
    Some(())
}

// TRLC-LINKS: REQ-TC-420, REQ-TC-460
/// Only request a second block for two distinct, default DM objects. Resolve the
/// pointers before the broadcast is renamed to I9 and the allocator reuses registers.
fn broadcast_object(plan: &Plan<'_>) -> Option<String> {
    let mf = plan.body.mf;
    let dm = |p| {
        crate::ptr_roots::root_by_objects(mf, p).filter(|s| mf.data_syms.get(s) == Some(&false))
    };
    let shared = dm(plan.bptr[1]?)?;
    let paired = plan.body.mem.iter().enumerate().any(|(k, a)| {
        matches!(plan.st.role.get(&k), Some(Role::Lane0(_)))
            && a.is_some_and(|a| !a.store && !a.pm && dm(a.ptr).is_some_and(|s| s != shared))
    });
    paired.then_some(shared)
}

thread_local! {
    /// Loops (end labels) whose invariants go to the pool ([`set_pooled`]).
    static POOLED: std::cell::RefCell<BTreeSet<u32>> = const { std::cell::RefCell::new(BTreeSet::new()) };
}

// TRLC-LINKS: REQ-TC-147
/// Pool mode for the loop ending at `end` (on or off): its lane-pair and shared invariants
/// are not held in registers through the SIMD region but stored before it into a stack pool
/// (lane 0's value at word 2j, lane 1's at 2j + 1) and re-loaded by a SIMD access before
/// every use (PEx gets word 2j, PEy word 2j + 1, PGR table 6-4). The allocation driver turns
/// it on for a paired loop whose allocation fails for register pressure (lib.rs).
pub(crate) fn set_pooled(end: u32, on: bool) {
    POOLED.with(|p| {
        let mut p = p.borrow_mut();
        if on {
            p.insert(end);
        } else {
            p.remove(&end);
        }
    });
}

// TRLC-LINKS: REQ-TC-147
/// Pool mode off for every loop (the end labels belong to one function).
pub(crate) fn clear_pooled() {
    POOLED.with(|p| p.borrow_mut().clear());
}

// TRLC-LINKS: REQ-TC-470
/// The loops in pool mode ([`set_pooled`]), in order.
pub(crate) fn pooled_loops() -> Vec<u32> {
    POOLED.with(|p| p.borrow().iter().copied().collect())
}

// TRLC-LINKS: REQ-TC-147
pub(crate) fn pooled(end: u32) -> bool {
    POOLED.with(|p| p.borrow().contains(&end))
}

/// The virtual data-register operands of an instruction in [`MI::map_regs`] order.
fn data_operands(mf: &MFunc, mi: &MI) -> Vec<Reg> {
    let mut v = Vec::new();
    let mut m = mi.clone();
    m.map_regs(&mut |r, _| {
        if is_rv(mf, r) {
            v.push(r);
        }
        r
    });
    v
}

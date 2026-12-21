// ENGMODEL-OWNER-UNIT: FU-TC-CC-REGALLOC
//! Circular buffers in DAG registers (`-fcircbuf`, plan A2, ADR-TC-CIRCBUF): the `circ`
//! values that instruction selection keeps in an index register with its B and L registers
//! set, instead of three data registers and a compare-and-correct step.
//!
//! A ring is a `circ` parameter `c` of the header of a hardware DO loop ([`HwLoop`]: no calls
//! in the body, one exit) whose uses are
//!
//! - `circ.ptr c`, the current position (used as a load or store address, or copied),
//! - `circ.ptr (circ.add c, k)` with a constant offset `k`, another tap of the ring, and
//! - one `cn = circ.add c, s` in the latch, passed back as `c`, with a constant step or one
//!   defined before the loop,
//!
//! where every value entering the loop is a `circ.new base, len, ptr` of one length `len`,
//! a constant above |k| and any constant |s|, or one run-time value (PGR 6-23: the modify
//! value must be smaller than the length; a run-time step or length must keep to it as the
//! source's `circ.add` does, whose meaning is
//! the same wrap, PGR 6-22). Nothing reads the position after it steps: in the latch, every
//! use of `c` and of a `circ.ptr c` precedes `cn`.
//!
//! isel then emits, in the loop header before the trip-count test, `CircSet(v, base, ptr,
//! len)` into a new index register `v` (`Bv = base; Iv = ptr; Lv = len` after allocation), the
//! position's accesses through `v`, an offset tap as `t = MODIFY(v, k)` into a plain index
//! register (the ADSP-214xx enhanced MODIFY wraps on the source's B and L, PGR 6-12), the
//! step as `MODIFY(v, s)` or `MODIFY(v, Mx)` with the run-time step loaded into an M register
//! before the loop (folded into the access before it as a post-modify: circular buffering
//! wraps only post-modify addresses, PGR 6-20, and MODIFY, PGR 6-11), and `CircClr(v)`
//! (`Lv = 0`) on both ways out, the zero-trip test and the loop exit. So L is non-zero only inside one call-free loop (docs/abi.md;
//! `loopcheck::check_abi` rule 4 verifies the finished code). The allocator never spills,
//! splits or moves `v` (`MFunc::circ`, racheck); when it would have to, the function is
//! selected again with its rings in data registers (crate::lib).
//!
//! Both processors (the SHARC+ crt0 sets the same MODE1.CBUFEN and clears L0-L15, and its
//! references keep rings in B/L registers too, research asm-ref-plus), not in interrupt
//! handlers, whose frames save the L registers but not the B registers of the interrupted code.

use crate::isel::HwLoop;
use sir::{Function, Inst, Opcode, Space, Term, Type, Value};
use std::collections::BTreeMap;

thread_local! {
    pub(crate) static RINGS: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

// TRLC-LINKS: REQ-TC-053
/// Runs `f` with rings in DAG registers allowed (`true`, the default under `-fcircbuf`) or
/// not: the fallback when an allocation would spill an index register.
pub fn with_rings<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = RINGS.with(|c| c.replace(on));
    let r = f();
    RINGS.with(|c| c.set(old));
    r
}

/// A ring of a hardware loop.
#[derive(Clone, Debug)]
pub struct Ring {
    /// The header parameter.
    pub param: Value,
    /// The latch's `circ.add param, step`.
    pub next: Value,
    pub step: RingStep,
    /// `circ.add param, k` results (other taps) and their constant offsets.
    pub offsets: Vec<(Value, i32)>,
    /// The buffer is in PM (a DAG2 index register).
    pub pm: bool,
    /// `circ.ptr` results used only as load and store addresses: the index register itself.
    pub addr_only: Vec<Value>,
}

/// The step of a ring per trip.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RingStep {
    Const(i32),
    /// A value defined before the loop (an M register).
    Var(Value),
}

/// Where a value is used: (block, instruction index; the terminator is `insts.len()`).
type Uses = BTreeMap<Value, Vec<(usize, usize)>>;

// TRLC-LINKS: REQ-TC-053
/// The uses of every value of one block.
fn block_uses(b: usize, blk: &sir::BlockData, out: &mut Uses) {
    let args = blk.insts.iter().enumerate();
    let args = args.flat_map(|(k, i)| i.args.iter().map(move |a| (*a, k)));
    let term = blk.term.uses().into_iter().map(|a| (a, blk.insts.len()));
    for (a, k) in args.chain(term) {
        out.entry(a).or_default().push((b, k));
    }
}

// TRLC-LINKS: REQ-TC-053
fn uses_of(f: &Function) -> Uses {
    let mut out: Uses = BTreeMap::new();
    for (b, blk) in f.blocks.iter().enumerate() {
        block_uses(b, blk, &mut out);
    }
    out
}

// TRLC-LINKS: REQ-TC-053
/// The defining instruction of `v`: (block, index).
fn def_of(f: &Function, v: Value) -> Option<(usize, usize)> {
    f.blocks.iter().enumerate().find_map(|(b, blk)| {
        let k = blk.insts.iter().position(|i| i.result == Some(v))?;
        Some((b, k))
    })
}

// TRLC-LINKS: REQ-TC-053
fn inst_of(f: &Function, v: Value) -> Option<&Inst> {
    def_of(f, v).map(|(b, k)| &f.blocks[b].insts[k])
}

// TRLC-LINKS: REQ-TC-053
fn const_of(f: &Function, v: Value) -> Option<i64> {
    match inst_of(f, v)? {
        Inst {
            op: Opcode::Const,
            imm: sir::Imm::Int(n),
            ..
        } => Some(*n as i32 as i64),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-053
/// Whether rings of `f` may live in index registers: `-fcircbuf`, not an interrupt handler,
/// and not the fallback ([`with_rings`]).
fn enabled(f: &Function) -> bool {
    let handler = f.attrs.interrupt || f.attrs.fast_interrupt;
    sir::ring::rings_on(&f.attrs) && !handler && RINGS.with(|c| c.get())
}

// TRLC-LINKS: REQ-TC-053
/// The rings of each hardware loop of `f`, by header block (none unless [`enabled`]).
pub fn rings(f: &Function, loops: &BTreeMap<u32, HwLoop>) -> BTreeMap<u32, Vec<Ring>> {
    if !enabled(f) {
        return BTreeMap::new();
    }
    let uses = uses_of(f);
    let mut out = BTreeMap::new();
    for (h, l) in loops {
        let cx = Cx {
            f,
            uses: &uses,
            h: *h,
            l,
        };
        let params = &f.blocks[*h as usize].params;
        let found = per_dag(params.iter().filter_map(|c| cx.ring_of(*c)).collect());
        if !found.is_empty() {
            out.insert(*h, found);
        }
    }
    out
}

/// Most rings of one loop in one DAG: DAG1 has six allocatable index registers, DAG2 eight
/// (regalloc::order); the loop's other pointers, and their reloads, need some too.
pub const MAX_RINGS_PER_DAG: usize = 4;

// TRLC-LINKS: REQ-TC-053
/// The first [`MAX_RINGS_PER_DAG`] rings of each space (the others stay in data registers).
fn per_dag(rings: Vec<Ring>) -> Vec<Ring> {
    let mut n = [0usize; 2];
    rings
        .into_iter()
        .filter(|r| {
            let k = &mut n[r.pm as usize];
            *k += 1;
            *k <= MAX_RINGS_PER_DAG
        })
        .collect()
}

/// The length of a ring: a constant, or a run-time value (the versioned rings of sir's
/// `wrapped_rings`, whose entry test keeps steps and taps below it; the DAG wraps once
/// like `circ.add` either way, PGR 6-22).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Len {
    Const(i64),
    Var(Value),
}

impl Len {
    // TRLC-LINKS: REQ-TC-053
    /// Whether offset or step `k` is below the length (always for a run-time length).
    fn above(self, k: i64) -> bool {
        match self {
            Len::Const(n) => k.abs() < n,
            Len::Var(_) => true,
        }
    }
}

/// One hardware loop of a function: header `h`, loop `l`.
struct Cx<'a> {
    f: &'a Function,
    uses: &'a Uses,
    h: u32,
    l: &'a HwLoop,
}

/// The latch's step of a ring: the `circ.add` passed back, its position, the step.
struct Step {
    next: Value,
    at: usize,
    step: RingStep,
}

/// What the uses of a ring other than its step are: positions and offset taps.
#[derive(Default)]
struct Taps {
    ptrs: Vec<Value>,
    offsets: Vec<(Value, i32)>,
}

impl Cx<'_> {
    // TRLC-LINKS: REQ-TC-053
    fn uses(&self, v: Value) -> &[(usize, usize)] {
        self.uses.get(&v).map(Vec::as_slice).unwrap_or(&[])
    }

    // TRLC-LINKS: REQ-TC-053
    /// The values entering the header at parameter position `pos` (not from the latch).
    fn entries(&self, pos: usize) -> Vec<Option<Value>> {
        let from_outside = |(b, _): &(usize, &sir::BlockData)| *b as u32 != self.l.latch;
        let blocks = self.f.blocks.iter().enumerate().filter(from_outside);
        let targets = blocks.flat_map(|(_, blk)| blk.term.targets());
        targets
            .filter(|t| t.block.0 == self.h)
            .map(|t| t.args.get(pos).copied())
            .collect()
    }

    // TRLC-LINKS: REQ-TC-053
    /// The length of a `circ.new`: its constant (above 0) or its value.
    fn new_length(&self, v: Option<Value>) -> Option<Len> {
        let new = inst_of(self.f, v?)?;
        let n = *new.args.get(1)?;
        if new.op != Opcode::CircNew {
            return None;
        }
        match const_of(self.f, n) {
            Some(k) => (k > 0).then_some(Len::Const(k)),
            None => Some(Len::Var(n)),
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// The one length of every value entering at parameter position `pos`.
    fn entry_length(&self, pos: usize) -> Option<Len> {
        let lens: Option<Vec<Len>> = self
            .entries(pos)
            .into_iter()
            .map(|v| self.new_length(v))
            .collect();
        let lens = lens?;
        let first = *lens.first()?;
        lens.iter().all(|n| *n == first).then_some(first)
    }

    // TRLC-LINKS: REQ-TC-053
    /// The latch's `circ.add c, s` passed back for `c` at position `pos`, used only there,
    /// with a constant step.
    fn latch_step(&self, c: Value, pos: usize) -> Option<Step> {
        let latch = self.l.latch as usize;
        let Term::Br(t) = &self.f.blocks[latch].term else {
            return None;
        };
        let next = *t.args.get(pos)?;
        let (b, at) = def_of(self.f, next)?;
        let add = &self.f.blocks[b].insts[at];
        let shape = add.op == Opcode::CircAdd && add.args[0] == c;
        if b != latch || !shape || self.uses(next).len() != 1 {
            return None;
        }
        let s = add.args[1];
        let step = match const_of(self.f, s) {
            Some(k) => RingStep::Const(k as i32),
            None if !self.defined_inside(s) => RingStep::Var(s),
            None => return None,
        };
        Some(Step { next, at, step })
    }

    // TRLC-LINKS: REQ-TC-053
    /// Whether `v` is defined in the loop (its header or body).
    fn defined_inside(&self, v: Value) -> bool {
        let blocks = self.l.body.iter().chain(std::iter::once(&self.h));
        blocks
            .map(|b| &self.f.blocks[*b as usize])
            .any(|blk| blk.params.contains(&v) || blk.insts.iter().any(|i| i.result == Some(v)))
    }

    // TRLC-LINKS: REQ-TC-053
    /// The uses of a ring other than its step, as positions and offset taps (|k| below the
    /// length `len`); `None` if one is anything else.
    fn taps(&self, others: &[(usize, usize)], len: Len) -> Option<Taps> {
        let mut t = Taps::default();
        for (b, k) in others {
            let i = self.f.blocks[*b].insts.get(*k)?;
            match (i.op, i.result) {
                (Opcode::CircPtr, Some(r)) => t.ptrs.push(r),
                (Opcode::CircAdd, Some(r)) => {
                    let k = const_of(self.f, i.args[1]).filter(|k| len.above(*k))?;
                    self.only_positions(r)?;
                    t.offsets.push((r, k as i32));
                }
                _ => return None,
            }
        }
        Some(t)
    }

    // TRLC-LINKS: REQ-TC-053
    /// `Some` if every use of `r` is a `circ.ptr`.
    fn only_positions(&self, r: Value) -> Option<()> {
        let ptr = |(b, k): &(usize, usize)| {
            let i = self.f.blocks[*b].insts.get(*k);
            i.is_some_and(|i| i.op == Opcode::CircPtr)
        };
        self.uses(r).iter().all(ptr).then_some(())
    }

    // TRLC-LINKS: REQ-TC-053
    /// Whether every use in `us` lies in the loop body, before position `before` of the
    /// latch.
    fn before_step(&self, us: &[(usize, usize)], before: usize) -> bool {
        let early = |(b, k): &(usize, usize)| *b as u32 != self.l.latch || *k < before;
        us.iter()
            .all(|u| self.l.body.contains(&(u.0 as u32)) && early(u))
    }

    // TRLC-LINKS: REQ-TC-053
    /// Whether `r` is used only as a load or store address, before the step at `at`.
    fn address_only(&self, r: Value, at: usize) -> bool {
        let rs = self.uses(r);
        let as_addr = |(b, k): &(usize, usize)| {
            let u = self.f.blocks[*b].insts.get(*k);
            u.is_some_and(|u| {
                let access = matches!(u.op, Opcode::Load | Opcode::Store);
                access && u.args[0] == r && !u.args[1..].contains(&r)
            })
        };
        rs.iter().all(as_addr) && self.before_step(rs, at)
    }

    // TRLC-LINKS: REQ-TC-053
    /// `c` as a ring of this loop, if it is one.
    fn ring_of(&self, c: Value) -> Option<Ring> {
        let Type::Circ(space) = self.f.ty(c) else {
            return None;
        };
        let pos = self.f.blocks[self.h as usize]
            .params
            .iter()
            .position(|p| *p == c)?;
        let len = self.entry_length(pos)?;
        let st = self.latch_step(c, pos)?;
        let step_use = (self.l.latch as usize, st.at);
        let others: Vec<(usize, usize)> = self
            .uses(c)
            .iter()
            .copied()
            .filter(|u| *u != step_use)
            .collect();
        let too_far = matches!(st.step, RingStep::Const(s) if !len.above(s as i64));
        if too_far || !self.before_step(&others, st.at) {
            return None;
        }
        let taps = self.taps(&others, len)?;
        let addr_only = taps
            .ptrs
            .into_iter()
            .filter(|r| self.address_only(*r, st.at))
            .collect();
        Some(Ring {
            param: c,
            next: st.next,
            step: st.step,
            offsets: taps.offsets,
            pm: space == Space::Pm,
            addr_only,
        })
    }
}

// TRLC-LINKS: REQ-TC-053
/// The length of `circ` value `c` when it is a constant power of two `L` and the pointer
/// provably stays in `[base, base + L)`: every `circ.new` it comes from (through `circ.add`
/// and block parameters) is `circ.new b, L, ptradd b, (x & (L - 1))`, ring_idioms' form. A
/// `circ.add` of such a ring is then `b + ((p - b + k) & (L - 1))` for |k| < L.
pub fn pow2_len(f: &Function, c: Value) -> Option<i64> {
    let mut seen = std::collections::BTreeSet::new();
    let mut work = vec![c];
    let mut lens = std::collections::BTreeSet::new();
    while let Some(v) = work.pop() {
        if !seen.insert(v) {
            continue;
        }
        match inst_of(f, v) {
            Some(i) if i.op == Opcode::CircAdd => work.push(i.args[0]),
            Some(i) if i.op == Opcode::CircNew => _ = lens.insert(in_buffer_length(f, i)?),
            Some(_) => return None,
            None => work.extend(incoming(f, v)?),
        }
    }
    let first = lens.first().copied();
    (lens.len() == 1).then_some(first).flatten()
}

// TRLC-LINKS: REQ-TC-053
/// The constant power-of-two length of `circ.new b, L, ptradd b, (x & (L - 1))`.
fn in_buffer_length(f: &Function, new: &Inst) -> Option<i64> {
    let n = const_of(f, new.args[1])?;
    let ptr = inst_of(f, new.args[2])?;
    let mask = inst_of(f, *ptr.args.get(1)?)?;
    let shape = ptr.op == Opcode::PtrAdd && ptr.args[0] == new.args[0] && mask.op == Opcode::And;
    let pow2 = n > 0 && n & (n - 1) == 0;
    (shape && pow2 && const_of(f, mask.args[1]) == Some(n - 1)).then_some(n)
}

// TRLC-LINKS: REQ-TC-053
/// The values passed for block parameter `p` on every edge into its block.
fn incoming(f: &Function, p: Value) -> Option<Vec<Value>> {
    let (b, k) = f
        .blocks
        .iter()
        .enumerate()
        .find_map(|(b, blk)| Some((b, blk.params.iter().position(|x| *x == p)?)))?;
    let edges = f.blocks.iter().flat_map(|blk| blk.term.targets());
    let args: Option<Vec<Value>> = edges
        .filter(|t| t.block.0 as usize == b)
        .map(|t| t.args.get(k).copied())
        .collect();
    args
}

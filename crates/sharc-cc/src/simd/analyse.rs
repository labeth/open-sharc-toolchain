// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Eligibility analysis of a hardware-loop body for SIMD iteration pairing: collects memory
//! accesses, loop-invariant registers, pointer step positions, valid reductions and downward
//! pointer directions, and rejects loops with loop-carried values or conflicting accesses.
//!
//! Conditional computations and moves are taken when an unconditional operation earlier in
//! the iteration sets the flags they test: in SIMD mode each processing element tests its own
//! flags (PGR 4-93), so each lane decides as its iteration did. The 40-bit windows of inline
//! exact divisions (MODE1 RND32 clear/set, shared by both elements) and their special-operand
//! fix-up are taken too ([`fixup_setter`]).

//!
//! A body that moves 40-bit values to or from memory (a native 40-bit word in a data
//! register, or the long-word image through PX) is a *mixed* body ([`BodyAnalysis::wide`]):
//! such an access moves one value in SIMD mode too (PGR 7-44: only the explicit access), so
//! its lanes are moved one after the other (super::mixed) while the computations run in both
//! processing elements.

use super::is_r;
use crate::mir::{Addr, Cc, Comp, Fixup, MFunc, Op1, Op2, Reg, Sys, MI};
use std::collections::{BTreeMap, BTreeSet};

/// The combined bus exchange register.
pub(super) const PX: Reg = Reg::Sys(Sys::Px);

/// A 40-bit access of a mixed body: its operation index, pointer, word offset from the
/// pointer's value at the start of the iteration, the words it moves (1: a native 40-bit
/// word, 2: the long word of PX) and whether it is a store.
#[derive(Clone, Copy, Debug)]
pub(super) struct WideAccess {
    pub k: usize,
    pub ptr: Reg,
    pub off: i64,
    pub words: i64,
    pub store: bool,
}

/// A body access: pointer, word offset from the pointer's value at the start of
/// the iteration, store.
#[derive(Clone, Copy)]
pub(super) struct Access {
    pub ptr: Reg,
    pub off: i64,
    pub store: bool,
}

/// The pointer stepping of one body: pointer, index of the op that steps it by +1 or -1.
pub(super) type Steps = Vec<(Reg, usize)>;

/// A reduction `acc = acc + t`, `acc = t + acc` or `acc = acc - t` carried around the
/// loop: integer `+`/`-` (exact in any order, modulo 2^32) or reassociable float ones
/// (`-ffast-math`). Each processing element accumulates its own iterations; the partial sums
/// are added after the loop. Fields: accumulator, float.
#[derive(Clone, Copy)]
pub(super) struct Reduction {
    pub acc: Reg,
    pub float: bool,
}

/// Accesses, loop invariants, pointer steps, reductions and the pointers walked downwards
/// (step -1) of an eligible body.
pub(super) struct BodyAnalysis {
    pub accesses: Vec<Access>,
    pub invariants: Vec<Reg>,
    pub steps: Steps,
    pub reds: Vec<Reduction>,
    pub down: Vec<Reg>,
    /// The 40-bit accesses of a mixed body (empty: every access moves both lanes at once).
    pub wide: Vec<WideAccess>,
    /// Mixed bodies: the words each pointer steps by per iteration.
    pub wstep: BTreeMap<Reg, i64>,
}

impl BodyAnalysis {
    // TRLC-LINKS: REQ-TC-054
    pub(super) fn is_down(&self, ptr: &Reg) -> bool {
        self.down.contains(ptr)
    }

    // TRLC-LINKS: REQ-TC-054
    pub(super) fn step_dir(&self) -> i64 {
        if self.down.is_empty() {
            1
        } else {
            -1
        }
    }
}

// TRLC-LINKS: REQ-TC-054
fn is_virtual_r(mf: &MFunc, r: Reg) -> bool {
    is_r(mf, r) && r.is_virtual()
}

// TRLC-LINKS: REQ-TC-1590
/// Whether a transfer from `y` to `x` is one between PX and a virtual data register.
fn px_transfer(mf: &MFunc, x: Reg, y: Reg) -> bool {
    let other = match (x == PX, y == PX) {
        (true, false) => y,
        (false, true) => x,
        _ => return false,
    };
    is_virtual_r(mf, other)
}

// TRLC-LINKS: REQ-TC-054
fn reduction_kind(op: &Op2) -> Option<(bool, bool)> {
    match op {
        Op2::Add => Some((false, true)),
        Op2::FAdd => Some((true, true)),
        Op2::Sub => Some((false, false)),
        Op2::FSub => Some((true, false)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-054
fn reduction_shape(op: &Op2, regs: (Reg, Reg, Reg)) -> Option<bool> {
    let (float, comm) = reduction_kind(op)?;
    let (d, a, b) = regs;
    let ok = if comm {
        (a == d) != (b == d)
    } else {
        a == d && b != d
    };
    ok.then_some(float)
}

// TRLC-LINKS: REQ-TC-054
fn reduction_candidate(mf: &MFunc, mi: &MI) -> Option<Reduction> {
    let MI::Comp(None, Comp::Op2(op, d, a, b)) = mi else {
        return None;
    };
    let float = reduction_shape(op, (*d, *a, *b))?;
    if !is_virtual_r(mf, *d) {
        return None;
    }
    if float && !mf.reassoc.contains(d) {
        return None;
    }
    Some(Reduction { acc: *d, float })
}

// TRLC-LINKS: REQ-TC-054
fn body_refs(body: &[MI], reg: Reg) -> usize {
    body.iter()
        .filter(|m| {
            let (defs, uses) = m.defs_uses();
            defs.contains(&reg) || uses.contains(&reg)
        })
        .count()
}

// TRLC-LINKS: REQ-TC-054
/// The reductions of a body: registers with exactly one reference in the body, that being a
/// reduction update.
pub(super) fn reductions(mf: &MFunc, body: &[MI]) -> Vec<Reduction> {
    body.iter()
        .filter_map(|mi| reduction_candidate(mf, mi))
        .filter(|r| body_refs(body, r.acc) == 1)
        .collect()
}

// TRLC-LINKS: REQ-TC-054
fn mconst(m: &Reg) -> Option<i64> {
    match m {
        Reg::M(6 | 14) => Some(1),
        Reg::M(5 | 13) => Some(0),
        Reg::M(7 | 15) => Some(-1),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-054
fn comp_eligible(mf: &MFunc, c: &Comp) -> bool {
    match c {
        Comp::Op2(op, x, a, b) => {
            !matches!(op, Op2::AddCi | Op2::SubCi)
                && [*x, *a, *b].iter().all(|r| is_virtual_r(mf, *r))
        }
        Comp::Op1(_, x, a) => [*x, *a].iter().all(|r| is_virtual_r(mf, *r)),
        // Compares only set flags, each processing element its own.
        Comp::Comp(a, b) | Comp::CompU(a, b) | Comp::FComp(a, b) => {
            is_virtual_r(mf, *a) && is_virtual_r(mf, *b)
        }
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-056, REQ-TC-711
/// The division fix-up `IF GE CALL` of an inline exact division (crate::isel::fdiv) on
/// virtual data registers.
fn is_div_fixup(mf: &MFunc, mi: &MI) -> bool {
    match mi {
        MI::Comp(Some(Cc::Ge), Comp::Fixup(Fixup::Div, d, a)) => {
            a.len() == 3 && std::iter::once(d).chain(a).all(|r| is_virtual_r(mf, *r))
        }
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-056, REQ-TC-711
/// For the division fix-up at `k` of `body`: the index of the operation that sets the flags
/// it tests, `t = m + 1` with `m = MAX(MANT a, MANT b)` (crate::isel::fdiv), when that is the
/// last ALU operation before it and `t` is read nowhere in the body. In SIMD mode a call is
/// taken only when its condition holds in both processing elements (PGR 4-94), so the paired
/// loop tests `MIN(n, n of the other element) <= 0` with `n = NOT m` instead (`n <= 0` iff
/// `m + 1` tests GE, also at `m = 0x7FFFFFFF`) and calls [`Fixup::DivLanes`].
pub(super) fn fixup_setter(body: &[MI], k: usize) -> Option<usize> {
    let j = (0..k)
        .rev()
        .find(|&j| crate::sched::flags_written(&body[j]).contains(&crate::sched::FLAG_ALU))?;
    let MI::Comp(None, Comp::Op1(Op1::Inc, t, _)) = &body[j] else {
        return None;
    };
    (body_refs(body, *t) == 1).then_some(j)
}

// TRLC-LINKS: REQ-TC-054
/// A conditional computation or move (it may leave its flags and destination unchanged).
pub(super) fn is_conditional(mi: &MI) -> bool {
    matches!(mi, MI::Comp(Some(_), _) | MI::Mov(Some(_), ..))
}

// TRLC-LINKS: REQ-TC-054
fn is_scalar_op(mf: &MFunc, mi: &MI) -> bool {
    match mi {
        MI::Comp(_, c) => comp_eligible(mf, c) || is_div_fixup(mf, mi),
        MI::Mov(_, x, a) => is_virtual_r(mf, *x) && is_virtual_r(mf, *a),
        _ => mi.is_rnd_window_op(),
    }
}

// TRLC-LINKS: REQ-TC-054
fn valid_ptr_layout(has_store: bool, has_reds: bool, dirs: (usize, usize)) -> bool {
    let (down_len, ptr_len) = dirs;
    if !has_store && !has_reds {
        return false;
    }
    // Mixed directions only without stores (the pointer checks below assume one step).
    let mixed = down_len > 0 && down_len != ptr_len;
    !(has_store && mixed)
}

// TRLC-LINKS: REQ-TC-054
fn access_conflicts(a: Access, b: Access, step: i64) -> bool {
    if a.ptr != b.ptr || b.off - a.off != step {
        return false;
    }
    a.store || b.store
}

// TRLC-LINKS: REQ-TC-054
/// Accesses through one pointer: iteration i + 1 of an earlier access must not hit the
/// word of a later one of iteration i.
fn check_pointer_deps(accesses: &[Access], step: i64) -> bool {
    for (ai, &a) in accesses.iter().enumerate() {
        if accesses[ai + 1..]
            .iter()
            .any(|&b| access_conflicts(a, b, step))
        {
            return false;
        }
    }
    true
}

struct ScanState {
    accesses: Vec<Access>,
    steps: Steps,
    cum: BTreeMap<Reg, i64>,
    defined: BTreeSet<Reg>,
    invariants: Vec<Reg>,
    reds: Vec<Reduction>,
    /// The flag groups (crate::sched::flags_written) an unconditional operation of the
    /// iteration has set so far, as bits.
    flags: u8,
    /// The 40-bit accesses ([`BodyAnalysis::wide`]).
    wide: Vec<WideAccess>,
}

impl ScanState {
    // TRLC-LINKS: REQ-TC-054
    fn new(reds: Vec<Reduction>) -> Self {
        Self {
            accesses: Vec::new(),
            steps: Vec::new(),
            cum: BTreeMap::new(),
            defined: BTreeSet::new(),
            invariants: Vec::new(),
            reds,
            flags: 0,
            wide: Vec::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-711
    /// A condition must test flags set earlier in the same iteration (each processing
    /// element then tests its own iteration's); unconditional operations set them.
    fn scan_flags(&mut self, body: &[MI], k: usize) -> Option<()> {
        let mi = &body[k];
        let set = crate::sched::flag_read(mi).is_none_or(|g| self.flags & (1 << g) != 0);
        let fixup_ok =
            !matches!(mi, MI::Comp(_, Comp::Fixup(..))) || fixup_setter(body, k).is_some();
        if !(set && fixup_ok) {
            return None;
        }
        if !is_conditional(mi) {
            self.flags |= crate::sched::flags_written(mi)
                .iter()
                .fold(0, |a, g| a | 1 << g);
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-054
    fn is_red(&self, r: Reg) -> bool {
        self.reds.iter().any(|x| x.acc == r)
    }

    // TRLC-LINKS: REQ-TC-054
    fn record_step(&mut self, idx: usize, step: (Reg, i64)) {
        let (ptr, delta) = step;
        *self.cum.entry(ptr).or_insert(0) += delta;
        self.steps.push((ptr, idx));
    }

    // TRLC-LINKS: REQ-TC-054
    fn scan_addr(&mut self, idx: usize, a: &Addr) -> Option<(Reg, i64)> {
        match a {
            Addr::Off(p, o) => Some((*p, *self.cum.get(p).unwrap_or(&0) + *o as i64)),
            Addr::PostImm(p, c) => {
                let o = *self.cum.get(p).unwrap_or(&0);
                self.record_step(idx, (*p, *c as i64));
                Some((*p, o))
            }
            Addr::Post(p, m) => {
                let o = *self.cum.get(p).unwrap_or(&0);
                self.record_step(idx, (*p, mconst(m)?));
                Some((*p, o))
            }
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-054
    fn scan_mem(&mut self, idx: usize, mem: (&Addr, bool)) -> Option<()> {
        let (a, store) = mem;
        let (ptr, off) = self.scan_addr(idx, a)?;
        if !ptr.is_virtual() {
            return None;
        }
        self.accesses.push(Access { ptr, off, store });
        Some(())
    }

    // TRLC-LINKS: REQ-TC-1590
    /// A 40-bit access of `words` words at `a`: through a virtual pointer at a constant
    /// offset or with a constant post-modify.
    fn scan_wide(&mut self, idx: usize, (a, store): (&Addr, bool), words: i64) -> Option<()> {
        if !matches!(a, Addr::Off(..) | Addr::PostImm(..)) {
            return None;
        }
        let (ptr, off) = self.scan_addr(idx, a)?;
        if !ptr.is_virtual() {
            return None;
        }
        let k = idx;
        self.wide.push(WideAccess {
            k,
            ptr,
            off,
            words,
            store,
        });
        Some(())
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-1590
    fn scan_op(&mut self, mf: &MFunc, item: (usize, &MI)) -> Option<()> {
        let (idx, mi) = item;
        if let Some(done) = self.scan_wide_op(mf, item) {
            return done;
        }
        match mi {
            MI::Ld(r, _, a) | MI::St(r, _, a) if is_virtual_r(mf, *r) => {
                self.scan_mem(idx, (a, matches!(mi, MI::St(..))))
            }
            MI::Modify(p, q, c) if p == q && p.is_virtual() => {
                self.record_step(idx, (*p, *c as i64));
                Some(())
            }
            _ if is_scalar_op(mf, mi) => Some(()),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-1590
    /// The moves of a 40-bit value, one lane at a time (super::mixed): `Some` with the
    /// result of the scan when `mi` is one, `None` for any other operation.
    fn scan_wide_op(&mut self, mf: &MFunc, (idx, mi): (usize, &MI)) -> Option<Option<()>> {
        let store = matches!(mi, MI::St(..));
        match mi {
            // The long word of PX and the transfer between PX and a data register: a 40-bit
            // value in the default form.
            MI::Ld(r, _, a) | MI::St(r, _, a) if *r == PX => {
                Some(self.scan_wide(idx, (a, store), 2))
            }
            MI::Mov(None, x, y) if px_transfer(mf, *x, *y) => Some(Some(())),
            // A 40-bit register moves a native 40-bit word: only the explicit access in SIMD
            // mode too (PGR 7-44). (No physical 40-bit register in a body.)
            MI::Ld(r, _, a) | MI::St(r, _, a) if mf.is_wide(*r) => {
                let virt = is_virtual_r(mf, *r);
                Some(
                    virt.then_some(())
                        .and_then(|_| self.scan_wide(idx, (a, store), 1)),
                )
            }
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-054
    fn add_invariant(&mut self, r: Reg) {
        if !self.invariants.contains(&r) && !self.is_red(r) {
            self.invariants.push(r);
        }
    }

    // TRLC-LINKS: REQ-TC-054
    fn record_uses(&mut self, mf: &MFunc, uses: &[Reg]) {
        for &r in uses {
            if is_r(mf, r) && !self.defined.contains(&r) {
                self.add_invariant(r);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-054
    fn record_defs(&mut self, mf: &MFunc, defs: &[Reg]) -> Option<()> {
        for &r in defs {
            if !is_r(mf, r) || self.is_red(r) {
                continue;
            }
            // A value used before its definition in the body is loop-carried.
            if self.invariants.contains(&r) {
                return None;
            }
            self.defined.insert(r);
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-054
    fn scan_inst(&mut self, mf: &MFunc, body: &[MI], item: (usize, &MI)) -> Option<()> {
        let (defs, uses) = item.1.defs_uses();
        self.scan_op(mf, item)?;
        self.scan_flags(body, item.0)?;
        self.record_uses(mf, &uses);
        self.record_defs(mf, &defs)
    }

    // TRLC-LINKS: REQ-TC-054
    /// Every pointer is stepped by exactly +1 or -1 once per iteration and used only by
    /// accesses and its step; a store or a reduction exists. Upward pointers use the implicit
    /// PEy word at address + 1 (PGR table 6-4); downward ones are accessed through the
    /// complement register (`Sd = DM(..)`, PGR 6-27), which puts the word at address + 1 into
    /// PEx, so both directions give iteration 2k to PEx and 2k + 1 to PEy.
    fn collect_down_ptrs(&self, ptrs: &BTreeSet<Reg>) -> Option<Vec<Reg>> {
        let mut down = Vec::new();
        for &p in ptrs {
            if self.steps.iter().filter(|s| s.0 == p).count() != 1 {
                return None;
            }
            match self.cum.get(&p) {
                Some(1) => {}
                Some(-1) => down.push(p),
                _ => return None,
            }
        }
        Some(down)
    }

    // TRLC-LINKS: REQ-TC-1590
    /// A mixed body: every access is a 40-bit one (a 32-bit access would move the next word
    /// for PEy, which the pointer steps of the 40-bit lanes do not follow), every step is of
    /// a pointer of such an access, and a store or a reduction exists. Which accesses may
    /// meet is decided where the lanes are laid out (super::mixed).
    fn finish_mixed(self) -> Option<BodyAnalysis> {
        let ptrs: BTreeSet<Reg> = self.wide.iter().map(|a| a.ptr).collect();
        let extra_step = self.steps.iter().any(|s| !ptrs.contains(&s.0));
        let has_store = self.wide.iter().any(|a| a.store);
        let idle = !has_store && self.reds.is_empty();
        if !self.accesses.is_empty() || extra_step || idle {
            return None;
        }
        let wstep = ptrs
            .iter()
            .map(|p| (*p, *self.cum.get(p).unwrap_or(&0)))
            .collect();
        Some(BodyAnalysis {
            accesses: Vec::new(),
            invariants: self.invariants,
            steps: self.steps,
            reds: self.reds,
            down: Vec::new(),
            wide: self.wide,
            wstep,
        })
    }

    // TRLC-LINKS: REQ-TC-054
    fn finish(self) -> Option<BodyAnalysis> {
        if !self.wide.is_empty() {
            return self.finish_mixed();
        }
        let ptrs: BTreeSet<Reg> = self.accesses.iter().map(|a| a.ptr).collect();
        let down = self.collect_down_ptrs(&ptrs)?;
        let has_store = self.accesses.iter().any(|a| a.store);
        let extra_step = self.steps.iter().any(|s| !ptrs.contains(&s.0));
        let layout_ok =
            valid_ptr_layout(has_store, !self.reds.is_empty(), (down.len(), ptrs.len()));
        if extra_step || !layout_ok {
            return None;
        }
        let step = if down.is_empty() { 1 } else { -1 };
        if !check_pointer_deps(&self.accesses, step) {
            return None;
        }
        Some(BodyAnalysis {
            accesses: self.accesses,
            invariants: self.invariants,
            steps: self.steps,
            reds: self.reds,
            down,
            wide: Vec::new(),
            wstep: BTreeMap::new(),
        })
    }
}

// TRLC-LINKS: REQ-TC-054
pub(super) fn analyse(mf: &MFunc, body: &[MI]) -> Option<BodyAnalysis> {
    let mut state = ScanState::new(reductions(mf, body));
    for item in body.iter().enumerate() {
        state.scan_inst(mf, body, item)?;
    }
    state.finish()
}

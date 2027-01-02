// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Distance between a DAG register write and its use, after allocation.
//!
//! An index or modify register written by one instruction and used to address memory by the
//! next stalls two cycles, by the one after that one cycle (PGR 6-21, "DAG register write
//! then use"). Delay-line taps are `Rt = IOTA - d; Rt = Rt AND mask; M4 = Rt; DM(M4, Ib)`
//! (research/faust-gap r4), so every tap pays two cycles in program order.
//!
//! Every run of consecutive simple instructions (bundles included, after packing) keeps its
//! program order except where the next instruction would stall: then the earliest ready
//! instruction of the next [`WINDOW`] that does not stall goes first. Dependences
//! ([`deps`]): registers, memory (a store keeps its order with every access) and flag
//! groups. Running after the packer keeps a packed `compute, M4 = R` from closing the gap
//! again. With `SHARC_CC_MUL_DIST=1` ([`mul_dist`]) a multiplication whose two operands the
//! computes of the instruction right before it wrote counts as a stall too (ADSP-2146x,
//! PGR 4-111: a packed `F2 = F1 * F5, F0 = F8 - F12` then `F4 = F0 * F2`), so independent
//! work moves between them.

use crate::mir::{MFunc, Reg, MI};
use crate::regs::Regs;

/// How many operations after the stalling one may move ahead of it.
pub const WINDOW: usize = 16;

// TRLC-LINKS: REQ-TC-096
/// Whether early DAG writes are on ([`with_early`]; crate::weighted_size keys its estimates by it).
pub(crate) fn early_on() -> bool {
    EARLY.with(std::cell::Cell::get)
}

// TRLC-LINKS: REQ-TC-096
/// Reorders the straight-line runs of `mf` so that fewer operations use a DAG register the
/// operation one or two before wrote. `SHARC_CC_NO_DAGDIST` turns it off.
pub fn run(mf: &mut MFunc) {
    if std::env::var_os("SHARC_CC_NO_DAGDIST").is_some() {
        return;
    }
    let early = EARLY.with(std::cell::Cell::get);
    let mut k = 0;
    while k < mf.insts.len() {
        let n = mf.insts[k..].iter().take_while(|mi| simple(mi)).count();
        reorder(mf, (k, n), early);
        k += n.max(1);
    }
}

thread_local! {
    pub(crate) static EARLY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

// TRLC-LINKS: REQ-TC-096
/// Runs `f` with [`run`] also trying to move index and modify register writes up
/// ([`schedule_with`]; default off). crate::lib finishes a function that way when its
/// estimate (`weighted_size`, after packing) is lower: an order with fewer stalls before
/// packing may pack worse.
pub fn with_early<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = EARLY.with(|c| c.replace(on));
    let r = f();
    EARLY.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-1280
/// The length of the run of simple instructions at `k`, and the run reordered as [`run`]
/// would ([`reorder`]); crate::modefill uses it after it fills a toggle's slot.
pub(crate) fn reorder_at(mf: &mut MFunc, k: usize) -> usize {
    let n = mf.insts[k..].iter().take_while(|mi| simple(mi)).count();
    if std::env::var_os("SHARC_CC_NO_DAGDIST").is_none() {
        reorder(mf, (k, n), EARLY.with(std::cell::Cell::get));
    }
    n
}

// TRLC-LINKS: REQ-TC-096
/// Reorders the run `insts[k..k + n]` in place when that removes stall cycles (`early`:
/// the better of the plain and the [`schedule_with`] order). The instructions just before
/// the run on its fall-through path ([`fall_through_before`]) count too: their DAG register
/// writes stall the run's first operations (a call's return reloads I6 and I7,
/// crate::dag_stall).
fn reorder(mf: &mut MFunc, (k, n): (usize, usize), early: bool) {
    if n < 3 {
        return;
    }
    let before = fall_through_before(&mf.insts[..k]);
    let run: Vec<MI> = mf.insts[k..k + n].to_vec();
    let cost = |v: &[MI]| stalls(before.iter().chain(v));
    if cost(&run) == stalls(before.iter()) {
        return;
    }
    // The plain schedule, or the one moving DAG register writes up, whichever stalls less
    // (the plain one on a tie).
    let mut orders = vec![schedule_after(&before, &run, false)];
    if early {
        orders.push(schedule_after(&before, &run, true));
    }
    let best = orders
        .into_iter()
        .map(|o| o.iter().map(|x| run[*x].clone()).collect::<Vec<MI>>())
        .min_by_key(|v| cost(v))
        .unwrap_or_default();
    if cost(&best) < cost(&run) {
        mf.insts.splice(k..k + n, best);
    }
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-095
/// The last [`crate::dag_window`] instructions of `prev` that emit code, in order, as far
/// back as the last label: a label is reached from elsewhere too (after a jump or a return
/// the instructions above it do not run before it), so nothing before it counts.
fn fall_through_before(prev: &[MI]) -> Vec<MI> {
    let mut out: Vec<MI> = prev
        .iter()
        .rev()
        .take_while(|m| !matches!(m, MI::Label(_)))
        .filter(|m| !crate::is_marker(m))
        .take(crate::dag_window())
        .cloned()
        .collect();
    out.reverse();
    out
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-095
/// Stall cycles of `ops` in this order ([`crate::dag_stall`]; with [`mul_dist`] also the
/// multiplier-operand stalls, [`stall_at`]).
pub(crate) fn stalls<'a>(ops: impl Iterator<Item = &'a MI>) -> u64 {
    let v: Vec<&MI> = ops.collect();
    (0..v.len())
        .map(|j| {
            let next: Vec<_> = (1..=crate::dag_window())
                .map(|d| v.get(j + d).copied())
                .collect();
            let after = next.iter().enumerate();
            let mul = after.filter_map(|(d, x)| Some(mul_stall_at(v[j], (*x)?, d + 1)));
            crate::dag_stall(v[j], &next) + mul.sum::<u64>()
        })
        .sum()
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-1333
/// Stall cycles of `x` issued `d` instructions after `p`: a DAG register write used to
/// address (crate::dag_stall_at) and, with [`mul_dist`], a multiplier whose two operands the
/// computes of `p` wrote (crate::costsim::mul_fresh_at; PGR 4-111). Not with crate::postsched
/// (SHARC+): there every result stall is its business, and this order sees none of the others.
fn stall_at(p: &MI, x: &MI, d: usize) -> u64 {
    crate::dag_stall_at(p, x, d) + mul_stall_at(p, x, d)
}

// TRLC-LINKS: REQ-TC-1333
/// The part of [`stall_at`] for the operands of a multiplication. The switches are read last:
/// few pairs of instructions stall so.
fn mul_stall_at(p: &MI, x: &MI, d: usize) -> u64 {
    match crate::costsim::mul_fresh_at(p, x, d) {
        n if n > 0 && !crate::postsched::enabled() && mul_dist() => n,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-1333
/// Whether the reordering also keeps a multiplication away from the instruction that wrote
/// both its operands (`SHARC_CC_MUL_DIST=1`; off by default).
pub(crate) fn mul_dist() -> bool {
    sir::clock::settings::switch_on("SHARC_CC_MUL_DIST")
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-095
/// The new order of `ops` (indices into `ops`): program order, except that an operation
/// that would stall after the last two placed lets the first ready one of the next
/// [`WINDOW`] that would not go first.
pub fn schedule(ops: &[MI]) -> Vec<usize> {
    schedule_with(ops, false)
}

// TRLC-LINKS: REQ-TC-096
/// Whether `mi` writes an index or modify register (crate::dag_stall's writes).
fn dag_write(mi: &MI) -> bool {
    parts(mi)
        .iter()
        .flat_map(|m| m.defs_uses().0)
        .any(|r| matches!(r, Reg::I(_) | Reg::M(_)))
}

// TRLC-LINKS: REQ-TC-096
/// [`schedule`]; `early`: a ready operation of the next [`WINDOW`] that writes an index or
/// modify register and would not stall goes before the program-order one (its use is then
/// further away: two delay-line taps `M0 = R` of the second before the first tap's access).
pub fn schedule_with(ops: &[MI], early: bool) -> Vec<usize> {
    schedule_after(&[], ops, early)
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-095
/// [`schedule_with`] for operations that follow the instructions `before` (in order, the
/// last right before them), whose DAG register writes stall the first ones placed.
fn schedule_after(before: &[MI], ops: &[MI], early: bool) -> Vec<usize> {
    let n = ops.len();
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (f, t) in deps(ops) {
        preds[t].push(f);
    }
    let mut st = Placing {
        before,
        ops,
        preds,
        placed: vec![false; n],
        order: Vec::with_capacity(n),
    };
    while st.order.len() < n {
        // The first operation not placed is always ready: its predecessors come before it.
        let first = (0..n).find(|k| !st.placed[*k]).unwrap();
        let pick = st.pick(first, early);
        st.placed[pick] = true;
        st.order.push(pick);
    }
    st.order
}

/// The state of [`schedule_with`]: operations, their predecessors, what is placed, in order.
struct Placing<'a> {
    /// The instructions before the operations ([`schedule_after`]).
    before: &'a [MI],
    ops: &'a [MI],
    preds: Vec<Vec<usize>>,
    placed: Vec<bool>,
    order: Vec<usize>,
}

impl Placing<'_> {
    // TRLC-LINKS: REQ-TC-096
    /// Operation `k` is not placed and its predecessors are.
    fn ready(&self, k: usize) -> bool {
        !self.placed[k] && self.preds[k].iter().all(|p| self.placed[*p])
    }

    // TRLC-LINKS: REQ-TC-096, REQ-TC-095
    /// Stall cycles of operation `k` placed next.
    fn stall_of(&self, k: usize) -> u64 {
        let last = |d: usize| match self.order.len().checked_sub(d) {
            Some(j) => Some(&self.ops[self.order[j]]),
            None => (self.before.len() + self.order.len())
                .checked_sub(d)
                .map(|j| &self.before[j]),
        };
        (1..=crate::dag_window())
            .map(|d| last(d).map_or(0, |p| stall_at(p, &self.ops[k], d)))
            .max()
            .unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-096
    /// The next operation after `first` (the first not placed): with `early` a ready DAG
    /// register write of the window that does not stall; else `first` unless it stalls,
    /// then the first ready one of the window that does not.
    fn pick(&self, first: usize, early: bool) -> usize {
        let window = first..self.ops.len().min(first + 1 + WINDOW);
        let calm = |c: &usize| self.ready(*c) && self.stall_of(*c) == 0;
        let hoist = window
            .clone()
            .filter(|c| early && dag_write(&self.ops[*c]))
            .find(calm);
        match hoist {
            Some(h) => h,
            None if self.stall_of(first) == 0 => first,
            None => window
                .filter(|c| self.ready(*c))
                .min_by_key(|c| (self.stall_of(*c), *c))
                .unwrap_or(first),
        }
    }
}

// TRLC-LINKS: REQ-TC-096
/// An instruction that may move within its run: a simple operation
/// ([`crate::sched::straight_op`]) or a bundle of them, apart from a move to or from the
/// frame or stack pointer, which is part of a fixed call or frame sequence
/// (loopcheck::check_abi: `R2 = I6` right before an indirect call's linkage).
pub(crate) fn simple(mi: &MI) -> bool {
    parts(mi)
        .iter()
        .all(|m| crate::sched::straight_op(m) && !frame_move(m))
}

// TRLC-LINKS: REQ-TC-096
/// A register move that reads or writes I6 or I7.
fn frame_move(mi: &MI) -> bool {
    let frame = |r: &Reg| matches!(r, Reg::I(6 | 7));
    matches!(mi, MI::Mov(_, d, s) if frame(d) || frame(s))
}

// TRLC-LINKS: REQ-TC-096
/// The parts of an instruction (a bundle's, or itself).
fn parts(mi: &MI) -> &[MI] {
    match mi {
        MI::Multi(v) => v,
        m => std::slice::from_ref(m),
    }
}

// TRLC-LINKS: REQ-TC-096
/// What an instruction touches, for [`depends`].
struct Touch {
    defs: Regs,
    uses: Regs,
    /// Some(stores) for a memory access.
    mem: Option<bool>,
    /// Per flag group (crate::sched::FLAG_ALL): written, read.
    writes: [bool; 3],
    reads: [bool; 3],
}

// TRLC-LINKS: REQ-TC-096
/// The registers, memory and flag groups `mi` touches.
fn touch(mi: &MI) -> Touch {
    use crate::sched::{flag_read, flags_written, FLAG_ALL};
    let p = parts(mi);
    let st = p.iter().any(|m| matches!(m, MI::St(..) | MI::StC(..)));
    let ld = p
        .iter()
        .any(|m| matches!(m, MI::Ld(..) | MI::LdIf(..) | MI::LdC(..)));
    let (defs, uses) = mi.defs_uses();
    Touch {
        defs,
        uses,
        mem: (st || ld).then_some(st),
        writes: FLAG_ALL.map(|g| p.iter().any(|m| flags_written(m).contains(&g))),
        reads: FLAG_ALL.map(|g| p.iter().any(|m| flag_read(m) == Some(g))),
    }
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-1280
/// Whether instruction `b` must stay after instruction `a` ([`depends`]).
pub(crate) fn dependent(a: &MI, b: &MI) -> bool {
    depends(&touch(a), &touch(b))
}

// TRLC-LINKS: REQ-TC-096
/// Whether `b` must stay after `a`: a register written by one and read or written by the
/// other, or read by `a` and written by `b`; two memory accesses of which one stores; a flag
/// group both touch and one writes. Flag writers keep their order (the sticky status bits
/// too, so that the MIR check of sharc-cc-tv compares like with like).
fn depends(a: &Touch, b: &Touch) -> bool {
    reg_dep(a, b) || mem_dep(a, b) || flag_dep(a, b)
}

// TRLC-LINKS: REQ-TC-096
/// A register written by one and read or written by the other, or read by `a` and written
/// by `b`.
fn reg_dep(a: &Touch, b: &Touch) -> bool {
    let hit = |x: &[Reg], y: &[Reg]| x.iter().any(|r| y.contains(r));
    hit(&a.defs, &b.uses) || hit(&a.defs, &b.defs) || hit(&a.uses, &b.defs)
}

// TRLC-LINKS: REQ-TC-096
/// Two memory accesses of which one stores.
fn mem_dep(a: &Touch, b: &Touch) -> bool {
    matches!((a.mem, b.mem), (Some(x), Some(y)) if x || y)
}

// TRLC-LINKS: REQ-TC-096
/// A flag group both touch and at least one writes.
fn flag_dep(a: &Touch, b: &Touch) -> bool {
    (0..3).any(|g| writes_and_touches(a, b, g) || writes_and_touches(b, a, g))
}

// TRLC-LINKS: REQ-TC-096
/// `w` writes flag group `g` and `t` reads or writes it.
fn writes_and_touches(w: &Touch, t: &Touch, g: usize) -> bool {
    w.writes[g] && (t.writes[g] || t.reads[g])
}

// TRLC-LINKS: REQ-TC-096
/// Dependences (earlier, later) of the run `ops` ([`depends`]).
fn deps(ops: &[MI]) -> Vec<(usize, usize)> {
    let t: Vec<Touch> = ops.iter().map(touch).collect();
    let n = ops.len();
    (0..n)
        .flat_map(|a| (a + 1..n).map(move |b| (a, b)))
        .filter(|&(a, b)| depends(&t[a], &t[b]))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Addr, Comp, Op2, Reg};

    // TRLC-LINKS: REQ-TC-1333
    /// A Newton step packed as `F2 = F1 * F5, F0 = F8 - F12` and then `F4 = F0 * F2`: with
    /// the setting on the 2146x an independent operation goes between them (PGR 4-111); off,
    /// or on SHARC+, the order stays.
    #[test]
    fn a_multiplication_moves_away_from_its_fresh_operands() {
        let f = Reg::R;
        let op = |o, [d, x, y]: [u8; 3]| MI::Comp(None, Comp::Op2(o, f(d), f(x), f(y)));
        let ops = vec![
            MI::Multi(vec![op(Op2::FMul, [2, 1, 5]), op(Op2::FSub, [0, 8, 12])]),
            op(Op2::FMul, [4, 0, 2]),
            op(Op2::FAdd, [9, 10, 11]),
        ];
        let run_with = |cpu, on: &'static str| {
            crate::target::with(cpu, || {
                sir::clock::settings::with("SHARC_CC_MUL_DIST", on, || {
                    let mut mf = MFunc {
                        insts: ops.clone(),
                        ..Default::default()
                    };
                    run(&mut mf);
                    mf.insts
                })
            })
        };
        use sharc_isa::target::Cpu;
        let moved = vec![ops[0].clone(), ops[2].clone(), ops[1].clone()];
        assert_eq!(run_with(Cpu::Adsp2146x, "1"), moved);
        assert_eq!(run_with(Cpu::Adsp2146x, "0"), ops);
        assert_eq!(run_with(Cpu::Adsp2156x, "1"), ops);
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-096
    /// After a call's linkage (the callee's RFRAME reloads I6 and I7) a frame load moves
    /// behind two independent operations instead of stalling right after the return (the
    /// computation that reads it writes the ALU flags, so it keeps its place after it).
    #[test]
    fn frame_access_moves_away_from_a_call_return() {
        let (r0, r1, r9, r10) = (Reg::R(0), Reg::R(1), Reg::R(9), Reg::R(10));
        let push = |r| MI::St(r, false, Addr::Post(Reg::I(7), Reg::M(7)));
        let slot = MI::Ld(r1, false, Addr::Off(Reg::I(6), -16));
        let run_ops = vec![
            slot.clone(),
            MI::Comp(None, Comp::Op2(Op2::FAdd, r0, r0, r1)),
            MI::Li(r9, crate::mir::Imm::Num(1)),
            MI::Mov(None, r10, r9),
        ];
        let mut insts = vec![
            MI::Call("f".into()),
            push(Reg::R(2)),
            push(Reg::Sys(crate::mir::Sys::Pc)),
        ];
        insts.extend(run_ops.clone());
        let mut mf = MFunc {
            insts,
            ..Default::default()
        };
        run(&mut mf);
        assert_eq!(
            mf.insts[3..],
            [
                run_ops[2].clone(),
                run_ops[3].clone(),
                run_ops[0].clone(),
                run_ops[1].clone()
            ]
        );
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-096
    /// `M4 = R0; DM(M4, I0)` followed by independent work: two independent operations move
    /// between the write and the access; a dependent one stays after it.
    #[test]
    fn tap_write_moves_away_from_its_use() {
        let (m4, i0, r0, r1, r2, r3) = (
            Reg::M(4),
            Reg::I(0),
            Reg::R(0),
            Reg::R(1),
            Reg::R(2),
            Reg::R(3),
        );
        let ops = vec![
            MI::Mov(None, m4, r0),
            MI::Ld(r1, false, Addr::PreM(i0, m4)),
            MI::Comp(None, Comp::Op2(Op2::FAdd, r2, r1, r1)),
            MI::Comp(None, Comp::Op2(Op2::FMul, r3, r0, r0)),
            MI::Comp(None, Comp::Op2(Op2::FMul, r0, r3, r3)),
        ];
        let mut mf = MFunc {
            insts: ops.clone(),
            ..Default::default()
        };
        run(&mut mf);
        assert_eq!(
            mf.insts,
            vec![
                ops[0].clone(),
                ops[3].clone(),
                ops[4].clone(),
                ops[1].clone(),
                ops[2].clone()
            ]
        );
        assert_eq!(stalls(mf.insts.iter()), 0);
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-096
    /// Nothing moves across a dependence: `R0` is read by the M write and rewritten later.
    #[test]
    fn dependences_hold() {
        let (m4, i0, r0, r1) = (Reg::M(4), Reg::I(0), Reg::R(0), Reg::R(1));
        let ops = vec![
            MI::Mov(None, m4, r0),
            MI::Ld(r1, false, Addr::PreM(i0, m4)),
            MI::St(r1, false, Addr::Off(i0, 3)),
            MI::Ld(r0, false, Addr::Off(i0, 3)),
        ];
        let mut mf = MFunc {
            insts: ops.clone(),
            ..Default::default()
        };
        run(&mut mf);
        assert_eq!(mf.insts, ops);
    }

    // TRLC-LINKS: REQ-TC-096
    /// faust_string's two taps (research faust-gap r4 shape) in two M registers with a
    /// serial use of each loaded value: the plain schedule leaves the second tap's
    /// `M0 = R` right before its access; moving DAG writes up places it before the first
    /// tap's access, and no stall is left.
    #[test]
    fn second_tap_write_moves_up() {
        let (m4, m0, i2) = (Reg::M(4), Reg::M(0), Reg::I(2));
        let r = Reg::R;
        let ops = vec![
            MI::Comp(None, Comp::Op2(Op2::Sub, r(8), r(6), r(1))),
            MI::Comp(None, Comp::Op2(Op2::And, r(8), r(8), r(2))),
            MI::Mov(None, m4, r(8)),
            MI::Ld(r(8), false, Addr::PreM(i2, m4)),
            MI::Comp(None, Comp::Op2(Op2::FMul, r(8), r(0), r(8))),
            MI::Comp(None, Comp::Op2(Op2::Sub, r(5), r(6), r(12))),
            MI::Comp(None, Comp::Op2(Op2::And, r(5), r(5), r(2))),
            MI::Mov(None, m0, r(5)),
            MI::Ld(r(5), false, Addr::PreM(i2, m0)),
            MI::Comp(None, Comp::Op2(Op2::FMul, r(5), r(4), r(5))),
        ];
        let plain: Vec<MI> = schedule(&ops).iter().map(|k| ops[*k].clone()).collect();
        assert!(stalls(plain.iter()) > 0);
        let mut mf = MFunc {
            insts: ops.clone(),
            ..Default::default()
        };
        with_early(true, || run(&mut mf));
        assert_eq!(stalls(mf.insts.iter()), 0, "{:?}", mf.insts);
        let mut sorted = mf.insts.clone();
        sorted.sort_by_key(|m| format!("{m:?}"));
        let mut want = ops;
        want.sort_by_key(|m| format!("{m:?}"));
        assert_eq!(sorted, want);
    }
}

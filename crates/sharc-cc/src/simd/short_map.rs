// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Unroll short pointwise maps in groups of four words. One distance check
//! replaces separate versioning for lane pairing and software pipelining.

use super::analyse::analyse;
use super::emit::{block_copies, exact_trip, non_red_defs, used_outside, LoopSite};
use crate::mir::{Addr, Cc, Class, Comp, Imm, MFunc, Op1, Op2, Reg, MI};
use std::collections::BTreeSet;

/// `input = DM(src, 1); value = input op gain; DM(dst, 1) = value`.
struct Map {
    src: Reg,
    dst: Reg,
    op: Op2,
    gain: Reg,
    /// `gain` is the left operand.
    gain_first: bool,
}

// TRLC-LINKS: REQ-TC-054
pub(super) fn unroll(mf: &mut MFunc, s: LoopSite) -> Option<()> {
    let n = exact_trip(mf, s.d, s.cnt)?;
    // Amortise PEYEN and the guard but cap straight-line code at 16 packets.
    if mf.opt_size || !(8..=16).contains(&n) || !n.is_multiple_of(4) {
        return None;
    }
    let MI::Jump(None, exit, false) = *mf.insts.get(s.e + 1)? else {
        return None;
    };
    let (mut body, _) = crate::sched::body_ops_pub(mf, s.d, s.e)?;
    crate::sched::fold_post_modify_pub(mf, &mut body);
    if body.len() == 2 {
        return unroll_copy(mf, s, (&body, n));
    }
    let map = match_map(mf, s, &body)?;
    let fb = mf.new_label();
    if mf.vector_for.contains(&s.end) {
        let code = map.packets(mf, n);
        mf.insts.splice(s.d..=s.e, code);
        return Some(());
    }
    let mut code = map.distance_check(mf, s, fb);
    code.extend(map.packets(mf, n));
    code.extend([MI::Jump(None, exit, false), MI::Label(fb)]);
    mf.guards.push((fb, 2));
    mf.no_pipeline.insert(s.end);
    mf.insts.splice(s.d..s.d, code);
    Some(())
}

// TRLC-LINKS: REQ-TC-054
/// Unrolls a copy of `n` words whose iterations are asserted to be independent.
fn unroll_copy(mf: &mut MFunc, s: LoopSite, (body, n): (&[MI], u32)) -> Option<()> {
    let [MI::Ld(x, false, Addr::PostImm(src, 1)), MI::St(y, false, Addr::PostImm(dst, 1))] = *body
    else {
        return None;
    };
    if !mf.vector_for.contains(&s.end) || x != y || src == dst {
        return None;
    }
    let single = super::is_r(mf, x) && !mf.is_wide(x);
    if !single || used_outside(mf, &BTreeSet::from([x]), (s.d, s.e)) {
        return None;
    }
    let mut code = vec![MI::SimdOn(Vec::new(), 0)];
    code.extend((0..n / 2).flat_map(|_| {
        let val = mf.vreg(Class::R);
        [
            MI::Ld(val, false, Addr::PostImm(src, 2)),
            MI::St(val, false, Addr::PostImm(dst, 2)),
        ]
    }));
    code.push(MI::SimdOff(0));
    mf.insts.splice(s.d..=s.e, code);
    Some(())
}

// TRLC-LINKS: REQ-TC-054
/// The pointer that an address steps by one word.
fn unit_step(a: &Addr) -> Option<Reg> {
    match *a {
        Addr::PostImm(p, 1) | Addr::Post(p, Reg::M(6)) => Some(p),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-054
fn match_map(mf: &MFunc, s: LoopSite, body: &[MI]) -> Option<Map> {
    let [MI::Ld(input, false, ref a), MI::Comp(None, Comp::Op2(op @ (Op2::FMul | Op2::FAdd | Op2::FSub), value, l, r)), MI::St(v, false, ref b)] =
        *body
    else {
        return None;
    };
    let (src, dst) = (unit_step(a)?, unit_step(b)?);
    let info = analyse(mf, body)?;
    let &[gain] = info.invariants.as_slice() else {
        return None;
    };
    let operands = [(input, gain), (gain, input)].contains(&(l, r));
    if src == dst || v != value || !operands {
        return None;
    }
    let single = [input, gain, value].iter().all(|x| !mf.is_wide(*x));
    if !single
        || !info.reds.is_empty()
        || used_outside(mf, &non_red_defs(mf, body, &[]), (s.d, s.e))
    {
        return None;
    }
    Some(Map {
        src,
        dst,
        op,
        gain,
        gain_first: l != input,
    })
}

impl Map {
    // TRLC-LINKS: REQ-TC-054
    /// Both loads precede both stores within each group. Only dst-src in
    /// 1..=3 can read a stale word. Those cases jump to the original loop at `fb`.
    fn distance_check(&self, mf: &mut MFunc, s: LoopSite, fb: u32) -> Vec<MI> {
        let roots = block_copies(mf, s.d);
        let mut code = Vec::new();
        let mut data = |p| {
            if let Some(&x) = roots.get(&p).filter(|&&x| super::is_r(mf, x)) {
                return x;
            }
            let x = mf.vreg(Class::R);
            code.push(MI::Mov(None, x, p));
            x
        };
        let (a, b) = (data(self.src), data(self.dst));
        let diff = mf.vreg(Class::R);
        let adj = mf.vreg(Class::R);
        let limit = mf.vreg(Class::R);
        code.extend([
            MI::Comp(None, Comp::Op2(Op2::Sub, diff, b, a)),
            MI::Comp(None, Comp::Op1(Op1::Dec, adj, diff)),
            MI::Li(limit, Imm::Num(3)),
            MI::Comp(None, Comp::CompU(adj, limit)),
            MI::Jump(Some(Cc::Lt), fb, false),
        ]);
        code
    }

    // TRLC-LINKS: REQ-TC-054
    fn compute(&self, x: Reg, y: Reg) -> MI {
        let (a, b) = if self.gain_first {
            (self.gain, x)
        } else {
            (x, self.gain)
        };
        MI::Comp(None, Comp::Op2(self.op, y, a, b))
    }

    // TRLC-LINKS: REQ-TC-054
    /// The whole map of `n` words in straight-line SIMD code. PGR 9-4..9-22: each compute
    /// overlaps the other pair's DM move.
    fn packets(&self, mf: &mut MFunc, n: u32) -> Vec<MI> {
        let load = |x| MI::Ld(x, false, Addr::Post(self.src, Reg::M(4)));
        let store = |x| MI::St(x, false, Addr::Post(self.dst, Reg::M(4)));
        let mut code = vec![
            // DAG allocation may move either stream to PM (as for paired loops).
            MI::Li(Reg::M(4), Imm::Num(2)),
            MI::Li(Reg::M(12), Imm::Num(2)),
            MI::SimdOn(vec![(self.gain, self.gain)], 0),
        ];
        for _ in 0..n / 4 {
            let [x, y, u, v] = std::array::from_fn(|_| mf.vreg(Class::R));
            code.extend([
                load(x),
                MI::Multi(vec![self.compute(x, u), load(y)]),
                MI::Multi(vec![self.compute(y, v), store(u)]),
                store(v),
            ]);
        }
        code.push(MI::SimdOff(0));
        code
    }
}

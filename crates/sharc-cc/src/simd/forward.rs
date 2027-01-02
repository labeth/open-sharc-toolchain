// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Forward an in-place map's result into a following unit-stride copy. A
//! forward copy to a higher overlapping address can read its own stores.

use super::emit::{block_copies, exact_trip, used_outside, LoopSite};
use crate::mir::{Addr, Cc, Class, Comp, Imm, MFunc, Op2, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// The hardware loop after a map, with one or two index initializers between the two.
struct NextLoop {
    /// The index of the first initializer and that past the last.
    moves: (usize, usize),
    /// The `DO`, its `LoopEnd`, its count register and its end label.
    site: LoopSite,
    /// Where the loop exits to.
    exit: u32,
}

/// `input = DM(0, base); value = l op r; DM(0, base) = value; MODIFY(base, 1)`.
struct InPlaceMap {
    input: Reg,
    base: Reg,
    value: Reg,
    op: Op2,
    l: Reg,
    r: Reg,
}

/// `tmp = DM(0, src); DM(offset, dst) = tmp` and the steps of its one or two indices.
struct BlockCopy {
    tmp: Reg,
    src: Reg,
    dst: Reg,
    offset: i32,
    /// The initializer of `src`.
    rewind: usize,
    /// The initial values of `src` and `dst`.
    from: Reg,
    to: Reg,
}

/// A map and the copy of its result, both of `n` words.
struct Fusion {
    first: LoopSite,
    n: u32,
    map: InPlaceMap,
    copy: BlockCopy,
    next: NextLoop,
}

/// What the fused loop uses besides the registers of the two loops.
struct FastLoop {
    /// Two iterations per pass.
    paired: bool,
    /// Its end label.
    end: u32,
    /// The index of the second output.
    out: Reg,
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-601
pub(super) fn fuse(mf: &mut MFunc, s: LoopSite) -> Option<u32> {
    let n = exact_trip(mf, s.d, s.cnt)?;
    if !(8..=256).contains(&n) || !n.is_multiple_of(2) || mf.opt_size {
        return None;
    }
    let next = next_loop(mf, s, n)?;
    let span = &mf.insts[s.d..=next.site.e];
    if mf.names_circ(span) {
        return None;
    }
    let paired = !crate::extmem::leaves(mf, span);
    let fusion = Fusion {
        first: s,
        n,
        map: in_place_map(mf, s)?,
        copy: block_copy(mf, &next, n)?,
        next,
    };
    let roots = block_copies(mf, s.d);
    if !fusion.same_block(mf, &roots) || !fusion.registers_die(mf) {
        return None;
    }
    let fallback = mf.new_label();
    let fast = FastLoop {
        paired,
        end: mf.new_label(),
        out: mf.vreg(Class::I2),
    };
    let mut code = fusion.start_output(mf, &roots, (fast.out, fallback));
    code.extend(fusion.fused_loop(&fast));
    mf.no_pipeline.insert(fast.end);
    fusion.install(mf, code, fallback);
    Some(fusion.next.site.end)
}

// TRLC-LINKS: REQ-TC-054
/// Whether `pos` holds a jump to the label right after it that nothing else jumps to.
fn falls_through(insts: &[MI], pos: usize) -> bool {
    let Some(&[MI::Jump(None, a, false), MI::Label(b)]) = insts.get(pos..pos + 2) else {
        return false;
    };
    let mut others = insts.iter().enumerate().filter(|(i, _)| *i != pos);
    a == b && !others.any(|(_, mi)| matches!(mi, MI::Jump(_, label, _) if *label == a))
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-601
/// The loop of the same count that follows `s`. No alternate entry may need the initializers
/// between them or the unmodified base.
fn next_loop(mf: &MFunc, s: LoopSite, n: u32) -> Option<NextLoop> {
    let first = s.e + 3;
    let second = matches!(mf.insts.get(first + 1), Some(MI::Mov(..)));
    let past = first + if second { 2 } else { 1 };
    let d = past + 3;
    if !falls_through(&mf.insts, s.e + 1) || !falls_through(&mf.insts, past) {
        return None;
    }
    let [MI::Li(k, Imm::Num(m)), MI::Do(cnt, end)] = *mf.insts.get(d - 1..=d)? else {
        return None;
    };
    if (k, m) != (cnt, n) || mf.no_pipeline.contains(&end) {
        return None;
    }
    let is_end = |i: &MI| matches!(i, MI::LoopEnd(l) if *l == end);
    let e = d + mf.insts[d..].iter().position(is_end)?;
    let MI::Jump(None, exit, false) = *mf.insts.get(e + 1)? else {
        return None;
    };
    Some(NextLoop {
        moves: (first, past),
        site: LoopSite { d, e, cnt, end },
        exit,
    })
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-601
fn in_place_map(mf: &MFunc, s: LoopSite) -> Option<InPlaceMap> {
    let (body, _) = crate::sched::body_ops_pub(mf, s.d, s.e)?;
    let [MI::Ld(input, false, Addr::Off(base, 0)), MI::Comp(None, Comp::Op2(op @ (Op2::FMul | Op2::FAdd | Op2::FSub), value, l, r)), MI::St(v, false, Addr::Off(w, 0)), MI::Modify(i, j, 1)] =
        *body.as_slice()
    else {
        return None;
    };
    let in_place = (w, i, j, v) == (base, base, base, value);
    (in_place && [l, r].contains(&input)).then_some(InPlaceMap {
        input,
        base,
        value,
        op,
        l,
        r,
    })
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-601
fn block_copy(mf: &MFunc, next: &NextLoop, n: u32) -> Option<BlockCopy> {
    let (body, _) = crate::sched::body_ops_pub(mf, next.site.d, next.site.e)?;
    let [MI::Ld(tmp, false, Addr::Off(src, 0)), MI::St(t, false, Addr::Off(dst, offset)), ref steps @ ..] =
        *body.as_slice()
    else {
        return None;
    };
    let setup = &mf.insts[next.moves.0..next.moves.1];
    let count = if src == dst { 1 } else { 2 };
    let moves = setup.iter().all(|mi| matches!(mi, MI::Mov(None, _, _)));
    if t != tmp || (steps.len(), setup.len()) != (count, count) || !moves {
        return None;
    }
    let init = |reg| {
        if !steps.contains(&MI::Modify(reg, reg, 1)) {
            return None;
        }
        setup.iter().enumerate().find_map(|(i, mi)| match mi {
            MI::Mov(None, p, x) if *p == reg => Some((next.moves.0 + i, *x)),
            _ => None,
        })
    };
    let (rewind, from) = init(src)?;
    let (_, to) = init(dst)?;
    // Two rows of the same array are separated by at least a full block.
    let apart = match src == dst {
        true => offset.unsigned_abs() >= n,
        false => offset == 0,
    };
    apart.then_some(BlockCopy {
        tmp,
        src,
        dst,
        offset,
        rewind,
        from,
        to,
    })
}

// TRLC-LINKS: REQ-TC-054
fn root(roots: &BTreeMap<Reg, Reg>, v: Reg) -> Reg {
    roots.get(&v).copied().unwrap_or(v)
}

impl InPlaceMap {
    // TRLC-LINKS: REQ-TC-054
    /// The operand that stays the same through the loop.
    fn gain(&self) -> Reg {
        if self.l == self.input {
            self.r
        } else {
            self.l
        }
    }
}

impl Fusion {
    // TRLC-LINKS: REQ-TC-054
    /// Whether one index serves both sides of the copy.
    fn shared(&self) -> bool {
        self.copy.src == self.copy.dst
    }

    // TRLC-LINKS: REQ-TC-054
    /// Whether the copy reads what the map wrote.
    fn same_block(&self, mf: &MFunc, roots: &BTreeMap<Reg, Reg>) -> bool {
        let base = self.map.base;
        root(roots, self.copy.from) == root(roots, base) && mf.class_of(base) == Some(Class::I1)
    }

    // TRLC-LINKS: REQ-TC-054
    /// All temporaries must die here. In particular neither copy base nor the
    /// invariant can depend on a result or an updated index in the first loop.
    fn registers_die(&self, mf: &MFunc) -> bool {
        let (map, copy) = (&self.map, &self.copy);
        let all = [
            map.input,
            map.value,
            map.base,
            copy.src,
            copy.dst,
            copy.tmp,
            self.next.site.cnt,
        ];
        let separate = all.len() - usize::from(self.shared());
        let local = BTreeSet::from(all);
        let gain = map.gain();
        let inputs = [copy.from, copy.to, gain, self.first.cnt];
        if local.len() != separate || inputs.iter().any(|v| local.contains(v)) {
            return false;
        }
        let plain = |v: &Reg| matches!(v, Reg::V(_)) && !mf.is_wide(*v);
        local.iter().all(plain)
            && !mf.is_wide(gain)
            && !used_outside(mf, &local, (self.first.d, self.next.site.e))
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-601
    /// Points `out` at the copy's destination, or jumps to `fallback` when the destination
    /// overlaps the block.
    fn start_output(
        &self,
        mf: &mut MFunc,
        roots: &BTreeMap<Reg, Reg>,
        (out, fallback): (Reg, u32),
    ) -> Vec<MI> {
        let base = self.map.base;
        if self.shared() {
            return vec![
                MI::Mov(None, out, base),
                MI::Modify(out, out, self.copy.offset),
            ];
        }
        let mut code = Vec::new();
        let mut data = |p| {
            let r = root(roots, p);
            if mf.class_of(r) == Some(Class::R) {
                return r;
            }
            let tmp = mf.vreg(Class::R);
            code.push(MI::Mov(None, tmp, p));
            tmp
        };
        let a = data(base);
        let b = data(self.copy.to);
        let delta = mf.vreg(Class::R);
        // An unsigned difference also admits lower destinations: each store
        // then overwrites only inputs already mapped and forwarded, even in
        // the paired loop. Only a positive short distance needs the fallback.
        code.extend([
            MI::Comp(None, Comp::Op2(Op2::Sub, delta, b, a)),
            MI::Comp(None, Comp::CompU(delta, self.first.cnt)),
            MI::Jump(Some(Cc::Lt), fallback, false),
            MI::Mov(None, out, self.copy.to),
        ]);
        code
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-601
    /// PGR 9-4..9-22: drain the previous output on PM while computing the next
    /// result. Peel the first load so neither stream goes past its end.
    fn fused_loop(&self, fast: &FastLoop) -> Vec<MI> {
        let (map, gain) = (&self.map, self.map.gain());
        let (width, dm, pm) = if fast.paired {
            (2, Reg::M(4), Reg::M(12))
        } else {
            (1, Reg::M(6), Reg::M(14))
        };
        let mut code = Vec::new();
        if fast.paired {
            code.extend([
                MI::Li(dm, Imm::Num(2)),
                MI::Li(pm, Imm::Num(2)),
                MI::SimdOn(vec![(gain, gain)], 0),
            ]);
        }
        let load = MI::Ld(map.input, false, Addr::Off(map.base, 0));
        let compute = MI::Comp(None, Comp::Op2(map.op, map.value, map.l, map.r));
        let write = MI::St(map.value, false, Addr::Post(map.base, dm));
        let forward = MI::St(map.value, true, Addr::Post(fast.out, pm));
        code.extend([
            load.clone(),
            compute.clone(),
            write.clone(),
            MI::Do(Reg::LoopImm((self.n / width - 1) as u16), fast.end),
            load,
            MI::Multi(vec![forward.clone(), compute]),
            write,
            MI::LoopEnd(fast.end),
            forward,
        ]);
        if fast.paired {
            code.push(MI::SimdOff(0));
        }
        code
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-601
    /// Puts `code` in place of the two loops, or before them when they stay as the fallback.
    fn install(&self, mf: &mut MFunc, mut code: Vec<MI>, fallback: u32) {
        let LoopSite { d, end, .. } = self.first;
        if self.shared() {
            mf.insts.splice(d..=self.next.site.e, code);
            return;
        }
        code.extend([MI::Jump(None, self.next.exit, false), MI::Label(fallback)]);
        // The overlap path can rewind the index instead of keeping a second
        // copy of the base live across both paths (a callee-save on DAG1).
        mf.insts[self.copy.rewind] = MI::Modify(self.copy.src, self.map.base, -(self.n as i32));
        mf.no_pipeline.insert(end);
        mf.insts.splice(d..d, code);
    }
}

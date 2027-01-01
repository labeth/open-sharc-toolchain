// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Straight-line lane code between an ordered reduction and a recurrence.
use super::*;
use crate::mir::{Fixup, Sys};
type Streams = BTreeMap<Reg, (Reg, i32)>;
type Word = (Reg, i32);

#[derive(Clone, Default)]
struct Values {
    regs: BTreeMap<Reg, Reg>,
    stores: BTreeMap<Word, (Reg, Reg)>,
}

struct Plan<'a> {
    base: &'a MFunc,
    streams: &'a Streams,
    next: u32,
    code: Vec<MI>,
    fields: BTreeMap<Word, Reg>,
    literals: BTreeMap<u32, Reg>,
}

impl Plan<'_> {
    // TRLC-LINKS: REQ-TC-054
    fn temp(&mut self) -> Reg {
        self.next += 1;
        Reg::V(self.next)
    }
    // TRLC-LINKS: REQ-TC-054
    fn literal(&mut self, n: u32) -> Reg {
        if let Some(&v) = self.literals.get(&n) {
            return v;
        }
        let v = self.temp();
        self.literals.insert(n, v);
        self.code.push(MI::Li(v, Imm::Num(n)));
        v
    }
    // TRLC-LINKS: REQ-TC-054
    fn read(&mut self, env: &Values, r: Reg) -> Option<Reg> {
        if let Some(&v) = env.regs.get(&r) {
            return Some(v);
        }
        Some(self.literal(constant(self.base, r)?))
    }
    // TRLC-LINKS: REQ-TC-054
    fn load(&mut self, word: Word) -> Option<Reg> {
        if let Some(&v) = self.fields.get(&word) {
            return Some(v);
        }
        let (p, n) = *self.streams.get(&word.0)?;
        let k = word.1 & !1;
        if k < 0 || k + 1 >= n {
            return None;
        }
        let (a, b) = (self.temp(), self.temp());
        self.code.extend([
            MI::Ld(a, bus(p), Addr::Off(p, k)),
            MI::Ld(b, bus(p), Addr::Off(p, k + n)),
            MI::Swap(b, a),
        ]);
        self.fields.insert((word.0, k), a);
        self.fields.insert((word.0, k + 1), b);
        self.fields.get(&word).copied()
    }
    // TRLC-LINKS: REQ-TC-054
    fn select(&mut self, test: &MI, cc: Cc, a: Reg, b: Reg) -> Reg {
        if a == b {
            return a;
        }
        let d = self.temp();
        self.code
            .extend([MI::Mov(None, d, a), test.clone(), MI::Mov(Some(cc), d, b)]);
        d
    }
    // TRLC-LINKS: REQ-TC-054
    fn merge(&mut self, test: &MI, cc: Cc, a: Values, b: Values) -> Values {
        let mut out = Values::default();
        for (key, x) in a.regs {
            if let Some(&y) = b.regs.get(&key) {
                out.regs.insert(key, self.select(test, cc, x, y));
            }
        }
        let words: BTreeSet<_> = a.stores.keys().chain(b.stores.keys()).copied().collect();
        for w in words {
            let zero = self.literal(0);
            let (x, m) = a.stores.get(&w).copied().unwrap_or((zero, zero));
            let (y, n) = b.stores.get(&w).copied().unwrap_or((zero, zero));
            out.stores.insert(
                w,
                (self.select(test, cc, x, y), self.select(test, cc, m, n)),
            );
        }
        out
    }
    // TRLC-LINKS: REQ-TC-054
    fn block(&mut self, mut code: &[MI], env: &mut Values, depth: u8) -> Option<()> {
        if depth > 4 {
            return None;
        }
        let mut extended = false;
        let mut previous: Option<&MI> = None;
        while let Some((m, rest)) = code.split_first() {
            code = rest;
            // Never speculate using flags inherited from another block.
            if let MI::Jump(Some(cc), ..) | MI::Comp(Some(cc), _) | MI::Mov(Some(cc), ..) = m {
                match (cc, previous) {
                    (Cc::Sz | Cc::NotSz, Some(MI::Comp(None, Comp::Btst(..)))) => (),
                    (
                        Cc::Eq | Cc::Ne | Cc::Lt | Cc::Le | Cc::Gt | Cc::Ge,
                        Some(MI::Comp(
                            None,
                            Comp::Comp(..)
                            | Comp::CompU(..)
                            | Comp::FComp(..)
                            | Comp::Op1(Op1::Pass | Op1::Rnd, ..)
                            | Comp::Op2(Op2::Add | Op2::Sub, ..),
                        )),
                    ) => (),
                    _ => return None,
                }
            }
            previous = Some(m);
            match *m {
                MI::Label(_) => {}
                MI::Jump(None, l, false) if code.first() == Some(&MI::Label(l)) => {}
                MI::Jump(Some(cc), yes, false) if !extended => {
                    let test = self.code.pop()?;
                    // A PASS may also feed either arm. Retain the original
                    // value and replay only its flag test at each select.
                    if let MI::Comp(None, Comp::Op1(Op1::Pass, d, _)) = test {
                        if env.regs.values().any(|&r| r == d) {
                            self.code.push(test.clone());
                        }
                    }
                    if !matches!(
                        test,
                        MI::Comp(
                            None,
                            Comp::FComp(..)
                                | Comp::Comp(..)
                                | Comp::CompU(..)
                                | Comp::Op1(Op1::Pass, ..)
                        )
                    ) {
                        return None;
                    }
                    let split = code.iter().position(|m| *m == MI::Label(yes))?;
                    let MI::Jump(None, join, false) = code[split.checked_sub(1)?] else {
                        return None;
                    };
                    let end = code.iter().position(|m| *m == MI::Label(join))?;
                    if end <= split + 1 || code[end - 1] != MI::Jump(None, join, false) {
                        return None;
                    }
                    let mut taken = env.clone();
                    let mut fall = code[..split].to_vec();
                    fall.push(MI::Label(join));
                    self.block(&fall, env, depth + 1)?;
                    self.block(&code[split + 1..end - 1], &mut taken, depth + 1)?;
                    *env = self.merge(&test, cc, std::mem::take(env), taken);
                    code = &code[end + 1..];
                }
                MI::Ld(d, _, Addr::Off(p, k)) => {
                    if env.stores.contains_key(&(p, k)) {
                        return None;
                    }
                    env.regs.insert(d, self.load((p, k))?);
                }
                MI::St(s, _, Addr::Off(p, k)) => {
                    let v = self.read(env, s)?;
                    env.stores.insert((p, k), (v, self.literal(1)));
                }
                MI::Mov(None, d, s) => {
                    let v = self.read(env, s)?;
                    env.regs.insert(d, v);
                }
                MI::Bit(op, Sys::Mode1, 0x10000)
                    if depth == 0 && op == if extended { "SET" } else { "CLR" } =>
                {
                    extended = !extended;
                    self.code.push(m.clone())
                }
                MI::Nop => self.code.push(m.clone()),
                MI::Comp(Some(_), Comp::Fixup(Fixup::Sqrt | Fixup::UnsignedFloat, ..))
                    if depth == 0 && !extended =>
                {
                    self.code.push(m.clone())
                }
                MI::Comp(
                    _,
                    Comp::Op2(
                        Op2::FAdd
                        | Op2::FSub
                        | Op2::FMul
                        | Op2::Add
                        | Op2::Sub
                        | Op2::Mul(..)
                        | Op2::FloatBy,
                        ..,
                    )
                    | Comp::Op1(..)
                    | Comp::Comp(..)
                    | Comp::FComp(..)
                    | Comp::CompU(..)
                    | Comp::Btst(..),
                )
                | MI::Mov(Some(_), ..) => {
                    let (defs, uses) = m.defs_uses();
                    let mut args = BTreeMap::new();
                    for r in uses {
                        args.insert(r, self.read(env, r)?);
                    }
                    let dst = self.temp();
                    if let Some(&d) = defs.first() {
                        if matches!(m, MI::Comp(Some(_), _) | MI::Mov(Some(_), ..)) {
                            self.code.push(MI::Mov(None, dst, *args.get(&d)?));
                        }
                        env.regs.insert(d, dst);
                    }
                    let mut op = m.clone();
                    op.map_regs(&mut |r, def| if def { dst } else { args[&r] });
                    self.code.push(op);
                }
                _ => return None,
            }
        }
        (!extended).then_some(())
    }
}

// TRLC-LINKS: REQ-TC-054
fn allocate(
    mf: &mut MFunc,
    code: &[MI],
    acc: Reg,
    outputs: &[Reg],
    fail: u32,
    out: &mut Vec<MI>,
) -> Option<Vec<Reg>> {
    let mut last = BTreeMap::new();
    for (i, m) in code.iter().enumerate() {
        if matches!(m, MI::Comp(_, Comp::Fixup(..))) {
            continue;
        }
        for r in m.defs_uses().1 {
            last.insert(r, i);
        }
    }
    for &r in outputs {
        last.insert(r, code.len());
    }
    let mut regs = BTreeMap::from([(acc, R(11))]);
    for (i, m) in code.iter().enumerate() {
        if let MI::Comp(Some(cc), Comp::Fixup(..)) = m {
            // An inverted jump would mean "both exceptional" instead of
            // "either exceptional". Keep the two branches apart in layout.
            let ok = mf.new_label();
            out.extend([
                MI::Jump(Some(cc.invert()), ok, false),
                MI::Nop,
                MI::Jump(None, fail, false),
                MI::Label(ok),
            ]);
            continue;
        }
        regs.retain(|r, _| last.get(r).is_some_and(|&n| n >= i));
        for r in m.defs_uses().0 {
            if !regs.contains_key(&r) {
                let p = (0..16).map(R).find(|p| !regs.values().any(|v| v == p))?;
                regs.insert(r, p);
            }
        }
        let mut op = m.clone();
        op.map_regs(&mut |r, _| regs.get(&r).copied().unwrap_or(r));
        out.push(op);
    }
    outputs.iter().map(|r| regs.get(r).copied()).collect()
}

// TRLC-LINKS: REQ-TC-054
pub(super) fn emit(
    base: &MFunc,
    mf: &mut MFunc,
    rows: &Rows,
    streams: &Streams,
    scratch: [Reg; 4],
    fail: u32,
    out: &mut Vec<MI>,
) -> Option<()> {
    let [left, right, first, second] = scratch;
    let load = |r, i| MI::Ld(r, true, Addr::Post(i, M(12)));
    let store = |r, i| MI::St(r, true, Addr::Post(i, M(12)));
    let code = &rows.active;
    let mut loops = code.iter().enumerate().filter_map(|(i, m)| {
        if let MI::Do(_, l) = m {
            Some((i, *l))
        } else {
            None
        }
    });
    let (a, la) = loops.next()?;
    let (b, lb) = loops.next()?;
    let end_a = code.iter().position(|m| *m == MI::LoopEnd(la))?;
    let end_b = code.iter().position(|m| *m == MI::LoopEnd(lb))?;
    if loops.next().is_some()
        || a < 4
        || b <= end_a + 4
        || base.no_pipeline.contains(&la)
        || base.no_pipeline.contains(&lb)
    {
        return None;
    }
    let strip = |s: &[MI]| {
        s.iter()
            .filter(|m| !matches!(m, MI::Loc(..) | MI::Label(_)))
            .cloned()
            .collect::<Vec<_>>()
    };
    let [MI::Ld(x, _, Addr::Off(src, 0)), MI::Comp(None, Comp::Op2(Op2::FMul, sq, u, v)), MI::Comp(None, Comp::Op2(Op2::FAdd, acc, old, prod)), MI::Modify(d, s, 1)] =
        strip(code.get(a + 1..end_a)?)[..]
    else {
        return None;
    };
    if x != u || x != v || sq != prod || acc != old || src != d || src != s || x == acc || sq == acc
    {
        return None;
    }
    let [MI::Comp(None, Comp::Op2(Op2::FSub, delta, target, prev)), MI::Comp(None, Comp::Op2(Op2::FMul, step, coeff, diff)), MI::Comp(None, Comp::Op2(Op2::FAdd, state, prior, inc)), MI::Ld(y, _, Addr::Off(dst, 0)), MI::Comp(None, Comp::Op2(Op2::FMul, z, sample, gain)), MI::Comp(None, Comp::Op2(Op2::FMul, result, t, scale)), MI::St(val, _, Addr::Off(write, 0)), MI::Modify(p, q, 1)] =
        strip(code.get(b + 1..end_b)?)[..]
    else {
        return None;
    };
    if delta != diff
        || step != inc
        || prev != state
        || prior != state
        || state != gain
        || y != sample
        || z != t
        || val != result
        || dst != write
        || dst != p
        || dst != q
        || [delta, step, y, z, result]
            .iter()
            .any(|r| [target, coeff, state, scale].contains(r))
    {
        return None;
    }
    let mut plan = Plan {
        base,
        streams,
        next: base.vclass.len() as u32,
        code: vec![],
        fields: BTreeMap::new(),
        literals: BTreeMap::new(),
    };
    let mut env = Values::default();
    let mut row_base = None;
    let mut counts = vec![];
    for (start, end) in [(0, a), (end_a + 1, b)] {
        let MI::Li(r, Imm::Num(n @ 8..=32766)) = code[end - 1] else {
            return None;
        };
        if !matches!(code[end],MI::Do(c,_) if c==r) || n % 2 != 0 {
            return None;
        }
        counts.push(n);
        let [MI::Mov(None, cursor, root), MI::Jump(None, j, false), MI::Label(l)] =
            code[end - 4..end - 1]
        else {
            return None;
        };
        if j != l
            || cursor != if start == 0 { src } else { dst }
            || row_base.replace(root).is_some_and(|p| p != root)
        {
            return None;
        }
        plan.block(&code[start..end - 4], &mut env, 0)?;
        if start == 0 {
            let seed = *env.regs.get(&acc)?;
            let (&num, _) = plan.literals.iter().find(|(_, v)| **v == seed)?;
            env.regs.insert(acc, acc);
            let (row, width) = *streams.get(&root)?;
            if width != n as i32 {
                return None;
            }
            out.extend([
                MI::Mov(None, left, row),
                MI::Mov(None, right, row),
                MI::Modify(right, right, width),
                MI::Li(R(11), Imm::Num(num)),
            ]);
            let refill = [load(R(0), left), load(R(1), right), MI::Swap(R(1), R(0))];
            out.extend(refill.clone());
            let sums = crate::simd::SquareSums {
                samples: [R(0), R(1)],
                acc: R(11),
                scratch: [R(2), R(3)],
                refill,
            };
            out.extend(crate::simd::paired_ordered_squares(mf, sums, n as u16)?);
        }
    }
    if counts[0] != counts[1] {
        return None;
    }
    let [MI::Jump(None, t, false), MI::Label(exit), MI::St(final_state, _, Addr::Off(state_ptr, offset)), MI::Jump(None, l, false), MI::Label(join), ..] =
        code[end_b + 1..]
    else {
        return None;
    };
    if final_state != state || l != join || t != exit {
        return None;
    }
    let (st, stride) = *streams.get(&state_ptr)?;
    if offset < 0
        || offset >= stride
        || state_ptr == row_base?
        || state_ptr == rows.tags
        || code.len() != end_b + 6 + streams.len()
    {
        return None;
    }
    let mut outputs = vec![];
    for r in [target, coeff, state, scale] {
        outputs.push(plan.read(&env, r)?);
    }
    for (&(ptr, k), &(value, mask)) in &env.stores {
        if ptr != state_ptr || k == offset || k < 0 || k >= stride {
            return None;
        }
        outputs.extend([value, mask]);
    }
    let mut middle = vec![];
    let old = allocate(mf, &plan.code, acc, &outputs, fail, &mut middle)?;
    // Permute the whole straight-line allocation once. The dual compute
    // needs multiplier inputs R0..3/R4..7 and ALU inputs R8..11/R12..15.
    let mut perm: [Reg; 16] = std::array::from_fn(|i| R(i as u8));
    let regs: Vec<_> = [8, 13, 15, 4, 14, 12, 11]
        .into_iter()
        .map(R)
        .take(old.len())
        .collect();
    if regs.len() != old.len() || old.iter().collect::<BTreeSet<_>>().len() != old.len() {
        return None;
    }
    for (&r, &new) in old.iter().zip(&regs) {
        let R(i) = r else { return None };
        let j = perm.iter().position(|&v| v == new)?;
        perm.swap(i as usize, j);
    }
    if perm[11] != R(11) {
        out.push(MI::Mov(None, perm[11], R(11)))
    }
    for mut m in middle {
        m.map_regs(&mut |r, _| if let R(i) = r { perm[i as usize] } else { r });
        out.push(m)
    }
    let width = counts[0] as i32;
    out.extend([
        MI::Modify(left, left, -width),
        MI::Modify(right, right, -width),
        MI::Mov(None, first, left),
        MI::Mov(None, second, right),
    ]);
    let [a, b, x, y, u, v, d, e, g] = [0, 1, 2, 3, 6, 7, 9, 10, 5].map(R);
    let [target, coeff, state, scale, ..] = regs[..] else {
        return None;
    };
    let op = |o, d, x, y| MI::Comp(None, Comp::Op2(o, d, x, y));
    let mul = |d, x, y| op(Op2::FMul, d, x, y);
    let sub = op(Op2::FSub, d, target, state);
    let update = mul(e, coeff, d);
    let add = op(Op2::FAdd, state, state, e);
    let end = mf.new_label();
    // Prime one state update. Each eight-word kernel consumes two samples
    // from each row and refills the next pair. Drain without overreading.
    out.extend([
        load(a, left),
        load(b, right),
        MI::Swap(b, a),
        sub.clone(),
        update.clone(),
        add.clone(),
        MI::Multi(vec![sub.clone(), MI::Mov(None, g, state)]),
        update.clone(),
        MI::Do(Reg::LoopImm(width as u16 / 2 - 1), end),
        MI::Multi(vec![mul(x, a, g), add.clone(), load(a, left)]),
        MI::Multi(vec![mul(y, b, state), load(b, right)]),
        MI::Multi(vec![mul(u, x, scale), MI::Swap(b, a)]),
        MI::Multi(vec![mul(v, y, scale), sub.clone()]),
        MI::Multi(vec![update.clone(), MI::Swap(v, u)]),
        MI::Multi(vec![add.clone(), store(u, first)]),
        MI::Multi(vec![sub, MI::Mov(None, g, state)]),
        MI::Multi(vec![update, store(v, second)]),
        MI::LoopEnd(end),
        MI::Multi(vec![mul(x, a, g), add]),
        mul(u, x, scale),
        mul(y, b, state),
        mul(v, y, scale),
        MI::Swap(v, u),
        store(u, first),
        store(v, second),
        MI::SimdOff(0),
    ]);
    out.extend([
        MI::FromS(g, state),
        MI::St(state, bus(st), Addr::Off(st, offset)),
        MI::St(g, bus(st), Addr::Off(st, offset + stride)),
    ]);
    for ((_, k), pair) in env.stores.keys().zip(regs[4..].chunks_exact(2)) {
        out.extend([MI::FromS(a, pair[0]), MI::FromS(b, pair[1])]);
        for (val, mask, off) in [(pair[0], pair[1], *k), (a, b, k + stride)] {
            let skip = mf.new_label();
            out.extend([
                MI::Comp(None, Comp::Op1(Op1::Pass, mask, mask)),
                MI::Jump(Some(Cc::Eq), skip, false),
                MI::St(val, bus(st), Addr::Off(st, off)),
                MI::Label(skip),
            ]);
        }
    }
    Some(())
}

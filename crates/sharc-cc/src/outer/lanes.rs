// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Straight-line lane code between an ordered reduction and a recurrence.
use super::paired::Pair;
use super::plan::{Plan, Values, Word};
use super::*;

/// An inner loop over the row: its first and last index and its even count.
struct Inner {
    start: usize,
    end: usize,
    count: u32,
}

/// `acc += *src * *src`, in order.
struct Squares {
    acc: Reg,
    src: Reg,
}

/// `state += coeff * (target - state)`, and the sample at `dst` times `state` and `scale`.
struct Recurrence {
    /// `target`, `coeff`, `state` and `scale`.
    kept: [Reg; 4],
    dst: Reg,
}

/// Where a row keeps the state of its recurrence: the cursor, its index register and stride,
/// and the offset.
struct Home {
    cursor: Reg,
    index: Reg,
    stride: i32,
    offset: i32,
}

/// The registers of the two inner loops over a pair of rows.
struct Kernel {
    /// `target`, `coeff`, `state` and `scale`.
    values: [Reg; 4],
    /// The reading and the writing index of each row.
    read: [Reg; 2],
    write: [Reg; 2],
    width: u32,
    end: u32,
}

// TRLC-LINKS: REQ-TC-054
fn load(r: Reg, i: Reg) -> MI {
    MI::Ld(r, true, Addr::Post(i, M(12)))
}

// TRLC-LINKS: REQ-TC-054
fn store(r: Reg, i: Reg) -> MI {
    MI::St(r, true, Addr::Post(i, M(12)))
}

// TRLC-LINKS: REQ-TC-054
/// The two inner loops of a row, each with four instructions of setup before its DO.
fn inner_loops(base: &MFunc, code: &[MI]) -> Option<[Inner; 2]> {
    let mut loops = code.iter().enumerate().filter_map(|(i, m)| match m {
        MI::Do(_, l) => Some((i, *l)),
        _ => None,
    });
    let mut next = || {
        let (start, label) = loops.next()?;
        let end = code.iter().position(|m| *m == MI::LoopEnd(label))?;
        let MI::Li(r, Imm::Num(count @ 8..=32766)) = code[start.checked_sub(4)? + 3] else {
            return None;
        };
        let counts = matches!(code[start], MI::Do(c, _) if c == r) && count % 2 == 0;
        (counts && !base.no_pipeline.contains(&label)).then_some(Inner { start, end, count })
    };
    let (a, b) = (next()?, next()?);
    let apart = b.start > a.end + 4 && a.count == b.count;
    (apart && loops.next().is_none()).then_some([a, b])
}

// TRLC-LINKS: REQ-TC-054
/// The instructions of a loop body without labels and line markers.
fn body(code: &[MI], l: &Inner) -> Option<Vec<MI>> {
    let real = |m: &&MI| !matches!(m, MI::Loc(..) | MI::Label(_));
    let body = code.get(l.start + 1..l.end)?;
    Some(body.iter().filter(real).cloned().collect())
}

// TRLC-LINKS: REQ-TC-054
fn squares(body: &[MI]) -> Option<Squares> {
    let [MI::Ld(x, _, Addr::Off(src, 0)), MI::Comp(None, Comp::Op2(Op2::FMul, sq, u, v)), MI::Comp(None, Comp::Op2(Op2::FAdd, acc, old, prod)), MI::Modify(d, s, 1)] =
        *body
    else {
        return None;
    };
    let linked = [u, v, prod, old, d, s] == [x, x, sq, acc, src, src];
    (linked && ![x, sq].contains(&acc)).then_some(Squares { acc, src })
}

// TRLC-LINKS: REQ-TC-054
fn recurrence(body: &[MI]) -> Option<Recurrence> {
    let [MI::Comp(None, Comp::Op2(Op2::FSub, delta, target, prev)), MI::Comp(None, Comp::Op2(Op2::FMul, step, coeff, diff)), MI::Comp(None, Comp::Op2(Op2::FAdd, state, prior, inc)), MI::Ld(y, _, Addr::Off(dst, 0)), MI::Comp(None, Comp::Op2(Op2::FMul, z, sample, gain)), MI::Comp(None, Comp::Op2(Op2::FMul, result, t, scale)), MI::St(val, _, Addr::Off(write, 0)), MI::Modify(p, q, 1)] =
        *body
    else {
        return None;
    };
    let linked = [diff, inc, prev, prior, gain] == [delta, step, state, state, state]
        && [sample, t, val] == [y, z, result]
        && [write, p, q] == [dst, dst, dst];
    let kept = [target, coeff, state, scale];
    let apart = ![delta, step, y, z, result].iter().any(|r| kept.contains(r));
    (linked && apart).then_some(Recurrence { kept, dst })
}

// TRLC-LINKS: REQ-TC-054
/// The cursor of the row that `cursor` starts at before the loop at `start`.
fn row_start(code: &[MI], start: usize, cursor: Reg) -> Option<Reg> {
    match code[start - 4..start - 1] {
        [MI::Mov(None, c, root), MI::Jump(None, j, false), MI::Label(l)]
            if c == cursor && j == l =>
        {
            Some(root)
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-054
/// Where the code after the recurrence, `tail`, stores `state`; the cursor steps follow it.
fn state_home(tail: &[MI], state: Reg, strides: &Strides) -> Option<Home> {
    let [MI::Jump(None, t, false), MI::Label(exit), MI::St(stored, _, Addr::Off(cursor, offset)), MI::Jump(None, l, false), MI::Label(join), ..] =
        *tail
    else {
        return None;
    };
    let (index, stride) = *strides.get(&cursor)?;
    let straight = (t, l) == (exit, join) && tail.len() == 5 + strides.len();
    (straight && stored == state && (0..stride).contains(&offset)).then_some(Home {
        cursor,
        index,
        stride,
        offset,
    })
}

impl Home {
    // TRLC-LINKS: REQ-TC-054
    /// Whether every store of the row goes beside the state.
    fn beside(&self, stores: &BTreeMap<Word, (Reg, Reg)>) -> bool {
        stores.keys().all(|&(cursor, k)| {
            cursor == self.cursor && k != self.offset && (0..self.stride).contains(&k)
        })
    }

    // TRLC-LINKS: REQ-TC-054
    /// Stores the state and, where its mask is set, each of `stores` from a register pair of
    /// value and mask.
    fn store(
        &self,
        mf: &mut MFunc,
        state: Reg,
        stores: impl Iterator<Item = (i32, [Reg; 2])>,
    ) -> Vec<MI> {
        let (st, stride) = (self.index, self.stride);
        let (a, b, g) = (R(0), R(1), R(5));
        let to = |r, off| MI::St(r, bus(st), Addr::Off(st, off));
        let mut out = vec![
            MI::FromS(g, state),
            to(state, self.offset),
            to(g, self.offset + stride),
        ];
        for (k, [value, mask]) in stores {
            out.extend([MI::FromS(a, value), MI::FromS(b, mask)]);
            for (val, mask, off) in [(value, mask, k), (a, b, k + stride)] {
                let skip = mf.new_label();
                out.extend([
                    MI::Comp(None, Comp::Op1(Op1::Pass, mask, mask)),
                    MI::Jump(Some(Cc::Eq), skip, false),
                    to(val, off),
                    MI::Label(skip),
                ]);
            }
        }
        out
    }
}

// TRLC-LINKS: REQ-TC-054
/// The ordered sums of squares of both rows from `row` on, in R11, which starts at `seed`.
fn paired_squares(
    mf: &mut MFunc,
    ([left, right], row): ([Reg; 2], Reg),
    (seed, width): (u32, u32),
) -> Option<Vec<MI>> {
    let refill = [load(R(0), left), load(R(1), right), MI::Swap(R(1), R(0))];
    let mut out = vec![
        MI::Mov(None, left, row),
        MI::Mov(None, right, row),
        MI::Modify(right, right, width as i32),
        MI::Li(R(11), Imm::Num(seed)),
    ];
    out.extend(refill.clone());
    let sums = crate::simd::SquareSums {
        samples: [R(0), R(1)],
        acc: R(11),
        scratch: [R(2), R(3)],
        refill,
    };
    out.extend(crate::simd::paired_ordered_squares(mf, sums, width as u16)?);
    Some(out)
}

// TRLC-LINKS: REQ-TC-054
/// The fixed registers of the first values of the kernel, in the order of `old`, and the
/// permutation of the data registers that puts them there. The dual compute needs multiplier
/// inputs R0..3/R4..7 and ALU inputs R8..11/R12..15.
fn kernel_registers(old: &[Reg]) -> Option<(Vec<Reg>, [Reg; 16])> {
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
    Some((regs, perm))
}

// TRLC-LINKS: REQ-TC-054
/// The whole straight-line allocation permuted once, with the sum in R11 at its start.
fn permuted(mut code: Vec<MI>, perm: &[Reg; 16]) -> Vec<MI> {
    for m in &mut code {
        m.map_regs(&mut |r, _| if let R(i) = r { perm[i as usize] } else { r });
    }
    if perm[11] != R(11) {
        code.insert(0, MI::Mov(None, perm[11], R(11)));
    }
    code
}

impl Kernel {
    // TRLC-LINKS: REQ-TC-054
    /// Back to the start of both rows, then the recurrence over them.
    /// Prime one state update. Each eight-word kernel consumes two samples
    /// from each row and refills the next pair. Drain without overreading.
    fn code(&self) -> Vec<MI> {
        let [target, coeff, state, scale] = self.values;
        let ([left, right], [first, second]) = (self.read, self.write);
        let back = -(self.width as i32);
        let [a, b, x, y, u, v, d, e, g] = [0, 1, 2, 3, 6, 7, 9, 10, 5].map(R);
        let mul = |d, x, y| MI::Comp(None, Comp::Op2(Op2::FMul, d, x, y));
        let sub = MI::Comp(None, Comp::Op2(Op2::FSub, d, target, state));
        let update = mul(e, coeff, d);
        let add = MI::Comp(None, Comp::Op2(Op2::FAdd, state, state, e));
        vec![
            MI::Modify(left, left, back),
            MI::Modify(right, right, back),
            MI::Mov(None, first, left),
            MI::Mov(None, second, right),
            load(a, left),
            load(b, right),
            MI::Swap(b, a),
            sub.clone(),
            update.clone(),
            add.clone(),
            MI::Multi(vec![sub.clone(), MI::Mov(None, g, state)]),
            update.clone(),
            MI::Do(Reg::LoopImm(self.width as u16 / 2 - 1), self.end),
            MI::Multi(vec![mul(x, a, g), add.clone(), load(a, left)]),
            MI::Multi(vec![mul(y, b, state), load(b, right)]),
            MI::Multi(vec![mul(u, x, scale), MI::Swap(b, a)]),
            MI::Multi(vec![mul(v, y, scale), sub.clone()]),
            MI::Multi(vec![update.clone(), MI::Swap(v, u)]),
            MI::Multi(vec![add.clone(), store(u, first)]),
            MI::Multi(vec![sub, MI::Mov(None, g, state)]),
            MI::Multi(vec![update, store(v, second)]),
            MI::LoopEnd(self.end),
            MI::Multi(vec![mul(x, a, g), add]),
            mul(u, x, scale),
            mul(y, b, state),
            mul(v, y, scale),
            MI::Swap(v, u),
            store(u, first),
            store(v, second),
            MI::SimdOff(0),
        ]
    }
}

/// The matched row: both loops, what they compute, the row's cursor and the state's home.
struct Shape {
    loops: [Inner; 2],
    squares: Squares,
    recurrence: Recurrence,
    row: Reg,
    home: Home,
}

// TRLC-LINKS: REQ-TC-054
fn shape(pair: &Pair) -> Option<Shape> {
    let code = &pair.rows.active;
    let strides = &pair.streams.regs;
    let loops = inner_loops(pair.base, code)?;
    let squares = squares(&body(code, &loops[0])?)?;
    let recurrence = recurrence(&body(code, &loops[1])?)?;
    let row = row_start(code, loops[0].start, squares.src)?;
    let same_row = row_start(code, loops[1].start, recurrence.dst)? == row;
    let whole_row = strides.get(&row)?.1 == loops[0].count as i32;
    let home = state_home(&code[loops[1].end + 1..], recurrence.kept[2], strides)?;
    let apart = ![row, pair.rows.tags].contains(&home.cursor);
    (same_row && whole_row && apart).then_some(Shape {
        loops,
        squares,
        recurrence,
        row,
        home,
    })
}

// TRLC-LINKS: REQ-TC-054
/// The paired code of the rows' work, which goes to `fail` where an operand is exceptional.
pub(super) fn emit(mf: &mut MFunc, pair: &Pair, fail: u32) -> Option<Vec<MI>> {
    let code = &pair.rows.active;
    let strides = &pair.streams.regs;
    let [left, right, first, second] = pair.scratch;
    let Shape {
        loops: [a, b],
        squares: Squares { acc, .. },
        recurrence,
        row,
        home,
    } = shape(pair)?;
    let mut plan = Plan::new(pair.base, strides);
    let mut env = Values::default();
    plan.block(&code[..a.start - 4], &mut env, 0)?;
    let seed = *env.regs.get(&acc)?;
    let (&seed, _) = plan.literals.iter().find(|(_, v)| **v == seed)?;
    env.regs.insert(acc, acc);
    let (row, _) = *strides.get(&row)?;
    let mut out = paired_squares(mf, ([left, right], row), (seed, a.count))?;
    plan.block(&code[a.end + 1..b.start - 4], &mut env, 0)?;
    if !home.beside(&env.stores) {
        return None;
    }
    let mut outputs = vec![];
    for r in recurrence.kept {
        outputs.push(plan.read(&env, r)?);
    }
    outputs.extend(env.stores.values().flat_map(|&(value, mask)| [value, mask]));
    let (middle, old) = plan.allocate(mf, (acc, &outputs), fail)?;
    let (regs, perm) = kernel_registers(&old)?;
    out.extend(permuted(middle, &perm));
    let (values, stored) = regs.split_first_chunk()?;
    let kernel = Kernel {
        values: *values,
        read: [left, right],
        write: [first, second],
        width: a.count,
        end: mf.new_label(),
    };
    out.extend(kernel.code());
    let pairs = stored.chunks_exact(2).map(|p| [p[0], p[1]]);
    let stores = env.stores.keys().map(|(_, k)| *k).zip(pairs);
    out.extend(home.store(mf, kernel.values[2], stores));
    Some(out)
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Counted loops of random programs that count in every direction: any comparison, `i32` and
//! `u32`, steps up and down, first value and bound at the ends of the value range, some with a
//! second way out. An `i32` counter never overflows in a round that is run, because C gives
//! that no meaning and the optimiser relies on it.

use super::Gen;
use sir::*;

/// The upper bits of a bound whose three low bits are any: around 0, below 0 (or the largest
/// `u32`), at the largest and at the smallest `i32`.
const ENDS: [u32; 4] = [0, 0xffff_fff8, 0x7fff_fff8, 0x8000_0000];
/// Most rounds of a loop.
const ROUNDS: u64 = 5;

/// The counter of one loop.
struct Counter {
    ty: Type,
    cond: Cond,
    step: i64,
    first: Value,
    bound: Value,
    /// The round (from 0) in which the loop leaves by its second way out.
    leaves: Option<i64>,
}

impl Gen<'_> {
    /// One of the ends that `i32` counters may start from (`start`) or count to without
    /// overflow when stepped by `step`; every one for `u32`.
    // TRLC-LINKS: REQ-TC-052
    fn end(&mut self, (ty, step): (Type, i64), start: bool) -> i64 {
        // Counting on from this end, or back from it to the first value, would overflow.
        let beyond = if (step > 0) == start {
            ENDS[2]
        } else {
            ENDS[3]
        };
        let usable = ENDS.iter().filter(|e| ty == Type::U32 || **e != beyond);
        let usable: Vec<u32> = usable.copied().collect();
        self.rng.pick(&usable) as i64
    }

    /// `end` with its low bits from the program's values, or as a constant.
    // TRLC-LINKS: REQ-TC-052
    fn near(&mut self, ty: Type, end: i64) -> Value {
        if self.rng.below(4) == 0 {
            return self.b.iconst(ty, end | self.rng.below(8) as i64);
        }
        let x = self.of(ty);
        let low = self.b.iconst(ty, 7);
        let any = self.b.bin(Opcode::And, x, low);
        let end = self.b.iconst(ty, end);
        self.b.bin(Opcode::Or, any, end)
    }

    /// A counter that meets its bound after a few rounds, or one with any values that leaves
    /// by a second way out.
    // TRLC-LINKS: REQ-TC-052
    fn counter(&mut self) -> Counter {
        let ty = self.rng.pick(&[Type::I32, Type::U32]);
        let step = self.rng.pick(&[1, 1, -1, -1, 2, 3, -3]);
        let cond = self.rng.pick(&Cond::ALL);
        let towards = match cond {
            Cond::Lt => step > 0,
            Cond::Gt => step < 0,
            Cond::Ne => true,
            _ => false,
        };
        if towards && self.rng.below(2) == 0 {
            let end = self.end((ty, step), false);
            let bound = self.near(ty, end);
            let far = step * self.rng.below(ROUNDS) as i64;
            let far = self.b.iconst(ty, far);
            let first = self.b.bin(Opcode::Sub, bound, far);
            let leaves = None;
            return Counter {
                ty,
                cond,
                step,
                first,
                bound,
                leaves,
            };
        }
        let end = self.end((ty, step), true);
        let first = self.near(ty, end);
        let end = self.rng.pick(&ENDS) as i64;
        let bound = self.near(ty, end);
        let leaves = Some(self.rng.below(ROUNDS) as i64);
        Counter {
            ty,
            cond,
            step,
            first,
            bound,
            leaves,
        }
    }

    /// A counted loop with an accumulator, as [`Gen::counted_loop`], on any [`Counter`].
    // TRLC-LINKS: REQ-TC-052
    pub(super) fn edge_loop(&mut self, depth: u32) {
        let c = self.counter();
        let [h, body, round, exit] = [(); 4].map(|_| self.b.block());
        let zero = self.b.iconst(Type::I32, 0);
        let init = self.of(Type::U32);
        self.b.br(h, &[c.first, init, zero]);
        self.b.switch_to(h);
        let i = self.b.block_param(h, c.ty);
        let acc = self.b.block_param(h, Type::U32);
        let k = self.b.block_param(h, Type::I32);
        let goes_on = self.b.cmp(c.cond, i, c.bound);
        self.b.cbr(goes_on, (body, &[]), (exit, &[]));
        self.b.switch_to(body);
        match c.leaves {
            Some(last) => {
                let last = self.b.iconst(Type::I32, last);
                let stays = self.b.cmp(Cond::Lt, k, last);
                self.b.cbr(stays, (round, &[]), (exit, &[]));
            }
            None => self.b.br(round, &[]),
        }
        self.b.switch_to(round);
        let saved = self.pool.clone();
        self.pool.push((c.ty, i));
        self.pool.push((Type::U32, acc));
        self.region(depth - 1);
        let v = self.fold_w(3, false);
        let step = self.b.iconst(c.ty, c.step);
        let next = self.b.bin(Opcode::Add, i, step);
        let one = self.b.iconst(Type::I32, 1);
        let k2 = self.b.bin(Opcode::Add, k, one);
        self.b.br(h, &[next, v, k2]);
        self.b.switch_to(exit);
        self.pool = saved;
        self.pool.push((Type::U32, acc));
        self.pool.push((c.ty, i));
    }
}

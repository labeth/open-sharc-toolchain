// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The random IR program generator of `tests/random.rs`, in its own module so other test
//! crates can include it (`#[path]`): sharc-cc-tv validates the passes on the same programs.
//! It depends only on `sir`.
#![allow(dead_code)]

mod edges;
pub mod f40;

use sir::arith::MulFmt;
use sir::build::{Builder, InstHead};
use sir::*;

pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    pub fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len() as u64) as usize]
    }
    pub fn word(&mut self) -> u32 {
        match self.below(6) {
            0 => self.pick(&[0, 1, u32::MAX, 0x8000_0000, 0x7FFF_FFFF, 2, 31, 32]),
            1 => self.below(100) as u32,
            2 => (self.next() as u32) >> self.below(32),
            3 => {
                let f: f32 = self.pick(&[0.5, -1.25, 3.0, 1e-3, 1e10, -7.5e-5, 0.0, -0.0, 2.0e38]);
                f.to_bits()
            }
            _ => self.next() as u32,
        }
    }
}

pub const TYS: [Type; 5] = [Type::I32, Type::U32, Type::F32, Type::Q31, Type::I64];
pub const MEM_WORDS: u32 = 16;
/// `-ffast-math` reductions per module; each stores its sum and the sum of the magnitudes of
/// its terms to `red` (two words), which is checked against the interpreter within the
/// reassociation bound instead of bit for bit ([`red_agree`]).
pub const RED_LOOPS: u32 = 8;
pub const RED_WORDS: u32 = 2 * RED_LOOPS;
/// Largest number of terms of a reduction (trip count + initial value).
pub const RED_TERMS: usize = 14;

struct Gen<'r> {
    rng: &'r mut Rng,
    b: Builder,
    pool: Vec<(Type, Value)>,
    callee: Option<String>,
    reds: u32,
    /// Constant pointers plus constant offsets (`ptradd (const ptr) (const)`), from their
    /// own random stream so the other programs stay as they were (open question 26: the
    /// generator only formed pointers from `addr`, so constant folding of `ptradd` was never
    /// exercised).
    cptr: Option<Rng>,
    /// Its counted loops count in every direction and at the ends of the value range (`edges`).
    edges: bool,
}

/// Flags with saturation and rounding as given.
// TRLC-LINKS: REQ-TC-052
fn flags(sat: bool, rnd: bool) -> Flags {
    Flags {
        sat,
        rnd,
        ..Flags::default()
    }
}

/// The reassociable (`-ffast-math`) flags.
// TRLC-LINKS: REQ-TC-052
fn fast_flags() -> Flags {
    Flags {
        fast: true,
        ..Flags::default()
    }
}

/// The data memory of the generated programs, or its PM twin.
// TRLC-LINKS: REQ-TC-052
fn mem_of(pm: bool) -> (Space, &'static str) {
    if pm {
        (Space::Pm, "pmem")
    } else {
        (Space::Dm, "mem")
    }
}

/// The binary f40 operation of choice `k` of [`Gen::f40_step`] (not 0, 1 or 5).
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn f40_bin_op(k: u64) -> Opcode {
    match k {
        2 => Opcode::Min,
        3 => Opcode::Max,
        4 => Opcode::Copysign,
        6 => Opcode::Mul,
        7 => Opcode::Sub,
        _ => Opcode::Add,
    }
}

impl Gen<'_> {
    // TRLC-LINKS: REQ-TC-052
    fn of(&mut self, t: Type) -> Value {
        let c: Vec<Value> = self.pool.iter().filter(|p| p.0 == t).map(|p| p.1).collect();
        if c.is_empty() || self.rng.below(8) == 0 {
            let w = self.rng.word();
            let v = match t {
                Type::I64 => {
                    let hi = self.rng.word() as u64;
                    self.b.iconst(t, (hi << 32 | w as u64) as i64)
                }
                _ => self.b.iconst(t, w as i64),
            };
            self.pool.push((t, v));
            return v;
        }
        // Prefer recent values (longer dependency chains).
        let k =
            (self.rng.below(c.len() as u64) as usize).min(self.rng.below(c.len() as u64) as usize);
        c[c.len() - 1 - k]
    }

    /// One random operation on two operands of a random type.
    // TRLC-LINKS: REQ-TC-052
    fn op(&mut self) {
        let t = self.rng.pick(&TYS);
        let x = self.of(t);
        let y = self.of(t);
        let v = match t {
            Type::I32 | Type::U32 => self.int_op(t, x, y),
            Type::F32 => self.f32_op(x, y),
            Type::Q31 => self.q31_op(t, x, y),
            _ => self.i64_op(x, y),
        };
        self.pool.push((t, v));
    }

    /// An i32 or u32 operation.
    // TRLC-LINKS: REQ-TC-052
    fn int_op(&mut self, t: Type, x: Value, y: Value) -> Value {
        use Opcode::*;
        let ops = [
            Add, Sub, Mul, And, Or, Xor, Min, Max, Shl, Shr, Div, Rem, Not, Clz, Rotl, Neg,
        ];
        match self.rng.pick(&ops) {
            o @ (Shl | Shr | Rotl) => {
                let amt = self.shift_amount();
                self.b.bin(o, x, amt)
            }
            Neg if t == Type::I32 => self.neg_abs(t, x),
            Neg | Not => self.b.un(Not, x),
            Clz => {
                let r = self
                    .b
                    .inst(InstHead::new(Clz, Some(Type::I32)), &[x])
                    .unwrap();
                self.b.bitcast(r, t)
            }
            o @ (Add | Sub) => {
                let sat = self.rng.below(3) == 0;
                self.b.bin_flags(o, flags(sat, false), [x, y])
            }
            o => self.b.bin(o, x, y),
        }
    }

    /// A shift amount: a constant below 32 or a value masked to 0..31.
    // TRLC-LINKS: REQ-TC-052
    fn shift_amount(&mut self) -> Value {
        if self.rng.below(2) == 0 {
            self.b.iconst(Type::I32, self.rng.below(32) as i64)
        } else {
            let a = self.of(Type::I32);
            let m = self.b.iconst(Type::I32, 31);
            self.b.bin(Opcode::And, a, m)
        }
    }

    /// An i32 negation or absolute value, saturating or not.
    // TRLC-LINKS: REQ-TC-052
    fn neg_abs(&mut self, t: Type, x: Value) -> Value {
        let o = self.rng.pick(&[Opcode::Neg, Opcode::Abs]);
        let sat = self.rng.below(2) == 0;
        self.b
            .inst(InstHead::new(o, Some(t)).flags(flags(sat, false)), &[x])
            .unwrap()
    }

    /// An f32 operation.
    // TRLC-LINKS: REQ-TC-052
    fn f32_op(&mut self, x: Value, y: Value) -> Value {
        let k = self.rng.below(12);
        match k {
            0..=3 => self.f32_arith(k, x, y),
            4..=7 => self.f32_sign_minmax(k, x, y),
            _ => self.f32_other(k, x, y),
        }
    }

    /// Choices 0-3 of [`Gen::f32_op`]: add, subtract, multiply, divide (half the divisions
    /// `div.fast`).
    // TRLC-LINKS: REQ-TC-052
    fn f32_arith(&mut self, k: u64, x: Value, y: Value) -> Value {
        use Opcode::*;
        match k {
            0 => self.b.bin(Add, x, y),
            1 => self.b.bin(Sub, x, y),
            2 => self.b.bin(Mul, x, y),
            _ if self.rng.below(2) == 0 => self.b.bin_flags(Div, fast_flags(), [x, y]),
            _ => self.b.bin(Div, x, y),
        }
    }

    /// Choices 4-7 of [`Gen::f32_op`]: absolute value, negation, minimum, maximum.
    // TRLC-LINKS: REQ-TC-052
    fn f32_sign_minmax(&mut self, k: u64, x: Value, y: Value) -> Value {
        use Opcode::*;
        match k {
            4 => self.b.un(Abs, x),
            5 => self.b.un(Neg, x),
            6 => self.b.bin(Min, x, y),
            _ => self.b.bin(Max, x, y),
        }
    }

    /// Choices 8-11 of [`Gen::f32_op`]: square root, conversion from an integer, copysign,
    /// clip.
    // TRLC-LINKS: REQ-TC-052
    fn f32_other(&mut self, k: u64, x: Value, y: Value) -> Value {
        use Opcode::*;
        match k {
            8 => {
                let a = self.b.un(Abs, x);
                self.b.un(Sqrt, a)
            }
            9 => {
                let st = self.rng.pick(&[Type::I32, Type::U32, Type::Q31, Type::I64]);
                let i = self.of(st);
                self.b.conv(i, Type::F32)
            }
            10 => self.b.bin(Copysign, x, y),
            _ => self.b.bin(Clip, x, y),
        }
    }

    /// A fractional (q31) operation.
    // TRLC-LINKS: REQ-TC-052
    fn q31_op(&mut self, t: Type, x: Value, y: Value) -> Value {
        use Opcode::*;
        match self.rng.below(7) {
            0 => {
                let (s, r) = (self.rng.below(2) == 0, self.rng.below(2) == 0);
                self.b.bin_flags(Mul, flags(s, r), [x, y])
            }
            1 => self.b.bin_flags(Add, flags(true, false), [x, y]),
            2 => self.b.bin_flags(Sub, flags(true, false), [x, y]),
            3 => {
                let f = self.of(Type::F32);
                self.b.conv(f, Type::Q31)
            }
            4 => self.q31_mac(x, y),
            5 => self
                .b
                .inst(InstHead::new(Neg, Some(t)).flags(flags(true, false)), &[x])
                .unwrap(),
            _ => self.b.bin(Max, x, y),
        }
    }

    /// A zeroed accumulator.
    // TRLC-LINKS: REQ-TC-052
    fn acc_zero(&mut self) -> Value {
        self.b
            .inst(InstHead::new(Opcode::AccZero, Some(Type::Acc)), &[])
            .unwrap()
    }

    /// The saturated q31 value of an accumulator.
    // TRLC-LINKS: REQ-TC-052
    fn acc_sat_get(&mut self, acc: Value) -> Value {
        let a = self
            .b
            .inst(
                InstHead::new(Opcode::AccSat, Some(Type::Acc)).imm(Imm::Mul(MulFmt::SSF)),
                &[acc],
            )
            .unwrap();
        self.b
            .inst(
                InstHead::new(Opcode::AccGet, Some(Type::Q31)).imm(Imm::Mul(MulFmt::SSF)),
                &[a],
            )
            .unwrap()
    }

    /// Two multiply-accumulates (the second adds or subtracts) on a fresh accumulator.
    // TRLC-LINKS: REQ-TC-052
    fn q31_mac(&mut self, x: Value, y: Value) -> Value {
        let a = self.acc_zero();
        let a = self.b.mac([a, x, y], MulFmt::SSF, false);
        let z = self.of(Type::Q31);
        let sub = self.rng.below(2) == 0;
        let a = self.b.mac([a, z, y], MulFmt::SSF, sub);
        self.acc_sat_get(a)
    }

    /// An i64 operation.
    // TRLC-LINKS: REQ-TC-052
    fn i64_op(&mut self, x: Value, y: Value) -> Value {
        use Opcode::*;
        let k = self.rng.below(8);
        match k {
            0..=3 => self.b.bin([Add, Sub, Mul, Xor][k as usize], x, y),
            4 => {
                let st = self.rng.pick(&[Type::I32, Type::U32]);
                let i = self.of(st);
                self.b.conv(i, Type::I64)
            }
            5 => self.b.bin(Div, x, y),
            6 => {
                let c = self.cond();
                self.b.select(c, x, y)
            }
            _ => {
                let a = self.b.iconst(Type::I32, self.rng.below(64) as i64);
                self.b.bin(Shr, x, a)
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn cond(&mut self) -> Value {
        let t = self
            .rng
            .pick(&[Type::I32, Type::U32, Type::F32, Type::I64, Type::Q31]);
        let x = self.of(t);
        let y = self.of(t);
        let c = self.rng.pick(&Cond::ALL);
        self.b.cmp(c, x, y)
    }

    // TRLC-LINKS: REQ-TC-052
    fn mem_index(&mut self) -> Value {
        let i = self.of(Type::I32);
        let m = self.b.iconst(Type::I32, (MEM_WORDS - 1) as i64);
        self.b.bin(Opcode::And, i, m)
    }

    /// From the `cptr` stream, half the time: a constant pointer plus a constant offset,
    /// stored to a word of `mem`.
    // TRLC-LINKS: REQ-TC-052
    fn const_ptr_store(&mut self) {
        let Some(r) = self.cptr.as_mut() else { return };
        if r.below(2) != 0 {
            return;
        }
        let base = (r.word() & 0x00FF_FFF0) as i64;
        let off = (r.word() % 64) as i64 - 16;
        let slot = (r.word() % MEM_WORDS) as i64;
        let p = self.b.iconst(Type::Ptr(Space::Dm), base);
        let k = self.b.iconst(Type::I32, off);
        let q = self.b.ptradd(p, k);
        let w = self.b.bitcast(q, Type::U32);
        let g = self.b.addr(Space::Dm, "mem", 0);
        let s = self.b.iconst(Type::I32, slot);
        let a = self.b.ptradd(g, s);
        self.b.store(a, w);
    }

    // TRLC-LINKS: REQ-TC-052
    fn memop(&mut self) {
        self.const_ptr_store();
        let g = self.b.addr(Space::Dm, "mem", 0);
        let i = self.mem_index();
        let p = self.b.ptradd(g, i);
        if self.rng.below(2) == 0 {
            let t = self.rng.pick(&[Type::I32, Type::F32, Type::U32]);
            let v = self.b.load(t, p);
            self.pool.push((t, v));
        } else {
            let t = self.rng.pick(&[Type::I32, Type::F32, Type::Q31]);
            let v = self.of(t);
            self.b.store(p, v);
        }
    }

    /// Mixes the most recent values into one u32.
    // TRLC-LINKS: REQ-TC-052
    fn fold(&mut self, n: usize) -> Value {
        self.fold_w(n, true)
    }

    /// `wide = false` folds only the low word of 64-bit values (no helper call, so loops
    /// that do not otherwise call helpers can become hardware loops).
    // TRLC-LINKS: REQ-TC-052
    fn fold_w(&mut self, n: usize, wide: bool) -> Value {
        let mut acc = self.b.iconst(Type::U32, 0x1234_5678);
        let vals: Vec<(Type, Value)> = self.pool.iter().rev().take(n).copied().collect();
        for (t, v) in vals {
            let w = match t {
                Type::U32 => v,
                Type::I64 if !wide => self.b.conv(v, Type::U32),
                Type::I64 => {
                    let lo = self.b.conv(v, Type::U32);
                    let sh = self.b.iconst(Type::I32, 32);
                    let hi = self.b.bin(Opcode::Shr, v, sh);
                    let hi = self.b.conv(hi, Type::U32);
                    self.b.bin(Opcode::Xor, lo, hi)
                }
                _ => self.b.bitcast(v, Type::U32),
            };
            let k = self.b.iconst(Type::I32, 5);
            let r = self.b.bin(Opcode::Rotl, acc, k);
            acc = self.b.bin(Opcode::Xor, r, w);
        }
        acc
    }

    /// 40-bit float arithmetic (`f40`: RND32 clear around each operation in the backend),
    /// from and back to `f32`/`i32`, sometimes through memory.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-070
    fn f40_chain(&mut self) {
        let mut vals = self.f40_operands();
        for _ in 0..2 + self.rng.below(4) {
            let v = self.f40_step(&vals);
            vals.push(v);
        }
        self.f40_result(*vals.last().unwrap());
    }

    /// The f40 operands of [`Gen::f40_chain`]: two converted f32 values, sometimes a 40-bit
    /// constant and a converted i32.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-070
    fn f40_operands(&mut self) -> Vec<Value> {
        let x = self.of(Type::F32);
        let y = self.of(Type::F32);
        let mut vals = vec![self.b.conv(x, Type::F40), self.b.conv(y, Type::F40)];
        if self.rng.below(3) == 0 {
            let w = self.rng.next() & 0xFF_FFFF_FFFF;
            vals.push(self.b.iconst(Type::F40, w as i64));
        }
        if self.rng.below(4) == 0 {
            let i = self.of(Type::I32);
            vals.push(self.b.conv(i, Type::F40));
        }
        vals
    }

    /// One f40 operation on two of `vals`.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-070
    fn f40_step(&mut self, vals: &[Value]) -> Value {
        let a = vals[self.rng.below(vals.len() as u64) as usize];
        let b = vals[self.rng.below(vals.len() as u64) as usize];
        let k = self.rng.below(9);
        match k {
            0 => self.b.un(Opcode::Neg, a),
            1 => self.b.un(Opcode::Abs, a),
            5 => {
                let c = self
                    .b
                    .cmp(self.rng.pick(&[Cond::Lt, Cond::Ge, Cond::Eq]), a, b);
                self.b.select(c, a, b)
            }
            _ => self.b.bin(f40_bin_op(k), a, b),
        }
    }

    /// The f40 result, sometimes through memory, back to an i32 or f32 in the pool.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-070
    fn f40_result(&mut self, mut r: Value) {
        if self.rng.below(3) == 0 {
            let k = self.rng.below(MEM_WORDS as u64 - 1) as i64;
            let p = self.b.addr(Space::Dm, "mem", k);
            self.b.store(p, r);
            r = self.b.load(Type::F40, p);
        }
        if self.rng.below(3) == 0 {
            let i = self.b.conv(r, Type::I32);
            self.pool.push((Type::I32, i));
        } else {
            let f = self.b.conv(r, Type::F32);
            self.pool.push((Type::F32, f));
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn straight(&mut self, n: u64) {
        for _ in 0..n {
            match self.rng.below(10) {
                0 => self.memop(),
                9 if self.rng.below(2) == 0 => self.f40_chain(),
                1 if self.callee.is_some() => self.call_leaf(),
                _ => self.op(),
            }
        }
    }

    /// A call of the leaf callee with an i32 and an f32 from the pool.
    // TRLC-LINKS: REQ-TC-052
    fn call_leaf(&mut self) {
        let a = self.of(Type::I32);
        let f = self.of(Type::F32);
        let c = self.callee.clone().unwrap();
        let r = self.b.call(&c, Some(Type::U32), &[a, f]).unwrap();
        self.pool.push((Type::U32, r));
    }

    /// Structured control flow; values flow out of regions through block parameters.
    // TRLC-LINKS: REQ-TC-052
    fn region(&mut self, depth: u32) {
        let n = 2 + self.rng.below(5);
        self.straight(n);
        if depth == 0 {
            return;
        }
        match self.rng.below(6) {
            4 | 5 => self.tail_branch_loop(depth - 1),
            2 if self.rng.below(3) == 0 => self.fast_reduction(),
            2 => self.array_loop(),
            0 => self.diamond(depth),
            1 => self.counted_loop(depth),
            _ => {}
        }
        let n = 1 + self.rng.below(3);
        self.straight(n);
    }

    /// An if/else diamond merging one u32.
    // TRLC-LINKS: REQ-TC-052
    fn diamond(&mut self, depth: u32) {
        let c = self.cond();
        let (t, e, j) = (self.b.block(), self.b.block(), self.b.block());
        let jp = self.b.block_param(j, Type::U32);
        self.b.cbr(c, (t, &[]), (e, &[]));
        let saved = self.pool.clone();
        for blk in [t, e] {
            self.b.switch_to(blk);
            self.pool = saved.clone();
            self.region(depth - 1);
            let v = self.fold(4);
            self.b.br(j, &[v]);
        }
        self.b.switch_to(j);
        self.pool = saved;
        self.pool.push((Type::U32, jp));
    }

    /// A counted loop carrying an accumulator.
    // TRLC-LINKS: REQ-TC-052
    fn counted_loop(&mut self, depth: u32) {
        if self.edges {
            return self.edge_loop(depth);
        }
        let trips = self.rng.below(6) as i64;
        let (h, body, exit) = (self.b.block(), self.b.block(), self.b.block());
        let zero = self.b.iconst(Type::I32, 0);
        let init = self.of(Type::U32);
        self.b.br(h, &[zero, init]);
        self.b.switch_to(h);
        let i = self.b.block_param(h, Type::I32);
        let acc = self.b.block_param(h, Type::U32);
        let n = self.b.iconst(Type::I32, trips);
        let c = self.b.cmp(Cond::Lt, i, n);
        self.b.cbr(c, (body, &[]), (exit, &[]));
        self.b.switch_to(body);
        let saved = self.pool.clone();
        self.pool.push((Type::I32, i));
        self.pool.push((Type::U32, acc));
        self.region(depth - 1);
        let v = self.fold_w(3, false);
        let one = self.b.iconst(Type::I32, 1);
        let i2 = self.b.bin(Opcode::Add, i, one);
        self.b.br(h, &[i2, v]);
        self.b.switch_to(exit);
        self.pool = saved;
        self.pool.push((Type::U32, acc));
    }
}

/// The blocks and values of a [`Gen::tail_branch_loop`] body.
struct TailLoop {
    /// 0: else arm of one operation, 1: `continue`, 2: `break`.
    kind: u64,
    latch: Block,
    exit: Block,
    acc: Value,
}

/// The header values of a [`Gen::fast_reduction`] loop: counter, sum, magnitude sum and
/// the pointers.
struct RedHead {
    i: Value,
    acc: Value,
    ab: Value,
    ps: Vec<Value>,
}

/// The loop-carried values of a [`Gen::array_loop`] body.
struct ArrLoop {
    /// 0: f32 multiply-add, 1: q31 MAC, 4: element-wise, other: integer mix.
    kind: u64,
    ety: Type,
    acc: Value,
    ps: Vec<Value>,
    steps: Vec<i64>,
}

impl Gen<'_> {
    /// A counted loop whose body ends in control flow, so the latch holds nothing but the
    /// counter step (empty after hardware-loop conversion and copy coalescing): an if/else
    /// diamond with arms of different sizes merging the accumulator straight into the latch
    /// (the CRC-table loop `c = (c & 1) ? (c >> 1) ^ K : c >> 1`), a `continue` (one arm
    /// branching directly to the latch), or a `break` to the exit block.
    // TRLC-LINKS: REQ-TC-052
    fn tail_branch_loop(&mut self, depth: u32) {
        let n = self.tail_trips();
        let kind = self.rng.below(3);
        let (h, body, latch, exit) = (
            self.b.block(),
            self.b.block(),
            self.b.block(),
            self.b.block(),
        );
        let zero = self.b.iconst(Type::I32, 0);
        let init = self.of(Type::U32);
        self.b.br(h, &[zero, init]);
        self.b.switch_to(h);
        let i = self.b.block_param(h, Type::I32);
        let acc = self.b.block_param(h, Type::U32);
        let c = self.b.cmp(Cond::Lt, i, n);
        self.b.cbr(c, (body, &[]), (exit, &[acc]));
        let xp = self.b.block_param(exit, Type::U32);
        self.b.switch_to(body);
        let saved = self.pool.clone();
        self.tail_body_start(depth, i, acc);
        let lp = self.b.block_param(latch, Type::U32);
        self.tail_arms(&TailLoop {
            kind,
            latch,
            exit,
            acc,
        });
        self.b.switch_to(latch);
        let one = self.b.iconst(Type::I32, 1);
        let i2 = self.b.bin(Opcode::Add, i, one);
        self.b.br(h, &[i2, lp]);
        self.b.switch_to(exit);
        self.pool = saved;
        self.pool.push((Type::U32, xp));
        // Observable: the loop's result goes to memory (the checks compare `mem`).
        let slot = self.rng.below(MEM_WORDS as u64) as i64;
        let a = self.b.addr(Space::Dm, "mem", slot);
        self.b.store(a, xp);
    }

    /// A variable trip count (x & 7), so the loop is not unrolled and becomes a DO loop;
    /// usually at least 4 trips, so a wrong exit in an early iteration shows.
    // TRLC-LINKS: REQ-TC-052
    fn tail_trips(&mut self) -> Value {
        let x = self.of(Type::I32);
        let k7 = self.b.iconst(Type::I32, 7);
        let n0 = self.b.bin(Opcode::And, x, k7);
        if self.rng.below(4) == 0 {
            n0
        } else {
            let k4 = self.b.iconst(Type::I32, 4);
            self.b.bin(Opcode::Or, n0, k4)
        }
    }

    /// The start of the body: the pool holds the accumulator (rarely the counter: usually
    /// it is not used in the body, then the latch's increment is dead in a hardware loop
    /// and the latch becomes empty, as in the CRC loop), sometimes a few operations follow.
    // TRLC-LINKS: REQ-TC-052
    fn tail_body_start(&mut self, depth: u32, i: Value, acc: Value) {
        if self.rng.below(4) == 0 {
            self.pool.push((Type::I32, i));
        }
        self.pool.push((Type::U32, acc));
        if depth > 0 && self.rng.below(2) == 0 {
            let k = 1 + self.rng.below(3);
            self.straight(k);
        }
    }

    /// A 32-bit integer condition (64-bit compares are helper calls, which keep the loop
    /// from becoming a hardware loop); half the time on the accumulator's low bit, as in
    /// the CRC loop.
    // TRLC-LINKS: REQ-TC-052
    fn tail_cond(&mut self, acc: Value) -> Value {
        if self.rng.below(2) == 0 {
            let one = self.b.iconst(Type::U32, 1);
            let b = self.b.bin(Opcode::And, acc, one);
            let z = self.b.iconst(Type::U32, 0);
            self.b.cmp(Cond::Ne, b, z)
        } else {
            let t = self.rng.pick(&[Type::I32, Type::U32]);
            let (x, y) = (self.of(t), self.of(t));
            let c = self.rng.pick(&Cond::ALL);
            self.b.cmp(c, x, y)
        }
    }

    /// The branch that ends the body. Then arm: a few operations; else arm: one, or a
    /// continue / break.
    // TRLC-LINKS: REQ-TC-052
    fn tail_arms(&mut self, l: &TailLoop) {
        let cond = self.tail_cond(l.acc);
        let (t, e) = (self.b.block(), self.b.block());
        self.b.cbr(cond, (t, &[]), (e, &[]));
        let inner = self.pool.clone();
        self.b.switch_to(t);
        self.pool = inner.clone();
        let k = 2 + self.rng.below(4);
        self.straight(k);
        let v = self.fold(3);
        self.b.br(l.latch, &[v]);
        self.b.switch_to(e);
        self.pool = inner;
        match l.kind {
            0 => {
                let v = self.fold(1);
                self.b.br(l.latch, &[v]);
            }
            1 => self.b.br(l.latch, &[l.acc]), // continue
            _ => {
                let v = self.fold(1);
                self.b.br(l.exit, &[v]); // break
            }
        }
    }

    /// Room for another reduction: the leaf function (no callee) fills the first half of
    /// the `red` slots, the entry function (which starts at the second half) the rest.
    // TRLC-LINKS: REQ-TC-052
    fn red_room(&self) -> bool {
        let limit = RED_LOOPS / 2
            + if self.callee.is_some() {
                RED_LOOPS / 2
            } else {
                0
            };
        self.reds < limit
    }

    /// A float reduction with reassociable additions (`add.fast`/`sub.fast`, as cfront emits
    /// under `-ffast-math`; the SIMD vectoriser splits it into PEx/PEy partial sums), next
    /// to the sum of the magnitudes of its terms; both go to `red` only.
    // TRLC-LINKS: REQ-TC-052
    fn fast_reduction(&mut self) {
        if !self.red_room() {
            return self.array_loop();
        }
        let slot = self.reds;
        self.reds += 1;
        let n = self.red_trips();
        let nptr = 2 + self.rng.below(2);
        let ptrs: Vec<(Value, i64)> = (0..nptr).map(|k| self.red_ptr(k)).collect();
        let init = self.of(Type::F32);
        let ab0 = self.b.un(Opcode::Abs, init);
        let (h, body, exit) = (self.b.block(), self.b.block(), self.b.block());
        let zero = self.b.iconst(Type::I32, 0);
        let mut args = vec![zero, init, ab0];
        args.extend(ptrs.iter().map(|p| p.0));
        self.b.br(h, &args);
        self.b.switch_to(h);
        let hd = self.red_head(h, &ptrs);
        let c = self.b.cmp(Cond::Lt, hd.i, n);
        self.b.cbr(c, (body, &[]), (exit, &[]));
        self.b.switch_to(body);
        let (acc2, ab2) = self.red_terms(&hd);
        let one = self.b.iconst(Type::I32, 1);
        let i2 = self.b.bin(Opcode::Add, hd.i, one);
        let mut bargs = vec![i2, acc2, ab2];
        for (k, (_, step)) in ptrs.iter().enumerate() {
            let st = self.b.iconst(Type::I32, *step);
            bargs.push(self.b.ptradd(hd.ps[k], st));
        }
        self.b.br(h, &bargs);
        self.b.switch_to(exit);
        let r0 = self.b.addr(Space::Dm, "red", 2 * slot as i64);
        self.b.store(r0, hd.acc);
        let r1 = self.b.addr(Space::Dm, "red", 2 * slot as i64 + 1);
        self.b.store(r1, hd.ab);
    }

    /// The trip count of a reduction: x & 7 or a constant below 13.
    // TRLC-LINKS: REQ-TC-052
    fn red_trips(&mut self) -> Value {
        if self.rng.below(2) == 0 {
            let x = self.of(Type::I32);
            let k = self.b.iconst(Type::I32, 7);
            self.b.bin(Opcode::And, x, k)
        } else {
            self.b.iconst(Type::I32, self.rng.below(13) as i64)
        }
    }

    /// Pointer `k` of a reduction (the second sometimes in PM) and its step.
    // TRLC-LINKS: REQ-TC-052
    fn red_ptr(&mut self, k: u64) -> (Value, i64) {
        let max_trips = RED_TERMS as i64 - 2;
        let pm = k == 1 && self.rng.below(3) == 0;
        let (sp, g) = mem_of(pm);
        let step: i64 = if self.rng.below(6) == 0 { -1 } else { 1 };
        let room = MEM_WORDS as i64 - max_trips - 1;
        let start = if step > 0 {
            self.rng.below(room as u64 + 1) as i64
        } else {
            max_trips - 1 + self.rng.below(room as u64 + 1) as i64
        };
        (self.b.addr(sp, g, start), step)
    }

    /// The header block parameters of a reduction loop.
    // TRLC-LINKS: REQ-TC-052
    fn red_head(&mut self, h: Block, ptrs: &[(Value, i64)]) -> RedHead {
        let i = self.b.block_param(h, Type::I32);
        let acc = self.b.block_param(h, Type::F32);
        let ab = self.b.block_param(h, Type::F32);
        let ps: Vec<Value> = ptrs
            .iter()
            .map(|(p, _)| {
                let t = self.b.ty(*p);
                self.b.block_param(h, t)
            })
            .collect();
        RedHead { i, acc, ab, ps }
    }

    /// The body of a reduction: the next term into the sum and its magnitude into the
    /// magnitude sum (a third pointer stores a maximum). Returns both new sums.
    // TRLC-LINKS: REQ-TC-052
    fn red_terms(&mut self, hd: &RedHead) -> (Value, Value) {
        let fast = fast_flags();
        let x = self.b.load(Type::F32, hd.ps[0]);
        let y = self.b.load(Type::F32, hd.ps[1]);
        let t = match self.rng.below(3) {
            0 => self.b.bin(Opcode::Mul, x, y),
            1 => x,
            _ => self.b.bin(Opcode::Sub, x, y),
        };
        let acc2 = match self.rng.below(3) {
            0 => self.b.bin_flags(Opcode::Sub, fast, [hd.acc, t]),
            1 => self.b.bin_flags(Opcode::Add, fast, [t, hd.acc]),
            _ => self.b.bin_flags(Opcode::Add, fast, [hd.acc, t]),
        };
        let at = self.b.un(Opcode::Abs, t);
        let ab2 = self.b.bin_flags(Opcode::Add, fast, [hd.ab, at]);
        if hd.ps.len() > 2 {
            let w = self.b.bin(Opcode::Max, x, y);
            self.b.store(hd.ps[2], w);
        }
        (acc2, ab2)
    }

    /// A counted loop over arrays through stepped pointers (one possibly in PM), carrying
    /// accumulators: float multiply-add, fractional MAC on an `acc`, integer mixes, and
    /// optionally a store into `mem` that may alias the loads. These are the loops that the
    /// modulo scheduler pipelines and the multifunction packer bundles.
    // TRLC-LINKS: REQ-TC-052
    fn array_loop(&mut self) {
        let (n, max_trips) = self.arr_trips();
        // Kind 4: element-wise (no loop-carried value; the SIMD vectoriser's loops).
        let kind = self.rng.below(5);
        let nptr = if kind == 4 { 3 } else { 2 + self.rng.below(2) };
        // Pointers: (space, start address, step).
        let ptrs: Vec<(Space, Value, i64)> =
            (0..nptr).map(|k| self.arr_ptr(k, max_trips)).collect();
        let ety = self.arr_ety(kind);
        let init = match kind {
            1 => self.acc_zero(),
            _ => self.of(ety),
        };
        let (h, body, exit) = (self.b.block(), self.b.block(), self.b.block());
        let zero = self.b.iconst(Type::I32, 0);
        let mut args = vec![zero, init];
        args.extend(ptrs.iter().map(|p| p.1));
        self.b.br(h, &args);
        self.b.switch_to(h);
        let i = self.b.block_param(h, Type::I32);
        let acc_t = if kind == 1 { Type::Acc } else { ety };
        let acc = self.b.block_param(h, acc_t);
        let ps: Vec<Value> = ptrs
            .iter()
            .map(|(sp, _, _)| self.b.block_param(h, Type::Ptr(*sp)))
            .collect();
        let c = self.b.cmp(Cond::Lt, i, n);
        self.b.cbr(c, (body, &[]), (exit, &[]));
        self.b.switch_to(body);
        let saved = self.pool.clone();
        let steps = ptrs.iter().map(|p| p.2).collect();
        let l = ArrLoop {
            kind,
            ety,
            acc,
            ps,
            steps,
        };
        let (acc2, p_next1) = self.arr_body(&l);
        let next = self.arr_steps(&l, p_next1);
        let one = self.b.iconst(Type::I32, 1);
        let i2 = self.b.bin(Opcode::Add, i, one);
        let mut bargs = vec![i2, acc2];
        bargs.extend(next);
        self.b.br(h, &bargs);
        self.b.switch_to(exit);
        self.pool = saved;
        self.arr_result(&l);
    }

    /// The trip count of an array loop and its largest value: x & 7 or a constant below 13.
    // TRLC-LINKS: REQ-TC-052
    fn arr_trips(&mut self) -> (Value, u32) {
        if self.rng.below(2) == 0 {
            let x = self.of(Type::I32);
            let k = self.b.iconst(Type::I32, 7);
            (self.b.bin(Opcode::And, x, k), 7)
        } else {
            let t = self.rng.below(13) as i64;
            (self.b.iconst(Type::I32, t), t.max(1) as u32)
        }
    }

    /// Pointer `k` of an array loop: its space (the second usually in PM), start address and
    /// step.
    // TRLC-LINKS: REQ-TC-052
    fn arr_ptr(&mut self, k: u64, max_trips: u32) -> (Space, Value, i64) {
        let pm = k == 1 && self.rng.below(3) != 0;
        let (sp, g) = mem_of(pm);
        let step = self.arr_step(max_trips);
        // One word of slack: accesses may also use p + 1.
        let span = (max_trips as i64 - 1) * step.abs();
        let room = MEM_WORDS as i64 - span - 2;
        let start = if step >= 0 {
            self.rng.below(room as u64 + 1) as i64
        } else {
            span + self.rng.below(room as u64 + 1) as i64
        };
        let p = self.b.addr(sp, g, start);
        (sp, p, step)
    }

    /// Steps 0 (a struct-like base) and 2 exercise the scheduler's whole-range alias
    /// checks, +1/-1 its distance checks.
    // TRLC-LINKS: REQ-TC-052
    fn arr_step(&mut self, max_trips: u32) -> i64 {
        match self.rng.below(8) {
            0 | 1 => -1,
            2 => 0,
            3 if max_trips <= 7 => 2,
            _ => 1,
        }
    }

    /// The element type of an array loop of `kind`.
    // TRLC-LINKS: REQ-TC-052
    fn arr_ety(&mut self, kind: u64) -> Type {
        match kind {
            0 => Type::F32,
            1 => Type::Q31,
            _ => self.rng.pick(&[Type::I32, Type::U32]),
        }
    }

    /// The body of an array loop: the loads, the new accumulator and the store through the
    /// third pointer. Returns the accumulator and the `p + 1` address if one was read.
    // TRLC-LINKS: REQ-TC-052
    fn arr_body(&mut self, l: &ArrLoop) -> (Value, Option<Value>) {
        let x = self.b.load(l.ety, l.ps[0]);
        let y = self.b.load(l.ety, l.ps[1]);
        let (y, p_next1) = self.arr_next_word(l, y);
        let acc2 = self.arr_acc(l, x, y);
        if l.ps.len() > 2 {
            // Store through the third pointer (DM; may alias the loads).
            let w = self.arr_store_val(l, x, y);
            self.b.store(l.ps[2], w);
        }
        (acc2, p_next1)
    }

    /// Sometimes also the next word through the same pointer (offset addressing next to
    /// a pointer step: the scheduler moves the step across such accesses), combined with
    /// `y`.
    // TRLC-LINKS: REQ-TC-052
    fn arr_next_word(&mut self, l: &ArrLoop, y: Value) -> (Value, Option<Value>) {
        if self.rng.below(3) != 0 {
            return (y, None);
        }
        let one = self.b.iconst(Type::I32, 1);
        let p1 = self.b.ptradd(l.ps[1], one);
        let z = self.b.load(l.ety, p1);
        let v = match l.kind {
            0 => self.b.bin(Opcode::Add, y, z),
            1 => self.b.bin_flags(Opcode::Add, flags(true, false), [y, z]),
            _ => self.b.bin(Opcode::Xor, y, z),
        };
        (v, Some(p1))
    }

    /// The accumulator after one element.
    // TRLC-LINKS: REQ-TC-052
    fn arr_acc(&mut self, l: &ArrLoop, x: Value, y: Value) -> Value {
        match l.kind {
            0 => {
                let m = self.b.bin(Opcode::Mul, x, y);
                let o = self.rng.pick(&[Opcode::Add, Opcode::Sub, Opcode::Max]);
                if self.rng.below(2) == 0 {
                    self.b.bin(o, l.acc, m)
                } else {
                    self.b.bin(o, m, l.acc)
                }
            }
            1 => {
                let sub = self.rng.below(4) == 0;
                self.b.mac([l.acc, x, y], MulFmt::SSF, sub)
            }
            4 => l.acc,
            _ => {
                let o = self
                    .rng
                    .pick(&[Opcode::Add, Opcode::Xor, Opcode::Sub, Opcode::Mul]);
                let m = self.b.bin(o, x, y);
                self.b.bin(Opcode::Add, l.acc, m)
            }
        }
    }

    /// The value stored through the third pointer.
    // TRLC-LINKS: REQ-TC-052
    fn arr_store_val(&mut self, l: &ArrLoop, x: Value, y: Value) -> Value {
        match l.kind {
            1 => x,
            4 => {
                let o = self
                    .rng
                    .pick(&[Opcode::Add, Opcode::Mul, Opcode::Sub, Opcode::Max]);
                let m = self.b.bin(o, x, y);
                let k = self.of(l.ety);
                self.b.bin(Opcode::Add, m, k)
            }
            _ => self.b.bin(Opcode::Max, x, y),
        }
    }

    /// The stepped pointers for the next iteration.
    // TRLC-LINKS: REQ-TC-052
    fn arr_steps(&mut self, l: &ArrLoop, p_next1: Option<Value>) -> Vec<Value> {
        let mut next = Vec::new();
        for (k, step) in l.steps.iter().enumerate() {
            if let Some(p1) = self.reuse_next(k, *step, p_next1) {
                next.push(p1);
                continue;
            }
            let st = self.b.iconst(Type::I32, *step);
            next.push(self.b.ptradd(l.ps[k], st));
        }
        next
    }

    /// The accessed `p + 1` itself as the stepped second pointer (one SSA value for both, as
    /// the e-graph optimiser leaves it: the backend stepped the register in place and still
    /// addressed `p + 1` from it, random seed 81 with -fegraph). From the cptr stream, so
    /// the other programs stay as they were.
    // TRLC-LINKS: REQ-TC-052
    fn reuse_next(&mut self, k: usize, step: i64, p_next1: Option<Value>) -> Option<Value> {
        if k != 1 || step != 1 {
            return None;
        }
        let p1 = p_next1?;
        let r = self.cptr.as_mut()?;
        (r.below(2) == 0).then_some(p1)
    }

    /// The loop's result into the pool (a q31 accumulator saturated to q31).
    // TRLC-LINKS: REQ-TC-052
    fn arr_result(&mut self, l: &ArrLoop) {
        if l.kind == 1 {
            let out = self.acc_sat_get(l.acc);
            self.pool.push((Type::Q31, out));
        } else {
            self.pool.push((l.ety, l.acc));
        }
    }
}

/// Optimisation mode of the generated modules (`SHARC_CC_MODE`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// Default: every third module `-Os`, the others `-O2`.
    Mixed,
    O2,
    Os,
    /// `-O2` with every f32 division `div.fast` (the `-ffast-math` division; bit-exact
    /// between the interpreter and the compiled code, unlike reassociation).
    Fast,
}

// TRLC-LINKS: REQ-TC-052
pub fn mode() -> Mode {
    match std::env::var("SHARC_CC_MODE").as_deref() {
        Ok("O2") => Mode::O2,
        Ok("Os") => Mode::Os,
        Ok("fast") => Mode::Fast,
        _ => Mode::Mixed,
    }
}

// TRLC-LINKS: REQ-TC-052
pub fn fast_divisions(f: &mut Function) {
    for i in f.blocks.iter_mut().flat_map(|b| b.insts.iter_mut()) {
        if i.op == Opcode::Div && i.ty == Some(Type::F32) {
            i.flags.fast = true;
        }
    }
}

/// An exported global of `init.len()` words.
// TRLC-LINKS: REQ-TC-052
fn global(name: &str, space: Space, init: Vec<InitWord>) -> Global {
    Global {
        name: name.into(),
        space,
        words: init.len() as u32,
        align: 1,
        wide: false,
        init: Some(init),
        readonly: false,
        export: true,
        section: None,
        facts: Default::default(),
    }
}

/// Every third module optimised for size (`-Os`: no unrolling, versioning, SIMD copies or
/// growing pipelines), so both modes stay under the differential tests; `SHARC_CC_MODE`
/// (`O2`, `Os`, `fast`) fixes the mode (scripts/soak.sh).
// TRLC-LINKS: REQ-TC-052
fn opt_size(md: Mode, seed: u64) -> bool {
    match md {
        Mode::Mixed => seed.is_multiple_of(3),
        Mode::O2 | Mode::Fast => false,
        Mode::Os => true,
    }
}

/// Function `k` of a generated module (0: the leaf callee, 1: the entry function).
struct FuncSpec<'a> {
    k: usize,
    name: &'a str,
    seed: u64,
    md: Mode,
}

/// A generated function with the signature `(i32, f32) -> u32`.
// TRLC-LINKS: REQ-TC-052
fn gen_func(rng: &mut Rng, sig: &Sig, spec: &FuncSpec) -> Function {
    let (k, seed) = (spec.k, spec.seed);
    let mut g = Gen {
        rng,
        b: Builder::new(spec.name, sig.clone()),
        pool: Vec::new(),
        callee: if k == 1 { Some("leaf".into()) } else { None },
        reds: if k == 1 { RED_LOOPS / 2 } else { 0 },
        // One seed in four (not those of the named regressions, which keep their
        // programs).
        cptr: (seed % 4 == 1).then(|| Rng(seed.wrapping_mul(0xD6E8_FEB8_6659_FD93) | 1)),
        // One in four, none of the named regressions here either.
        edges: matches!(seed % 8, 3 | 6),
    };
    let (p0, p1) = (g.b.param(0), g.b.param(1));
    g.pool.push((Type::I32, p0));
    g.pool.push((Type::F32, p1));
    let depth = if k == 0 { 1 } else { 3 };
    g.region(depth);
    let r = g.fold(8);
    g.b.ret(Some(r));
    let mut f = g.b.finish();
    f.attrs.export = true;
    f.attrs.opt_size = opt_size(spec.md, seed);
    if spec.md == Mode::Fast {
        fast_divisions(&mut f);
    }
    f
}

// TRLC-LINKS: REQ-TC-052
pub fn gen_module_mode(seed: u64, md: Mode) -> Module {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut m = Module::default();
    let init: Vec<InitWord> = (0..MEM_WORDS).map(|_| InitWord::Word(rng.word())).collect();
    m.globals.push(global("mem", Space::Dm, init));
    let pinit: Vec<InitWord> = (0..MEM_WORDS).map(|_| InitWord::Word(rng.word())).collect();
    m.globals.push(global("pmem", Space::Pm, pinit));
    let red = vec![InitWord::Word(0); RED_WORDS as usize];
    m.globals.push(global("red", Space::Dm, red));
    let sig = Sig {
        params: vec![Type::I32, Type::F32],
        ret: Some(Type::U32),
        variadic: false,
    };
    // A leaf callee and the entry function.
    for (k, name) in ["leaf", "entry"].into_iter().enumerate() {
        let spec = FuncSpec { k, name, seed, md };
        m.funcs.push(gen_func(&mut rng, &sig, &spec));
    }
    m
}

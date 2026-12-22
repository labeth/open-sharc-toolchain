// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Random programs that mix `f32` and `f40` arithmetic over control flow: values of both
//! types carried round loops and merged after branches, parts that use one type only next to
//! parts that mix them, breaks, early returns, calls and memory. The compiler places the
//! MODE1 RND32 switches of such a function as a whole (`sharc_cc::rndmode`), so an operation
//! in the wrong mode shows as different bits.

use super::{global, Rng, MEM_WORDS};
use sir::build::Builder;
use sir::*;

/// The types a part of the program computes in.
#[derive(Clone, Copy, PartialEq)]
enum Mix {
    Single,
    Wide,
    Both,
}

struct Gen<'r> {
    rng: &'r mut Rng,
    b: Builder,
    singles: Vec<Value>,
    wides: Vec<Value>,
    mix: Mix,
    calls: bool,
}

/// The values of both types at a point where control flow meets.
#[derive(Clone)]
struct Pools(Vec<Value>, Vec<Value>);

impl Gen<'_> {
    // TRLC-LINKS: REQ-TC-1541
    fn single(&mut self) -> Value {
        let n = self.singles.len() as u64;
        let k = self.rng.below(n).max(self.rng.below(n));
        self.singles[k as usize]
    }

    // TRLC-LINKS: REQ-TC-1541
    fn wide(&mut self) -> Value {
        let n = self.wides.len() as u64;
        let k = self.rng.below(n).max(self.rng.below(n));
        self.wides[k as usize]
    }

    // TRLC-LINKS: REQ-TC-1541
    fn pools(&self) -> Pools {
        Pools(self.singles.clone(), self.wides.clone())
    }

    // TRLC-LINKS: REQ-TC-1541
    fn restore(&mut self, p: &Pools) {
        self.singles.clone_from(&p.0);
        self.wides.clone_from(&p.1);
    }

    /// An operation of the part's types.
    // TRLC-LINKS: REQ-TC-1541
    fn op(&mut self) {
        let wide = match self.mix {
            Mix::Single => false,
            Mix::Wide => true,
            Mix::Both => self.rng.below(2) == 0,
        };
        let v = if wide {
            self.wide_op()
        } else {
            self.single_op()
        };
        if wide {
            self.wides.push(v);
        } else {
            self.singles.push(v);
        }
    }

    // TRLC-LINKS: REQ-TC-1541
    fn single_op(&mut self) -> Value {
        let (x, y) = (self.single(), self.single());
        match self.rng.below(12) {
            0 => {
                let w = self.wide();
                self.b.conv(w, Type::F32)
            }
            k @ 1..=4 => self.exact_single(k, x, y),
            5 => {
                let p = self.word(1);
                self.b.store(p, x);
                let p = self.word(1);
                self.b.load(Type::F32, p)
            }
            6 if self.calls => {
                let k = self.b.iconst(Type::I32, 3);
                let r = self.b.call("leaf", Some(Type::U32), &[k, x]).unwrap();
                self.b.bitcast(r, Type::F32)
            }
            7 => {
                let i = self.b.conv(x, Type::I32);
                self.b.conv(i, Type::F32)
            }
            k => self.b.bin(arith(k), x, y),
        }
    }

    /// An operation on floats that does not round.
    // TRLC-LINKS: REQ-TC-1541
    fn exact_single(&mut self, k: u64, x: Value, y: Value) -> Value {
        match k {
            1 => self.b.un(Opcode::Neg, x),
            2 => self.b.un(Opcode::Abs, x),
            3 => self.b.bin(Opcode::Max, x, y),
            _ => {
                let c = self.b.cmp(Cond::Lt, x, y);
                self.b.select(c, x, y)
            }
        }
    }

    // TRLC-LINKS: REQ-TC-1541
    fn wide_op(&mut self) -> Value {
        let (x, y) = (self.wide(), self.wide());
        match self.rng.below(12) {
            0 | 1 => {
                let s = self.single();
                self.b.conv(s, Type::F40)
            }
            2 => self.b.un(Opcode::Neg, x),
            3 => self.b.bin(Opcode::Min, x, y),
            4 => {
                let c = self.b.cmp(Cond::Ge, x, y);
                self.b.select(c, x, y)
            }
            5 => {
                let p = self.word(2);
                self.b.store(p, x);
                self.b.load(Type::F40, p)
            }
            6 => {
                let i = self.b.conv(x, Type::I32);
                self.b.conv(i, Type::F40)
            }
            k => self.b.bin(arith(k), x, y),
        }
    }

    /// The address of `words` words of `mem`.
    // TRLC-LINKS: REQ-TC-1541
    fn word(&mut self, words: u32) -> Value {
        let k = self.rng.below(u64::from(MEM_WORDS - words + 1));
        self.b.addr(Space::Dm, "mem", k as i64)
    }

    // TRLC-LINKS: REQ-TC-1541
    fn straight(&mut self, n: u64) {
        for _ in 0..n {
            self.op();
        }
    }

    /// Straight code in types of its own, then perhaps a branch or a loop, then more code.
    // TRLC-LINKS: REQ-TC-1541
    fn region(&mut self, depth: u32) {
        self.mix = self
            .rng
            .pick(&[Mix::Single, Mix::Wide, Mix::Wide, Mix::Both]);
        let n = self.rng.below(4);
        self.straight(n);
        if depth > 0 {
            match self.rng.below(5) {
                0 | 1 => self.diamond(depth),
                2 | 3 => self.counted(depth),
                _ => self.leave(),
            }
        }
        let n = 1 + self.rng.below(3);
        self.straight(n);
    }

    /// A condition on two values of either type.
    // TRLC-LINKS: REQ-TC-1541
    fn cond(&mut self) -> Value {
        let c = self.rng.pick(&[Cond::Lt, Cond::Ge, Cond::Eq]);
        let (x, y) = if self.rng.below(2) == 0 {
            (self.single(), self.single())
        } else {
            (self.wide(), self.wide())
        };
        self.b.cmp(c, x, y)
    }

    /// Two arms, each with its own types, merging one value of each type.
    // TRLC-LINKS: REQ-TC-1541
    fn diamond(&mut self, depth: u32) {
        let c = self.cond();
        let (t, e, j) = (self.b.block(), self.b.block(), self.b.block());
        let s = self.b.block_param(j, Type::F32);
        let w = self.b.block_param(j, Type::F40);
        let saved = self.pools();
        if self.rng.below(3) == 0 {
            let args = [self.single(), self.wide()];
            self.b.cbr(c, (t, &[]), (j, &args));
        } else {
            self.b.cbr(c, (t, &[]), (e, &[]));
            self.arm(e, (depth, j));
            self.restore(&saved);
        }
        self.arm(t, (depth, j));
        self.b.switch_to(j);
        self.restore(&saved);
        self.singles.push(s);
        self.wides.push(w);
    }

    // TRLC-LINKS: REQ-TC-1541
    fn arm(&mut self, at: Block, (depth, join): (u32, Block)) {
        self.b.switch_to(at);
        self.region(depth - 1);
        let args = [self.single(), self.wide()];
        self.b.br(join, &args);
    }

    /// A return from the middle of the function.
    // TRLC-LINKS: REQ-TC-1541
    fn leave(&mut self) {
        let c = self.cond();
        let (t, j) = (self.b.block(), self.b.block());
        self.b.cbr(c, (t, &[]), (j, &[]));
        self.b.switch_to(t);
        self.finish();
        self.b.switch_to(j);
    }

    /// The function's result: the last value of each type, the 40-bit one through memory.
    // TRLC-LINKS: REQ-TC-1541
    fn finish(&mut self) {
        let (s, w) = (*self.singles.last().unwrap(), *self.wides.last().unwrap());
        let p = self.b.addr(Space::Dm, "mem", 0);
        self.b.store(p, w);
        let r = self.b.bitcast(s, Type::U32);
        self.b.ret(Some(r));
    }

    /// Another region, or straight code of one type or both.
    // TRLC-LINKS: REQ-TC-1541
    fn loop_body(&mut self, depth: u32) {
        if self.rng.below(3) == 0 {
            self.region(depth - 1);
        } else {
            self.mix = self
                .rng
                .pick(&[Mix::Single, Mix::Wide, Mix::Wide, Mix::Both]);
            let n = 1 + self.rng.below(5);
            self.straight(n);
        }
    }

    /// Leaves a loop for `exit` under a condition, one time in four.
    // TRLC-LINKS: REQ-TC-1541
    fn maybe_leave(&mut self, exit: Block) {
        if self.rng.below(4) == 0 {
            let c = self.cond();
            let on = self.b.block();
            let args = [self.single(), self.wide()];
            self.b.cbr(c, (exit, &args), (on, &[]));
            self.b.switch_to(on);
        }
    }

    /// A constant or one that depends on the argument, up to 8.
    // TRLC-LINKS: REQ-TC-1541
    fn trip_count(&mut self) -> Value {
        if self.rng.below(2) == 0 {
            let (n, m) = (self.b.param(0), self.b.iconst(Type::I32, 7));
            self.b.bin(Opcode::And, n, m)
        } else {
            let k = self.rng.below(9) as i64;
            self.b.iconst(Type::I32, k)
        }
    }

    /// A loop that carries a value of each type and reads memory through a stepped pointer,
    /// some with a break or another region inside. The count is a constant or `n & 7`.
    // TRLC-LINKS: REQ-TC-1541
    fn counted(&mut self, depth: u32) {
        let (h, body, exit) = (self.b.block(), self.b.block(), self.b.block());
        let zero = self.b.iconst(Type::I32, 0);
        let count = self.trip_count();
        let p0 = self.b.addr(Space::Dm, "mem", 2);
        let init = [zero, p0, self.single(), self.wide()];
        self.b.br(h, &init);
        self.b.switch_to(h);
        let i = self.b.block_param(h, Type::I32);
        let p = self.b.block_param(h, Type::Ptr(Space::Dm));
        let s = self.b.block_param(h, Type::F32);
        let w = self.b.block_param(h, Type::F40);
        let (xs, xw) = (
            self.b.block_param(exit, Type::F32),
            self.b.block_param(exit, Type::F40),
        );
        let c = self.b.cmp(Cond::Lt, i, count);
        self.b.cbr(c, (body, &[]), (exit, &[s, w]));
        self.b.switch_to(body);
        let saved = self.pools();
        self.singles.push(s);
        self.wides.push(w);
        self.element(p);
        self.loop_body(depth);
        self.maybe_leave(exit);
        let one = self.b.iconst(Type::I32, 1);
        let next = [
            self.b.bin(Opcode::Add, i, one),
            self.b.ptradd(p, one),
            *self.singles.last().unwrap(),
            *self.wides.last().unwrap(),
        ];
        self.b.br(h, &next);
        self.b.switch_to(exit);
        self.restore(&saved);
        self.singles.push(xs);
        self.wides.push(xw);
    }

    /// The word at `p` as a value of either type.
    // TRLC-LINKS: REQ-TC-1541
    fn element(&mut self, p: Value) {
        let x = self.b.load(Type::F32, p);
        self.singles.push(x);
        if self.rng.below(2) == 0 {
            let w = self.b.conv(x, Type::F40);
            self.wides.push(w);
        }
    }
}

// TRLC-LINKS: REQ-TC-1541
fn arith(k: u64) -> Opcode {
    match k % 3 {
        0 => Opcode::Add,
        1 => Opcode::Sub,
        _ => Opcode::Mul,
    }
}

/// A float of moderate size, so sums and products round instead of overflowing.
// TRLC-LINKS: REQ-TC-1541
pub fn moderate(rng: &mut Rng) -> u32 {
    let exponent = 120 + rng.below(14) as u32;
    (rng.next() as u32 & 0x807F_FFFF) | exponent << 23
}

/// A leaf and an entry function `(i32, f32) -> u32` over the 16-word global `mem`.
// TRLC-LINKS: REQ-TC-1541
pub fn gen_module(seed: u64) -> Module {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut m = Module::default();
    let init = (0..MEM_WORDS)
        .map(|_| InitWord::Word(moderate(&mut rng)))
        .collect();
    m.globals.push(global("mem", Space::Dm, init));
    let sig = Sig {
        params: vec![Type::I32, Type::F32],
        ret: Some(Type::U32),
        variadic: false,
    };
    for name in ["leaf", "entry"] {
        let mut g = Gen {
            rng: &mut rng,
            b: Builder::new(name, sig.clone()),
            singles: Vec::new(),
            wides: Vec::new(),
            mix: Mix::Both,
            calls: name == "entry",
        };
        let x = g.b.param(1);
        let w = g.b.conv(x, Type::F40);
        let k = g.b.iconst(Type::F40, 0x3E_AAAA_AAAB);
        g.singles.push(x);
        g.wides.extend([k, w]);
        let (regions, depth) = if g.calls { (3, 2) } else { (1, 1) };
        (0..regions).for_each(|_| g.region(depth));
        g.finish();
        let mut f = g.b.finish();
        f.attrs.export = true;
        f.attrs.opt_size = seed.is_multiple_of(5);
        m.funcs.push(f);
    }
    m
}

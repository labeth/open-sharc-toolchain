//! Random typed functions through the pass: the result verifies, and the interpreter gives
//! the same return value and memory before and after, for boundary and random inputs.
//! `SIR_EGRAPH_SEEDS=n` sets the number of functions (default 400).

mod common;
use common::{Rng, EDGES};
use sir::build::{Builder, InstHead};
use sir::interp::{Interp, Val};
use sir::{
    Block, Cond, Flags, Function, Global, InitWord, Module, Opcode, Sig, Space, Term, Type, Value,
};
use sir_egraph::{optimize_function, Config};

const OUT: u32 = 48;

struct Gen {
    r: Rng,
    b: Builder,
    pool: Vec<Value>,
}

impl Gen {
    fn pick(&mut self, t: Type) -> Option<Value> {
        let c: Vec<Value> = self
            .pool
            .iter()
            .copied()
            .filter(|v| self.b.ty(*v) == t)
            .collect();
        if c.is_empty() {
            None
        } else {
            Some(c[(self.r.next_u64() % c.len() as u64) as usize])
        }
    }
    fn konst(&mut self, t: Type) -> Value {
        let w = match self.r.next_u64() % 5 {
            0 => EDGES[(self.r.next_u64() % EDGES.len() as u64) as usize],
            1 => 1u32 << (self.r.next_u64() % 32),
            2 => (self.r.next_u64() % 9) as u32,
            3 => ((self.r.next_u64() % 9) as u32).wrapping_neg(),
            _ => self.r.word(),
        };
        let n = if t == Type::I1 {
            (w & 1) as i64
        } else if t.is_signed() {
            w as i32 as i64
        } else {
            w as i64
        };
        self.b.iconst(t, n)
    }
    fn val(&mut self, t: Type) -> Value {
        if self.r.next_u64().is_multiple_of(4) {
            return self.konst(t);
        }
        match self.pick(t) {
            Some(v) => v,
            None => self.konst(t),
        }
    }
    fn amount(&mut self) -> Value {
        if self.r.next_u64().is_multiple_of(3) {
            self.val(Type::I32)
        } else {
            let n = (self.r.next_u64() % 70) as i64 - 35;
            self.b.iconst(Type::I32, n)
        }
    }
    fn step(&mut self) {
        let t = TYS[(self.r.next_u64() % TYS.len() as u64) as usize];
        let sat = self.r.next_u64().is_multiple_of(3);
        let rnd = self.r.next_u64().is_multiple_of(2);
        let k = (self.r.next_u64() % 16) as usize;
        let v = if t == Type::I1 {
            self.bool_op(k)
        } else {
            WORD_OPS[k](self, t, (sat, rnd))
        };
        self.pool.push(v);
    }
    fn bool_op(&mut self, k: usize) -> Value {
        let t = Type::I1;
        match k {
            0..=5 => {
                let ct = TYS[(self.r.next_u64() % 4) as usize];
                let (a, b) = (self.val(ct), self.val(ct));
                let c = Cond::ALL[(self.r.next_u64() % 6) as usize];
                self.b.cmp(c, a, b)
            }
            6..=8 => {
                let ops = [Opcode::And, Opcode::Or, Opcode::Xor];
                let (a, b) = (self.val(t), self.val(t));
                self.b.bin(ops[(self.r.next_u64() % 3) as usize], a, b)
            }
            9 => {
                let a = self.val(t);
                self.b.un(Opcode::Not, a)
            }
            _ => {
                let a = self.val(Type::I32);
                self.b.conv(a, Type::I1)
            }
        }
    }
    fn add(&mut self, t: Type, _: (bool, bool)) -> Value {
        let (a, b) = (self.val(t), self.val(t));
        self.b.bin(Opcode::Add, a, b)
    }
    fn arith(&mut self, t: Type, (sat, _): (bool, bool)) -> Value {
        let op = [Opcode::Add, Opcode::Sub][(self.r.next_u64() % 2) as usize];
        let (a, b) = (self.val(t), self.val(t));
        let f = Flags {
            sat,
            ..Flags::default()
        };
        self.b.bin_flags(op, f, [a, b])
    }
    fn mul(&mut self, t: Type, (sat, rnd): (bool, bool)) -> Value {
        let (a, b) = (self.val(t), self.val(t));
        let f = if t.is_fract() {
            Flags {
                sat,
                rnd,
                ..Flags::default()
            }
        } else {
            Flags::default()
        };
        self.b.bin_flags(Opcode::Mul, f, [a, b])
    }
    fn logic(&mut self, t: Type, _: (bool, bool)) -> Value {
        let ops = [
            Opcode::And,
            Opcode::Or,
            Opcode::Xor,
            Opcode::Min,
            Opcode::Max,
            Opcode::Clip,
        ];
        let mut op = ops[(self.r.next_u64() % 6) as usize];
        if op == Opcode::Clip && !t.is_signed() {
            op = Opcode::Max;
        }
        let (a, b) = (self.val(t), self.val(t));
        self.b.bin(op, a, b)
    }
    fn shift(&mut self, t: Type, _: (bool, bool)) -> Value {
        let ops = [Opcode::Shl, Opcode::Shr, Opcode::Rotl];
        let a = self.val(t);
        let k = self.amount();
        let op = ops[(self.r.next_u64() % 3) as usize];
        self.b.inst(InstHead::new(op, Some(t)), &[a, k]).unwrap()
    }
    fn clz(&mut self) -> Value {
        let a = self.val(Type::I32);
        self.b
            .inst(InstHead::new(Opcode::Clz, Some(Type::I32)), &[a])
            .unwrap()
    }
    fn unary(&mut self, t: Type, (sat, _): (bool, bool)) -> Value {
        let ops = [Opcode::Neg, Opcode::Abs, Opcode::Not, Opcode::Clz];
        let mut op = ops[(self.r.next_u64() % 4) as usize];
        if matches!(op, Opcode::Neg | Opcode::Abs) && matches!(t, Type::U32 | Type::UQ32) {
            op = Opcode::Not;
        }
        if op == Opcode::Clz {
            return self.clz();
        }
        let a = self.val(t);
        let f = Flags {
            sat: sat && matches!(op, Opcode::Neg | Opcode::Abs) && t.is_signed(),
            ..Flags::default()
        };
        self.b
            .inst(InstHead::new(op, Some(t)).flags(f), &[a])
            .unwrap()
    }
    /// A select of a compare of its operands (min/max/abs shapes).
    fn select(&mut self, t: Type, _: (bool, bool)) -> Value {
        let (a, b) = (self.val(t), self.val(t));
        let c = Cond::ALL[(self.r.next_u64() % 6) as usize];
        let zero = self.b.iconst(t, 0);
        let rhs = if self.r.next_u64().is_multiple_of(3) {
            zero
        } else {
            b
        };
        let cc = self.b.cmp(c, a, rhs);
        let na = if t.is_signed() {
            self.b.un(Opcode::Neg, a)
        } else {
            self.b.un(Opcode::Not, a)
        };
        let (x, y) = match self.r.next_u64() % 3 {
            0 => (a, b),
            1 => (b, a),
            _ => (na, a),
        };
        self.b.select(cc, x, y)
    }
    /// min(max(x, -c), c) for the signed types, an add otherwise.
    fn clamp(&mut self, t: Type, fl: (bool, bool)) -> Value {
        if !matches!(t, Type::I32 | Type::Q31) {
            return self.add(t, fl);
        }
        let x = self.val(t);
        let c = (self.r.next_u64() % 0x7FFF_FFFF) as i64;
        let (cp, cn) = (self.b.iconst(t, c), self.b.iconst(t, -c));
        let m = self.b.bin(Opcode::Max, x, cn);
        self.b.bin(Opcode::Min, m, cp)
    }
    fn bitcast(&mut self, t: Type, _: (bool, bool)) -> Value {
        let other = TYS[(self.r.next_u64() % 4) as usize];
        let a = self.val(other);
        if t == other {
            a
        } else {
            self.b.bitcast(a, t)
        }
    }
    /// An i1 widened for the integer types, an add otherwise.
    fn widen(&mut self, t: Type, fl: (bool, bool)) -> Value {
        if !matches!(t, Type::I32 | Type::U32) {
            return self.add(t, fl);
        }
        let a = self.val(Type::I1);
        self.b.conv(a, t)
    }
    /// A load from the table (an in-block leaf).
    fn load(&mut self, t: Type, _: (bool, bool)) -> Value {
        let p = self.b.addr(Space::Dm, "tab", 0);
        let k = (self.r.next_u64() % 16) as i64;
        let kk = self.b.iconst(Type::I32, k);
        let q = self.b.ptradd(p, kk);
        self.b.load(t, q)
    }
    /// A successor block of the entry: more values from the entry's pool, one passed to `join`.
    fn successor(&mut self, t: Block, join: Block, entry_pool: &[Value]) {
        self.b.switch_to(t);
        self.pool = entry_pool.to_vec();
        for _ in 0..(3 + self.r.next_u64() % 6) {
            self.step();
        }
        let v = self.val(Type::I32);
        self.b.br(join, &[v]);
    }
    /// Stores the entry's values to `out`.
    fn store_outs(&mut self, entry_pool: &[Value]) {
        let base = self.b.addr(Space::Dm, "out", 0);
        for (k, v) in entry_pool.iter().enumerate().take(OUT as usize) {
            let kk = self.b.iconst(Type::I32, k as i64);
            let p = self.b.ptradd(base, kk);
            self.b.store(p, *v);
        }
    }
}

/// The value types of the generator (the first four are the word types).
const TYS: [Type; 5] = [Type::I32, Type::U32, Type::Q31, Type::UQ32, Type::I1];

type WordOp = fn(&mut Gen, Type, (bool, bool)) -> Value;

/// The operation of a word-typed step by its draw (0..16).
const WORD_OPS: [WordOp; 16] = [
    Gen::arith,
    Gen::arith,
    Gen::arith,
    Gen::mul,
    Gen::logic,
    Gen::logic,
    Gen::shift,
    Gen::shift,
    Gen::unary,
    Gen::select,
    Gen::select,
    Gen::clamp,
    Gen::bitcast,
    Gen::widen,
    Gen::load,
    Gen::add,
];

fn function(seed: u64) -> Function {
    let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let sig = Sig {
        params: vec![Type::I32, Type::U32, Type::Q31, Type::UQ32, Type::I1],
        ret: Some(Type::I32),
        variadic: false,
    };
    let b = Builder::new("f", sig);
    let pool: Vec<Value> = (0..5).map(|k| b.param(k)).collect();
    let n = 8 + (r.next_u64() % 30) as usize;
    let mut g = Gen { r, b, pool };
    for _ in 0..n {
        g.step();
    }
    // Branch on an i1, use values of the entry block in both successors.
    let c = g.val(Type::I1);
    let t1 = g.b.block();
    let t2 = g.b.block();
    let join = g.b.block();
    let jp = g.b.block_param(join, Type::I32);
    g.b.cbr(c, (t1, &[]), (t2, &[]));
    let entry_pool = g.pool.clone();
    for t in [t1, t2] {
        g.successor(t, join, &entry_pool);
    }
    g.b.switch_to(join);
    g.store_outs(&entry_pool);
    g.b.term(Term::Ret(Some(jp)));
    g.b.finish()
}

fn table(seed: u64) -> Global {
    let mut r2 = Rng(seed ^ 0xABCD);
    Global {
        name: "tab".into(),
        space: Space::Dm,
        words: 16,
        align: 1,
        wide: false,
        init: Some(
            (0..16)
                .map(|k| InitWord::Word(if k < 8 { EDGES[k * 2] } else { r2.word() }))
                .collect(),
        ),
        readonly: true,
        export: true,
        section: None,
        facts: Default::default(),
    }
}

fn module(seed: u64) -> Module {
    let mut m = Module::default();
    m.globals.push(Global {
        name: "out".into(),
        space: Space::Dm,
        words: OUT,
        align: 1,
        wide: false,
        init: None,
        readonly: false,
        export: true,
        section: None,
        facts: Default::default(),
    });
    m.globals.push(table(seed));
    m.funcs.push(function(seed));
    m
}

fn run(m: &Module, args: &[Val]) -> (Option<Val>, Vec<u32>) {
    let mut it = Interp::new(m);
    let r = it.call("f", args).expect("runs");
    (r, it.read_global("out", OUT).unwrap())
}

fn seeds() -> u64 {
    std::env::var("SIR_EGRAPH_SEEDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(400)
}

/// Arguments of run `k`: boundary words for the first eight runs, random ones after.
fn args(r: &mut Rng, k: usize) -> Vec<Val> {
    let w = |r: &mut Rng| {
        if k < 8 {
            EDGES[(r.next_u64() % 20) as usize]
        } else {
            r.word()
        }
    };
    vec![
        Val::W(w(r)),
        Val::W(w(r)),
        Val::W(w(r)),
        Val::W(w(r)),
        Val::W(r.word() & 1),
    ]
}

/// The pass on a copy of `m0` (for size or cycles) verifies and computes the same as `m0`;
/// true if it changed a block.
fn check_pass(seed: u64, m0: &Module, size: bool) -> bool {
    let mut m1 = m0.clone();
    let cfg = Config {
        size,
        ..Config::default()
    };
    let rep = optimize_function(&mut m1.funcs[0], &cfg);
    sir::verify_module(&m1).unwrap_or_else(|e| {
        panic!(
            "seed {} size {}: {}\nbefore\n{}\nafter\n{}",
            seed, size, e, m0, m1
        )
    });
    let mut r = Rng(seed + 17);
    for k in 0..24 {
        let args = args(&mut r, k);
        assert_eq!(
            run(m0, &args),
            run(&m1, &args),
            "seed {} size {} args {:x?}\nbefore\n{}\nafter\n{}",
            seed,
            size,
            args,
            m0,
            m1
        );
    }
    rep.blocks_changed > 0
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn pass_preserves_semantics() {
    let seeds = seeds();
    let mut changed = 0;
    for seed in 0..seeds {
        let m0 = module(seed);
        sir::verify_module(&m0)
            .unwrap_or_else(|e| panic!("seed {}: generator: {}\n{}", seed, e, m0));
        changed += [false, true]
            .into_iter()
            .filter(|&size| check_pass(seed, &m0, size))
            .count();
    }
    eprintln!("{} of {} rewrites changed code", changed, seeds * 2);
    assert!(changed > 0);
}

// TRLC-LINKS: REQ-TC-105
/// Same input, same output: the pass is deterministic within a process (across processes
/// it is checked by sharc-cc's determinism test).
#[test]
fn pass_is_deterministic() {
    for seed in 0..60 {
        let m0 = module(seed);
        let mut a = m0.clone();
        let mut b = m0.clone();
        optimize_function(&mut a.funcs[0], &Config::default());
        optimize_function(&mut b.funcs[0], &Config::default());
        assert_eq!(a.to_string(), b.to_string(), "seed {}", seed);
    }
}

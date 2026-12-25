// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Reference interpreter. Its results define the meaning of an IR program; compiled code
//! must produce the same bits (checked by differential tests in the simulator).
//!
//! Memory is two word-addressed spaces. Globals are laid out from configurable bases, the
//! DM stack grows down from `stack_top`. Function addresses are synthetic PM addresses.

use crate::arith::{self, Acc, Boundary, FMode, FixMode, MulFmt, Round};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// A runtime value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Val {
    /// Any one-word type: i1 (0/1), i32, u32, q31, uq32, f32 (bits), pointers.
    W(u32),
    /// i64, u64, f64 (bits), f40 (40-bit register pattern).
    D(u64),
    A(Acc),
    C {
        ptr: u32,
        base: u32,
        len: u32,
    },
    V(u32, u32),
}

impl Val {
    // TRLC-LINKS: REQ-TC-050
    pub fn w(self) -> u32 {
        match self {
            Val::W(x) => x,
            v => panic!("expected a word, got {:?}", v),
        }
    }
    // TRLC-LINKS: REQ-TC-050
    pub fn d(self) -> u64 {
        match self {
            Val::D(x) => x,
            v => panic!("expected a double word, got {:?}", v),
        }
    }
    // TRLC-LINKS: REQ-TC-050
    pub fn f32(x: f32) -> Val {
        Val::W(x.to_bits())
    }
    // TRLC-LINKS: REQ-TC-050
    pub fn i32(x: i32) -> Val {
        Val::W(x as u32)
    }
}

/// Why execution stopped abnormally.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Trap {
    OutOfFuel,
    Unreachable(String),
    /// A block without a terminator ([`Term::Open`]) was reached in this function.
    Open(String),
    UnknownFunction(String),
    UnknownSymbol(String),
    BadIndirectCall(u32),
    StackOverflow,
    Intrinsic(String),
    /// A host hook asked to stop (e.g. `exit`).
    Exit(u32),
    /// A promise of the module was broken (only with fact checks on, crate::facts).
    Fact(String),
    /// A `load.al` or `store.al` at this odd address.
    Misaligned(u32),
}

impl std::fmt::Display for Trap {
    // TRLC-LINKS: REQ-TC-050
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{:?}", self)
    }
}

impl std::error::Error for Trap {}

/// Sparse word memory.
#[derive(Clone, Debug, Default)]
pub struct Mem {
    pages: BTreeMap<u32, Box<[u32; 1024]>>,
    /// The low 8 bits of the 40-bit words (`n40` accesses of `wide` globals), by address;
    /// the word of [`Mem::read`] at the address is their bits 39-8. (On the processor a
    /// 32-bit access to such a block reaches other storage; no valid program makes one.)
    low: BTreeMap<u32, u8>,
}

impl Mem {
    // TRLC-LINKS: REQ-TC-050
    pub fn read(&self, a: u32) -> u32 {
        self.pages
            .get(&(a >> 10))
            .map_or(0, |p| p[(a & 1023) as usize])
    }
    // TRLC-LINKS: REQ-TC-050
    pub fn write(&mut self, a: u32, v: u32) {
        self.pages
            .entry(a >> 10)
            .or_insert_with(|| Box::new([0; 1024]))[(a & 1023) as usize] = v;
    }
    // TRLC-LINKS: REQ-TC-1526
    /// The 40-bit word at `a` of a native 40-bit object.
    pub fn read40(&self, a: u32) -> u64 {
        (self.read(a) as u64) << 8 | *self.low.get(&a).unwrap_or(&0) as u64
    }
    // TRLC-LINKS: REQ-TC-1526
    pub fn write40(&mut self, a: u32, v: u64) {
        self.write(a, (v >> 8) as u32);
        self.low.insert(a, v as u8);
    }
}

/// Address layout used by the interpreter.
#[derive(Clone, Debug)]
pub struct Layout {
    pub dm_base: u32,
    pub pm_base: u32,
    pub code_base: u32,
    pub stack_top: u32,
    pub stack_words: u32,
}

impl Default for Layout {
    // TRLC-LINKS: REQ-TC-050
    fn default() -> Layout {
        // The default linker map (crates/sharc-ld/mem/adsp21469.mem): DM data in block 1 from
        // 0xB2000, PM data in block 2 from 0xC0000, the stack in its own region of block 3
        // (0xE4000..0xE8000). Addresses do not change IR semantics, but the stack must not
        // grow into the globals (checked: `Trap::StackOverflow`).
        Layout {
            dm_base: 0x000B_2000,
            pm_base: 0x000C_0000,
            code_base: 0x0009_0000,
            stack_top: 0x000E_8000,
            stack_words: 0x4000,
        }
    }
}

/// A host function callable from IR (for externs such as `putchar` in tests).
pub type Hook = Box<dyn FnMut(&mut Mem, &mut Mem, &[Val]) -> Result<Option<Val>, Trap>>;

impl std::fmt::Debug for Interp<'_> {
    // TRLC-LINKS: REQ-TC-050
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.debug_struct("Interp").finish_non_exhaustive()
    }
}

pub struct Interp<'m> {
    /// End of the DM globals (the stack must stay out of `dm_base..dm_end`).
    dm_end: u32,
    pub module: &'m Module,
    pub dm: Mem,
    pub pm: Mem,
    pub layout: Layout,
    pub symbols: HashMap<String, (Space, u32)>,
    func_at: HashMap<u32, usize>,
    hooks: HashMap<String, Hook>,
    /// Remaining instruction budget.
    pub fuel: u64,
    sp: u32,
    /// Lowest stack pointer reached so far (the stack words any call has used lie in
    /// `sp_low..layout.stack_top`).
    pub sp_low: u32,
    /// Values of intrinsic system registers.
    pub sysregs: HashMap<u32, u32>,
    depth: u32,
    /// Check the module's promises while running (crate::facts; [`Interp::enable_fact_checks`]).
    pub check_facts: bool,
    facts: crate::facts::Checker,
    /// Provenance of the arguments of the call being made (fact checks only).
    pending_provs: Vec<Option<u32>>,
    /// The types of the arguments of the call being made by `call` or `calli`, for the words
    /// of its variadic arguments (a 40-bit float and a 64-bit integer are both [`Val::D`]).
    pending_tys: Vec<Type>,
    /// The check of `lanes` facts (fact checks only).
    lanes: crate::lanecheck::LaneCheck,
    /// Memory that answers for itself, like the registers of a peripheral.
    pub device: Option<Device>,
    /// The words that loads and stores reach, recorded when it is set.
    pub touched: Option<Touched>,
}

/// Asked at each access of one word with its address and the value of a store, in the order of the
/// program. `None`: the address is ordinary memory. Otherwise the value of a load.
pub type Device = Box<dyn FnMut(u32, Option<u32>) -> Option<u32>>;

/// The words that the loads and the stores of a run reach.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Touched {
    pub loaded: BTreeSet<(Space, u32)>,
    pub stored: BTreeSet<(Space, u32)>,
}

/// Rounding mode in force for IR float semantics (docs/abi.md: MODE1 TRUNC = 0, RND32 = 1).
const M32: FMode = FMode::ABI;
const M40: FMode = FMode::EXT;

// TRLC-LINKS: REQ-TC-050
fn f32op(a: u32, b: u32, op: fn(u64, u64, FMode) -> u64) -> u32 {
    arith::f40_to_32(op(arith::f32_to_40(a), arith::f32_to_40(b), M32))
}

// TRLC-LINKS: REQ-TC-094
fn host_f64(b: u64) -> f64 {
    f64::from_bits(b)
}

use crate::lanecheck::Step;

// TRLC-LINKS: REQ-TC-435
/// Passes the provenance of a jump's arguments to the target's parameters `to` (fact checks
/// only: `prov` is empty when they are off).
fn pass_prov(prov: &mut [Option<u32>], t: &Target, to: &[Value]) {
    if prov.is_empty() {
        return;
    }
    let ps: Vec<Option<u32>> = t.args.iter().map(|v| prov[v.0 as usize]).collect();
    for (p, x) in to.iter().zip(ps) {
        prov[p.0 as usize] = x;
    }
}

impl<'m> Interp<'m> {
    // TRLC-LINKS: REQ-TC-050
    pub fn new(module: &'m Module) -> Interp<'m> {
        Interp::with_layout(module, Layout::default())
    }

    // TRLC-LINKS: REQ-TC-050
    /// An interpreter of `module` with the address layout `layout`: globals, functions and
    /// externs placed, initializers written.
    pub fn with_layout(module: &'m Module, layout: Layout) -> Interp<'m> {
        let mut it = Interp::blank(module, layout);
        let mut next = (it.layout.dm_base, it.layout.pm_base);
        for g in &module.globals {
            it.place(
                &g.name,
                (g.space, g.words.max(1), g.align.max(1)),
                &mut next,
            );
        }
        it.dm_end = next.0;
        it.place_funcs();
        it.place_externs(&mut next);
        for g in &module.globals {
            it.init_global(g);
        }
        it
    }

    // TRLC-LINKS: REQ-TC-050
    /// An interpreter with nothing placed yet.
    fn blank(module: &'m Module, layout: Layout) -> Interp<'m> {
        Interp {
            module,
            dm: Mem::default(),
            pm: Mem::default(),
            symbols: HashMap::new(),
            func_at: HashMap::new(),
            hooks: HashMap::new(),
            fuel: 100_000_000,
            sp: layout.stack_top,
            sp_low: layout.stack_top,
            layout,
            sysregs: HashMap::new(),
            depth: 0,
            dm_end: 0,
            check_facts: false,
            facts: crate::facts::Checker::default(),
            pending_provs: Vec::new(),
            pending_tys: Vec::new(),
            lanes: crate::lanecheck::LaneCheck::default(),
            device: None,
            touched: None,
        }
    }

    // TRLC-LINKS: REQ-TC-050
    /// Places the data symbol `name` of `words.1` words in space `words.0` at the next free
    /// address of that space that is a multiple of `words.2` (`next`: DM, PM).
    fn place(&mut self, name: &str, words: (Space, u32, u32), next: &mut (u32, u32)) {
        let align = words.2;
        let a = match words.0 {
            Space::Dm => &mut next.0,
            Space::Pm => &mut next.1,
        };
        *a = a.next_multiple_of(align);
        self.symbols.insert(name.to_string(), (words.0, *a));
        *a += words.1;
    }

    // TRLC-LINKS: REQ-TC-050
    /// Gives every function a synthetic PM address.
    fn place_funcs(&mut self) {
        for (i, f) in self.module.funcs.iter().enumerate() {
            let a = self.layout.code_base + 0x100 * i as u32;
            self.symbols.insert(f.name.clone(), (Space::Pm, a));
            self.func_at.insert(a, i);
        }
    }

    // TRLC-LINKS: REQ-TC-050
    /// Places the external functions after the functions and external data (64 words each)
    /// after the globals.
    fn place_externs(&mut self, next: &mut (u32, u32)) {
        let module = self.module;
        let mut code = self.layout.code_base + 0x100 * module.funcs.len() as u32;
        for e in &module.externs {
            match e {
                Extern::Func(n, _) => {
                    self.symbols.insert(n.clone(), (Space::Pm, code));
                    code += 0x100;
                }
                Extern::Data(n, s) => self.place(n, (*s, 64, 2), next),
            }
        }
    }

    // TRLC-LINKS: REQ-TC-050
    /// Writes the initializer of global `g`.
    fn init_global(&mut self, g: &Global) {
        let (sp, base) = self.symbols[&g.name];
        let Some(init) = &g.init else {
            return;
        };
        for (k, w) in init.iter().enumerate() {
            let v = match w {
                InitWord::Wide(v) => {
                    self.mem(sp).write40(base + k as u32, *v);
                    continue;
                }
                InitWord::Word(v) => *v,
                InitWord::Addr(s, o) => self.addr_of(s).unwrap_or(0).wrapping_add(*o as u32),
            };
            self.mem(sp).write(base + k as u32, v);
        }
    }

    // TRLC-LINKS: REQ-TC-435
    /// Turns on the checks of the module's promises (`noalias`, `ronly`, `ring` guards,
    /// `init_const`) and of its lane groups (`lanes`, [`crate::lanecheck`]): a broken one stops
    /// the run with [`Trap::Fact`].
    pub fn enable_fact_checks(&mut self) {
        let syms = &self.symbols;
        self.facts = crate::facts::Checker::for_module(self.module, |n| syms.get(n).copied());
        self.lanes = crate::lanecheck::LaneCheck::for_module(self.module);
        self.check_facts = true;
    }

    // TRLC-LINKS: REQ-TC-050
    /// Registers a host implementation for an external function.
    pub fn hook(&mut self, name: &str, h: Hook) {
        self.hooks.insert(name.to_string(), h);
    }

    // TRLC-LINKS: REQ-TC-050
    pub fn mem(&mut self, s: Space) -> &mut Mem {
        match s {
            Space::Dm => &mut self.dm,
            Space::Pm => &mut self.pm,
        }
    }

    // TRLC-LINKS: REQ-TC-050
    /// Address of a global or function.
    pub fn addr_of(&self, name: &str) -> Option<u32> {
        self.symbols.get(name).map(|x| x.1)
    }

    // TRLC-LINKS: REQ-TC-050
    /// Reads `n` words of a global.
    pub fn read_global(&mut self, name: &str, n: u32) -> Option<Vec<u32>> {
        let (s, a) = *self.symbols.get(name)?;
        Some((0..n).map(|k| self.mem(s).read(a + k)).collect())
    }

    // TRLC-LINKS: REQ-TC-1526
    /// Reads `n` words of a native 40-bit global (`Global::wide`).
    pub fn read_global40(&mut self, name: &str, n: u32) -> Option<Vec<u64>> {
        let (s, a) = *self.symbols.get(name)?;
        Some((0..n).map(|k| self.mem(s).read40(a + k)).collect())
    }

    // TRLC-LINKS: REQ-TC-050
    fn load(&mut self, s: Space, a: u32, t: Type) -> Val {
        if t == Type::N40 {
            return Val::D(self.mem(s).read40(a));
        }
        self.load_words(s, a, t)
    }

    // TRLC-LINKS: REQ-TC-050
    /// The value of type `t` in the 32-bit words at `a`.
    fn load_words(&mut self, s: Space, a: u32, t: Type) -> Val {
        let m = self.mem(s);
        let r = |k: u32| m.read(a.wrapping_add(k));
        match t {
            Type::I64 | Type::U64 | Type::F64 => Val::D(r(0) as u64 | (r(1) as u64) << 32),
            Type::F40 => Val::D(arith::f40_from_words(r(0), r(1))),
            Type::Acc => Val::A(Acc::from_bits(
                r(0) as u128 | (r(1) as u128) << 32 | ((r(2) & 0xFFFF) as u128) << 64,
            )),
            Type::Circ(_) => Val::C {
                ptr: r(0),
                base: r(1),
                len: r(2),
            },
            Type::V2(_) => Val::V(r(0), r(1)),
            Type::I1 => Val::W(r(0) & 1),
            _ => Val::W(r(0)),
        }
    }

    // TRLC-LINKS: REQ-TC-050
    // ENGMODEL-LINKS: TR-RGC-STORE-ONE, TR-RGC-STORE-SYNC, EVT-SM-RGC-STORE-ONE, EVT-SM-RGC-STORE-SYNC
    /// Stores `v` of type `t` at address `at.1` of space `at.0`.
    fn store(&mut self, at: (Space, u32), v: Val, t: Type) {
        let (s, a) = at;
        if t == Type::N40 {
            return self.mem(s).write40(a, v.d() & 0xFF_FFFF_FFFF);
        }
        let (w, n) = store_words(t, v);
        let m = self.mem(s);
        for (k, x) in w[..n].iter().enumerate() {
            m.write(a.wrapping_add(k as u32), *x);
        }
    }

    // TRLC-LINKS: REQ-TC-050
    /// Calls a function by name.
    pub fn call(&mut self, name: &str, args: &[Val]) -> Result<Option<Val>, Trap> {
        if let Some(i) = self.module.funcs.iter().position(|f| f.name == name) {
            return self.run(i, args, args.len());
        }
        self.pending_tys.clear();
        if let Some(mut h) = self.hooks.remove(name) {
            let r = h(&mut self.dm, &mut self.pm, args);
            self.hooks.insert(name.to_string(), h);
            return r;
        }
        Err(Trap::UnknownFunction(name.to_string()))
    }

    // TRLC-LINKS: REQ-TC-050
    /// Runs function `fi` with `args`.
    fn run(&mut self, fi: usize, args: &[Val], _fixed: usize) -> Result<Option<Val>, Trap> {
        let f = &self.module.funcs[fi];
        self.depth += 1;
        if self.depth > 2000 {
            return Err(Trap::StackOverflow);
        }
        let saved_sp = self.sp;
        let tys = std::mem::take(&mut self.pending_tys);
        let va_ptr = self.push_varargs(f, args, &tys)?;
        let mut regs: Vec<Option<Val>> = vec![None; f.values.len()];
        for (p, a) in f.params().iter().zip(args) {
            regs[p.0 as usize] = Some(*a);
        }
        let prov = self.fact_enter(f, args);
        let lf = self.lane_enter(f, args);
        let mut fr = CallFrame {
            regs,
            prov,
            lf,
            va_ptr,
        };
        let result = self.body(f, &mut fr);
        self.sp = saved_sp;
        self.facts.exit(f, self.depth);
        self.lanes.exit(self.depth);
        self.depth -= 1;
        result
    }

    // TRLC-LINKS: REQ-TC-050
    /// Variadic arguments are passed in DM words, the first at the lowest address
    /// (docs/abi.md); returns that address (`intrin "va.start"`), 0 for a fixed signature.
    fn push_varargs(&mut self, f: &Function, args: &[Val], tys: &[Type]) -> Result<u32, Trap> {
        if !f.sig.variadic {
            return Ok(0);
        }
        let fixed = f.sig.params.len().min(args.len());
        let extra = &args[fixed..];
        // The types the caller passes (none for a call from the host: 64-bit integers then).
        let ty = |k: usize, v: Val| match tys.get(fixed + k) {
            Some(t) if tys.len() == args.len() => *t,
            _ => val_type_for_store(v),
        };
        let words: u32 = extra.iter().map(|v| val_words(*v)).sum();
        self.sp = self.sp.wrapping_sub(words);
        if self.stack_overflowed() {
            return Err(Trap::StackOverflow);
        }
        let va_ptr = self.sp;
        self.sp_low = self.sp_low.min(self.sp);
        let mut a = va_ptr;
        for (k, v) in extra.iter().enumerate() {
            let t = ty(k, *v);
            self.store((Space::Dm, a), *v, t);
            a += val_words(*v);
        }
        Ok(va_ptr)
    }

    // TRLC-LINKS: REQ-TC-050
    /// The stack has grown beyond its size or into the DM globals.
    fn stack_overflowed(&self) -> bool {
        let into_globals = self.sp < self.dm_end && self.sp >= self.layout.dm_base;
        self.layout.stack_top.wrapping_sub(self.sp) > self.layout.stack_words || into_globals
    }

    // TRLC-LINKS: REQ-TC-050
    /// Runs the blocks of `f` from the entry until a return.
    fn body(&mut self, f: &Function, fr: &mut CallFrame) -> Result<Option<Val>, Trap> {
        let mut b = 0usize;
        loop {
            let blk = &f.blocks[b];
            for inst in &blk.insts {
                self.step(f, inst, fr)?;
            }
            match self.next_block(f, (b, &blk.term), fr)? {
                Flow::Next(n) => b = n,
                Flow::Ret(v) => return Ok(v),
            }
        }
    }

    // TRLC-LINKS: REQ-TC-050
    /// Runs one instruction (with the fact and lane checks when they are on).
    fn step(&mut self, f: &Function, inst: &Inst, fr: &mut CallFrame) -> Result<(), Trap> {
        if self.fuel == 0 {
            return Err(Trap::OutOfFuel);
        }
        self.fuel -= 1;
        let args: Vec<Val> = inst.args.iter().map(|v| fr.get(*v)).collect();
        let tys: Vec<Type> = inst.args.iter().map(|v| f.ty(*v)).collect();
        let cx = Step {
            inst,
            args: &args,
            tys: &tys,
        };
        self.fact_before(&cx, &fr.prov)?;
        self.lanes.before(&fr.lf, &cx).map_err(Trap::Fact)?;
        let r = self.exec(&cx, fr.va_ptr)?;
        self.fact_result(&cx, &mut fr.prov);
        self.lanes.result(&mut fr.lf, &cx);
        if let (Some(d), Some(v)) = (inst.result, r) {
            fr.regs[d.0 as usize] = Some(v);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-050
    /// Where the terminator `bt.1` of block `bt.0` goes: the next block (its parameters set),
    /// or the return.
    fn next_block(
        &mut self,
        f: &Function,
        bt: (usize, &Term),
        fr: &mut CallFrame,
    ) -> Result<Flow, Trap> {
        let (t, cond) = match bt.1 {
            Term::Ret(r) => {
                self.lanes.ret(&fr.lf, *r);
                return Ok(Flow::Ret(r.map(|v| fr.get(v))));
            }
            Term::Unreachable => return Err(Trap::Unreachable(f.name.clone())),
            Term::Open => return Err(Trap::Open(f.name.clone())),
            term => jump_target(term, fr),
        };
        let to = &f.blocks[t.block.0 as usize].params;
        self.lanes.jump(&mut fr.lf, (bt.0, cond), (t, to));
        Ok(Flow::Next(fr.jump(t, to)))
    }

    // TRLC-LINKS: REQ-TC-435
    /// Opens `f`'s frame for the fact checks: the provenance of every value, with the
    /// parameters' set from the call; empty when the checks are off.
    fn fact_enter(&mut self, f: &Function, args: &[Val]) -> Vec<Option<u32>> {
        if !self.check_facts {
            return Vec::new();
        }
        let mut prov = vec![None; f.values.len()];
        let words = pointer_words(args);
        let provs = std::mem::take(&mut self.pending_provs);
        let call = crate::facts::Call {
            depth: self.depth,
            args: &words,
            provs: &provs,
        };
        let syms = &self.symbols;
        let pv = self.facts.enter(f, &call, |n| syms.get(n).copied());
        for (p, t) in f.params().iter().zip(pv) {
            prov[p.0 as usize] = t;
        }
        prov
    }

    // TRLC-LINKS: REQ-TC-436
    /// Opens `f`'s frame for the lane check (empty when it is off).
    fn lane_enter(&mut self, f: &Function, args: &[Val]) -> crate::lanecheck::Frame {
        if !self.check_facts {
            return crate::lanecheck::Frame::default();
        }
        let words = pointer_words(args);
        let syms = &self.symbols;
        self.lanes
            .enter(f, (&words, self.depth), |n| syms.get(n).copied())
    }

    // TRLC-LINKS: REQ-TC-435
    /// Fact checks before an instruction: the access rules of loads and stores, and the
    /// provenance of a call's arguments. Nothing when the checks are off.
    fn fact_before(&mut self, cx: &Step, prov: &[Option<u32>]) -> Result<(), Trap> {
        if !self.check_facts {
            return Ok(());
        }
        let of = |v: &Value| prov[v.0 as usize];
        match cx.inst.op {
            Opcode::Load => self.fact_load(cx, prov),
            Opcode::Store => self.fact_store(cx, prov),
            Opcode::Call => {
                self.pending_provs = cx.inst.args.iter().map(of).collect();
                Ok(())
            }
            Opcode::CallInd => {
                self.pending_provs = cx.inst.args[1..].iter().map(of).collect();
                Ok(())
            }
            _ => Ok(()),
        }
    }

    // TRLC-LINKS: REQ-TC-435
    /// The access through a pointer argument `cx.args[0]` of `words` words.
    fn fact_access(cx: &Step, prov: &[Option<u32>], words: u32) -> Option<crate::facts::Access> {
        let Type::Ptr(space) = cx.tys[0] else {
            return None;
        };
        Some(crate::facts::Access {
            space,
            addr: cx.args[0].w(),
            words,
            prov: prov[cx.inst.args[0].0 as usize],
            store: cx.inst.op == Opcode::Store,
        })
    }

    // ENGMODEL-LINKS: SM-TC-RING-GUARD-CHECK, STATE-RGC-RUNNING, EVT-SM-RGC-LOAD
    // TRLC-LINKS: REQ-TC-435, REQ-TC-362
    /// Fact checks of a load: the access rules and the ring guard words.
    fn fact_load(&self, cx: &Step, prov: &[Option<u32>]) -> Result<(), Trap> {
        let words = cx.inst.ty.map_or(1, |t| t.words());
        let Some(x) = Self::fact_access(cx, prov, words) else {
            return Ok(());
        };
        let broken = |e: crate::facts::Broken| Trap::Fact(e.0);
        self.facts.access(&x).map_err(broken)?;
        let m = match x.space {
            Space::Dm => &self.dm,
            Space::Pm => &self.pm,
        };
        self.facts
            .guard_read(x.space, x.addr, |a| m.read(a))
            .map_err(broken)?;
        if !self.facts.has_ranges() {
            return Ok(());
        }
        let w: Vec<u32> = (0..words).map(|k| m.read(x.addr.wrapping_add(k))).collect();
        self.facts
            .range_words((x.space, x.addr), &w, false)
            .map_err(broken)
    }

    // TRLC-LINKS: REQ-TC-435
    /// Fact checks of a store: the access rules, and the provenance of a stored pointer.
    fn fact_store(&mut self, cx: &Step, prov: &[Option<u32>]) -> Result<(), Trap> {
        let Some(x) = Self::fact_access(cx, prov, cx.tys[1].words()) else {
            return Ok(());
        };
        self.facts.access(&x).map_err(|e| Trap::Fact(e.0))?;
        let (w, n) = store_words(cx.tys[1], cx.args[1]);
        self.facts
            .range_words((x.space, x.addr), &w[..n], true)
            .map_err(|e| Trap::Fact(e.0))?;
        let vp = match cx.tys[1] {
            Type::Ptr(_) | Type::Circ(_) => prov[cx.inst.args[1].0 as usize],
            _ => None,
        };
        self.facts.store_ptr(x.space, x.addr, vp);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-435
    /// Records the provenance of an instruction's result (fact checks only).
    fn fact_result(&self, cx: &Step, prov: &mut [Option<u32>]) {
        if let Some(d) = cx.inst.result.filter(|_| !prov.is_empty()) {
            prov[d.0 as usize] = self.fact_prov(cx, prov);
        }
    }

    // TRLC-LINKS: REQ-TC-435
    /// The provenance of an instruction's result.
    fn fact_prov(&self, cx: &Step, prov: &[Option<u32>]) -> Option<u32> {
        let p = |k: usize| cx.inst.args.get(k).and_then(|v| prov[v.0 as usize]);
        match cx.inst.op {
            Opcode::PtrAdd | Opcode::CircNew | Opcode::CircAdd | Opcode::CircPtr => p(0),
            Opcode::Select => p(if cx.args[0].w() & 1 == 1 { 1 } else { 2 }),
            Opcode::Load => match (cx.tys[0], cx.inst.ty) {
                (Type::Ptr(s), Some(Type::Ptr(_) | Type::Circ(_))) => {
                    self.facts.load_ptr(s, cx.args[0].w())
                }
                _ => None,
            },
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-050
    /// Executes one instruction; its result, if any.
    fn exec(&mut self, cx: &Step, va_ptr: u32) -> Result<Option<Val>, Trap> {
        use Opcode::*;
        match cx.inst.op {
            Const | Addr | Stack => self.exec_leaf(cx.inst).map(Some),
            Load | Store => self.exec_mem(cx),
            CircNew | CircAdd | CircPtr => Ok(Some(circ_op(cx.inst.op, cx.args))),
            Call | CallInd => self.exec_call(cx),
            Intrin => self.exec_intrin(cx, va_ptr),
            _ => {
                let rt = cx.inst.ty.unwrap_or(Type::I32);
                Ok(Some(eval_pure(cx.inst, (cx.args, cx.tys), rt)))
            }
        }
    }

    // TRLC-LINKS: REQ-TC-050
    /// `const`, `addr` and `stack`.
    fn exec_leaf(&mut self, i: &Inst) -> Result<Val, Trap> {
        match i.op {
            Opcode::Const => Ok(const_val(i)),
            Opcode::Addr => {
                let (s, o) = match &i.imm {
                    Imm::Sym(s, o) => (s, *o),
                    _ => unreachable!(),
                };
                let a = self
                    .addr_of(s)
                    .ok_or_else(|| Trap::UnknownSymbol(s.clone()))?;
                Ok(Val::W(a.wrapping_add(o as u32)))
            }
            _ => self.stack_alloc(i),
        }
    }

    // TRLC-LINKS: REQ-TC-050
    /// `stack N`: N words below the stack pointer.
    fn stack_alloc(&mut self, i: &Inst) -> Result<Val, Trap> {
        let n = match i.imm {
            Imm::Int(n) => n as u32,
            _ => 0,
        };
        self.sp = self.sp.wrapping_sub(n);
        if i.flags.al {
            // `stack.al`: an even address (the stack grows downwards).
            self.sp &= !1;
        }
        if self.stack_overflowed() {
            return Err(Trap::StackOverflow);
        }
        self.sp_low = self.sp_low.min(self.sp);
        Ok(Val::W(self.sp))
    }

    // TRLC-LINKS: REQ-TC-050
    /// `load` (its value) and `store` (none).
    /// An access marked `.al` at an odd address is a trap: the compiled code reads the long
    /// word at the even address below it (REQ-TC-1524).
    fn exec_mem(&mut self, cx: &Step) -> Result<Option<Val>, Trap> {
        let Type::Ptr(s) = cx.tys[0] else {
            unreachable!()
        };
        let a = cx.args[0].w();
        let store = cx.inst.op == Opcode::Store;
        let ty = if store {
            cx.tys[1]
        } else {
            cx.inst.ty.unwrap()
        };
        self.touch((s, a), ty.words(), store);
        if cx.inst.flags.al && a & 1 == 1 {
            return Err(Trap::Misaligned(a));
        }
        let word = store.then(|| cx.args[1]);
        if let Some(x) = self.ask_device(a, ty, word) {
            return Ok((!store).then_some(Val::W(x)));
        }
        let Some(value) = word else {
            return Ok(Some(self.load(s, a, ty)));
        };
        self.store((s, a), value, ty);
        Ok(None)
    }

    // TRLC-LINKS: REQ-TC-050
    /// Notes the `words` words from address `a` of space `s` as stored or loaded, if somebody
    /// wants to know.
    fn touch(&mut self, (s, a): (Space, u32), words: u32, store: bool) {
        let Some(t) = &mut self.touched else { return };
        let set = if store { &mut t.stored } else { &mut t.loaded };
        set.extend((0..words).map(|k| (s, a.wrapping_add(k))));
    }

    // TRLC-LINKS: REQ-TC-050
    /// What the device says to an access of type `ty` at `a` (`stored`: the value of a store).
    /// It has words only.
    fn ask_device(&mut self, a: u32, ty: Type, stored: Option<Val>) -> Option<u32> {
        let ask = self.device.as_mut().filter(|_| ty.words() == 1)?;
        ask(a, stored.map(|v| v.w()))
    }

    // TRLC-LINKS: REQ-TC-050
    /// `call` and `calli`.
    fn exec_call(&mut self, cx: &Step) -> Result<Option<Val>, Trap> {
        let a = cx.args;
        if cx.inst.op == Opcode::CallInd {
            self.pending_tys = cx.tys[1..].to_vec();
            return self.call_indirect(a);
        }
        self.pending_tys = cx.tys.to_vec();
        let name = match &cx.inst.imm {
            Imm::Sym(s, _) => s.clone(),
            _ => unreachable!(),
        };
        self.call(&name, a)
    }

    // TRLC-LINKS: REQ-TC-050
    /// `calli`: the function at the address `a[0]`, or the hook of the extern there.
    fn call_indirect(&mut self, a: &[Val]) -> Result<Option<Val>, Trap> {
        let addr = a[0].w();
        if let Some(&fi) = self.func_at.get(&addr) {
            return self.run(fi, &a[1..], a.len() - 1);
        }
        let name = self
            .symbols
            .iter()
            .find(|(_, v)| v.1 == addr && v.0 == Space::Pm)
            .map(|(k, _)| k.clone());
        match name {
            Some(n) => self.call(&n, &a[1..]),
            None => Err(Trap::BadIndirectCall(addr)),
        }
    }

    // TRLC-LINKS: REQ-TC-050
    /// `intrin "name"(..)`.
    fn exec_intrin(&mut self, cx: &Step, va_ptr: u32) -> Result<Option<Val>, Trap> {
        let a = cx.args;
        let name = match &cx.inst.imm {
            Imm::Name(n) => n.as_str(),
            _ => unreachable!(),
        };
        match name {
            "nop" | "idle" => Ok(None),
            "va.start" => Ok(Some(Val::W(va_ptr))),
            "sysreg.read" => Ok(Some(Val::W(*self.sysregs.get(&a[0].w()).unwrap_or(&0)))),
            "sysreg.write" => {
                self.sysregs.insert(a[0].w(), a[1].w());
                Ok(None)
            }
            _ => self.intrin_hook(name, a),
        }
    }

    // TRLC-LINKS: REQ-TC-050
    /// `trap`, or an intrinsic a host hook implements.
    fn intrin_hook(&mut self, name: &str, a: &[Val]) -> Result<Option<Val>, Trap> {
        if name == "trap" {
            return Err(Trap::Intrinsic("trap".into()));
        }
        if self.hooks.contains_key(name) {
            return self.call(name, a);
        }
        Err(Trap::Intrinsic(name.to_string()))
    }
}

// TRLC-LINKS: REQ-TC-435, REQ-TC-436
/// The arguments as words, for checks that read only the pointers among them: values of more
/// than one word (64-bit, 40-bit float) count as 0.
fn pointer_words(args: &[Val]) -> Vec<u32> {
    let word = |v: &Val| if let Val::W(x) = v { *x } else { 0 };
    args.iter().map(word).collect()
}

/// The registers of a running call, the provenance of its values (fact checks), its lane
/// check frame and its variadic argument address.
struct CallFrame {
    regs: Vec<Option<Val>>,
    prov: Vec<Option<u32>>,
    lf: crate::lanecheck::Frame,
    va_ptr: u32,
}

impl CallFrame {
    // TRLC-LINKS: REQ-TC-050
    /// The value of `v` (0 if never set).
    fn get(&self, v: Value) -> Val {
        self.regs[v.0 as usize].unwrap_or(Val::W(0))
    }
    // TRLC-LINKS: REQ-TC-050
    /// Passes the arguments of `t` to the target's parameters `to`; returns the target.
    fn jump(&mut self, t: &Target, to: &[Value]) -> usize {
        let vals: Vec<Val> = t.args.iter().map(|v| self.get(*v)).collect();
        pass_prov(&mut self.prov, t, to);
        for (p, v) in to.iter().zip(vals) {
            self.regs[p.0 as usize] = Some(v);
        }
        t.block.0 as usize
    }
}

/// Where a block goes.
enum Flow {
    Next(usize),
    Ret(Option<Val>),
}

// TRLC-LINKS: REQ-TC-050
/// The target of a branch or switch terminator, and the value it tests.
fn jump_target<'t>(term: &'t Term, fr: &CallFrame) -> (&'t Target, Option<&'t Value>) {
    match term {
        Term::CondBr(c, x, y) => (if fr.get(*c).w() & 1 == 1 { x } else { y }, Some(c)),
        Term::Switch(v, d, cs) => {
            let k = fr.get(*v).w();
            let t = cs.iter().find(|(c, _)| *c as u32 == k).map_or(d, |c| &c.1);
            (t, Some(v))
        }
        Term::Br(t) => (t, None),
        _ => unreachable!("returns are handled by next_block"),
    }
}

// TRLC-LINKS: REQ-TC-050
/// The value of a `const` of its result type.
fn const_val(i: &Inst) -> Val {
    let n = match i.imm {
        Imm::Int(n) => n,
        _ => 0,
    };
    match i.ty.unwrap() {
        Type::I64 | Type::U64 | Type::F64 => Val::D(n as u64),
        // (a native 40-bit word is a double word here as its float is: Interp::store)
        Type::F40 | Type::N40 => Val::D(n as u64 & 0xFF_FFFF_FFFF),
        Type::I1 => Val::W(n as u32 & 1),
        _ => Val::W(n as u32),
    }
}

// TRLC-LINKS: REQ-TC-050
/// The parts (pointer, base, length) of a circular buffer value.
fn circ_parts(v: Val) -> (u32, u32, u32) {
    match v {
        Val::C { ptr, base, len } => (ptr, base, len),
        _ => unreachable!(),
    }
}

// TRLC-LINKS: REQ-TC-050
/// `circ.new`, `circ.add` and `circ.ptr`.
fn circ_op(op: Opcode, a: &[Val]) -> Val {
    match op {
        Opcode::CircNew => Val::C {
            base: a[0].w(),
            len: a[1].w(),
            ptr: a[2].w(),
        },
        Opcode::CircAdd => {
            let (ptr, base, len) = circ_parts(a[0]);
            Val::C {
                ptr: circ_add(ptr, a[1].w() as i32, (base, len)),
                base,
                len,
            }
        }
        _ => Val::W(circ_parts(a[0]).0),
    }
}

// TRLC-LINKS: REQ-TC-050
fn val_words(v: Val) -> u32 {
    match v {
        Val::W(_) => 1,
        Val::D(_) | Val::V(..) => 2,
        Val::A(_) | Val::C { .. } => 3,
    }
}

// TRLC-LINKS: REQ-TC-050
fn val_type_for_store(v: Val) -> Type {
    match v {
        Val::W(_) => Type::I32,
        Val::D(_) => Type::I64,
        Val::A(_) => Type::Acc,
        Val::C { .. } => Type::Circ(Space::Dm),
        Val::V(..) => Type::V2(Scalar::I32),
    }
}

// TRLC-LINKS: REQ-TC-050
/// Circular-buffer post-modify (PGR 6-22) of index `i` by `m` in the buffer `bl` (base B,
/// length L): with a positive step, wrap down by L when the new index reaches B + L; with a
/// negative step, wrap up by L when it falls below B. L = 0 disables wrapping.
pub fn circ_add(i: u32, m: i32, bl: (u32, u32)) -> u32 {
    let n = i as i64 + m as i64;
    if bl.1 == 0 {
        return n as u32;
    }
    let (b, l) = (bl.0 as i64, bl.1 as i64);
    let r = if m >= 0 {
        if n >= b + l {
            n - l
        } else {
            n
        }
    } else if n < b {
        n + l
    } else {
        n
    };
    r as u32
}

// TRLC-LINKS: REQ-TC-050
/// Evaluates a pure (memory-free) instruction with the operand values and types `ops`
/// (`(values, types)`) and the result type `rt`. Also used for constant folding.
pub fn eval_pure(i: &Inst, ops: (&[Val], &[Type]), rt: Type) -> Val {
    use Opcode::*;
    let (a, tys) = ops;
    match i.op {
        VSplat | VBuild | VGet => vector_op(i, a),
        Select | Cmp | Conv | Bitcast => choice_op(i, ops, rt),
        // As in `Interp::exec` (constant folding of constant pointers plus offsets).
        PtrAdd => Val::W(a[0].w().wrapping_add(a[1].w())),
        PtrDiff => Val::W(a[0].w().wrapping_sub(a[1].w())),
        AccZero | AccMac | AccRnd | AccSat | AccGet => acc_op(i, a),
        _ => lanewise(i, (a, tys), rt),
    }
}

// TRLC-LINKS: REQ-TC-050
/// `vsplat`, `vbuild` and `vget`.
fn vector_op(i: &Inst, a: &[Val]) -> Val {
    match (i.op, a[0], &i.imm) {
        (Opcode::VSplat, _, _) => Val::V(a[0].w(), a[0].w()),
        (Opcode::VBuild, _, _) => Val::V(a[0].w(), a[1].w()),
        (_, Val::V(x, _), Imm::Int(0)) => Val::W(x),
        (_, Val::V(_, y), _) => Val::W(y),
        _ => unreachable!(),
    }
}

// TRLC-LINKS: REQ-TC-050
/// `select`, `cmp`, `conv` and `bitcast`.
fn choice_op(i: &Inst, (a, tys): (&[Val], &[Type]), rt: Type) -> Val {
    match i.op {
        Opcode::Select => a[if a[0].w() & 1 == 1 { 1 } else { 2 }],
        Opcode::Cmp => {
            let c = match i.imm {
                Imm::Cond(c) => c,
                _ => unreachable!(),
            };
            Val::W(compare(c, (a[0], a[1]), tys[0]) as u32)
        }
        Opcode::Conv => convert(a[0], tys[0], rt),
        _ => a[0],
    }
}

// TRLC-LINKS: REQ-TC-050
/// The accumulator operations.
fn acc_op(i: &Inst, a: &[Val]) -> Val {
    if i.op == Opcode::AccZero {
        return Val::A(Acc::ZERO);
    }
    let (acc, f) = match a[0] {
        Val::A(acc) => (acc, mulfmt(i)),
        _ => unreachable!(),
    };
    match i.op {
        Opcode::AccMac => Val::A(arith::mac(
            acc,
            (a[1].w(), a[2].w()),
            arith::MacOp::new(f, i.flags.sub, i.flags.rnd),
        )),
        Opcode::AccRnd => Val::A(arith::acc_rnd(acc, f)),
        Opcode::AccSat => Val::A(arith::acc_sat(acc, f)),
        _ => Val::W(arith::acc_extract(acc, f)),
    }
}

// TRLC-LINKS: REQ-TC-050
/// A scalar operation, or one on each lane of a two-lane vector.
fn lanewise(i: &Inst, (a, tys): (&[Val], &[Type]), rt: Type) -> Val {
    let Type::V2(s) = rt else {
        return scalar_op(i, a, rt);
    };
    let lane = |k: usize| -> Vec<Val> {
        a.iter()
            .map(|v| match v {
                Val::V(x, y) => Val::W(if k == 0 { *x } else { *y }),
                w => *w,
            })
            .collect()
    };
    let _ = tys;
    let x = scalar_op(i, &lane(0), s.ty()).w();
    let y = scalar_op(i, &lane(1), s.ty()).w();
    Val::V(x, y)
}

// TRLC-LINKS: REQ-TC-050
fn mulfmt(i: &Inst) -> MulFmt {
    match i.imm {
        Imm::Mul(m) => m,
        _ => MulFmt::SSF,
    }
}

// TRLC-LINKS: REQ-TC-050
fn fract_fmt(t: Type) -> MulFmt {
    if t == Type::UQ32 {
        MulFmt::UUF
    } else {
        MulFmt::SSF
    }
}

// TRLC-LINKS: REQ-TC-050
/// A scalar operation of result type `t`.
fn scalar_op(i: &Inst, a: &[Val], t: Type) -> Val {
    match t {
        Type::I32 | Type::U32 | Type::Q31 | Type::UQ32 | Type::I1 => Val::W(word_op(i, a, t)),
        Type::Ptr(_) => a[0],
        Type::I64 | Type::U64 => Val::D(dword_op(i, a, t)),
        Type::F32 | Type::F40 => float_op(i, a, t),
        Type::F64 => f64_op(i, a),
        _ => unreachable!("{:?} on {}", i.op, t),
    }
}

/// The operands and modifiers of a 32-bit integer or fractional operation.
#[derive(Clone, Copy)]
struct W32 {
    x: u32,
    y: u32,
    t: Type,
    signed: bool,
    sat: bool,
    rnd: bool,
}

// TRLC-LINKS: REQ-TC-050
/// A 32-bit integer, fractional or i1 operation (i1 results keep their low bit).
fn word_op(i: &Inst, a: &[Val], t: Type) -> u32 {
    use Opcode::*;
    let c = W32 {
        x: a[0].w(),
        y: a.get(1).map_or(0, |v| v.w()),
        t,
        signed: matches!(t, Type::I32 | Type::Q31),
        sat: i.flags.sat,
        rnd: i.flags.rnd,
    };
    let r = match i.op {
        Add | Sub | Neg | Abs => w32_alu(i.op, c),
        Mul | Div | Rem => w32_mul_div(i.op, c),
        Min | Max | Clip => w32_min_max(i.op, c),
        And | Or | Xor | Not => w32_logic(i.op, c),
        Shl | Shr | Rotl | Clz => w32_shift(i.op, c),
        _ => unreachable!("{:?} on {}", i.op, t),
    };
    mask_i1(r, t)
}

// TRLC-LINKS: REQ-TC-050
/// An i1 result keeps its low bit.
fn mask_i1(r: u32, t: Type) -> u32 {
    if t == Type::I1 {
        r & 1
    } else {
        r
    }
}

// TRLC-LINKS: REQ-TC-050
/// `add`, `sub` (unsigned saturating with `.sat` on u32/uq32), `neg` and `abs`.
fn w32_alu(op: Opcode, c: W32) -> u32 {
    let add = op == Opcode::Add;
    match op {
        Opcode::Neg => arith::neg(c.x, c.sat),
        Opcode::Abs => arith::abs(c.x, c.sat),
        _ if c.sat && matches!(c.t, Type::U32 | Type::UQ32) => {
            if add {
                c.x.saturating_add(c.y)
            } else {
                c.x.saturating_sub(c.y)
            }
        }
        _ if add => arith::add(c.x, c.y, c.sat),
        _ => arith::sub(c.x, c.y, c.sat),
    }
}

// TRLC-LINKS: REQ-TC-050
/// `mul` (the multiplier for fractional types), `div` and `rem`.
fn w32_mul_div(op: Opcode, c: W32) -> u32 {
    if op == Opcode::Mul {
        return w32_mul(c);
    }
    let (q, r) = if c.signed {
        arith::sdiv(c.x, c.y)
    } else {
        arith::udiv(c.x, c.y)
    };
    if op == Opcode::Div {
        q
    } else {
        r
    }
}

// TRLC-LINKS: REQ-TC-050
/// `mul`: wrapping for integers, the (saturating) fractional multiply for q31/uq32.
fn w32_mul(c: W32) -> u32 {
    if !c.t.is_fract() {
        return c.x.wrapping_mul(c.y);
    }
    let f = fract_fmt(c.t);
    if c.sat {
        arith::mul32_sat((c.x, c.y), f, c.rnd)
    } else {
        arith::mul32((c.x, c.y), f, c.rnd)
    }
}

// TRLC-LINKS: REQ-TC-050
/// `min`, `max` and `clip`.
fn w32_min_max(op: Opcode, c: W32) -> u32 {
    if op == Opcode::Clip {
        return arith::clip(c.x, c.y);
    }
    match (c.signed, op == Opcode::Min) {
        (true, true) => arith::min(c.x, c.y),
        (true, false) => arith::max(c.x, c.y),
        (false, true) => c.x.min(c.y),
        (false, false) => c.x.max(c.y),
    }
}

// TRLC-LINKS: REQ-TC-050
/// `and`, `or`, `xor` and `not` (on i1: of the low bit).
fn w32_logic(op: Opcode, c: W32) -> u32 {
    match op {
        Opcode::And => c.x & c.y,
        Opcode::Or => c.x | c.y,
        Opcode::Xor => c.x ^ c.y,
        _ if c.t == Type::I1 => c.x ^ 1,
        _ => !c.x,
    }
}

// TRLC-LINKS: REQ-TC-050
/// `shl`, `shr` (arithmetic when signed), `rotl` and `clz`.
fn w32_shift(op: Opcode, c: W32) -> u32 {
    match op {
        Opcode::Shl => arith::lshift(c.x, c.y as i32),
        Opcode::Shr if c.signed => arith::ashift(c.x, (c.y as i32).wrapping_neg()),
        Opcode::Shr => arith::lshift(c.x, (c.y as i32).wrapping_neg()),
        Opcode::Rotl => arith::rot(c.x, c.y as i32),
        _ => arith::leftz(c.x),
    }
}

// TRLC-LINKS: REQ-TC-050
/// A 64-bit integer operation.
fn dword_op(i: &Inst, a: &[Val], t: Type) -> u64 {
    use Opcode::*;
    let x = a[0].d();
    let y = second_dword(a);
    let signed = t == Type::I64;
    match i.op {
        Add | Sub | Mul | Neg | Abs => d64_alu(i.op, (x, y)),
        Div | Rem => d64_div(i.op, (x, y), signed),
        Min | Max => d64_min_max(i.op, (x, y), signed),
        And | Or | Xor | Not => d64_logic(i.op, (x, y)),
        Shl | Shr => d64_shift(i.op, (x, y), signed),
        _ => unreachable!("{:?} on {}", i.op, t),
    }
}

// TRLC-LINKS: REQ-TC-050
/// The second operand of a 64-bit operation (a shift count is a word), 0 without one.
fn second_dword(a: &[Val]) -> u64 {
    match a.get(1) {
        Some(Val::D(d)) => *d,
        Some(Val::W(w)) => *w as u64,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-050
fn d64_alu(op: Opcode, (x, y): (u64, u64)) -> u64 {
    match op {
        Opcode::Add => x.wrapping_add(y),
        Opcode::Sub => x.wrapping_sub(y),
        Opcode::Mul => x.wrapping_mul(y),
        Opcode::Neg => x.wrapping_neg(),
        _ => (x as i64).wrapping_abs() as u64,
    }
}

// TRLC-LINKS: REQ-TC-050
fn d64_div(op: Opcode, (x, y): (u64, u64), signed: bool) -> u64 {
    let (q, r) = if signed {
        arith::sdiv64(x, y)
    } else {
        arith::udiv64(x, y)
    };
    if op == Opcode::Div {
        q
    } else {
        r
    }
}

// TRLC-LINKS: REQ-TC-050
fn d64_min_max(op: Opcode, (x, y): (u64, u64), signed: bool) -> u64 {
    match (signed, op == Opcode::Min) {
        (true, true) => (x as i64).min(y as i64) as u64,
        (true, false) => (x as i64).max(y as i64) as u64,
        (false, true) => x.min(y),
        (false, false) => x.max(y),
    }
}

// TRLC-LINKS: REQ-TC-050
fn d64_logic(op: Opcode, (x, y): (u64, u64)) -> u64 {
    match op {
        Opcode::And => x & y,
        Opcode::Or => x | y,
        Opcode::Xor => x ^ y,
        _ => !x,
    }
}

// TRLC-LINKS: REQ-TC-050
fn d64_shift(op: Opcode, (x, y): (u64, u64), signed: bool) -> u64 {
    match (op, signed) {
        (Opcode::Shl, _) => x << (y & 63),
        (_, true) => ((x as i64) >> (y & 63)) as u64,
        _ => x >> (y & 63),
    }
}

// TRLC-LINKS: REQ-TC-050
/// An f32 or f40 operation.
fn float_op(i: &Inst, a: &[Val], t: Type) -> Val {
    if t == Type::F40 {
        return Val::D(f40_op(i, a));
    }
    Val::W(f32_val_op(i, a))
}

// TRLC-LINKS: REQ-TC-050
/// An f32 operation in the ABI mode (32-bit boundary, round to nearest).
fn f32_val_op(i: &Inst, a: &[Val]) -> u32 {
    use Opcode::*;
    let x = a[0].w();
    let y = a.get(1).map_or(0, |v| v.w());
    let (x40, y40) = (arith::f32_to_40(x), arith::f32_to_40(y));
    match i.op {
        Add | Sub | Mul | Div => f32op(x, y, f32_arith_fn(i)),
        Neg | Abs | Min | Max | Copysign => {
            arith::f40_to_32(sign_op(i.op, (x40, y40), Boundary::B32))
        }
        Scalb => arith::f40_to_32(arith::fscalb(x40, y as i32, M32)),
        Sqrt => arith::f40_to_32(arith::fsqrt(x40, M32)),
        Clip => f32_clip(x40, y40),
        _ => unreachable!("{:?} on f32", i.op),
    }
}

// TRLC-LINKS: REQ-TC-050
/// The rounded arithmetic of `add`, `sub`, `mul` and `div` (`div.fast`: the reciprocal
/// sequence).
fn f32_arith_fn(i: &Inst) -> fn(u64, u64, FMode) -> u64 {
    match i.op {
        Opcode::Add => arith::fadd,
        Opcode::Sub => arith::fsub,
        Opcode::Mul => arith::fmul,
        _ if i.flags.fast => arith::fdiv_fast,
        _ => arith::fdiv,
    }
}

// TRLC-LINKS: REQ-TC-050
/// CLIP Fx BY Fy (PGR 11-48): |Fx| < |Fy| ? Fx : copysign(|Fy|, Fx).
fn f32_clip(x40: u64, y40: u64) -> u32 {
    let b = Boundary::B32;
    let ay = arith::fabs(y40, b);
    match arith::fcmp(arith::fabs(x40, b), ay, b) {
        None => arith::NAN40 as u32,
        Some(std::cmp::Ordering::Less) => arith::f40_to_32(arith::fpass(x40, b)),
        _ => arith::f40_to_32(arith::fcopysign(ay, x40, b)),
    }
}

// TRLC-LINKS: REQ-TC-050
/// `neg`, `abs`, `min`, `max` and `copysign` of 40-bit values at boundary `b`.
fn sign_op(op: Opcode, (x, y): (u64, u64), b: Boundary) -> u64 {
    match op {
        Opcode::Neg => arith::fneg(x, b),
        Opcode::Abs => arith::fabs(x, b),
        Opcode::Min => arith::fmin(x, y, b),
        Opcode::Max => arith::fmax(x, y, b),
        _ => arith::fcopysign(x, y, b),
    }
}

// TRLC-LINKS: REQ-TC-050
/// An f40 operation in the extended mode.
fn f40_op(i: &Inst, a: &[Val]) -> u64 {
    use Opcode::*;
    let x = a[0].d();
    let y = a.get(1).map_or(0, |v| v.d());
    match i.op {
        Add | Sub | Mul | Div | Sqrt => f40_arith(i.op, (x, y)),
        Neg | Abs | Min | Max | Copysign => sign_op(i.op, (x, y), Boundary::B40),
        _ => unreachable!("{:?} on f40", i.op),
    }
}

// TRLC-LINKS: REQ-TC-050
fn f40_arith(op: Opcode, (x, y): (u64, u64)) -> u64 {
    match op {
        Opcode::Add => arith::fadd(x, y, M40),
        Opcode::Sub => arith::fsub(x, y, M40),
        Opcode::Mul => arith::fmul(x, y, M40),
        Opcode::Div => arith::fdiv(x, y, M40),
        _ => arith::fsqrt(x, M40),
    }
}

// TRLC-LINKS: REQ-TC-094
/// A `double` operation: the target's model (crate::dpplus) where it differs, else IEEE
/// binary64 as the soft-double helpers compute it.
fn f64_op(i: &Inst, a: &[Val]) -> Val {
    if let Some(v) = crate::dpplus::op(i.op, a) {
        return v;
    }
    let (b0, b1) = (a[0].d(), a.get(1).map_or(0, |v| v.d()));
    if let Some(r) = f64_sign_op(i.op, b0, b1) {
        return Val::D(r);
    }
    let f = F64_OPS
        .iter()
        .find(|e| e.0 == i.op)
        .unwrap_or_else(|| unreachable!("{:?} on f64", i.op))
        .1;
    Val::D(arith::f64_canon(f(host_f64(b0), host_f64(b1))))
}

// TRLC-LINKS: REQ-TC-094
/// Sign operations on `double` bits (no rounding, NaNs kept).
fn f64_sign_op(op: Opcode, a: u64, b: u64) -> Option<u64> {
    const S: u64 = 1 << 63;
    match op {
        Opcode::Neg => Some(a ^ S),
        Opcode::Abs => Some(a & !S),
        Opcode::Copysign => Some((a & !S) | (b & S)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-094
/// MIN/MAX of `double`: a NaN operand gives NaN; `x` only when strictly smaller (larger), so
/// equal operands (+0 and -0) give `y`, as the soft-double helpers do.
fn f64_pick(x: f64, y: f64, max: bool) -> f64 {
    let x_wins = if max { x > y } else { x < y };
    if x.is_nan() || y.is_nan() {
        f64::NAN
    } else if x_wins {
        x
    } else {
        y
    }
}

/// IEEE `double` arithmetic of the host (canonicalised by [`arith::f64_canon`]).
type F64Fn = fn(f64, f64) -> f64;
const F64_OPS: [(Opcode, F64Fn); 7] = [
    (Opcode::Add, |x, y| x + y),
    (Opcode::Sub, |x, y| x - y),
    (Opcode::Mul, |x, y| x * y),
    (Opcode::Div, |x, y| x / y),
    (Opcode::Min, |x, y| f64_pick(x, y, false)),
    (Opcode::Max, |x, y| f64_pick(x, y, true)),
    (Opcode::Sqrt, |x, _| x.sqrt()),
];

// TRLC-LINKS: REQ-TC-094
/// Compare semantics (see [`Cond`]) of `xy` of type `t`.
pub fn compare(c: Cond, xy: (Val, Val), t: Type) -> bool {
    use std::cmp::Ordering;
    match ordering(xy, t) {
        None => c == Cond::Ne,
        Some(o) => match c {
            Cond::Eq => o == Ordering::Equal,
            Cond::Ne => o != Ordering::Equal,
            Cond::Lt => o == Ordering::Less,
            Cond::Le => o != Ordering::Greater,
            Cond::Gt => o == Ordering::Greater,
            Cond::Ge => o != Ordering::Less,
        },
    }
}

// TRLC-LINKS: REQ-TC-050
/// The order of `(x, y)` of an integer type (none for other types).
fn int_ordering((x, y): (Val, Val), t: Type) -> Option<std::cmp::Ordering> {
    match t {
        Type::I32 | Type::Q31 => Some((x.w() as i32).cmp(&(y.w() as i32))),
        Type::I1 | Type::U32 | Type::UQ32 | Type::Ptr(_) => Some(x.w().cmp(&y.w())),
        Type::I64 => Some((x.d() as i64).cmp(&(y.d() as i64))),
        Type::U64 => Some(x.d().cmp(&y.d())),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-094
/// The order of `(x, y)` of type `t`; none when unordered (a NaN) or not comparable.
fn ordering((x, y): (Val, Val), t: Type) -> Option<std::cmp::Ordering> {
    match t {
        Type::F32 => arith::fcmp(
            arith::f32_to_40(x.w()),
            arith::f32_to_40(y.w()),
            Boundary::B32,
        ),
        Type::F40 => arith::fcmp(x.d(), y.d(), Boundary::B40),
        Type::F64 => crate::dpplus::compare(x.d(), y.d())
            .unwrap_or_else(|| host_f64(x.d()).partial_cmp(&host_f64(y.d()))),
        _ => int_ordering((x, y), t),
    }
}

const TWO31_F32: u32 = 0x4F00_0000;

// TRLC-LINKS: REQ-TC-050
/// Rounds an exact integer magnitude to the format of `m` (one correct rounding: for the
/// 32-bit boundary this equals FLOAT, exact for 32-bit integers, followed by RND).
fn int_to_f40(neg: bool, mag: u64, m: FMode) -> u64 {
    arith::round_to(arith::exact(neg, mag as u128, 0), m)
}

// TRLC-LINKS: REQ-TC-094
/// f64 to f32/f40 in the SHARC format: round with unbounded exponent, flush tiny results.
fn f64_to_f40(b: u64, m: FMode) -> u64 {
    let neg = b >> 63 == 1;
    let e = ((b >> 52) & 0x7FF) as i32;
    let f = b & ((1u64 << 52) - 1);
    let sign = (neg as u64) << 39;
    if e == 0x7FF {
        return if f == 0 {
            sign | (0xFFu64 << 31)
        } else {
            arith::NAN40
        };
    }
    if e == 0 {
        // Subnormal doubles are far below the float range.
        return sign;
    }
    let sig = (f | (1u64 << 52)) as u128;
    // Build through fadd of an exact value: reuse fscalb on a 40-bit rounded mantissa would
    // double-round, so round directly here.
    arith::round_to(arith::exact(neg, sig, e - 1023 - 52), m)
}

// TRLC-LINKS: REQ-TC-094
/// SHARC float (40-bit pattern, already in the given boundary) to binary64, exact.
fn f40_to_f64(v: u64, b: Boundary) -> u64 {
    let v = v & if b == Boundary::B32 {
        0xFF_FFFF_FF00
    } else {
        0xFF_FFFF_FFFF
    };
    let neg = (v >> 39) & 1;
    let e = (v >> 31) & 0xFF;
    let f = v & 0x7FFF_FFFF;
    let s = neg << 63;
    match e {
        0 => s,
        255 if f == 0 => s | (0x7FFu64 << 52),
        255 => arith::F64_NAN,
        _ => s | ((e + 1023 - 127) << 52) | (f << 21),
    }
}

// TRLC-LINKS: REQ-TC-094
/// f32 to f64 under the target's model (crate::dpplus), else exactly.
fn f32_to_f64(w: u32) -> u64 {
    crate::dpplus::conv_from_f32(w)
        .unwrap_or_else(|| f40_to_f64(arith::f32_to_40(w), Boundary::B32))
}

// TRLC-LINKS: REQ-TC-094
/// f64 to f32 under the target's model, else as [`f64_to_f40`].
fn f64_to_f32(b: u64) -> u32 {
    crate::dpplus::conv_to_f32(b).unwrap_or_else(|| arith::f40_to_32(f64_to_f40(b, M32)))
}

// TRLC-LINKS: REQ-TC-094
/// f64 to integer: toward zero, saturating, NaN gives 0 (run-time `__sharc_dtoi` family);
/// to `int` under the target's model (crate::dpplus) where it has one.
fn f64_to_int(b: u64, t: Type) -> Val {
    if let (Type::I32, Some(w)) = (t, crate::dpplus::conv_to_i32(b)) {
        return Val::W(w);
    }
    // Rust's float-to-integer `as` rounds toward zero, saturates and maps NaN to 0.
    let x = host_f64(b);
    match t {
        Type::I32 => Val::W(x as i32 as u32),
        Type::U32 => Val::W(x as u32),
        Type::I64 => Val::D(x as i64 as u64),
        Type::U64 => Val::D(x as u64),
        _ => unreachable!(),
    }
}

// TRLC-LINKS: REQ-TC-094
/// SHARC float to 64-bit integer: toward zero, saturating, NaN gives 0.
fn f40_to_i64(v: u64, b: Boundary, t: Type) -> Val {
    f64_to_int(f40_to_f64(v, b), t)
}

// TRLC-LINKS: REQ-TC-050
/// Value conversion semantics for every pair allowed by `verify::conv_ok`.
///
/// * integer to integer: truncation / sign or zero extension by the source type; to i1 is
///   `!= 0`.
/// * 32-bit integer to f32: `FLOAT` (exact at the 40-bit boundary) then `RND` (PGR 11-33):
///   correctly rounded to nearest. u32 uses the halving trick in the backend; same bits.
///   64-bit integers round correctly (run-time routine).
/// * f32 to i32: `TRUNC` (PGR 11-36): toward zero; NaN, infinities and |x| >= 2^31 give
///   0xFFFF_FFFF (ALUSAT is off in the ABI). f32 to u32: values >= 2^31 convert as
///   `TRUNC(x - 2^31) + 2^31`, others as i32. To 64-bit integers: toward zero, saturating,
///   NaN -> 0.
/// * f32 <-> f40: exact widening; narrowing rounds to nearest (`RND`).
/// * f32/f40 <-> f64: exact widening (denormals were flushed already); narrowing rounds to
///   nearest with SHARC flush-to-zero.
/// * q31 -> f32: `FLOAT Rx BY -31` + `RND`; f32 -> q31: `FIX Fx BY 31` (nearest) with
///   ALUSAT set, so out-of-range values saturate; NaN gives 0xFFFF_FFFF.
/// * uq32 <-> float analogous with scale 2^-32 (u32 path), clamped to [0, 1 - 2^-24]
///   (f40: [0, 1 - 2^-32]).
/// * i32 -> q31 (TR 18037 value conversion, saturating): 0 -> 0, negative -> -1.0, positive
///   -> max. q31 -> i32: toward zero, i.e. -1 only for exactly -1.0. uq32 <-> i32: 0 and
///   saturation to max for positive.
/// * q31 <-> uq32: q31 -> uq32 is `x << 1` saturating negatives to 0; uq32 -> q31 is
///   `x >> 1` (truncating).
pub fn convert(v: Val, from: Type, to: Type) -> Val {
    use Type::*;
    // (the memory word of a native 40-bit object and its float are the same bits)
    let same_bits = |a: Type, b: Type| a == b || matches!((a, b), (N40, F40) | (F40, N40));
    if same_bits(from, to) {
        return v;
    }
    let c = Conv { v, from, to };
    match (from, to) {
        (_, I1) | (I1 | I32 | U32 | I64 | U64, _) => c.of_int(),
        (F32 | F40, I32 | U32 | I64 | U64) => c.float_to_int(),
        (F32 | F40 | F64, F32 | F40 | F64) => c.float_to_float(),
        (F64, I32 | U32 | I64 | U64) => f64_to_int(v.d(), to),
        (Q31 | UQ32, F32 | F40 | F64) | (F32 | F40 | F64, Q31 | UQ32) => c.fract_float(),
        _ => c.fract_int(),
    }
}

/// One conversion: the value, its type and the target type.
#[derive(Clone, Copy)]
struct Conv {
    v: Val,
    from: Type,
    to: Type,
}

impl Conv {
    // TRLC-LINKS: REQ-TC-050
    /// The source integer widened to 64 bits by its type (sign- or zero-extended).
    fn ext(self) -> u64 {
        match (self.from, self.v) {
            (Type::I32, Val::W(w)) => w as i32 as i64 as u64,
            (_, Val::W(w)) => w as u64,
            (_, Val::D(d)) => d,
            _ => 0,
        }
    }
    // TRLC-LINKS: REQ-TC-050
    /// To i1 (`!= 0`), or from an integer type: truncation or extension, rounding to a float
    /// (to a fractional type: [`Conv::fract_int`]).
    fn of_int(self) -> Val {
        use Type::*;
        let wide = self.ext();
        let signed = matches!(self.from, I32 | I64);
        match self.to {
            I1 => Val::W((wide != 0) as u32),
            I32 | U32 => Val::W(wide as u32),
            I64 | U64 => Val::D(wide),
            F32 | F40 => int_to_float(wide, signed, self.to),
            F64 if signed => Val::D((wide as i64 as f64).to_bits()),
            F64 => Val::D((wide as f64).to_bits()),
            _ => self.fract_int(),
        }
    }
    // TRLC-LINKS: REQ-TC-050
    fn undefined(self) -> Val {
        panic!("conv from {} to {} is not defined", self.from, self.to)
    }
    // TRLC-LINKS: REQ-TC-050
    /// f32/f40 to an integer: TRUNC (u32 above 2^31 as TRUNC(x - 2^31) + 2^31), 64-bit
    /// through binary64.
    fn float_to_int(self) -> Val {
        let (x, b) = match self.v {
            Val::W(w) => (arith::f32_to_40(w), Boundary::B32),
            Val::D(d) => (d, Boundary::B40),
            _ => unreachable!(),
        };
        let m = FMode {
            round: Round::Nearest,
            boundary: b,
        };
        let trunc = |x: u64| arith::ffix(x, 0, FixMode::new(true, false, m));
        match self.to {
            Type::I32 => Val::W(trunc(x)),
            Type::U32 => {
                let two31 = arith::f32_to_40(TWO31_F32);
                let below = arith::fcmp(x, two31, b) != Some(std::cmp::Ordering::Greater)
                    && arith::fcmp(x, two31, b) != Some(std::cmp::Ordering::Equal);
                if below {
                    Val::W(trunc(x))
                } else {
                    Val::W(trunc(arith::fsub(x, two31, m)).wrapping_add(0x8000_0000))
                }
            }
            _ => f40_to_i64(x, b, self.to),
        }
    }
    // TRLC-LINKS: REQ-TC-050
    /// Between f32, f40 and f64: exact widening, rounding narrowing.
    fn float_to_float(self) -> Val {
        use Type::*;
        let v = self.v;
        match (self.from, self.to) {
            (F32, F40) => Val::D(arith::fpass(arith::f32_to_40(v.w()), Boundary::B32)),
            (F40, F32) => Val::W(arith::f40_to_32(arith::frnd(v.d(), Round::Nearest))),
            (F32, F64) => Val::D(f32_to_f64(v.w())),
            (F40, F64) => Val::D(f40_to_f64(v.d(), Boundary::B40)),
            (F64, F32) => Val::W(f64_to_f32(v.d())),
            _ => Val::D(f64_to_f40(v.d(), M40)),
        }
    }
    // TRLC-LINKS: REQ-TC-050
    /// Between q31/uq32 and the float types.
    fn fract_float(self) -> Val {
        if matches!(self.from, Type::Q31 | Type::UQ32) {
            fract_to_float(self.v.w(), self.from, self.to)
        } else {
            self.float_to_fract()
        }
    }
    // TRLC-LINKS: REQ-TC-050
    /// A float to q31 (FIX BY 31, saturating) or uq32 (clamped, scaled, as unsigned).
    fn float_to_fract(self) -> Val {
        let (x, b) = match (self.from, self.v) {
            (Type::F32, Val::W(w)) => (arith::f32_to_40(w), Boundary::B32),
            (Type::F40, Val::D(d)) => (d, Boundary::B40),
            (_, Val::D(d)) => (f64_to_f40(d, M40), Boundary::B40),
            _ => unreachable!(),
        };
        let m = FMode {
            round: Round::Nearest,
            boundary: b,
        };
        if self.to == Type::Q31 {
            // ALUSAT is set around this FIX (docs/abi.md), so -1.0 and below give
            // 0x8000_0000 and 1.0 and above 0x7FFF_FFFF (PGR 11-36).
            return Val::W(arith::ffix(x, 31, FixMode::new(false, true, m)));
        }
        // 0.32: clamp to [0, the largest value below 1] (1 - 2^-24 for float and binary64,
        // whose helpers clamp in float; 1 - 2^-32 for f40), scale by 2^32, convert as
        // unsigned.
        let hi = if self.from == Type::F40 {
            126 << 31 | 0x7FFF_FFFF
        } else {
            arith::f32_to_40(0x3F7F_FFFF)
        };
        let c = arith::fmax(arith::fmin(x, hi, b), 0, b);
        convert(Val::D(arith::fscalb(c, 32, m)), Type::F40, Type::U32)
    }
    // TRLC-LINKS: REQ-TC-050
    /// Between q31/uq32 and i32, and between q31 and uq32.
    fn fract_int(self) -> Val {
        use Type::*;
        let w = self.v.w();
        Val::W(match (self.from, self.to) {
            (I32, Q31 | UQ32) => int_to_fract(w as i32, self.to),
            (Q31 | UQ32, I32) => fract_to_int(w, self.from),
            (Q31, UQ32) => q31_to_uq32(w as i32),
            (UQ32, Q31) => w >> 1,
            _ => return self.undefined(),
        })
    }
}

// TRLC-LINKS: REQ-TC-050
/// An integer (64-bit `wide`, signed or not) rounded to f32 or f40 (`to`).
fn int_to_float(wide: u64, signed: bool, to: Type) -> Val {
    let m = if to == Type::F32 { M32 } else { M40 };
    let (neg, mag) = if signed && (wide as i64) < 0 {
        (true, (wide as i64).unsigned_abs())
    } else {
        (false, wide)
    };
    let r = int_to_f40(neg, mag, m);
    if to == Type::F32 {
        Val::W(arith::f40_to_32(r))
    } else {
        Val::D(r)
    }
}

// TRLC-LINKS: REQ-TC-050
/// q31 (`FLOAT BY -31`) or uq32 (exact, scaled by 2^-32) `w` to the float type `to`.
fn fract_to_float(w: u32, from: Type, to: Type) -> Val {
    let f40 = if from == Type::Q31 {
        arith::ffloat(w as i32, -31, Round::Nearest)
    } else {
        // exact: 32 bits fit the 40-bit format
        arith::fscalb(int_to_f40(false, w as u64, M40), -32, M40)
    };
    match to {
        Type::F32 => Val::W(arith::f40_to_32(arith::frnd(f40, Round::Nearest))),
        Type::F40 => Val::D(f40),
        _ => Val::D(f40_to_f64(f40, Boundary::B40)),
    }
}

// TRLC-LINKS: REQ-TC-050
/// i32 to q31 or uq32 (TR 18037 value conversion, saturating).
fn int_to_fract(x: i32, to: Type) -> u32 {
    if to == Type::Q31 {
        return i32_to_q31(x);
    }
    if x > 0 {
        u32::MAX
    } else {
        0
    }
}

// TRLC-LINKS: REQ-TC-050
/// q31 or uq32 to i32: toward zero, i.e. -1 only for exactly -1.0, else 0.
fn fract_to_int(w: u32, from: Type) -> u32 {
    if from == Type::Q31 && w == 0x8000_0000 {
        u32::MAX
    } else {
        0
    }
}

// TRLC-LINKS: REQ-TC-050
/// i32 to q31 (TR 18037, saturating): 0 -> 0, negative -> -1.0, positive -> max.
fn i32_to_q31(x: i32) -> u32 {
    match x {
        0 => 0,
        x if x < 0 => 0x8000_0000,
        _ => 0x7FFF_FFFF,
    }
}

// TRLC-LINKS: REQ-TC-050
/// q31 to uq32: `x << 1`, negatives saturate to 0.
fn q31_to_uq32(x: i32) -> u32 {
    if x < 0 {
        0
    } else {
        (x as u32) << 1
    }
}

// TRLC-LINKS: REQ-TC-050
/// Shorthand: parse, verify and run `name` with `args`.
pub fn run_text(src: &str, name: &str, args: &[Val]) -> Result<Option<Val>, String> {
    let m = crate::text::parse_module(src).map_err(|e| e.to_string())?;
    crate::verify::verify_module(&m).map_err(|e| e.to_string())?;
    let mut it = Interp::new(&m);
    it.call(name, args).map_err(|e| e.to_string())
}

// TRLC-LINKS: REQ-TC-050
/// The memory words a store of `v` (of type `t`) writes, and how many.
fn store_words(t: Type, v: Val) -> ([u32; 3], usize) {
    match (t, v) {
        (Type::F40, Val::D(x)) => {
            let w = arith::f40_words(x);
            ([w[0], w[1], 0], 2)
        }
        (_, Val::D(x)) => ([x as u32, (x >> 32) as u32, 0], 2),
        // The third word is MR2 as a register file read gives it, sign-extended (PGR 3-15).
        (_, Val::A(acc)) => (acc.parts(), 3),
        (_, Val::C { ptr, base, len }) => ([ptr, base, len], 3),
        (_, Val::V(x, y)) => ([x, y, 0], 2),
        (_, Val::W(x)) => ([x, 0, 0], 1),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-050
    /// PGR 3-15: the 16 bits of MR2 are read sign-extended, and so stored.
    #[test]
    fn the_third_word_of_an_accumulator_is_sign_extended() {
        let stored = |bits: u128| store_words(Type::Acc, Val::A(Acc::from_bits(bits)));
        assert_eq!(stored(0x8000 << 64), ([0, 0, 0xFFFF_8000], 3));
        assert_eq!(stored((0x7FFF << 64) | 5), ([5, 0, 0x7FFF], 3));
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn conversions() {
        use Type::*;
        let cases: [(Val, Type, Type, Val); 16] = [
            (Val::i32(-5), I32, F32, Val::f32(-5.0)),
            (Val::W(0xFFFF_FFFF), U32, F32, Val::f32(4294967296.0)),
            (
                Val::W(0x8000_0081),
                U32,
                F32,
                Val::f32(0x8000_0081u32 as f32),
            ),
            (Val::f32(-7.9), F32, I32, Val::i32(-7)),
            (Val::f32(3e9), F32, U32, Val::W(3_000_000_000)),
            (Val::f32(0.5), F32, Q31, Val::W(0x4000_0000)),
            (Val::f32(2.0), F32, Q31, Val::W(0x7FFF_FFFF)),
            (Val::f32(-1.0), F32, Q31, Val::W(0x8000_0000)),
            (Val::f32(-3.0), F32, Q31, Val::W(0x8000_0000)),
            (Val::W(0x4000_0000), Q31, F32, Val::f32(0.5)),
            (
                Val::D((1u64 << 40) + 1),
                I64,
                F32,
                Val::f32(((1u64 << 40) + 1) as f32),
            ),
            (Val::D(1.5f64.to_bits()), F64, F32, Val::f32(1.5)),
            (Val::f32(1.25), F32, F64, Val::D(1.25f64.to_bits())),
            (Val::i32(-1), I32, I64, Val::D(u64::MAX)),
            (Val::W(0x8000_0000), U32, I64, Val::D(0x8000_0000)),
            (Val::i32(7), I32, Q31, Val::W(0x7FFF_FFFF)),
        ];
        for (v, from, to, want) in cases {
            assert_eq!(convert(v, from, to), want, "{v:?} {from} -> {to}");
        }
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn i64_to_f32_is_correctly_rounded() {
        let mut s = 0x1234_5678_9abc_def1u64;
        for _ in 0..2000 {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            let v = s >> (s % 40);
            let want = v as f32;
            assert_eq!(
                convert(Val::D(v), Type::U64, Type::F32),
                Val::f32(want),
                "{v}"
            );
            let sv = v as i64 - (s as i64 >> 30);
            assert_eq!(
                convert(Val::D(sv as u64), Type::I64, Type::F32),
                Val::f32(sv as f32),
                "{sv}"
            );
        }
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn circular() {
        assert_eq!(circ_add(10, 4, (0, 11)), 3);
        assert_eq!(circ_add(1, -4, (0, 11)), 8);
        assert_eq!(circ_add(5, 2, (0, 0)), 7);
    }
}

// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! An instruction-level executor for final (physical-register) MIR.
//!
//! It runs the backend's output with SHARC semantics from the PGR (40-bit data registers,
//! ALU flags, delayed branches, CJUMP/RFRAME, the 80-bit MR registers) so that
//! instruction selection, register allocation and frame code can be tested against the
//! `sir` interpreter before the assembler and the cycle-accurate simulator are available.
//! It models no pipeline timing and is not a substitute for the simulator crate `sharc`.
//!
//! External functions are executed on the host with the `sir` helper semantics.

use crate::isel::ArgLoc;
use crate::mir::{Addr, Cc, Comp, Fixup, Imm, MFunc, Op1, Op2, Reg, Sys, MI};
use sir::arith::{self, Acc, FMode, FixMode, MacOp, Round};
use sir::interp::{Mem, Val};
use sir::{InitWord, Module, Space, Type};
use std::collections::HashMap;

/// Why a run stopped abnormally.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stop {
    OutOfFuel,
    Error(String),
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Flags {
    az: bool,
    an: bool,
    ac: bool,
    av: bool,
    sz: bool,
}

impl std::fmt::Debug for Sim<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.debug_struct("Sim").finish_non_exhaustive()
    }
}

pub struct Sim<'a> {
    module: &'a Module,
    prog: Vec<MI>,
    func_of: Vec<usize>,
    labels: HashMap<(usize, u32), usize>,
    sym: HashMap<String, (Space, u32)>,
    externs: HashMap<u32, String>,
    /// The internal memory (both spaces).
    pub dm: Mem,
    /// Unused (kept for API compatibility).
    pub pm: Mem,
    r: [u64; 16],
    /// PEy data registers S0-S15 (SIMD, PGR 3-40).
    s: [u64; 16],
    i: [u32; 16],
    m: [u32; 16],
    l: [u32; 16],
    b: [u32; 16],
    mr: [Acc; 2],
    sys: HashMap<Sys, u32>,
    /// MODE1/MODE2 as the execution sees them: a write by a register move, load or bit
    /// instruction takes effect in the second instruction after it (one instruction of
    /// effect latency, PGR A-31..A-34 tables A-10/A-11); reads see the new value at once.
    mode_eff: [u32; 2],
    /// Pending effective-mode updates: (MODE1 = 0 / MODE2 = 1, value, instructions left).
    mode_pending: Vec<(usize, u32, u8)>,
    fl: Flags,
    /// PEy's flags (SIMD: conditions are tested in each processing element, PGR 4-93).
    fl_y: Flags,
    /// Loop stack: (first body index, end index, remaining count) (PGR 4-45).
    loops: Vec<(usize, usize, u32)>,
    pub fuel: u64,
    /// Instructions executed (no stall model).
    pub steps: u64,
    /// Per function: the clobber sets its calls rely on ([`MFunc::call_clobbers`]).
    clob: Vec<std::collections::BTreeMap<String, std::collections::BTreeSet<Reg>>>,
    /// Open direct calls whose callee has a clobber set: (return index, I7 at the call,
    /// the caller-saved registers outside the set with their values). When execution
    /// reaches the return index with that I7, they must be unchanged: an independent
    /// check of crate::ipra::clobbers_of against these semantics.
    guards: Vec<Guard>,
}

/// An open call with a clobber set: (return index, I7 at the call, the registers outside
/// the set with their values).
type Guard = (usize, u32, Vec<(Reg, u64, Acc)>);

const HALT: u32 = 0x00FF_FFF0;
const CODE: u32 = 0x0008_C100;

fn rfix(v: u32) -> u64 {
    (v as u64) << 8
}

fn fixr(v: u64) -> u32 {
    (v >> 8) as u32
}

/// Addresses from `next` on for the external functions of `module` without a symbol in
/// `sym` (added to it); the external functions by address.
fn place_externs(
    module: &Module,
    sym: &mut HashMap<String, (Space, u32)>,
    mut next: u32,
) -> HashMap<u32, String> {
    let mut externs = HashMap::new();
    for e in &module.externs {
        let sir::Extern::Func(n, _) = e else { continue };
        if !sym.contains_key(n) {
            sym.insert(n.clone(), (Space::Pm, next));
            externs.insert(next, n.clone());
            next += 1;
        }
    }
    externs
}

/// The globals of `module` added to `sym`, laid out as in the default linker map (block 1
/// DM, block 2 PM data).
fn place_globals(module: &Module, sym: &mut HashMap<String, (Space, u32)>) {
    let (mut dm, mut pm) = (0x000B_2000u32, 0x000C_0000u32);
    for g in &module.globals {
        let a = match g.space {
            Space::Dm => &mut dm,
            Space::Pm => &mut pm,
        };
        *a = a.next_multiple_of(g.align.max(1));
        sym.insert(g.name.clone(), (g.space, *a));
        *a += g.words.max(1);
    }
}

/// The program of compiled functions: the instructions (labels, uses and defs dropped), the
/// function of each, the labels' positions and the functions' addresses.
struct Layout {
    prog: Vec<MI>,
    func_of: Vec<usize>,
    labels: HashMap<(usize, u32), usize>,
    sym: HashMap<String, (Space, u32)>,
}

impl Layout {
    // TRLC-LINKS: REQ-TC-052
    fn of(funcs: &[MFunc]) -> Layout {
        let mut lay = Layout {
            prog: Vec::new(),
            func_of: Vec::new(),
            labels: HashMap::new(),
            sym: HashMap::new(),
        };
        for (fi, f) in funcs.iter().enumerate() {
            lay.add_func(fi, f);
        }
        lay
    }

    /// Appends function `f` (number `fi`).
    // TRLC-LINKS: REQ-TC-052
    fn add_func(&mut self, fi: usize, f: &MFunc) {
        self.sym
            .insert(f.name.clone(), (Space::Pm, CODE + self.prog.len() as u32));
        for mi in &f.insts {
            match mi {
                MI::Label(l) => {
                    self.labels.insert((fi, *l), self.prog.len());
                }
                MI::Use(_) | MI::Def(_) | MI::Loc(..) => {}
                m => {
                    self.prog.push(m.clone());
                    self.func_of.push(fi);
                }
            }
        }
    }
}

/// The values of the registers a multifunction instruction's parts read and write
/// ([`Sim::exec_parallel`]): R, I, M, MR, the flags and S.
type Regs = (
    [u64; 16],
    [u32; 16],
    [u32; 16],
    [Acc; 2],
    Flags,
    [u64; 16],
    Flags,
);

/// Takes `now` into `out` when it differs from `before`.
// TRLC-LINKS: REQ-TC-052
fn keep_change<T: PartialEq + Copy>(out: &mut T, now: T, before: T) {
    if now != before {
        *out = now;
    }
}

/// The data register number of an operand (0 for any other register).
// TRLC-LINKS: REQ-TC-052
fn dreg(r: &Reg) -> usize {
    match r {
        Reg::R(n) => *n as usize,
        _ => 0,
    }
}

/// The MR register number of an operand (0 for any other register).
// TRLC-LINKS: REQ-TC-052
fn mreg(r: &Reg) -> usize {
    match r {
        Reg::Mr(b) => *b as usize,
        _ => 0,
    }
}

/// LT (PGR Table 4-37 footnote 2, p. 4-93): `[!AF and (AN xor (AV and !ALUSAT))] or
/// [AF and AN and !AZ]`; GE is its negation. Only fixed-point operations set AV here (a float
/// result clears it), so a set AV without ALUSAT is a fixed-point overflow, whose AN (bit 31
/// of the wrapped output) the condition inverts; otherwise AN and not AZ, which for a
/// fixed-point result is AN.
// TRLC-LINKS: REQ-TC-052
fn lt(f: Flags, alusat: bool) -> bool {
    if f.av && !alusat {
        !f.an
    } else {
        f.an && !f.az
    }
}

/// LE (PGR Table 4-37 footnote 4): LT's sign term or AZ; GT is its negation.
// TRLC-LINKS: REQ-TC-052
fn le(f: Flags, alusat: bool) -> bool {
    let neg = if f.av && !alusat { !f.an } else { f.an };
    neg || f.az
}

/// The status-flag conditions: AC, AV, SZ and their negations ([`Sim::cond`] takes the
/// others).
// TRLC-LINKS: REQ-TC-052
fn status_cond(f: Flags, c: Cc) -> bool {
    match c {
        Cc::Ac | Cc::NotAc => f.ac == (c == Cc::Ac),
        Cc::Av | Cc::NotAv => f.av == (c == Cc::Av),
        _ => f.sz == (c == Cc::Sz),
    }
}

/// The operand values of a two-operand computation: fixed-point words and 40-bit floats.
#[derive(Clone, Copy)]
struct Ops2 {
    x: u32,
    y: u32,
    fa: u64,
    fb: u64,
}

/// The wrapped 33-bit sum and the exact signed result of an addition or subtraction
/// (subtraction adds the complement plus one, or plus CI for SubCi).
// TRLC-LINKS: REQ-TC-052
fn add_sub_parts(op: &Op2, (x, y): (u32, u32), ci: u64) -> (u64, i64) {
    let (sx, sy) = (x as i32 as i64, y as i32 as i64);
    match op {
        Op2::Add => (x as u64 + y as u64, sx + sy),
        Op2::AddCi => (x as u64 + y as u64 + ci, sx + sy + ci as i64),
        Op2::Sub => (x as u64 + (!y) as u64 + 1, sx - sy),
        _ => (x as u64 + (!y) as u64 + ci, sx - sy + ci as i64 - 1),
    }
}

/// The result word of an addition: `r`, or saturated to the sign of `exact` when ALUSAT is
/// on and it overflowed.
// TRLC-LINKS: REQ-TC-052
fn saturated(sat: bool, exact: i64, r: u32) -> u32 {
    let ov = exact != r as i32 as i64;
    if !(sat && ov) {
        return r;
    }
    if exact < 0 {
        0x8000_0000
    } else {
        0x7FFF_FFFF
    }
}

/// AND, OR, XOR, MIN, MAX and CLIP.
// TRLC-LINKS: REQ-TC-052
fn logic(op: &Op2, x: u32, y: u32) -> u32 {
    match op {
        Op2::And => x & y,
        Op2::Or => x | y,
        Op2::Xor => x ^ y,
        Op2::Min => arith::min(x, y),
        Op2::Max => arith::max(x, y),
        _ => arith::clip(x, y),
    }
}

/// Float CLIP: `fa` clipped to the magnitude of `fb`.
// TRLC-LINKS: REQ-TC-052
fn fclip(fa: u64, fb: u64, b: arith::Boundary) -> u64 {
    let ay = arith::fabs(fb, b);
    match arith::fcmp(arith::fabs(fa, b), ay, b) {
        None => arith::NAN40,
        Some(std::cmp::Ordering::Less) => arith::fpass(fa, b),
        _ => arith::fcopysign(ay, fa, b),
    }
}

/// The two-operand float computations.
// TRLC-LINKS: REQ-TC-052
fn float2(op: &Op2, (fa, fb): (u64, u64), fm: FMode) -> u64 {
    let b = fm.boundary;
    match op {
        Op2::FAdd => arith::fadd(fa, fb, fm),
        Op2::FSub => arith::fsub(fa, fb, fm),
        Op2::FAbsAdd => arith::fabs(arith::fadd(fa, fb, fm), b),
        Op2::FAbsSub => arith::fabs(arith::fsub(fa, fb, fm), b),
        Op2::FMul => arith::fmul(fa, fb, fm),
        _ => fselect(op, (fa, fb), b),
    }
}

/// The two-operand float computations that pick one of the operands or its sign.
// TRLC-LINKS: REQ-TC-052
fn fselect(op: &Op2, (fa, fb): (u64, u64), b: arith::Boundary) -> u64 {
    match op {
        Op2::FMin => arith::fmin(fa, fb, b),
        Op2::FMax => arith::fmax(fa, fb, b),
        Op2::FCopysign => arith::fcopysign(fa, fb, b),
        _ => fclip(fa, fb, b),
    }
}

/// LSHIFT, ASHIFT and ROT by a register.
// TRLC-LINKS: REQ-TC-052
fn shift2(op: &Op2, x: u32, y: u32) -> u32 {
    match op {
        Op2::Lshift => arith::lshift(x, y as i32),
        Op2::Ashift => arith::ashift(x, y as i32),
        _ => arith::rot(x, y as i32),
    }
}

/// The one-operand float computations.
// TRLC-LINKS: REQ-TC-052
fn float1(op: &Op1, fa: u64, b: arith::Boundary) -> u64 {
    match op {
        Op1::FPass => arith::fpass(fa, b),
        Op1::FNeg => arith::fneg(fa, b),
        Op1::FAbs => arith::fabs(fa, b),
        Op1::Recips => arith::frecips(fa, b),
        Op1::Rsqrts => arith::frsqrts(fa, b),
        _ => arith::frnd(fa, Round::Nearest),
    }
}

/// The one-operand fixed-point computations with their AV and AC.
// TRLC-LINKS: REQ-TC-052
fn int1(op: &Op1, x: u32, sat: bool) -> (u32, bool, bool) {
    match op {
        Op1::Pass => (x, false, false),
        Op1::Neg => (arith::neg(x, sat), x == 0x8000_0000, x == 0),
        Op1::Abs => (arith::abs(x, sat), x == 0x8000_0000, false),
        Op1::Not => (!x, false, false),
        Op1::Inc => (arith::add(x, 1, sat), x == 0x7FFF_FFFF, x == u32::MAX),
        _ => (arith::sub(x, 1, sat), x == 0x8000_0000, x != 0),
    }
}

/// Shifts by an immediate and LEFTZ.
// TRLC-LINKS: REQ-TC-052
fn shift1(op: &Op1, x: u32) -> u32 {
    match op {
        Op1::LshiftI(n) => arith::lshift(x, *n as i32),
        Op1::AshiftI(n) => arith::ashift(x, *n as i32),
        Op1::RotI(n) => arith::rot(x, *n as i32),
        _ => arith::leftz(x),
    }
}

/// The shifter computations of one operand: field extract and deposit, bit set and clear,
/// and [`shift1`].
// TRLC-LINKS: REQ-TC-052
fn bits1(op: &Op1, x: u32) -> u32 {
    match op {
        Op1::Fext(p, l, se) => arith::fext(x, (*p as u32, *l as u32), *se),
        Op1::Fdep(p, l) => arith::fdep(x, (*p as u32, *l as u32), false),
        Op1::BsetI(n) => x | bit(*n),
        Op1::BclrI(n) => x & !bit(*n),
        _ => shift1(op, x),
    }
}

/// The mask of bit `n` of BSET, BCLR and BTST: none above bit 31 (PGR 11-61, 11-62).
// TRLC-LINKS: REQ-TC-052
fn bit(n: u8) -> u32 {
    1u32.checked_shl(u32::from(n)).unwrap_or(0)
}

impl<'a> Sim<'a> {
    /// Builds a program from compiled functions; `module` is the legalized module (globals
    /// and extern signatures).
    // TRLC-LINKS: REQ-TC-052
    pub fn new(module: &'a Module, funcs: &[MFunc]) -> Sim<'a> {
        let mut lay = Layout::of(funcs);
        let externs = place_externs(module, &mut lay.sym, CODE + lay.prog.len() as u32 + 0x100);
        place_globals(module, &mut lay.sym);
        let mut s = Sim::blank(module, lay, externs);
        s.clob = funcs.iter().map(|f| f.call_clobbers.clone()).collect();
        s.init_globals();
        // ABI constants (docs/abi.md).
        s.m[6] = 1;
        s.m[7] = u32::MAX;
        s.m[14] = 1;
        s.m[15] = u32::MAX;
        s.i[7] = 0x000E_7FFF;
        s.i[6] = 0x000E_7FFF;
        s
    }

    /// A machine at reset with program `lay` (no clobber sets, globals not initialised).
    // TRLC-LINKS: REQ-TC-052
    fn blank(module: &'a Module, lay: Layout, externs: HashMap<u32, String>) -> Sim<'a> {
        Sim {
            module,
            prog: lay.prog,
            func_of: lay.func_of,
            labels: lay.labels,
            sym: lay.sym,
            externs,
            dm: Mem::default(),
            pm: Mem::default(),
            r: [0; 16],
            s: [0; 16],
            i: [0; 16],
            m: [0; 16],
            l: [0; 16],
            b: [0; 16],
            mr: [Acc::ZERO; 2],
            // The ABI's MODE1 (docs/abi.md): CBUFEN and RND32.
            sys: [(Sys::Mode1, 0x0101_0000u32)].into_iter().collect(),
            mode_eff: [0x0101_0000, 0],
            mode_pending: Vec::new(),
            fl: Flags::default(),
            fl_y: Flags::default(),
            loops: Vec::new(),
            fuel: 50_000_000,
            steps: 0,
            clob: Vec::new(),
            guards: Vec::new(),
        }
    }

    /// The value of an initializer word.
    // TRLC-LINKS: REQ-TC-052
    fn init_word(&self, w: &InitWord) -> u32 {
        match w {
            InitWord::Word(v) => *v,
            InitWord::Wide(v) => (*v >> 8) as u32,
            InitWord::Addr(n, o) => self.sym.get(n).map_or(0, |x| x.1).wrapping_add(*o as u32),
        }
    }

    /// Writes the initializers of the module's globals.
    // TRLC-LINKS: REQ-TC-052
    fn init_globals(&mut self) {
        let module = self.module;
        for g in &module.globals {
            let (sp, base) = self.sym[&g.name];
            let Some(init) = &g.init else { continue };
            for (k, w) in init.iter().enumerate() {
                self.init_at((sp, base + k as u32), w);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Writes the initial word `w` at `addr`: the 40 bits of a native 40-bit object, or a
    /// 32-bit word.
    fn init_at(&mut self, (sp, a): (Space, u32), w: &InitWord) {
        if let InitWord::Wide(v) = w {
            self.mem(sp).write40(a, *v);
        } else {
            let v = self.init_word(w);
            self.mem(sp).write(a, v);
        }
    }

    pub fn addr_of(&self, name: &str) -> Option<u32> {
        self.sym.get(name).map(|x| x.1)
    }

    /// Internal memory is one address space for both buses (a DM pointer may be accessed
    /// through DAG2 and the PM bus, `regalloc` flexible pointers); the layout keeps DM and
    /// PM globals apart, so one memory serves both.
    fn mem(&mut self, _s: Space) -> &mut Mem {
        &mut self.dm
    }

    /// An f40 argument: the whole 40-bit register, or two stack words (docs/abi.md).
    // TRLC-LINKS: REQ-TC-052
    fn place_f40(
        &mut self,
        x: u64,
        ls: &[ArgLoc],
        stack: &mut Vec<(u32, u32)>,
    ) -> Result<(), Stop> {
        match ls {
            [ArgLoc::Reg(n)] => self.r[*n as usize] = x & 0xFF_FFFF_FFFF,
            [ArgLoc::Stack(s), _] => {
                stack.push((*s, (x >> 8) as u32));
                stack.push((*s + 1, (x & 0xFF) as u32));
            }
            _ => return Err(Stop::Error("bad f40 argument".into())),
        }
        Ok(())
    }

    /// One argument `v` at its locations `ls` (`f40`: of type f40); stack words are added to
    /// `stack`.
    // TRLC-LINKS: REQ-TC-052
    fn place_arg(
        &mut self,
        (v, ls, f40): (&Val, &[ArgLoc], bool),
        stack: &mut Vec<(u32, u32)>,
    ) -> Result<(), Stop> {
        if let (true, Val::D(x)) = (f40, v) {
            return self.place_f40(*x, ls, stack);
        }
        let ws: Vec<u32> = match v {
            Val::W(x) => vec![*x],
            Val::D(x) => vec![*x as u32, (*x >> 32) as u32],
            Val::V(a, b) => vec![*a, *b],
            _ => return Err(Stop::Error("unsupported argument".into())),
        };
        for (w, l) in ws.iter().zip(ls) {
            match l {
                ArgLoc::Reg(n) => self.r[*n as usize] = rfix(*w),
                ArgLoc::Stack(k) => stack.push((*k, *w)),
            }
        }
        Ok(())
    }

    /// Places the arguments of a call per docs/abi.md: registers set, stack words returned.
    // TRLC-LINKS: REQ-TC-052
    fn place_args(&mut self, args: &[Val], arg_types: &[Type]) -> Result<Vec<(u32, u32)>, Stop> {
        let words: Vec<(u32, u32)> = arg_types
            .iter()
            .map(|t| crate::isel::arg_words(*t))
            .collect();
        let locs = crate::isel::arg_locs_split(&words, args.len());
        let mut stack = Vec::new();
        for (k, (v, ls)) in args.iter().zip(&locs).enumerate() {
            let f40 = matches!(arg_types.get(k), Some(Type::F40));
            self.place_arg((v, ls, f40), &mut stack)?;
        }
        Ok(stack)
    }

    /// Calls a function with arguments per docs/abi.md and returns R0, R1.
    // TRLC-LINKS: REQ-TC-052
    pub fn call(
        &mut self,
        name: &str,
        args: &[Val],
        arg_types: &[Type],
    ) -> Result<(u32, u32), Stop> {
        let stack = self.place_args(args, arg_types)?;
        for (k, w) in stack {
            let a = self.i[7] + 1 + k;
            self.dm.write(a, w);
        }
        // CJUMP semantics and the two delay-slot pushes.
        self.r[2] = rfix(self.i[6]);
        self.i[6] = self.i[7];
        let i7 = self.i[7];
        self.dm.write(i7, fixr(self.r[2]));
        self.dm.write(i7 - 1, HALT - 1);
        self.i[7] = i7 - 2;
        let a = self
            .sym
            .get(name)
            .map(|x| x.1)
            .ok_or_else(|| Stop::Error(format!("no function {}", name)))?;
        let mut pc = 0;
        if !self.arrive(a, &mut pc)? {
            self.run(pc)?;
        }
        Ok((fixr(self.r[0]), fixr(self.r[1])))
    }

    /// At a direct call whose callee has a clobber set (crate::ipra): remembers the
    /// caller-saved registers outside the set, to compare when the call returns.
    fn open_guard(&mut self, pc: usize, callee: &str) -> Result<(), Stop> {
        let Some(set) = self.clob[self.func_of[pc]].get(callee) else {
            return Ok(());
        };
        let regs = crate::ipra::abi_set()
            .into_iter()
            .filter(|r| !set.contains(r))
            .map(|r| {
                let (v, a) = self.snap(r);
                (r, v, a)
            })
            .collect();
        // The callee returns after the PC push, the second delay slot (docs/abi.md).
        if !matches!(self.prog.get(pc + 2), Some(MI::St(Reg::Sys(Sys::Pc), ..))) {
            return Err(Stop::Error(format!(
                "call at {} without the PC push in its second delay slot",
                pc
            )));
        }
        self.guards.push((pc + 3, self.i[7], regs));
        Ok(())
    }

    /// Checks the calls returning to `pc` (with their I7): the registers outside their
    /// callee's set must be unchanged.
    fn close_guards(&mut self, pc: usize) -> Result<(), Stop> {
        while let Some((ret, i7, regs)) = self.guards.last() {
            if *ret != pc || *i7 != self.i[7] {
                break;
            }
            if let Some((r, ..)) = regs.iter().find(|(r, v, a)| self.snap(*r) != (*v, *a)) {
                return Err(Stop::Error(format!(
                    "a call returning to {} changed {:?}, outside its callee's clobber set",
                    pc, r
                )));
            }
            self.guards.pop();
        }
        Ok(())
    }

    /// The whole value of a register the clobber check compares (all 40 bits of a data
    /// register, the 80 of an MR register).
    fn snap(&self, r: Reg) -> (u64, Acc) {
        match r {
            Reg::R(n) => (self.r[n as usize], Acc::ZERO),
            Reg::Mr(b) => (0, self.mr[b as usize]),
            _ => (self.reg_read(r) as u64, Acc::ZERO),
        }
    }

    fn reg_read(&self, r: Reg) -> u32 {
        match r {
            Reg::LoopImm(n) => n.into(),
            Reg::R(n) => fixr(self.r[n as usize]),
            Reg::I(n) => self.i[n as usize],
            Reg::M(n) => self.m[n as usize],
            Reg::Sys(s) => self.sys_read(s),
            _ => 0,
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn sys_read(&self, s: Sys) -> u32 {
        match s {
            Sys::L(n) => self.l[n as usize],
            Sys::B(n) => self.b[n as usize],
            s => *self.sys.get(&s).unwrap_or(&0),
        }
    }

    /// Applies pending mode writes at once (pseudo-instructions whose expansion includes
    /// the NOP of effect latency).
    fn mode_now(&mut self) {
        for (k, v, _) in std::mem::take(&mut self.mode_pending) {
            self.mode_eff[k] = v;
        }
    }

    /// One instruction executed: pending mode writes come one instruction closer.
    fn mode_tick(&mut self) {
        let mut keep = Vec::new();
        for (k, v, n) in std::mem::take(&mut self.mode_pending) {
            if n <= 1 {
                self.mode_eff[k] = v;
            } else {
                keep.push((k, v, n - 1));
            }
        }
        self.mode_pending = keep;
    }

    // TRLC-LINKS: REQ-TC-052
    fn reg_write(&mut self, r: Reg, v: u32) {
        match r {
            Reg::R(n) => self.r[n as usize] = rfix(v),
            Reg::I(n) => self.i[n as usize] = v,
            Reg::M(n) => self.m[n as usize] = v,
            Reg::Sys(Sys::L(n)) => self.l[n as usize] = v,
            Reg::Sys(Sys::B(n)) => {
                // Writing B also loads I (PGR 6-23).
                self.b[n as usize] = v;
                self.i[n as usize] = v;
            }
            Reg::Sys(s) => self.sys_write(s, v),
            _ => {}
        }
    }

    /// A write of a system register; MODE1 and MODE2 take effect after the effect latency.
    // TRLC-LINKS: REQ-TC-052
    fn sys_write(&mut self, s: Sys, v: u32) {
        self.sys.insert(s, v);
        match s {
            Sys::Mode1 => self.mode_pending.push((0, v, 2)),
            Sys::Mode2 => self.mode_pending.push((1, v, 2)),
            _ => {}
        }
    }

    fn alusat(&self) -> bool {
        // MODE1 ALUSAT is bit 13 (PGR A-5).
        self.mode_eff[0] & (1 << 13) != 0
    }

    // TRLC-LINKS: REQ-TC-052
    fn cond(&self, c: Cc) -> bool {
        // PGR Table 4-37 footnotes 1-4 (p. 4-93): a fixed-point overflow without ALUSAT
        // inverts AN.
        let (f, sat) = (self.fl, self.alusat());
        match c {
            Cc::Eq => f.az,
            Cc::Ne => !f.az,
            Cc::Lt => lt(f, sat),
            Cc::Ge => !lt(f, sat),
            Cc::Le => le(f, sat),
            Cc::Gt => !le(f, sat),
            c => status_cond(f, c),
        }
    }

    /// Whether an optional condition holds (none: always).
    // TRLC-LINKS: REQ-TC-052
    fn holds(&self, c: Option<Cc>) -> bool {
        c.is_none_or(|c| self.cond(c))
    }

    fn addr(&mut self, a: &Addr) -> Result<(u32, Option<(u8, u32)>), Stop> {
        Ok(match a {
            Addr::Abs(s, o) => (self.symbol(s)?.wrapping_add(*o as u32), None),
            Addr::Off(Reg::I(n), o) => (self.i[*n as usize].wrapping_add(*o as u32), None),
            Addr::Post(Reg::I(n), Reg::M(m)) => {
                (self.i[*n as usize], Some((*n, self.m[*m as usize])))
            }
            Addr::PostImm(Reg::I(n), o) => (self.i[*n as usize], Some((*n, *o as u32))),
            Addr::PreM(Reg::I(n), Reg::M(m)) => {
                (self.i[*n as usize].wrapping_add(self.m[*m as usize]), None)
            }
            a => return Err(Stop::Error(format!("bad address {:?}", a))),
        })
    }

    /// The address of the symbol `s` (0 for none: an absolute address).
    // TRLC-LINKS: REQ-TC-052
    fn symbol(&self, s: &str) -> Result<u32, Stop> {
        if s.is_empty() {
            return Ok(0);
        }
        let known = self.sym.get(s).map(|x| x.1);
        known.ok_or_else(|| Stop::Error(format!("unknown symbol {}", s)))
    }

    fn post(&mut self, upd: Option<(u8, u32)>) {
        if let Some((n, m)) = upd {
            let n = n as usize;
            self.i[n] = sir::interp::circ_add(self.i[n], m as i32, (self.b[n], self.l[n]));
        }
    }

    fn set_fix(&mut self, v: u32) {
        self.fl.az = v == 0;
        self.fl.an = v >> 31 == 1;
        self.fl.ac = false;
        self.fl.av = false;
    }

    fn set_float(&mut self, v: u64) {
        self.fl.az = (v >> 31) & 0xFF == 0;
        self.fl.an = (v >> 39) & 1 == 1 && v != arith::NAN40;
        self.fl.ac = false;
        self.fl.av = false;
    }

    /// The fixed-point value of a data register operand (0 for any other register).
    // TRLC-LINKS: REQ-TC-052
    fn rx(&self, r: &Reg) -> u32 {
        match r {
            Reg::R(n) => fixr(self.r[*n as usize]),
            _ => 0,
        }
    }

    /// The 40-bit value of a data register operand (0 for any other register).
    // TRLC-LINKS: REQ-TC-052
    fn fx(&self, r: &Reg) -> u64 {
        match r {
            Reg::R(n) => self.r[*n as usize],
            _ => 0,
        }
    }

    /// The float mode: MODE1 RND32 (bit 16, PGR A-5): 32-bit boundary, else 40-bit (PGR 3-37).
    // TRLC-LINKS: REQ-TC-052
    fn fmode(&self) -> FMode {
        if self.mode_eff[0] & (1 << 16) != 0 {
            FMode::ABI
        } else {
            FMode {
                round: Round::Nearest,
                boundary: arith::Boundary::B40,
            }
        }
    }

    /// `d` takes a fixed-point result and its flags.
    // TRLC-LINKS: REQ-TC-052
    fn set_x(&mut self, d: usize, r: u32) {
        self.r[d] = rfix(r);
        self.set_fix(r);
    }

    /// `d` takes a float result and its flags.
    // TRLC-LINKS: REQ-TC-052
    fn set_f(&mut self, d: usize, r: u64) {
        self.r[d] = r;
        self.set_float(r);
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-056, REQ-TC-170
    fn comp(&mut self, c: &Comp) {
        match c {
            Comp::Op2(op, d, a, b) => {
                let v = Ops2 {
                    x: self.rx(a),
                    y: self.rx(b),
                    fa: self.fx(a),
                    fb: self.fx(b),
                };
                self.op2(op, dreg(d), v);
            }
            Comp::Op1(op, d, a) => self.op1(op, dreg(d), a),
            Comp::Fixup(k, d, args) => self.fixup(*k, dreg(d), args),
            Comp::Dp(k, regs) => self.dp(*k, regs),
            c => self.compare(c),
        }
    }

    /// A two-operand computation into data register `d`.
    // TRLC-LINKS: REQ-TC-052
    fn op2(&mut self, op: &Op2, d: usize, v: Ops2) {
        match op {
            Op2::Add | Op2::Sub | Op2::AddCi | Op2::SubCi => self.add_sub(op, d, (v.x, v.y)),
            Op2::And | Op2::Or | Op2::Xor | Op2::Min | Op2::Max | Op2::Clip => {
                self.set_x(d, logic(op, v.x, v.y))
            }
            Op2::FAdd
            | Op2::FSub
            | Op2::FAbsAdd
            | Op2::FAbsSub
            | Op2::FMin
            | Op2::FMax
            | Op2::FCopysign
            | Op2::FClip
            | Op2::FMul => {
                let r = float2(op, (v.fa, v.fb), self.fmode());
                self.r[d] = r;
                if *op != Op2::FMul {
                    self.set_float(r);
                }
            }
            op => self.op2_conv(op, d, v),
        }
    }

    /// An addition or subtraction (with carry), saturating with ALUSAT.
    // TRLC-LINKS: REQ-TC-052
    fn add_sub(&mut self, op: &Op2, d: usize, (x, y): (u32, u32)) {
        let (wide, exact) = add_sub_parts(op, (x, y), self.fl.ac as u64);
        let r = wide as u32;
        let ov = exact != r as i32 as i64;
        let out = saturated(self.alusat(), exact, r);
        self.r[d] = rfix(out);
        self.fl.az = out == 0;
        self.fl.an = out >> 31 == 1;
        self.fl.ac = wide >> 32 != 0;
        self.fl.av = ov;
    }

    /// Conversions, SCALB, shifts and the fixed-point multiply of two operands.
    // TRLC-LINKS: REQ-TC-052
    fn op2_conv(&mut self, op: &Op2, d: usize, v: Ops2) {
        let fm = self.fmode();
        match op {
            Op2::FloatBy => self.set_f(d, arith::ffloat(v.x as i32, v.y as i32, Round::Nearest)),
            Op2::FixBy | Op2::TruncBy => {
                let r = arith::ffix(
                    v.fa,
                    v.y as i32,
                    FixMode::new(*op == Op2::TruncBy, self.alusat(), fm),
                );
                self.set_x(d, r);
            }
            Op2::Scalb => self.set_f(d, arith::fscalb(v.fa, v.y as i32, fm)),
            Op2::Mul(f, rnd) => self.r[d] = rfix(arith::mul32((v.x, v.y), *f, *rnd)),
            _ => {
                let r = shift2(op, v.x, v.y);
                self.r[d] = rfix(r);
                self.fl.sz = r == 0;
            }
        }
    }

    /// A one-operand computation into data register `d`.
    // TRLC-LINKS: REQ-TC-052
    fn op1(&mut self, op: &Op1, d: usize, a: &Reg) {
        let (x, fa) = (self.rx(a), self.fx(a));
        let b = self.fmode().boundary;
        match op {
            Op1::Pass | Op1::Neg | Op1::Abs | Op1::Not | Op1::Inc | Op1::Dec => {
                let (r, ov, ac) = int1(op, x, self.alusat());
                self.set_x(d, r);
                self.fl.av = ov;
                self.fl.ac = ac;
            }
            Op1::Mant => self.set_x(d, arith::fmant(fa, b)),
            Op1::Logb => match arith::flogb(fa, b) {
                Ok(e) => self.set_x(d, e as u32),
                Err(v) => self.set_f(d, v),
            },
            Op1::FPass | Op1::FNeg | Op1::FAbs | Op1::Rnd | Op1::Recips | Op1::Rsqrts => {
                self.set_f(d, float1(op, fa, b))
            }
            op => self.op1_conv(op, d, (x, fa)),
        }
    }

    /// FLOAT, FIX and TRUNC of one operand, and the single-operand shifter operations (all set
    /// `SZ`, PGR Table A-1).
    // TRLC-LINKS: REQ-TC-052
    fn op1_conv(&mut self, op: &Op1, d: usize, (x, fa): (u32, u64)) {
        match op {
            Op1::Float => self.set_f(d, arith::ffloat(x as i32, 0, Round::Nearest)),
            Op1::Fix | Op1::Trunc => {
                let r = arith::ffix(
                    fa,
                    0,
                    FixMode::new(*op == Op1::Trunc, self.alusat(), self.fmode()),
                );
                self.set_x(d, r);
            }
            _ => {
                let r = bits1(op, x);
                self.r[d] = rfix(r);
                self.fl.sz = r == 0;
            }
        }
    }

    /// Comparisons and BTST; the MR operations go on to [`Sim::mr_op`]. A compare sets the
    /// ALU flags only and keeps `SZ` (PGR 11-8, 11-29; the simulator's `alu::compare`).
    // TRLC-LINKS: REQ-TC-052
    fn compare(&mut self, c: &Comp) {
        match c {
            Comp::Comp(a, b) => {
                let (x, y) = (self.rx(a) as i32, self.rx(b) as i32);
                self.fl = Flags {
                    az: x == y,
                    an: x < y,
                    sz: self.fl.sz,
                    ..Default::default()
                };
            }
            Comp::CompU(a, b) => {
                let (x, y) = (self.rx(a), self.rx(b));
                self.fl = Flags {
                    az: x == y,
                    an: x < y,
                    sz: self.fl.sz,
                    ..Default::default()
                };
            }
            Comp::FComp(a, b) => {
                let o = arith::fcmp(self.fx(a), self.fx(b), self.fmode().boundary);
                self.fl = Flags {
                    az: o == Some(std::cmp::Ordering::Equal),
                    an: o == Some(std::cmp::Ordering::Less),
                    sz: self.fl.sz,
                    ..Default::default()
                };
            }
            Comp::Btst(a, n) => self.fl.sz = self.rx(a) & bit(*n) == 0,
            c => self.mr_op(c),
        }
    }

    /// Multiply-accumulate, saturation and rounding of an MR register.
    // TRLC-LINKS: REQ-TC-052
    fn mr_op(&mut self, c: &Comp) {
        match c {
            Comp::MrMul(acc, a, b, f, rnd) => {
                let (x, y) = (self.rx(a), self.rx(b));
                self.mr[mreg(acc)] = arith::mac(Acc::ZERO, (x, y), MacOp::new(*f, false, *rnd));
            }
            Comp::MrMac(acc, a, b, f, sub, rnd) => {
                let k = mreg(acc);
                self.mr[k] = arith::mac(
                    self.mr[k],
                    (self.rx(a), self.rx(b)),
                    MacOp::new(*f, *sub, *rnd),
                );
            }
            Comp::MrSat(acc, f) => self.mr[mreg(acc)] = arith::acc_sat(self.mr[mreg(acc)], *f),
            Comp::MrRnd(acc, f) => self.mr[mreg(acc)] = arith::acc_rnd(self.mr[mreg(acc)], *f),
            c => self.mr_move(c),
        }
    }

    /// Transfers between MR registers and data registers, and MR clear.
    // TRLC-LINKS: REQ-TC-052
    fn mr_move(&mut self, c: &Comp) {
        match c {
            Comp::MrSatTo(d, acc, f) => {
                let v = arith::acc_extract(arith::acc_sat(self.mr[mreg(acc)], *f), *f);
                self.r[dreg(d)] = rfix(v);
            }
            Comp::MrClear(acc) => self.mr[mreg(acc)] = Acc::ZERO,
            Comp::MrRead(d, acc, p) => {
                let v = self.mr[mreg(acc)].parts()[*p as usize];
                self.r[dreg(d)] = rfix(v);
            }
            Comp::MrWrite(acc, p, s) => {
                let k = mreg(acc);
                self.mr[k] = self.mr[k].set_part(*p as usize, self.rx(s));
            }
            _ => unreachable!("computation dispatched by Sim::comp"),
        }
    }

    /// The stub of mir::fixup_stub, by its effect (flags: those of its last instruction, a
    /// RECIPS or a multiply; nothing reads them).
    // TRLC-LINKS: REQ-TC-056
    fn fixup(&mut self, k: Fixup, d: usize, args: &[Reg]) {
        let fm = self.fmode();
        let b = fm.boundary;
        let r = match (k, args) {
            (Fixup::UnsignedFloat, [x, s]) => {
                arith::fround_int(i128::from(self.rx(x)), self.rx(s) as i32, FMode::ABI)
            }
            (Fixup::Div, [a, y, ma]) => self.fixup_div((a, y, ma), fm),
            (Fixup::Sqrt, [x]) => arith::frecips(arith::frsqrts(self.fx(x), b), b),
            // This element's own test (n <= 0); otherwise dst keeps its value.
            (Fixup::DivLanes, [a, y, ma, n]) if self.rx(n) as i32 <= 0 => {
                self.fixup_div((a, y, ma), fm)
            }
            (Fixup::DivLanes, [_, _, _, _]) => return,
            _ => unreachable!("fix-up with the wrong operands"),
        };
        self.set_f(d, r);
    }

    /// The division fix-up of operands `a` and `y`; the sign of `ma` + 1 picks the form
    /// (mir::fixup_stub).
    // TRLC-LINKS: REQ-TC-056
    fn fixup_div(&self, (a, y, ma): (&Reg, &Reg, &Reg), fm: FMode) -> u64 {
        let b = fm.boundary;
        let (fa, fy) = (self.fx(a), self.fx(y));
        if self.rx(ma).wrapping_add(1) as i32 >= 0 {
            let s = arith::fmul(arith::frecips(fa, b), fy, fm);
            arith::frecips(s, b)
        } else {
            arith::fmul(fa, arith::frecips(fy, b), fm)
        }
    }

    // TRLC-LINKS: REQ-TC-170
    /// A SHARC+ 64-bit operation (crate::dp::eval) on the 32-bit fields of its registers.
    fn dp(&mut self, k: crate::dp::DpKind, regs: &[Reg]) {
        let mut d = crate::regs::Regs::default();
        let mut u = crate::regs::Regs::default();
        crate::dp::defs_uses(k, regs, (&mut d, &mut u));
        let field = |r: &Reg| match r {
            Reg::R(n) => fixr(self.r[*n as usize]),
            _ => 0,
        };
        let ins: Vec<u32> = u.iter().map(field).collect();
        let e = crate::dp::eval(k, &ins);
        for (r, w) in d.iter().zip(&e.words) {
            if let Reg::R(n) = r {
                self.r[*n as usize] = rfix(*w);
            }
        }
        if let Some((az, an)) = e.flags {
            self.fl = Flags {
                az,
                an,
                ..Default::default()
            };
        }
    }

    /// The word of an argument location of a host call (I6: the caller's stack pointer).
    // TRLC-LINKS: REQ-TC-052
    fn arg_word(&self, l: &ArgLoc) -> u32 {
        match l {
            ArgLoc::Reg(n) => fixr(self.r[*n as usize]),
            ArgLoc::Stack(k) => self.dm.read(self.i[6] + 1 + k),
        }
    }

    /// One argument of a host call of type `t` at locations `ls`.
    // TRLC-LINKS: REQ-TC-052
    fn host_arg(&self, t: &Type, ls: &[ArgLoc]) -> Val {
        // f40: the whole 40-bit register, or two stack words (docs/abi.md).
        match (t, ls) {
            (Type::F40, [ArgLoc::Reg(n)]) => return Val::D(self.r[*n as usize] & 0xFF_FFFF_FFFF),
            (Type::F40, [ArgLoc::Stack(k), _]) => {
                let a = self.i[6] + 1 + k;
                let (w0, w1) = (self.dm.read(a), self.dm.read(a + 1));
                return Val::D((w0 as u64) << 8 | (w1 as u64 & 0xFF));
            }
            _ => {}
        }
        let ws: Vec<u32> = ls.iter().map(|l| self.arg_word(l)).collect();
        match ws.len() {
            1 => Val::W(ws[0]),
            _ if matches!(t, Type::V2(_)) => Val::V(ws[0], ws[1]),
            _ => Val::D(ws[0] as u64 | (ws[1] as u64) << 32),
        }
    }

    /// The result of a host call in R0 (and R1).
    // TRLC-LINKS: REQ-TC-052
    fn host_ret(&mut self, r: Option<Val>, ret: Option<Type>) {
        match r {
            Some(Val::W(w)) => self.r[0] = rfix(w),
            Some(Val::D(d)) if ret == Some(Type::F40) => self.r[0] = d & 0xFF_FFFF_FFFF,
            Some(Val::D(d)) => {
                self.r[0] = rfix(d as u32);
                self.r[1] = rfix((d >> 32) as u32);
            }
            _ => {}
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn host(&mut self, name: &str) -> Result<(), Stop> {
        let sig = match self.module.sig_of(name) {
            Some(s) => s.clone(),
            None => return Err(Stop::Error(format!("call to undefined {}", name))),
        };
        let words: Vec<(u32, u32)> = sig
            .params
            .iter()
            .map(|t| crate::isel::arg_words(*t))
            .collect();
        let locs = crate::isel::arg_locs_split(&words, sig.params.len());
        let args: Vec<Val> = sig
            .params
            .iter()
            .zip(&locs)
            .map(|(t, ls)| self.host_arg(t, ls))
            .collect();
        let empty = Module::default();
        let mut it = sir::Interp::new(&empty);
        crate::legalize::host_helpers(&mut it);
        let r = it
            .call(name, &args)
            .map_err(|e| Stop::Error(format!("{}: {}", name, e)))?;
        self.host_ret(r, sig.ret);
        // Caller-saved registers are clobbered by a real callee; poison some of them.
        for n in [2usize, 4, 8, 12] {
            self.r[n] = rfix(0xDEAD_0000 | n as u32);
        }
        Ok(())
    }

    /// The instruction at `pc`, one unit of fuel spent, after the calls returning there
    /// were checked ([`Sim::close_guards`]).
    fn fetch(&mut self, pc: usize) -> Result<MI, Stop> {
        if self.fuel == 0 {
            return Err(Stop::OutOfFuel);
        }
        self.fuel -= 1;
        self.steps += 1;
        let mi = match self.prog.get(pc) {
            Some(m) => m.clone(),
            None => return Err(Stop::Error(format!("pc {} out of program", pc))),
        };
        self.close_guards(pc)?;
        Ok(mi)
    }

    /// The data part of an instruction: a multifunction instruction's parts, or any
    /// instruction that is not a change of flow or a frame routine.
    // TRLC-LINKS: REQ-TC-052
    fn exec_data(&mut self, mi: &MI, pc: usize) -> Result<(), Stop> {
        match mi {
            MI::Multi(parts) => self.exec_parallel(parts, pc),
            MI::Jump(..)
            | MI::JumpInd(..)
            | MI::Call(_)
            | MI::Rframe
            | MI::Do(..)
            | MI::SaveRegs(_)
            | MI::SaveIRegs(_)
            | MI::RestoreIRegs(_)
            | MI::RestoreRet(_) => Ok(()),
            _ => self.exec_simple(mi, pc),
        }
    }

    /// The address of label `l` of the function at `pc`.
    // TRLC-LINKS: REQ-TC-052
    fn label_at(&self, pc: usize, l: u32) -> Option<usize> {
        self.labels.get(&(self.func_of[pc], l)).copied()
    }

    /// The control part of an instruction: the branch it takes (target, delayed), if any.
    // TRLC-LINKS: REQ-TC-052
    fn control(&mut self, mi: &MI, pc: usize) -> Result<Option<(u32, bool)>, Stop> {
        match mi {
            MI::Jump(c, l, db) if self.holds(*c) => {
                let t = self
                    .label_at(pc, *l)
                    .ok_or_else(|| Stop::Error(format!("label {} not found", l)))?;
                Ok(Some((CODE + t as u32, *db)))
            }
            MI::JumpInd(Reg::M(m), Reg::I(i), db) => Ok(Some((
                self.i[*i as usize].wrapping_add(self.m[*m as usize]),
                *db,
            ))),
            MI::Call(s) => self.call_insn(pc, s).map(Some),
            MI::RestoreRet(n) => Ok(Some(self.restore_ret(*n))),
            m => self.frame_op(m, pc).map(|()| None),
        }
    }

    /// A direct call: CJUMP: R2 = I6, I6 = I7, delayed jump (PGR 4-119).
    // TRLC-LINKS: REQ-TC-052
    fn call_insn(&mut self, pc: usize, s: &str) -> Result<(u32, bool), Stop> {
        self.open_guard(pc, s)?;
        self.r[2] = rfix(self.i[6]);
        self.i[6] = self.i[7];
        let t = self
            .sym
            .get(s)
            .map(|x| x.1)
            .ok_or_else(|| Stop::Error(format!("no {}", s)))?;
        Ok((t, true))
    }

    /// RFRAME, DO and the shared save/restore routines of libsharc-rt (frame.rs,
    /// docs/abi.md) that do not branch.
    // TRLC-LINKS: REQ-TC-052
    fn frame_op(&mut self, mi: &MI, pc: usize) -> Result<(), Stop> {
        match mi {
            MI::Rframe => {
                self.i[7] = self.i[6];
                self.i[6] = self.dm.read(self.i[6]);
            }
            MI::SaveRegs(n) => self.save_regs(*n),
            MI::SaveIRegs(n) => self.save_iregs(*n),
            MI::RestoreIRegs(n) => self.restore_iregs(*n),
            MI::Do(c, l) => {
                let end = self
                    .label_at(pc, *l)
                    .ok_or_else(|| Stop::Error("DO end label".into()))?;
                let n = self.reg_read(*c);
                self.loops.push((pc + 1, end, n));
            }
            _ => {}
        }
        Ok(())
    }

    /// The stack word of the `k`-th register of the shared save area (below I6).
    // TRLC-LINKS: REQ-TC-052
    fn save_slot(&self, k: usize) -> u32 {
        self.i[6].wrapping_sub(2 + k as u32)
    }

    // TRLC-LINKS: REQ-TC-052
    fn save_regs(&mut self, n: u8) {
        for (k, r) in crate::mir::shared_regs(n).enumerate() {
            let a = self.save_slot(k);
            let v = self.reg_read(r);
            self.dm.write(a, v);
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn save_iregs(&mut self, n: u8) {
        for (k, r) in crate::mir::SHARED_ISAVE[..n as usize].iter().enumerate() {
            let a = self.i[4].wrapping_sub(k as u32);
            let v = self.reg_read(Reg::I(*r));
            self.dm.write(a, v);
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn restore_iregs(&mut self, n: u8) {
        for (k, r) in crate::mir::SHARED_ISAVE[..n as usize].iter().enumerate() {
            let a = self.i[4].wrapping_sub(k as u32);
            let v = self.dm.read(a);
            self.reg_write(Reg::I(*r), v);
        }
    }

    /// The shared restore-and-return routine: the saved registers back, RFRAME, and the
    /// return branch (not delayed).
    // TRLC-LINKS: REQ-TC-052
    fn restore_ret(&mut self, n: u8) -> (u32, bool) {
        for (k, r) in crate::mir::shared_regs(n).enumerate() {
            let a = self.save_slot(k);
            let v = self.dm.read(a);
            self.reg_write(r, v);
        }
        let ra = self.dm.read(self.i[6].wrapping_sub(1));
        self.i[7] = self.i[6];
        self.i[6] = self.dm.read(self.i[6]);
        (ra.wrapping_add(self.m[14]), false)
    }

    /// DO loop end at `pc`: loop back while the count lasts (counter-based, LCE).
    // TRLC-LINKS: REQ-TC-052
    fn loop_end(&mut self, pc: usize, next: &mut usize) {
        let Some(&(start, end, n)) = self.loops.last() else {
            return;
        };
        if pc != end {
            return;
        }
        if n > 1 {
            self.loops.last_mut().unwrap().2 = n - 1;
            *next = start;
        } else {
            self.loops.pop();
        }
    }

    /// The delayed branch in `pending` (target, delay slots still to execute) and this
    /// instruction's `jump`: true when the harness return address is reached.
    // TRLC-LINKS: REQ-TC-052
    fn branch(
        &mut self,
        pending: &mut Option<(u32, u32)>,
        jump: Option<(u32, bool)>,
        next: &mut usize,
    ) -> Result<bool, Stop> {
        if let Some((t, rem)) = pending.take() {
            if rem != 1 {
                *pending = Some((t, rem - 1));
            } else if self.arrive(t, next)? {
                return Ok(true);
            }
        }
        let Some((t, db)) = jump else {
            return Ok(false);
        };
        if db {
            *pending = Some((t, 2));
            return Ok(false);
        }
        self.arrive(t, next)
    }

    // TRLC-LINKS: REQ-TC-052
    fn run(&mut self, mut pc: usize) -> Result<(), Stop> {
        // (target, delay slots still to execute)
        let mut pending: Option<(u32, u32)> = None;
        loop {
            let mi = self.fetch(pc)?;
            let mut next = pc + 1;
            self.exec_data(&mi, pc)?;
            let jump = self.control(&mi, pc)?;
            if jump.is_none() && pending.is_none() {
                self.loop_end(pc, &mut next);
            }
            if self.branch(&mut pending, jump, &mut next)? {
                return Ok(());
            }
            if !matches!(mi, MI::Label(_) | MI::Loc(..) | MI::Use(_) | MI::Def(_)) {
                self.mode_tick();
            }
            pc = next;
        }
    }

    /// Takes the registers a part of a multifunction instruction changed (against `s0`, the
    /// values before the instruction) into `out`.
    // TRLC-LINKS: REQ-TC-052
    fn merge_changes(&self, s0: &Regs, out: &mut Regs) {
        for k in 0..16 {
            keep_change(&mut out.0[k], self.r[k], s0.0[k]);
            keep_change(&mut out.5[k], self.s[k], s0.5[k]);
            keep_change(&mut out.1[k], self.i[k], s0.1[k]);
            keep_change(&mut out.2[k], self.m[k], s0.2[k]);
        }
        for k in 0..2 {
            keep_change(&mut out.3[k], self.mr[k], s0.3[k]);
        }
        keep_change(&mut out.4, self.fl, s0.4);
        keep_change(&mut out.6, self.fl_y, s0.6);
    }

    /// Executes the parts of a multifunction instruction in parallel: every part reads the
    /// registers as they were before the instruction, and the writes land together. The
    /// software-pipelined listings of PGR 3-34 (3-4, 3-5) rely on this: `MRF = MRF - R5 * R6,
    /// R5 = DM(I1, M2)` multiplies the previous R5. The DM access is complete before the PM
    /// access (PGR 7-20).
    // TRLC-LINKS: REQ-TC-052
    fn exec_parallel(&mut self, parts: &[MI], pc: usize) -> Result<(), Stop> {
        let s0: Regs = (self.r, self.i, self.m, self.mr, self.fl, self.s, self.fl_y);
        let mut out = s0;
        let (pm, dm): (Vec<&MI>, Vec<&MI>) = parts.iter().partition(|p| p.on_pm());
        for p in dm.into_iter().chain(pm) {
            (self.r, self.i, self.m, self.mr, self.fl, self.s, self.fl_y) = s0;
            self.exec_simple(p, pc)?;
            self.merge_changes(&s0, &mut out);
        }
        (self.r, self.i, self.m, self.mr, self.fl, self.s, self.fl_y) = out;
        Ok(())
    }

    /// Executes one non-control instruction (also a part of a multifunction instruction).
    /// MODE1 PEYEN (bit 21, PGR A-5): SIMD.
    fn simd(&self) -> bool {
        self.mode_eff[0] & (1 << 21) != 0
    }

    /// A data-register load that MODE1 BDCST1 / BDCST9 broadcasts to both processing
    /// elements: through I1 from DM, or through I9 from PM (PGR 6-28).
    // TRLC-LINKS: REQ-TC-052
    fn broadcast(&self, pm: bool, a: &Addr) -> bool {
        let base = match a {
            Addr::Off(p, _) | Addr::Post(p, _) | Addr::PostImm(p, _) | Addr::PreM(p, _) => *p,
            _ => return false,
        };
        let m = self.mode_eff[0];
        match (base, pm) {
            (Reg::I(1), false) => m & crate::mir::BDCST1 != 0,
            (Reg::I(9), true) => m & crate::mir::BDCST9 != 0,
            _ => false,
        }
    }

    fn exec_simple(&mut self, mi: &MI, pc: usize) -> Result<(), Stop> {
        if self.simd() {
            return self.exec_simd(mi, pc);
        }
        self.exec_sisd(mi, pc)
    }

    /// `d = s` (one register move of `exec_sisd`).
    fn mov(&mut self, d: Reg, s: Reg) {
        match (d, s) {
            // Register-file moves carry all 40 bits.
            (Reg::R(a), Reg::R(b)) => self.r[a as usize] = self.r[b as usize],
            // PX <-> register file: the upper 40 bits of PX (PGR 2-10).
            (Reg::R(a), Reg::Sys(Sys::Px)) => {
                let hi = *self.sys.get(&Sys::Px2).unwrap_or(&0) as u64;
                let lo = *self.sys.get(&Sys::Px1).unwrap_or(&0) as u64;
                self.r[a as usize] = hi << 8 | lo >> 24;
            }
            (Reg::Sys(Sys::Px), Reg::R(b)) => {
                let v = self.r[b as usize];
                self.sys.insert(Sys::Px2, (v >> 8) as u32);
                self.sys.insert(Sys::Px1, ((v & 0xFF) << 24) as u32);
            }
            _ => {
                let v = self.reg_read(s);
                self.reg_write(d, v);
            }
        }
    }

    /// Executes a conditional computation.
    // TRLC-LINKS: REQ-TC-052
    fn comp_if(&mut self, c: Option<Cc>, comp: &Comp) {
        if self.holds(c) {
            self.comp(comp);
        }
    }

    /// Executes a conditional register move.
    // TRLC-LINKS: REQ-TC-052
    fn mov_if(&mut self, c: Option<Cc>, (d, s): (Reg, Reg)) {
        if self.holds(c) {
            self.mov(d, s);
        }
    }

    /// The value of an immediate (a symbol's address plus its offset).
    // TRLC-LINKS: REQ-TC-052
    fn imm(&self, imm: &Imm) -> Result<u32, Stop> {
        match imm {
            Imm::Num(n) => Ok(*n),
            Imm::Sym(s, o) => match self.sym.get(s) {
                Some(x) => Ok(x.1.wrapping_add(*o as u32)),
                None => Err(Stop::Error(format!("unknown symbol {}", s))),
            },
        }
    }

    /// The memory space of an access (`pm`: PM).
    // TRLC-LINKS: REQ-TC-052
    fn space(pm: bool) -> Space {
        if pm {
            Space::Pm
        } else {
            Space::Dm
        }
    }

    /// A load in SISD mode.
    // TRLC-LINKS: REQ-TC-052
    fn load_sisd(&mut self, d: Reg, pm: bool, a: &Addr) -> Result<(), Stop> {
        if d == Reg::Sys(Sys::Px) {
            return self.load_lw(pm, a);
        }
        let bd = self.broadcast(pm, a);
        let (ad, upd) = self.addr(a)?;
        if let (true, Reg::R(n)) = (self.is_wide(ad), d) {
            // A data register and a native 40-bit word: all 40 bits (PGR 7-20), to PEy's
            // register too when the load is a broadcast (PGR figure 7-26).
            self.r[n as usize] = self.mem(Self::space(pm)).read40(ad);
            if bd {
                self.s[n as usize] = self.r[n as usize];
            }
            self.post(upd);
            return Ok(());
        }
        let v = self.mem(Self::space(pm)).read(ad);
        self.post(upd);
        self.reg_write(d, v);
        // A broadcast load in SISD mode also writes the PEy register (PGR 6-28).
        if let (true, Reg::R(n)) = (bd, d) {
            self.s[n as usize] = rfix(v);
        }
        Ok(())
    }

    /// `PX = DM(a) (LW)`: PX1 from the even word of the pair `a` is in, PX2 from the odd one
    /// (PGR 6-8: the low address bit does not select).
    // TRLC-LINKS: REQ-TC-1524
    fn load_lw(&mut self, pm: bool, a: &Addr) -> Result<(), Stop> {
        let (ad, upd) = self.addr(a)?;
        let (lo, hi) = (ad & !1, ad | 1);
        let v1 = self.mem(Self::space(pm)).read(lo);
        let v2 = self.mem(Self::space(pm)).read(hi);
        self.post(upd);
        self.reg_write(Reg::Sys(Sys::Px1), v1);
        self.reg_write(Reg::Sys(Sys::Px2), v2);
        Ok(())
    }

    /// `DM(a) = PX (LW)`.
    // TRLC-LINKS: REQ-TC-1524
    fn store_lw(&mut self, pm: bool, a: &Addr) -> Result<(), Stop> {
        let v1 = self.reg_read(Reg::Sys(Sys::Px1));
        let v2 = self.reg_read(Reg::Sys(Sys::Px2));
        let (ad, upd) = self.addr(a)?;
        self.mem(Self::space(pm)).write(ad & !1, v1);
        self.mem(Self::space(pm)).write(ad | 1, v2);
        self.post(upd);
        Ok(())
    }

    /// A store in SISD mode (`PC`: the address of the instruction at `pc`).
    // TRLC-LINKS: REQ-TC-052
    fn store_sisd(&mut self, pc: usize, (s, pm, a): (Reg, bool, &Addr)) -> Result<(), Stop> {
        if s == Reg::Sys(Sys::Px) {
            return self.store_lw(pm, a);
        }
        let v = if s == Reg::Sys(Sys::Pc) {
            CODE + pc as u32
        } else {
            self.reg_read(s)
        };
        let (ad, upd) = self.addr(a)?;
        if let (true, Reg::R(n)) = (self.is_wide(ad), s) {
            let x = self.r[n as usize] & 0xFF_FFFF_FFFF;
            self.mem(Self::space(pm)).write40(ad, x);
        } else {
            self.mem(Self::space(pm)).write(ad, v);
        }
        self.post(upd);
        Ok(())
    }

    /// Whether `ad` is a word of a native 40-bit object (`Global::wide`).
    // TRLC-LINKS: REQ-TC-1527
    fn is_wide(&self, ad: u32) -> bool {
        let inside = |g: &sir::Global| {
            g.wide
                && self
                    .sym
                    .get(&g.name)
                    .is_some_and(|x| (x.1..x.1 + g.words.max(1)).contains(&ad))
        };
        self.module.globals.iter().any(inside)
    }

    /// [`Self::exec_simple`] in SISD mode (also the DAG operations of SIMD mode, which
    /// happen once).
    // TRLC-LINKS: REQ-TC-052
    fn exec_sisd(&mut self, mi: &MI, pc: usize) -> Result<(), Stop> {
        match mi {
            MI::Comp(c, comp) => self.comp_if(*c, comp),
            MI::Mov(c, d, s) => self.mov_if(*c, (*d, *s)),
            MI::Li(d, imm) => {
                let v = self.imm(imm)?;
                self.reg_write(*d, v);
            }
            MI::Nop | MI::PushSts | MI::PopSts | MI::Vol(_) => {}
            m => return self.exec_memory(m, pc),
        }
        Ok(())
    }

    /// The loads and stores of SISD mode ([`Self::exec_sisd`]).
    // TRLC-LINKS: REQ-TC-052
    fn exec_memory(&mut self, mi: &MI, pc: usize) -> Result<(), Stop> {
        match mi {
            MI::Ld(d, pm, a) => self.load_sisd(*d, *pm, a)?,
            MI::LdIf(cc, d, pm, a) => self.load_if(*cc, (*d, *pm, a))?,
            MI::St(s, pm, a) => self.store_sisd(pc, (*s, *pm, a))?,
            m => return self.exec_lanes(m),
        }
        Ok(())
    }

    /// A load where `cc` holds.
    // TRLC-LINKS: REQ-TC-052
    fn load_if(&mut self, cc: Cc, (d, pm, a): (Reg, bool, &Addr)) -> Result<(), Stop> {
        if self.cond(cc) {
            self.load_sisd(d, pm, a)?;
        }
        Ok(())
    }

    /// SIMD entry: the S copies of `rs`, then MODE1 PEYEN (and `extra`) at once.
    // TRLC-LINKS: REQ-TC-052
    fn simd_on(&mut self, rs: &[(Reg, Reg)], extra: u32) {
        self.s_copies(rs);
        let filled = extra & crate::modefill::FILLED != 0;
        let extra = extra & !crate::modefill::FILLED;
        let v = self.reg_read(Reg::Sys(Sys::Mode1)) | crate::mir::PEYEN | extra;
        self.reg_write(Reg::Sys(Sys::Mode1), v);
        // The expansion's NOP covers the effect latency; a filled toggle's next instruction
        // runs with the old mode (crate::modefill).
        if !filled {
            self.mode_now();
        }
    }

    /// `Sd = Rs` for each `(d, s)` of `rs` ([`MI::SimdOn`], [`MI::ToS`]).
    // TRLC-LINKS: REQ-TC-052
    fn s_copies(&mut self, rs: &[(Reg, Reg)]) {
        for r in rs {
            if let (Reg::R(d), Reg::R(n)) = r {
                self.s[*d as usize] = self.r[*n as usize];
            }
        }
    }

    /// SIMD entry and the transfers between the processing elements ([`Self::exec_sisd`]).
    // TRLC-LINKS: REQ-TC-052
    fn exec_lanes(&mut self, mi: &MI) -> Result<(), Stop> {
        match mi {
            MI::SimdOn(rs, extra) => self.simd_on(rs, *extra),
            MI::ToS(rs) => self.s_copies(rs),
            MI::FromS(Reg::R(d), Reg::R(n)) => {
                self.r[*d as usize] = self.s[*n as usize];
            }
            // `Rx <-> Sy`: all 40 bits each way, the same in SISD and SIMD mode (PGR 9-22).
            MI::Swap(Reg::R(x), Reg::R(y)) => {
                let (a, b) = (self.r[*x as usize], self.s[*y as usize]);
                self.r[*x as usize] = b;
                self.s[*y as usize] = a;
            }
            m => return self.exec_dag(m),
        }
        Ok(())
    }

    /// DAG modifies, bit operations on system registers and IDLE ([`Self::exec_sisd`]).
    // TRLC-LINKS: REQ-TC-052
    fn exec_dag(&mut self, mi: &MI) -> Result<(), Stop> {
        match mi {
            MI::Modify(Reg::I(d), Reg::I(s), imm) => {
                let (d, s) = (*d as usize, *s as usize);
                self.i[d] = sir::interp::circ_add(self.i[s], *imm, (self.b[s], self.l[s]));
            }
            MI::ModifyM(Reg::I(d), Reg::I(s), Reg::M(m)) => {
                let (d, s) = (*d as usize, *s as usize);
                self.i[d] = sir::interp::circ_add(
                    self.i[s],
                    self.m[*m as usize] as i32,
                    (self.b[s], self.l[s]),
                );
            }
            MI::Bit(op, s, mask) => {
                let v = self.reg_read(Reg::Sys(*s));
                let n = match *op {
                    "SET" => v | mask,
                    "CLR" => v & !mask,
                    _ => v ^ mask,
                };
                self.reg_write(Reg::Sys(*s), n);
            }
            MI::Idle => return Err(Stop::Error("IDLE reached".into())),
            m => return Err(Stop::Error(format!("cannot execute {:?}", m))),
        }
        Ok(())
    }

    /// The two words a SIMD data access moves: at the address for PEx (the explicit
    /// register) and at the address + 1 for PEy, or the same word for both when `bd`
    /// (broadcast); the DAG update happens once.
    // TRLC-LINKS: REQ-TC-052
    fn simd_read(&mut self, (pm, a): (bool, &Addr), bd: bool) -> Result<(u32, u32), Stop> {
        let (ad, upd) = self.addr(a)?;
        let sp = Self::space(pm);
        let w_ad = if bd { ad } else { ad.wrapping_add(1) };
        let (v, w) = (self.mem(sp).read(ad), self.mem(sp).read(w_ad));
        self.post(upd);
        Ok((v, w))
    }

    /// A SIMD store of the words `v` (at the address) and `w` (at the address + 1).
    // TRLC-LINKS: REQ-TC-052
    fn simd_write(&mut self, (v, w): (u32, u32), pm: bool, a: &Addr) -> Result<(), Stop> {
        let (ad, upd) = self.addr(a)?;
        let sp = Self::space(pm);
        self.mem(sp).write(ad, v);
        self.mem(sp).write(ad.wrapping_add(1), w);
        self.post(upd);
        Ok(())
    }

    /// Runs `f` as PEy: on the S registers and PEy's flags.
    // TRLC-LINKS: REQ-TC-052
    fn as_pey(&mut self, f: impl FnOnce(&mut Self)) {
        std::mem::swap(&mut self.r, &mut self.s);
        std::mem::swap(&mut self.fl, &mut self.fl_y);
        f(self);
        std::mem::swap(&mut self.r, &mut self.s);
        std::mem::swap(&mut self.fl, &mut self.fl_y);
    }

    /// A data-register move `a = b` in both processing elements, each where its own flags
    /// meet the condition (PGR 4-93).
    // TRLC-LINKS: REQ-TC-052
    fn simd_mov(&mut self, c: Option<Cc>, (a, b): (usize, usize)) {
        if self.holds(c) {
            self.r[a] = self.r[b];
        }
        let mut y = false;
        self.as_pey(|me| y = me.holds(c));
        if y {
            self.s[a] = self.s[b];
        }
    }

    /// A computation in both processing elements, PEy (on S) first, each where its own
    /// flags meet the condition (PGR 4-93).
    // TRLC-LINKS: REQ-TC-052
    fn simd_comp(&mut self, c: Option<Cc>, comp: &Comp) {
        self.as_pey(|me| me.comp_if(c, comp));
        self.comp_if(c, comp);
    }

    /// One instruction in SIMD mode, as used by compiled code: unconditional computations and
    /// register moves run in PEx and, on the complementary S registers, in PEy; a data-register
    /// access of normal-word memory also moves the implicit word at address + 1 (PGR 6-26,
    /// table 6-4); DAG updates happen once.
    // TRLC-LINKS: REQ-TC-052
    fn exec_simd(&mut self, mi: &MI, pc: usize) -> Result<(), Stop> {
        match mi {
            MI::SimdOff(extra) => {
                let filled = extra & crate::modefill::FILLED != 0;
                let v = self.reg_read(Reg::Sys(Sys::Mode1)) & !(crate::mir::PEYEN | extra);
                self.reg_write(Reg::Sys(Sys::Mode1), v & !crate::modefill::FILLED);
                if !filled {
                    self.mode_now();
                }
            }
            MI::Nop | MI::Use(_) | MI::Vol(_) => {}
            // DAG operations happen once (PGR 6-26); the swap is mode independent (PGR 9-22).
            // MODE1 is shared by both elements.
            MI::Modify(..)
            | MI::ModifyM(..)
            | MI::Swap(..)
            | MI::Bit(..)
            | MI::Mov(None, Reg::I(_), Reg::I(_))
            | MI::Li(Reg::M(_), _) => return self.exec_sisd(mi, pc),
            MI::Comp(c, comp) => self.simd_comp(*c, comp),
            MI::Mov(c, Reg::R(a), Reg::R(b)) => self.simd_mov(*c, (*a as usize, *b as usize)),
            m => return self.simd_access(m, pc),
        }
        Ok(())
    }

    /// The data-register memory accesses of SIMD mode ([`Self::exec_simd`]).
    // TRLC-LINKS: REQ-TC-052
    fn simd_access(&mut self, mi: &MI, pc: usize) -> Result<(), Stop> {
        if self.one_value_move(mi) {
            return self.exec_sisd(mi, pc);
        }
        match mi {
            // PX has no complement: the transfer fills both elements (PGR table 4-43).
            MI::Mov(None, Reg::R(d), Reg::Sys(Sys::Px)) => {
                self.mov(Reg::R(*d), Reg::Sys(Sys::Px));
                self.s[*d as usize] = self.r[*d as usize];
            }
            MI::Li(Reg::R(d), imm) => {
                // PGR 9-62: type 17 immediate load writes both PEx and PEy in SIMD mode.
                let v = self.imm(imm)?;
                self.r[*d as usize] = rfix(v);
                self.s[*d as usize] = rfix(v);
            }
            MI::Ld(Reg::R(d), pm, a) => {
                let bd = self.broadcast(*pm, a);
                let (v, w) = self.simd_read((*pm, a), bd)?;
                self.r[*d as usize] = rfix(v);
                self.s[*d as usize] = rfix(w);
            }
            MI::LdC(Reg::R(_), ..) | MI::StC(Reg::R(_), ..) => self.simd_complement(mi)?,
            MI::St(Reg::R(d), pm, a) => {
                let (v, w) = (fixr(self.r[*d as usize]), fixr(self.s[*d as usize]));
                self.simd_write((v, w), *pm, a)?;
            }
            m => {
                return Err(Stop::Error(format!(
                    "unsupported in SIMD mode at {}: {:?}",
                    pc, m
                )))
            }
        }
        Ok(())
    }

    /// Complement-named accesses (PGR 6-27): PEy's register at the address, PEx's at
    /// address + 1.
    // TRLC-LINKS: REQ-TC-052
    fn simd_complement(&mut self, mi: &MI) -> Result<(), Stop> {
        match mi {
            MI::LdC(Reg::R(d), pm, a) => {
                let (v, w) = self.simd_read((*pm, a), false)?;
                self.s[*d as usize] = rfix(v);
                self.r[*d as usize] = rfix(w);
            }
            MI::StC(Reg::R(d), pm, a) => {
                let (v, w) = (fixr(self.s[*d as usize]), fixr(self.r[*d as usize]));
                self.simd_write((v, w), *pm, a)?;
            }
            _ => {}
        }
        Ok(())
    }

    /// Whether `mi` moves one value in SIMD mode as in SISD mode: a long-word move of PX
    /// (PGR 7-48), PEx's register to PX (PGR table 4-44: no implicit move), or a data
    /// register and a native 40-bit word (PGR 7-44: only the explicit access).
    // TRLC-LINKS: REQ-TC-1590
    fn one_value_move(&mut self, mi: &MI) -> bool {
        match mi {
            MI::Mov(None, Reg::Sys(Sys::Px), Reg::R(_)) => true,
            MI::Ld(r, _, _) | MI::St(r, _, _) if *r == Reg::Sys(Sys::Px) => true,
            MI::Ld(Reg::R(_), _, a) | MI::St(Reg::R(_), _, a) => {
                self.addr(a).is_ok_and(|(ad, _)| self.is_wide(ad))
            }
            _ => false,
        }
    }

    /// Transfers control to address `t`; true when the harness return address is reached.
    /// Host functions run at once and return to their caller.
    fn arrive(&mut self, t: u32, next: &mut usize) -> Result<bool, Stop> {
        if t == HALT {
            return Ok(true);
        }
        if let Some(name) = self.externs.get(&t).cloned() {
            self.host(&name)?;
            // Return like an epilogue: target = DM(I6 - 1) + 1, then RFRAME.
            let ret = self.dm.read(self.i[6] - 1) + 1;
            self.i[7] = self.i[6];
            self.i[6] = self.dm.read(self.i[6]);
            return self.arrive(ret, next);
        }
        if t < CODE || (t - CODE) as usize >= self.prog.len() {
            return Err(Stop::Error(format!("jump to 0x{:X}", t)));
        }
        *next = (t - CODE) as usize;
        Ok(false)
    }

    /// Reads `n` words of a global.
    pub fn read_global(&mut self, name: &str, n: u32) -> Option<Vec<u32>> {
        let (s, a) = *self.sym.get(name)?;
        Some((0..n).map(|k| self.mem(s).read(a + k)).collect())
    }

    /// Stack pointer and frame pointer, to check that calls are balanced.
    pub fn sp_fp(&self) -> (u32, u32) {
        (self.i[7], self.i[6])
    }
}

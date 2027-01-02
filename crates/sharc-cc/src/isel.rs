// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Instruction selection: legalized `sir` to [`MFunc`] over virtual registers.
//!
//! Value representation: 32-bit scalars in one R-class register; pointers in an index
//! register of the DAG that serves their space (I1 class for DM, I2 for PM, PGR 6-1);
//! 64-bit scalars and two-lane vectors in two R registers (low word / lane 0 first);
//! circular pointers in three R registers (pointer, base, length); accumulators in an
//! Mr-class register (MRF/MRB).

use crate::legalize::Unsupported;
use crate::mir::{self, Addr, Cc, Class, Comp, MFunc, Op1, Op2, Reg, Sys, MI, WCET_LOOP};
use sir::arith::MulFmt;
use sir::{Block, Cond, Function, Inst, Module, Opcode, Space, Term, Type, Value};
use std::collections::{BTreeMap, BTreeSet};

mod arith;
mod call;
mod conv;
pub(crate) mod dp;
pub(crate) mod fdiv;
mod hwloop;
mod inst;
pub(crate) mod internal;
mod term;

#[path = "isel_chain.rs"]
mod chain;

pub use hwloop::HwLoop;

/// Register representation of an IR value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VR {
    One(Reg),
    Two(Reg, Reg),
    Three(Reg, Reg, Reg),
}

impl VR {
    // TRLC-LINKS: REQ-TC-052
    fn regs(self) -> Vec<Reg> {
        match self {
            VR::One(a) => vec![a],
            VR::Two(a, b) => vec![a, b],
            VR::Three(a, b, c) => vec![a, b, c],
        }
    }
}

/// Argument registers in order (docs/abi.md).
pub const ARG_REGS: [u8; 3] = [4, 8, 12];

/// A word-slot assignment for call arguments: register index or stack word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgLoc {
    Reg(u8),
    Stack(u32),
}

// TRLC-LINKS: REQ-TC-052
/// Assigns argument words per docs/abi.md. `fixed` is the number of non-variadic arguments.
pub fn arg_locs(words: &[u32], fixed: usize) -> Vec<Vec<ArgLoc>> {
    let ws: Vec<(u32, u32)> = words.iter().map(|w| (*w, *w)).collect();
    arg_locs_split(&ws, fixed)
}

// TRLC-LINKS: REQ-TC-052
/// [`arg_locs`] with separate register and stack word counts per argument (an `f40` takes
/// one 40-bit register or two stack words in the memory layout, docs/abi.md).
pub fn arg_locs_split(words: &[(u32, u32)], fixed: usize) -> Vec<Vec<ArgLoc>> {
    let mut next_reg = 0;
    let mut stack = 0;
    let mut regs_done = false;
    let mut out = Vec::new();
    for (k, &(w, sw)) in words.iter().enumerate() {
        if k >= fixed {
            regs_done = true;
        }
        let locs = if !regs_done && next_reg + w as usize <= ARG_REGS.len() {
            take_arg_regs(&mut next_reg, w)
        } else {
            regs_done = true;
            take_arg_stack(&mut stack, sw)
        };
        out.push(locs);
    }
    out
}

// TRLC-LINKS: REQ-TC-052
fn take_arg_regs(next_reg: &mut usize, count: u32) -> Vec<ArgLoc> {
    let start = *next_reg;
    *next_reg += count as usize;
    (start..*next_reg)
        .map(|i| ArgLoc::Reg(ARG_REGS[i]))
        .collect()
}

// TRLC-LINKS: REQ-TC-052
fn take_arg_stack(stack: &mut u32, count: u32) -> Vec<ArgLoc> {
    let start = *stack;
    *stack += count;
    (start..*stack).map(ArgLoc::Stack).collect()
}

// TRLC-LINKS: REQ-TC-052
/// (register words, stack words) of an argument of this type.
pub fn arg_words(t: Type) -> (u32, u32) {
    match t {
        Type::F40 => (1, 2),
        t => (reg_words(t), reg_words(t)),
    }
}

// TRLC-LINKS: REQ-TC-052
/// Words a value of this type occupies in registers and argument slots.
pub fn reg_words(t: Type) -> u32 {
    match t {
        Type::I64 | Type::U64 | Type::F64 | Type::V2(_) => 2,
        Type::Circ(_) | Type::Acc => 3,
        _ => 1,
    }
}

// TRLC-LINKS: REQ-TC-052
fn space_pm(t: Type) -> bool {
    matches!(t, Type::Ptr(Space::Pm) | Type::Circ(Space::Pm))
}

struct Sel<'a> {
    m: &'a Module,
    f: &'a Function,
    mf: MFunc,
    /// The numbers of the volatile accesses (crate::volorder).
    numbers: BTreeMap<(usize, usize), u32>,
    vals: BTreeMap<Value, VR>,
    labels: Vec<u32>,
    /// Defining instruction of each value (block, index).
    defs: BTreeMap<Value, (u32, usize)>,
    /// Use counts (instructions and terminators).
    uses: BTreeMap<Value, u32>,
    /// `f32` to `f40` conversions that need no instruction ([`conv::free_widenings`]).
    free_widenings: BTreeSet<Value>,
    /// Values whose single use is in the same block: compares deferred to their use.
    deferred: BTreeMap<Value, (Cond, Value, Value)>,
    /// `and`/`not` trees of compares selected as flag chains ([`chain`]).
    chains: chain::Chains,
    /// Value ranges ([`sir::vrange`]): integers that convert to binary32 exactly.
    ranges: sir::vrange::Ranges,
    /// Predecessors for edge-local unsigned conversion bounds.
    preds: std::cell::OnceCell<Vec<Vec<Block>>>,
    /// Immediate dominators for loop selection and address reuse.
    idom: Vec<Option<Block>>,
    /// An asm leaves at most two of the six allocatable DM cursors free.
    tight_dm: bool,
    /// Operations computed by their (single) select: `IF cc d = x op y` (PGR 4-91,
    /// conditional compute) instead of `t = x op y; IF cc d = t`.
    cond_ops: BTreeSet<Value>,
    /// The last deferred compare emitted: (compare, instruction count after it, condition),
    /// so selects of one compare share its flags while nothing in between writes them.
    last_cmp: Option<(Value, usize, Cc)>,
    cur_block: u32,
    /// Edge stubs to emit after the current terminator.
    pending: Vec<(u32, sir::Target)>,
    /// `ptradd p, n` results used only as the address of loads/stores in their own block.
    addr_only: BTreeSet<Value>,
    /// Variable-offset ptradds used only as the position of a `circ.new`: an ALU add into a
    /// data register (the ring's index register is loaded from it), not an M-register
    /// MODIFY with its DAG stall ([`circ_position_only`]).
    circ_pos: BTreeSet<Value>,
    /// Loops lowered to hardware DO loops, by header block.
    loops: BTreeMap<u32, HwLoop>,
    /// Latch block -> DO end label of its loop.
    latch_end: BTreeMap<u32, u32>,
    /// Index of the instruction being selected in the current block.
    cur_pos: usize,
    /// Destination for the next `op2`: a loop-carried parameter updated in place.
    inplace: Option<Reg>,
    /// Rings kept in index registers ([`crate::circ`]), by loop header.
    rings: BTreeMap<u32, Vec<crate::circ::Ring>>,
    /// The index register of each ring parameter, once its loop header is selected, with
    /// the M register of a run-time step.
    ring_reg: BTreeMap<Value, (Reg, crate::circ::Ring, Option<Reg>)>,
    /// The plain index register of each offset tap of a ring (`MODIFY(v, k)`).
    ring_tap: BTreeMap<Value, Reg>,
    /// Per latch: the label where the rings of its loop end, and their index registers.
    ring_clr: BTreeMap<u32, (u32, Vec<Reg>)>,
    /// Constants of the inline exact divisions and square roots ([`fdiv`]).
    fx: fdiv::Consts,
    /// Single-use `conv i32/i1 -> f32` values folded into a same-block `fmul` by `2^k`.
    scaled_convs: BTreeSet<Value>,
    /// `fmul(conv(a), 2^k)` results folded into `RND(FLOAT a BY k)`: `(a, k)`.
    scaled_muls: BTreeMap<Value, (Value, i32)>,
    /// Entry-hoisted integer exponent registers for `scaled_muls`.
    scale_regs: BTreeMap<i32, Reg>,
    /// Block-local, non-updating index modifiers, keyed by index and DAG.
    index_mods: BTreeMap<(Value, bool), Reg>,
    /// Integer-to-pointer casts by source and DAG, with the block defining the copy.
    pointer_casts: BTreeMap<(Value, bool), (u32, VR)>,
    /// Function-local `Opcode::Stack` values mapped to their MIR frame slot index.
    stack_slots: BTreeMap<Value, u32>,
    /// Pointers that certainly point into internal memory, with their globals
    /// ([`internal::internal_pointers`]): only these take the long-word move of PX.
    internal: BTreeMap<Value, BTreeSet<String>>,
}

thread_local! {
    pub(crate) static FIXED_M: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

// TRLC-LINKS: REQ-TC-052
/// Runs `f` with the variable index and step registers hard-wired to M4/M12 (`true`) or
/// virtual M registers (`false`, the default). crate::lib compiles a function both ways when
/// it has any and keeps the cheaper one.
pub fn with_fixed_m<T>(fixed: bool, f: impl FnOnce() -> T) -> T {
    let old = FIXED_M.with(|c| c.replace(fixed));
    let r = f();
    FIXED_M.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-438, REQ-TC-1351, REQ-TC-1353
/// A label per sir block, with the block's frequency (sir::freq) for the allocator unless
/// `SIR_NO_FACTS` has `prob_ra`, and what the hints say about each loop (`SIR_LOOP_TRIPS`,
/// on by default).
fn block_labels(s: &mut Sel) {
    let keep = !sir::facts::fact_off("prob_ra");
    for fr in sir::freq::block_freq(s.f) {
        let l = s.mf.new_label();
        s.labels.push(l);
        keep.then(|| s.mf.label_freq.insert(l, fr));
    }
    if keep && sir::clock::settings::switch_on("SIR_LOOP_TRIPS") {
        let hints = sir::freq::loop_hints(s.f).into_iter().enumerate();
        for (b, h) in hints.filter_map(|(b, h)| Some((b, h?))) {
            s.mf.loop_hints.insert(s.labels[b], h);
        }
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-056
/// Selects instructions for one (legalized) function.
pub fn select(m: &Module, f: &Function) -> Result<MFunc, Unsupported> {
    if let Some(why) = &f.attrs.broken {
        return Err(Unsupported(format!("{}: {why}", f.name)));
    }
    let mut s = init_sel(m, f);
    note_defs_uses(&mut s, f);
    s.addr_only = find_addr_only(f);
    block_labels(&mut s);
    s.alloc_block_params();
    s.entry()?;
    // From here on: the entry's own loads of the arguments are not the program's.
    s.numbers = crate::volorder::numbers(f);
    s.fx_consts();
    s.find_scaled_floats();
    s.loops = hwloop::find_hw_loops(&s);
    s.rings = crate::circ::rings(f, &s.loops);
    for b in hwloop::layout(f, &s.loops) {
        s.block(b)?;
    }
    s.flush_stubs();
    s.mf.order = crate::volorder::Order::of(f, &s.mf);
    Ok(s.mf)
}

// TRLC-LINKS: REQ-TC-052
fn init_sel<'a>(m: &'a Module, f: &'a Function) -> Sel<'a> {
    Sel {
        m,
        f,
        mf: MFunc {
            places: Some(crate::extmem::Places::of(m, f.attrs.internal_pointers)),
            ..init_mfunc(f)
        },
        numbers: BTreeMap::new(),
        vals: BTreeMap::new(),
        labels: Vec::new(),
        defs: BTreeMap::new(),
        uses: BTreeMap::new(),
        free_widenings: conv::free_widenings(f),
        deferred: BTreeMap::new(),
        cond_ops: BTreeSet::new(),
        chains: Default::default(),
        ranges: sir::vrange::ranges(f),
        preds: Default::default(),
        idom: sir::verify::idoms(f),
        tight_dm: f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(asm_takes_most_dm_pointers),
        last_cmp: None,
        cur_block: 0,
        pending: Vec::new(),
        addr_only: Default::default(),
        circ_pos: circ_position_only(f),
        loops: BTreeMap::new(),
        latch_end: BTreeMap::new(),
        cur_pos: 0,
        inplace: None,
        rings: BTreeMap::new(),
        ring_reg: BTreeMap::new(),
        ring_tap: BTreeMap::new(),
        ring_clr: BTreeMap::new(),
        fx: fdiv::Consts::default(),
        scaled_convs: BTreeSet::new(),
        scaled_muls: BTreeMap::new(),
        scale_regs: BTreeMap::new(),
        index_mods: BTreeMap::new(),
        pointer_casts: BTreeMap::new(),
        stack_slots: BTreeMap::new(),
        internal: internal::internal_pointers(m, f),
    }
}

// TRLC-LINKS: REQ-TC-052
/// Whether inline assembly clobbers four or more of I0 to I5.
fn asm_takes_most_dm_pointers(i: &Inst) -> bool {
    let sir::Imm::Name(n) = &i.imm else {
        return false;
    };
    n.strip_prefix("asmop:")
        .and_then(|s| s.split(':').nth(1))
        .and_then(|s| call::parse_asm_clobbers(s).ok())
        .is_some_and(|regs| regs.iter().filter(|r| matches!(r, Reg::I(0..=5))).count() >= 4)
}

// TRLC-LINKS: REQ-TC-621
/// Exact binary32 power-of-two exponent `k` in `-126..=95` for `v = 2^k` (positive normal
/// power of two where `RND(FLOAT i32 BY k)` cannot underflow or overflow).
fn f32_pow2_exp(f: &Function, defs: &BTreeMap<Value, (u32, usize)>, v: Value) -> Option<i32> {
    let &(b, k) = defs.get(&v)?;
    let inst = &f.blocks[b as usize].insts[k];
    if inst.op != Opcode::Const || inst.ty != Some(Type::F32) {
        return None;
    }
    let sir::Imm::Int(raw) = inst.imm else {
        return None;
    };
    let bits = raw as u32;
    if (bits & 0x807F_FFFF) != 0 {
        return None;
    }
    let exp = ((bits >> 23) & 0xFF) as i32 - 127;
    (-126..=95).contains(&exp).then_some(exp)
}

// TRLC-LINKS: REQ-TC-052
/// Lets `comp` write `d`, and read it in place of `other`, which has the same value.
fn read_result(comp: &mut Comp, d: Reg, other: Reg) {
    let own = |r: &mut Reg| {
        if *r == other {
            *r = d;
        }
    };
    match comp {
        Comp::Op2(_, r, x, y) => {
            *r = d;
            own(x);
            own(y);
        }
        Comp::Op1(_, r, x) => {
            *r = d;
            own(x);
        }
        _ => unreachable!("only these computations are made conditional"),
    }
}

impl Sel<'_> {
    // TRLC-LINKS: REQ-TC-621
    /// Finds same-block `fmul(conv(integer -> f32, a), 2^k)` pairs whose `conv` has one use,
    /// deferring the `conv` and hoisting the integer exponent `k` into entry.
    fn find_scaled_floats(&mut self) {
        let this = &*self;
        let pairs: Vec<(Value, Value, Value, i32)> = this
            .f
            .blocks
            .iter()
            .enumerate()
            .flat_map(|(bi, blk)| {
                blk.insts
                    .iter()
                    .filter_map(move |inst| this.scaled_float_of(bi as u32, inst))
            })
            .collect();
        for (res, cv, a, exp) in pairs {
            self.scaled_convs.insert(cv);
            self.scaled_muls.insert(res, (a, exp));
            if !self.scale_regs.contains_key(&exp) {
                let r = self.li(exp as u32);
                self.scale_regs.insert(exp, r);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-621
    fn scaled_float_of(&self, bi: u32, inst: &Inst) -> Option<(Value, Value, Value, i32)> {
        if inst.op != Opcode::Mul || inst.ty != Some(Type::F32) || inst.args.len() != 2 {
            return None;
        }
        let res = inst.result?;
        let (cv, exp) = self.match_scaled_mul(bi, inst.args[0], inst.args[1])?;
        let (cb, ck) = self.defs[&cv];
        let a = self.f.blocks[cb as usize].insts[ck].args[0];
        Some((res, cv, a, exp))
    }

    // TRLC-LINKS: REQ-TC-621
    fn match_scaled_mul(&self, bi: u32, x: Value, y: Value) -> Option<(Value, i32)> {
        [(x, y), (y, x)].into_iter().find_map(|(cv, kv)| {
            let exp = f32_pow2_exp(self.f, &self.defs, kv)?;
            self.is_scalable_conv(bi, cv).then_some((cv, exp))
        })
    }

    // TRLC-LINKS: REQ-TC-621
    /// Whether `cv` is a single-use integer conversion of block `bi` that `FLOAT BY` can do.
    fn is_scalable_conv(&self, bi: u32, cv: Value) -> bool {
        if self.uses.get(&cv) != Some(&1) {
            return false;
        }
        let Some(&(cb, ck)) = self.defs.get(&cv) else {
            return false;
        };
        let ci = &self.f.blocks[cb as usize].insts[ck];
        if cb != bi || ci.op != Opcode::Conv || ci.ty != Some(Type::F32) {
            return false;
        }
        let src = ci.args[0];
        match self.ty(src) {
            Type::I32 | Type::I1 => true,
            Type::U32 => self.magnitude_bits(src),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-621
    /// Magnitudes usually have a clear sign bit. This only chooses a fast
    /// path: negative zero and NaNs still use the exact unsigned fix-up.
    fn magnitude_bits(&self, mut v: Value) -> bool {
        if self.mf.opt_size || !crate::target::five_stage() {
            return false;
        }
        while let Some(&(b, k)) = self.defs.get(&v) {
            let i = &self.f.blocks[b as usize].insts[k];
            let source = match i.op {
                Opcode::Bitcast => Some(i.args[0]),
                Opcode::Mul if i.ty == Some(Type::F32) => self.pow2_scaled(i),
                Opcode::Sqrt | Opcode::Abs => return i.ty == Some(Type::F32),
                _ => None,
            };
            let Some(x) = source else {
                return false;
            };
            v = x;
        }
        false
    }

    // TRLC-LINKS: REQ-TC-621
    /// The operand that the product `i` scales by a power of two.
    fn pow2_scaled(&self, i: &Inst) -> Option<Value> {
        let is_pow2 = |v| f32_pow2_exp(self.f, &self.defs, v).is_some();
        match (i.args[0], i.args[1]) {
            (x, k) if is_pow2(k) => Some(x),
            (k, x) if is_pow2(k) => Some(x),
            _ => None,
        }
    }
}

// TRLC-LINKS: REQ-TC-052
fn init_mfunc(f: &Function) -> MFunc {
    let insts = || f.blocks.iter().flat_map(|b| &b.insts);
    MFunc {
        name: f.name.clone(),
        export: f.attrs.export,
        interrupt: f.attrs.interrupt,
        fast_interrupt: f.attrs.fast_interrupt,
        returns: crate::endcheck::all_return(f),
        opt_size: f.attrs.opt_size,
        compact_calls: f.attrs.compact_calls,
        has_volatile: insts().any(|i| i.flags.vol),
        waits: insts().any(|i| i.flags.vol || i.op == Opcode::Intrin),
        cold_out_of_line: f.attrs.cold_out_of_line,
        fire_scratch: f.attrs.fire_scratch,
        external_code: f
            .attrs
            .section
            .as_deref()
            .is_some_and(|s| s.starts_with(".exttext")),
        ..Default::default()
    }
}

// TRLC-LINKS: REQ-TC-052
/// Variable-offset ptradds used only as same-block load/store addresses are folded into
/// `DM(Mx, Ix)` at each access instead of computing the pointer.
fn find_addr_only(f: &Function) -> BTreeSet<Value> {
    f.blocks
        .iter()
        .enumerate()
        .flat_map(|(bi, b)| {
            b.insts
                .iter()
                .filter(|i| i.op == Opcode::PtrAdd)
                .map(move |i| (bi, i.result.unwrap()))
        })
        .filter(|&(bi, r)| is_addr_only_ptradd(f, bi, r))
        .map(|(_, r)| r)
        .collect()
}

// TRLC-LINKS: REQ-TC-052
fn is_addr_only_ptradd(f: &Function, bi: usize, r: Value) -> bool {
    let mut count = 0;
    for (bj, bb) in f.blocks.iter().enumerate() {
        if bb.term.uses().contains(&r) {
            return false;
        }
        let Some(n) = count_block_addr_uses(f, bb, (r, bj == bi)) else {
            return false;
        };
        count += n;
    }
    count > 0
}

// TRLC-LINKS: REQ-TC-052
fn count_block_addr_uses(
    f: &Function,
    bb: &sir::BlockData,
    (r, same_blk): (Value, bool),
) -> Option<usize> {
    let mut n = 0;
    for j in &bb.insts {
        n += count_inst_addr_uses(f, j, (r, same_blk))?;
    }
    Some(n)
}

// TRLC-LINKS: REQ-TC-052
fn count_inst_addr_uses(f: &Function, j: &Inst, (r, same_blk): (Value, bool)) -> Option<usize> {
    let mut n = 0;
    for (k, _) in j.args.iter().enumerate().filter(|(_, a)| **a == r) {
        if !same_blk || k != 0 || !is_word1_addr_use(f, j) {
            return None;
        }
        n += 1;
    }
    Some(n)
}

// TRLC-LINKS: REQ-TC-052
fn is_word1_addr_use(f: &Function, j: &Inst) -> bool {
    match j.op {
        Opcode::Load => j.ty.is_some_and(|t| t.words() == 1 && t != Type::Acc),
        Opcode::Store => f.ty(j.args[1]).words() == 1,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-053
/// The variable-offset ptradds of `f` whose every use is the position operand of a
/// `circ.new` (`Sel::circ_pos`).
fn circ_position_only(f: &Function) -> BTreeSet<Value> {
    let insts = || f.blocks.iter().flat_map(|b| b.insts.iter());
    let in_terms = |r: Value| f.blocks.iter().any(|b| b.term.uses().contains(&r));
    let only_pos = |r: Value| {
        let mut uses = insts().flat_map(|j| {
            let at = j.args.iter().enumerate().filter(move |(_, a)| **a == r);
            at.map(move |(k, _)| j.op == Opcode::CircNew && k == 2)
        });
        let first = uses.next();
        first == Some(true) && uses.all(|u| u) && !in_terms(r)
    };
    let var = |i: &Inst| i.op == Opcode::PtrAdd && const_arg(f, i.args[1]).is_none();
    insts()
        .filter(|i| var(i))
        .filter_map(|i| i.result)
        .filter(|r| only_pos(*r))
        .collect()
}

// TRLC-LINKS: REQ-TC-053
/// The constant `v` holds, if a `const` defines it.
fn const_arg(f: &Function, v: Value) -> Option<i64> {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .find_map(|i| match (i.result, i.op, &i.imm) {
            (Some(r), Opcode::Const, sir::Imm::Int(n)) if r == v => Some(*n),
            _ => None,
        })
}

// TRLC-LINKS: REQ-TC-052
/// Where each value is defined (block, position) and how often it is used.
fn note_defs_uses(s: &mut Sel, f: &Function) {
    for (bi, b) in f.blocks.iter().enumerate() {
        for (k, r) in b
            .insts
            .iter()
            .enumerate()
            .filter_map(|(k, i)| Some((k, i.result?)))
        {
            s.defs.insert(r, (bi as u32, k));
        }
        let args = b.insts.iter().flat_map(|i| i.args.iter().copied());
        for a in args.chain(b.term.uses()) {
            *s.uses.entry(a).or_default() += 1;
        }
    }
}

// TRLC-LINKS: REQ-TC-052
/// An instruction that selects to one unconditional computation into a 32-bit register,
/// which a select may make conditional (PGR 4-91).
fn cond_computable(j: &Inst) -> bool {
    let op_ok = matches!(
        j.op,
        Opcode::Add
            | Opcode::Sub
            | Opcode::Mul
            | Opcode::Neg
            | Opcode::Abs
            | Opcode::Min
            | Opcode::Max
            | Opcode::And
            | Opcode::Or
            | Opcode::Xor
            | Opcode::Not
    );
    let ty_ok = j.ty.is_some_and(|t| {
        matches!(
            t,
            Type::I32 | Type::U32 | Type::F32 | Type::Q31 | Type::UQ32
        )
    });
    op_ok && !j.flags.sat && ty_ok
}

impl Sel<'_> {
    // TRLC-LINKS: REQ-TC-052
    fn alloc_block_params(&mut self) {
        for b in &self.f.blocks {
            for p in &b.params {
                let vr = self.new_vr(self.f.ty(*p));
                self.set(*p, vr);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn emit(&mut self, i: MI) {
        self.mf.insts.push(i);
    }

    // TRLC-LINKS: REQ-TC-1622
    /// Emits `mi`, a memory move of the instruction being selected, with its number if the
    /// access is volatile.
    fn emit_access(&mut self, mi: MI) {
        let mi = match self
            .numbers
            .get_mut(&(self.cur_block as usize, self.cur_pos))
        {
            Some(n) => {
                *n += 1;
                MI::Multi(vec![mi, MI::Vol(*n - 1)])
            }
            None => mi,
        };
        self.emit(mi);
    }

    // TRLC-LINKS: REQ-TC-052
    fn r(&mut self) -> Reg {
        self.mf.vreg(Class::R)
    }

    // TRLC-LINKS: REQ-TC-052
    fn new_vr(&mut self, t: Type) -> VR {
        match t {
            Type::Ptr(Space::Dm) => VR::One(self.mf.vreg(Class::I1)),
            Type::Ptr(Space::Pm) => VR::One(self.mf.vreg(Class::I2)),
            Type::Acc => VR::One(self.mf.vreg(Class::Mr)),
            Type::I64 | Type::U64 | Type::F64 | Type::V2(_) => VR::Two(self.r(), self.r()),
            Type::Circ(_) => VR::Three(self.r(), self.r(), self.r()),
            _ => VR::One(self.r()),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn vr(&self, v: Value) -> VR {
        *self
            .vals
            .get(&v)
            .unwrap_or_else(|| panic!("no register for {} in @{}", v, self.f.name))
    }

    // TRLC-LINKS: REQ-TC-052
    fn one(&self, v: Value) -> Reg {
        match self.vr(v) {
            VR::One(r) => r,
            x => panic!("{} is not one register: {:?}", v, x),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn two(&self, v: Value) -> (Reg, Reg) {
        match self.vr(v) {
            VR::Two(a, b) => (a, b),
            x => panic!("{} is not a pair: {:?}", v, x),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn ty(&self, v: Value) -> Type {
        self.f.ty(v)
    }

    // TRLC-LINKS: REQ-TC-052
    /// The value as an R register (pointers are copied out of their index register).
    fn as_r(&mut self, v: Value) -> Reg {
        let r = self.one(v);
        match self.mf.class_of(r) {
            Some(Class::R) => r,
            _ => {
                let t = self.r();
                self.emit(MI::Mov(None, t, r));
                t
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn li(&mut self, n: u32) -> Reg {
        let r = self.r();
        self.emit(MI::Li(r, mir::Imm::Num(n)));
        r
    }

    // TRLC-LINKS: REQ-TC-052
    fn comp(&mut self, c: Comp) {
        self.emit(MI::Comp(None, c));
    }

    // TRLC-LINKS: REQ-TC-052
    fn op2(&mut self, op: Op2, a: Reg, b: Reg) -> Reg {
        let d = self
            .inplace
            .take()
            .unwrap_or_else(|| self.mf.vreg(Class::R));
        self.comp(Comp::Op2(op, d, a, b));
        d
    }

    // TRLC-LINKS: REQ-TC-052
    fn op1(&mut self, op: Op1, a: Reg) -> Reg {
        let d = self.r();
        self.comp(Comp::Op1(op, d, a));
        d
    }

    // TRLC-LINKS: REQ-TC-052
    fn set(&mut self, v: Value, vr: VR) {
        if matches!(self.f.values.get(v.0 as usize), Some(Type::F40 | Type::N40)) {
            self.mark_wide(vr);
        }
        self.vals.insert(v, vr);
    }

    // TRLC-LINKS: REQ-TC-052
    /// `d` holds an exact 40-bit float (a FLOAT result before its RND, PGR 3-37): marked wide,
    /// so a spill keeps all 40 bits (PX) and the RND after the reload still rounds once; a
    /// plain 32-bit spill would truncate the value instead.
    fn wide40(&mut self, d: Reg) -> Reg {
        if let Reg::V(n) = d {
            self.mf.wide.insert(n);
        }
        d
    }

    // TRLC-LINKS: REQ-TC-052
    fn mark_wide(&mut self, vr: VR) {
        for r in vr.regs() {
            if let Reg::V(n) = r {
                self.mf.wide.insert(n);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Loads a 40-bit float from its two memory words (`sir::arith::f40_words`: PX1's image,
    /// then PX2's) through the halves of PX (PGR 2-10); any address.
    fn emit_load_f40(&mut self, dst: Reg, pm: bool, a: Addr) {
        self.emit_access(MI::Ld(Reg::Sys(Sys::Px1), pm, a.clone()));
        self.emit_access(MI::Ld(Reg::Sys(Sys::Px2), pm, add_off(&a, 1)));
        self.emit(MI::Mov(None, dst, Reg::Sys(Sys::Px)));
    }

    // TRLC-LINKS: REQ-TC-052
    /// Stores a 40-bit float to its two memory words (`sir::arith::f40_words`) through the
    /// halves of PX (PGR 2-10: a data register to PX fills the low 24 bits with zeros).
    fn emit_store_f40(&mut self, src: Reg, pm: bool, a: Addr) {
        self.emit(MI::Mov(None, Reg::Sys(Sys::Px), src));
        self.emit_access(MI::St(Reg::Sys(Sys::Px1), pm, a.clone()));
        self.emit_access(MI::St(Reg::Sys(Sys::Px2), pm, add_off(&a, 1)));
    }

    // TRLC-LINKS: REQ-TC-1524, REQ-TC-1533
    /// Whether the marked (`.al`) 40-bit access through pointer `p` at `a` takes the
    /// long-word move: `p` certainly points into internal memory ([`internal`]; the modifier
    /// does not apply to external memory), and `a` is not a frame offset, whose parity is not
    /// known. Records the globals for the linker's check (`MFunc::lw_objects`).
    fn long_word(&mut self, p: Value, a: &Addr) -> bool {
        if matches!(a, Addr::Slot(..)) {
            return false;
        }
        let Some(objects) = self.internal.get(&p) else {
            return false;
        };
        self.mf.lw_objects.extend(objects.iter().cloned());
        true
    }

    // TRLC-LINKS: REQ-TC-1524
    /// Loads a 40-bit float from an even address (`load.al`): the long word into PX, one
    /// instruction (PGR 6-8).
    fn emit_load_f40_lw(&mut self, dst: Reg, pm: bool, a: Addr) {
        self.emit_access(MI::Ld(Reg::Sys(Sys::Px), pm, a));
        self.emit(MI::Mov(None, dst, Reg::Sys(Sys::Px)));
    }

    // TRLC-LINKS: REQ-TC-1524
    /// Stores a 40-bit float to an even address (`store.al`): PX as a long word.
    fn emit_store_f40_lw(&mut self, src: Reg, pm: bool, a: Addr) {
        self.emit(MI::Mov(None, Reg::Sys(Sys::Px), src));
        self.emit_access(MI::St(Reg::Sys(Sys::Px), pm, a));
    }

    // TRLC-LINKS: REQ-TC-056
    /// Runs `f` with MODE1 RND32 clear: 40-bit float inputs and results (PGR 3-37, MODE1
    /// bit 16, A-5), one instruction of effect latency after each change.
    /// Code in external memory (a `.exttext*` section, sharc-as hazards) has two instructions
    /// of effect latency (PGR table A-11).
    fn with_rnd40(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<(), Unsupported>,
    ) -> Result<(), Unsupported> {
        let ext = self
            .f
            .attrs
            .section
            .as_deref()
            .is_some_and(|s| s.starts_with(".exttext"));
        self.emit(MI::Bit("CLR", Sys::Mode1, 1 << 16));
        self.emit(MI::Nop);
        if ext {
            self.emit(MI::Nop);
        }
        f(self)?;
        self.emit(MI::Bit("SET", Sys::Mode1, 1 << 16));
        self.emit(MI::Nop);
        if ext {
            self.emit(MI::Nop);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    fn with_alusat(&mut self, f: impl FnOnce(&mut Self)) {
        // MODE1 ALUSAT (bit 13, PGR A-5), one instruction of effect latency.
        self.emit(MI::Bit("SET", Sys::Mode1, 1 << 13));
        self.emit(MI::Nop);
        f(self);
        self.emit(MI::Bit("CLR", Sys::Mode1, 1 << 13));
        // The clear has the same latency: the next instruction still saturates (random
        // simulator seed 9312: an addition right after the CLR saturated in the simulator).
        self.emit(MI::Nop);
    }

    // TRLC-LINKS: REQ-TC-052
    /// Decides which compares are deferred to their uses: those whose every use is the
    /// condition of a later select of this block or the terminator's (the compare is emitted
    /// at each, once while the flags last).
    fn defer_compares(&mut self, bd: &sir::BlockData) {
        for (k, i) in bd.insts.iter().enumerate() {
            if i.op != Opcode::Cmp {
                continue;
            }
            let r = i.result.unwrap();
            let n = self.uses.get(&r).copied().unwrap_or(0);
            let used_by_term = matches!(&bd.term, Term::CondBr(c, ..) if *c == r);
            let sel_uses = bd.insts[k + 1..]
                .iter()
                .filter(|j| j.op == Opcode::Select && j.args[0] == r && !j.args[1..].contains(&r))
                .count() as u32;
            if let (true, sir::Imm::Cond(c)) =
                (n >= 1 && n == sel_uses + used_by_term as u32, &i.imm)
            {
                self.deferred.insert(r, (*c, i.args[0], i.args[1]));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// `select c, op(x, y), b` with the op's only use that select: computed under the
    /// condition (single-register results only; `cond_compute` checks the emitted form).
    fn find_cond_ops(&mut self, bd: &sir::BlockData) {
        for (k, i) in bd.insts.iter().enumerate() {
            if i.op != Opcode::Select {
                continue;
            }
            let a = i.args[1];
            if a == i.args[2] || self.uses.get(&a) != Some(&1) {
                continue;
            }
            let def = bd.insts[..k].iter().find(|j| j.result == Some(a));
            if def.is_some_and(cond_computable)
                && !self.loops.values().any(|l| l.dead_inc == Some(a))
            {
                self.cond_ops.insert(a);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-515
    /// The block's `private` words ([`MFunc::private`]) whose root is a one-register value.
    fn private_words(&mut self, l: u32, bd: &sir::BlockData) {
        for w in &bd.private {
            if let ([root], Ok(off)) = (&self.vr(w.root).regs()[..], i32::try_from(w.off)) {
                self.mf.private.push(mir::PrivateWord {
                    label: l,
                    root: *root,
                    off,
                    loads: w.loads,
                });
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-160, REQ-TC-515
    fn block(&mut self, b: Block) -> Result<(), Unsupported> {
        self.cur_block = b.0;
        let l = self.labels[b.0 as usize];
        self.emit(MI::Label(l));
        let bd = self.f.block(b).clone();
        self.loop_bound(b, bd.loop_count);
        if let Some(kind) = sir::guard::fallback_kind(self.f, b.0 as usize) {
            self.mf.guards.push((l, kind.code()));
        }
        self.private_words(l, &bd);
        self.last_cmp = None;
        self.defer_compares(&bd);
        self.find_chains(&bd);
        self.cond_ops.clear();
        self.find_cond_ops(&bd);
        self.index_mods.clear();
        for (k, i) in bd.insts.iter().enumerate() {
            self.cur_pos = k;
            if matches!(i.op, Opcode::Call | Opcode::CallInd | Opcode::Intrin) {
                self.index_mods.clear();
            }
            self.inst(i)?;
        }
        self.term(&bd.term)
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-160
    /// A loop bound only on a block that is still in a cycle (a loop the passes reduced to
    /// straight-line code has none: its marker would land in an enclosing loop).
    fn loop_bound(&mut self, b: Block, count: Option<(u32, u32)>) {
        let Some((max, min)) = count else {
            return;
        };
        if hwloop::in_cycle(self.f, b) {
            self.emit(MI::Loc(format!("{}{}", WCET_LOOP, b.0), max, min));
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-170
    /// Emits a compare and returns the condition code that is true when `c(a, b)` holds.
    fn compare(&mut self, c: Cond, a: Value, b: Value) -> Cc {
        let t = self.ty(a);
        let cc = dp::cond_cc;
        match t {
            Type::F64 => self.dp_compare(c, a, b),
            Type::F32 | Type::F40 => self.float_compare(c, a, b),
            _ => {
                self.word_compare((c, t.is_signed()), a, b);
                cc(c)
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Sets the flags for the condition `c` of two integers of a word.
    fn word_compare(&mut self, (c, signed): (Cond, bool), a: Value, b: Value) {
        let x = self.as_r(a);
        // PASS and a subtraction set AZ for either signedness, but AN for signed words.
        let by_result = signed || matches!(c, Cond::Eq | Cond::Ne);
        if by_result && self.const_of(b) == Some(0) {
            let d = self.r();
            self.comp(Comp::Op1(Op1::Pass, d, x));
            return;
        }
        let y = self.as_r(b);
        if by_result && self.just_subtracted(x, y) {
            return;
        }
        if signed {
            self.comp(Comp::Comp(x, y));
        } else {
            // COMPU sets AN for unsigned less-than (PGR 11-8).
            self.comp(Comp::CompU(x, y));
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Whether the ALU flags are those of `x - y`: the subtraction stands before in the same
    /// run with no later write of the flags. They order the operands as signed
    /// words the way COMP does: LT is AN, inverted on an overflow while ALUSAT is off, and a
    /// saturated result has the sign of the exact one (PGR 4-92, 11-4).
    fn just_subtracted(&self, x: Reg, y: Reg) -> bool {
        let writes = |mi: &MI| {
            let alu = crate::sched::flags_written(mi).contains(&crate::sched::FLAG_ALU);
            alu || matches!(mi, MI::Label(_))
        };
        let end = self.mf.insts.len();
        let Some(k) = self.mf.insts.iter().rposition(writes) else {
            return false;
        };
        let same = |r, a| self.origin(r, end) == self.origin(a, k);
        matches!(self.mf.insts[k], MI::Comp(None, Comp::Op2(Op2::Sub, _, a, b))
            if same(x, a) && same(y, b))
    }

    // TRLC-LINKS: REQ-TC-052
    /// Where the value that `r` has before instruction `at` comes from, through copies: the
    /// register and the place that wrote it, or the label that starts the run.
    fn origin(&self, mut r: Reg, mut at: usize) -> (Reg, Option<usize>) {
        loop {
            let writes = |mi: &MI| matches!(mi, MI::Label(_)) || mi.defs_uses().0.contains(&r);
            let Some(k) = self.mf.insts[..at].iter().rposition(writes) else {
                return (r, None);
            };
            match self.mf.insts[k] {
                MI::Mov(None, _, from) => (r, at) = (from, k),
                _ => return (r, Some(k)),
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Whether a 64-bit value's high word is known to be zero: a zero-extended 32-bit value or
    /// a constant below 2^32.
    fn hi_zero(&self, v: Value) -> bool {
        let Some(&(b, k)) = self.defs.get(&v) else {
            return false;
        };
        let i = &self.f.blocks[b as usize].insts[k];
        match (i.op, &i.imm) {
            (Opcode::Const, sir::Imm::Int(n)) => (0..=u32::MAX as i64).contains(n),
            (Opcode::Conv, _) => i
                .args
                .first()
                .is_some_and(|a| matches!(self.ty(*a), Type::U32 | Type::I1)),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-414
    /// Whether every value of the integer `v` is exact in binary32 (an `i1`, a range
    /// within 2^24 in magnitude, or under `-ffast-math` a `conv f32 -> i32` whose finite
    /// in-range input already has <= 24 significant bits); `SHARC_CC_EXACT_FLOAT=0` says no.
    fn exact_f32(&self, v: Value) -> bool {
        let off = std::env::var_os("SHARC_CC_EXACT_FLOAT").is_some_and(|x| x == "0");
        if off {
            return false;
        }
        if self.ty(v) == Type::I1 || self.ranges.exact_f32(v) {
            return true;
        }
        self.fast_math_fn() && (self.is_f32_trunc(v) || self.f32_conv_only_cmps(v))
    }

    // TRLC-LINKS: REQ-TC-414
    /// True when every use of `conv.f32(v)` is a float compare (`COMP(FLOAT x, t)` is exact
    /// without `RND` for every `|t| < 2^24`).
    fn f32_conv_only_cmps(&self, v: Value) -> bool {
        let mut results = self
            .f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter(|i| {
                i.op == Opcode::Conv && i.ty == Some(Type::F32) && i.args.first() == Some(&v)
            })
            .map(|i| i.result)
            .peekable();
        results.peek().is_some() && results.all(|r| r.is_some_and(|x| self.used_only_in_cmp(x)))
    }

    // TRLC-LINKS: REQ-TC-414
    fn used_only_in_cmp(&self, r: Value) -> bool {
        let in_term = self.f.blocks.iter().any(|b| b.term.uses().contains(&r));
        if in_term {
            return false;
        }
        self.f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter(|i| i.args.contains(&r))
            .all(|i| i.op == Opcode::Cmp)
    }

    // TRLC-LINKS: REQ-TC-414
    fn fast_math_fn(&self) -> bool {
        self.f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|i| i.flags.fast)
    }

    // TRLC-LINKS: REQ-TC-414
    fn is_f32_trunc(&self, v: Value) -> bool {
        let Some(&(b, k)) = self.defs.get(&v) else {
            return false;
        };
        let i = &self.f.blocks[b as usize].insts[k];
        i.op == Opcode::Conv
            && i.ty == Some(Type::I32)
            && i.args.first().is_some_and(|a| self.ty(*a) == Type::F32)
    }

    // TRLC-LINKS: REQ-TC-052
    /// A fresh register holding `a` (a move the allocator can coalesce).
    fn mov_new(&mut self, a: Reg) -> Reg {
        let d = self.r();
        self.emit(MI::Mov(None, d, a));
        d
    }

    // TRLC-LINKS: REQ-TC-052
    fn const_of(&self, v: Value) -> Option<i64> {
        let (b, k) = *self.defs.get(&v)?;
        let i = &self.f.blocks[b as usize].insts[k];
        match (i.op, &i.imm) {
            (Opcode::Const, sir::Imm::Int(n)) => Some(*n),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// The condition of compare `c` when the flags are still those of its last selection:
    /// only moves since (no flag writes).
    fn flags_still(&self, c: Value) -> Option<Cc> {
        let (v, at, cc) = self.last_cmp?;
        let moves_since = |at: usize| {
            self.mf.insts[at..]
                .iter()
                .all(|m| matches!(m, MI::Mov(..) | MI::Li(..)))
        };
        (v == c && at <= self.mf.insts.len() && moves_since(at)).then_some(cc)
    }

    // TRLC-LINKS: REQ-TC-052
    /// Condition for branching on an i1 value.
    fn test(&mut self, c: Value) -> Cc {
        if let Some((cond, a, b)) = self.deferred.get(&c).copied() {
            if let Some(cc) = self.flags_still(c) {
                return cc;
            }
            let cc = self.compare(cond, a, b);
            self.last_cmp = Some((c, self.mf.insts.len(), cc));
            return cc;
        }
        let r = self.one(c);
        let d = self.r();
        self.comp(Comp::Op1(Op1::Pass, d, r));
        Cc::Ne
    }

    // TRLC-LINKS: REQ-TC-052
    /// `IF cc d = x op y` for the select of `a` (a [`Sel::cond_ops`] value) under `c`, with
    /// `d` already holding the false value. The operation is selected first; when it is one
    /// unconditional computation into a fresh register it becomes conditional on `d` (PGR
    /// 4-91, compute types with a condition); otherwise its result moves under the condition.
    /// An operand that is the false value is read from `d`: the copy is then often its
    /// register's last use, and the allocator can drop it.
    fn cond_compute(&mut self, a: Value, c: Value, d: Reg) -> Result<(), Unsupported> {
        let (b, k) = self.defs[&a];
        let def = self.f.blocks[b as usize].insts[k].clone();
        self.cond_ops.remove(&a);
        let start = self.mf.insts.len();
        self.inst(&def)?;
        let ra = match self.vals.get(&a) {
            Some(VR::One(r)) => *r,
            _ => unreachable!("conditional compute of a multi-register value"),
        };
        let shared = self
            .vals
            .iter()
            .any(|(v, x)| *v != a && x.regs().contains(&ra));
        let single = self.mf.insts.len() == start + 1
            && !shared
            && matches!(
                &self.mf.insts[start],
                MI::Comp(None, Comp::Op2(_, r, ..) | Comp::Op1(_, r, _)) if *r == ra
            );
        if single {
            let MI::Comp(None, mut comp) = self.mf.insts.pop().unwrap() else {
                unreachable!()
            };
            let other = match start.checked_sub(1).map(|k| &self.mf.insts[k]) {
                Some(MI::Mov(None, to, from)) if *to == d => *from,
                _ => d,
            };
            let cc = self.test(c);
            read_result(&mut comp, d, other);
            self.emit(MI::Comp(Some(cc), comp));
        } else {
            let cc = self.test(c);
            self.emit(MI::Mov(Some(cc), d, ra));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    /// A modify register for a variable step or index of the DAG of `pm`: a virtual one,
    /// allocated like the others (a pipelined loop may keep several iterations' indices
    /// live), except in fast interrupt handlers, whose scratch M4 the frame pass moves to the
    /// alternate M3 (frame::fast_interrupt_registers).
    fn m_reg(&mut self, pm: bool) -> Reg {
        let fixed = self.f.attrs.fast_interrupt || FIXED_M.with(|c| c.get());
        match (fixed, pm) {
            (true, true) => Reg::M(12),
            (true, false) => Reg::M(4),
            (false, true) => self.mf.vreg(Class::M2),
            (false, false) => self.mf.vreg(Class::M1),
        }
    }

    // TRLC-LINKS: REQ-TC-312
    /// Whether `v` is a one-word constant with all bits clear (integer 0, float +0.0).
    fn zero_word(&self, v: Value) -> bool {
        let Some((b, k)) = self.defs.get(&v).copied() else {
            return false;
        };
        let d = &self.f.blocks[b as usize].insts[k];
        let one =
            d.ty.is_some_and(|t| t.words() == 1 && !matches!(t, Type::F40 | Type::N40));
        one && d.op == Opcode::Const && matches!(d.imm, sir::Imm::Int(0))
    }

    // TRLC-LINKS: REQ-TC-312
    /// `select c, a, 0` and `select c, 0, b` of one-word values: the other operand, cleared
    /// under the condition (or its inverse) by `IF cc d = d XOR d`, so no register has to
    /// hold the zero (in loops the allocator rematerialises it, a load each time). The
    /// exclusive or of a register with itself is 0 in every bit, the word of integer 0 and of
    /// float +0.0 (PGR 4-91 conditional compute, 11-12 XOR); the conditions come in exact
    /// complementary pairs (PGR Table 4-37).
    fn select_zero(&mut self, i: &Inst) -> bool {
        let Some((c, keep, zero_a)) = self.zero_arm(i) else {
            return false;
        };
        let vr = self.new_vr(i.ty.unwrap());
        let d = vr.regs()[0];
        let keep = self.one(keep);
        self.emit(MI::Mov(None, d, keep));
        let cc = self.test(c);
        let clear = if zero_a { cc } else { cc.invert() };
        self.emit(MI::Comp(Some(clear), Comp::Op2(Op2::Xor, d, d, d)));
        self.set(i.result.unwrap(), vr);
        true
    }

    // TRLC-LINKS: REQ-TC-312
    /// For [`Sel::select_zero`]: the condition, the operand that is kept, and whether the
    /// zero is the chosen (`true`) operand; `None` if the select has no zero arm, is wider
    /// than a word, chooses a conditional computation, or `SHARC_CC_SELECT_ZERO=0`; and for
    /// a pointer or accumulator, whose register (an I register, MR) has no XOR.
    fn zero_arm(&self, i: &Inst) -> Option<(Value, Value, bool)> {
        let [c, a, b] = i.args[..] else { return None };
        let off = std::env::var_os("SHARC_CC_SELECT_ZERO").is_some_and(|v| v == "0");
        let ty = i.ty?;
        let data_word = ty.words() == 1 && !matches!(ty, Type::Ptr(_) | Type::Acc);
        if off || !data_word || self.cond_ops.contains(&a) {
            return None;
        }
        match (self.zero_word(a), self.zero_word(b)) {
            (true, _) => Some((c, b, true)),
            (false, true) => Some((c, a, false)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-312
    /// `select c, a, b`: d = b; IF cond d = a (a conditional computation of `a` when it is
    /// one, PGR 4-91).
    fn select_value(&mut self, i: &Inst) -> Result<(), Unsupported> {
        if self.select_zero(i) {
            return Ok(());
        }
        let t = i.ty.unwrap();
        let vr = self.new_vr(t);
        let cond_op = self.cond_ops.contains(&i.args[1]);
        let xb = self.vr(i.args[2]).regs();
        let xa = if cond_op {
            Vec::new()
        } else {
            self.vr(i.args[1]).regs()
        };
        for (d, s) in vr.regs().iter().zip(&xb) {
            self.emit(MI::Mov(None, *d, *s));
        }
        if t == Type::Acc {
            return Err(Unsupported(format!(
                "select on acc ({})",
                sir::text::inst_str(i)
            )));
        }
        if cond_op {
            let d = vr.regs()[0];
            self.cond_compute(i.args[1], i.args[0], d)?;
        } else {
            let cc = self.test(i.args[0]);
            for (d, s) in vr.regs().iter().zip(&xa) {
                self.emit(MI::Mov(Some(cc), *d, *s));
            }
        }
        self.set(i.result.unwrap(), vr);
        Ok(())
    }
}

// TRLC-LINKS: REQ-TC-053
fn mulfmt(i: &Inst) -> MulFmt {
    match i.imm {
        sir::Imm::Mul(m) => m,
        _ => MulFmt::SSF,
    }
}

// TRLC-LINKS: REQ-TC-052
fn add_off(a: &Addr, k: i32) -> Addr {
    if k == 0 {
        return a.clone();
    }
    match a {
        Addr::Abs(s, o) => Addr::Abs(s.clone(), o + k),
        Addr::Off(r, o) => Addr::Off(*r, o + k),
        Addr::Slot(s, o) => Addr::Slot(*s, o + k),
        other => other.clone(),
    }
}

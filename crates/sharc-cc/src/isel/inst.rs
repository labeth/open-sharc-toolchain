// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Instruction selection for memory accesses, pointer arithmetic, constants, circular
//! pointers, accumulators, vector lanes, addressing modes, and in-place loop updates.

use super::{add_off, mulfmt, space_pm, Sel, VR};
use crate::legalize::Unsupported;
use crate::mir::{self, Addr, Cc, Class, Comp, Op1, Op2, Reg, Sys, MI};
use sir::{BlockData, Inst, Opcode, Term, Type, Value};
use std::collections::BTreeSet;

// TRLC-LINKS: REQ-TC-052
fn block_uses_of(b: &BlockData, v: Value) -> usize {
    b.insts.iter().filter(|i| i.args.contains(&v)).count()
        + b.term.uses().iter().filter(|u| **u == v).count()
}

// TRLC-LINKS: REQ-TC-052
fn inst_uses_fam(i: &Inst, fam: &BTreeSet<Value>) -> bool {
    i.args.iter().any(|a| fam.contains(a))
}

// TRLC-LINKS: REQ-TC-052
fn term_uses_fam(t: &Term, fam: &BTreeSet<Value>) -> bool {
    t.uses().iter().any(|a| fam.contains(a))
}

// TRLC-LINKS: REQ-TC-052
/// Returns whether `v` (a `bb0` DM `Stack` slot) is only ever used directly as the address
/// operand of `Load` or `Store` (never escaping into another register, pointer arithmetic,
/// call, or stored value).
fn stack_direct_only(f: &sir::Function, v: Value) -> bool {
    !space_pm(f.ty(v)) && f.blocks.iter().all(|blk| block_uses_stack_directly(blk, v))
}

// TRLC-LINKS: REQ-TC-052
fn block_uses_stack_directly(blk: &BlockData, v: Value) -> bool {
    !blk.term.uses().contains(&v) && blk.insts.iter().all(|i| inst_uses_stack_directly(i, v))
}

// TRLC-LINKS: REQ-TC-052
fn inst_uses_stack_directly(i: &Inst, v: Value) -> bool {
    if !i.args.contains(&v) {
        return true;
    }
    match (i.op, &i.args[..]) {
        (Opcode::Load, [p]) => *p == v,
        (Opcode::Store, [p, val]) => *p == v && *val != v,
        _ => false,
    }
}

impl Sel<'_> {
    // TRLC-LINKS: REQ-TC-052
    /// Resolves `p` to `(is_pm, Addr)`, folding data symbols, constant pointer offsets,
    /// in-place stepped pointers, and same-block variable `ptradd`s into SHARC addressing.
    pub(super) fn addr_of(&mut self, p: Value) -> (bool, Addr) {
        let pm = space_pm(self.ty(p));
        if let Some(a) = self.addr_of_def(p, pm) {
            return (pm, a);
        }
        (pm, Addr::Off(self.one(p), 0))
    }

    // TRLC-LINKS: REQ-TC-052
    fn addr_of_def(&mut self, p: Value, pm: bool) -> Option<Addr> {
        if !pm {
            if let Some(&slot) = self.stack_slots.get(&p) {
                return Some(Addr::Slot(slot, 0));
            }
        }
        if let Some(n) = self.register_addr(p) {
            return Some(mir::register(n));
        }
        let (b, k) = *self.defs.get(&p)?;
        let i = self.f.blocks[b as usize].insts[k].clone();
        match (i.op, &i.imm) {
            (Opcode::Addr, sir::Imm::Sym(s, o)) if self.m.func(s).is_none() => {
                Some(Addr::Abs(s.clone(), *o as i32))
            }
            (Opcode::PtrAdd, _) => self.addr_of_ptr_add(p, &i, pm),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// The address `p` when it is that of a memory-mapped register: a constant below the
    /// internal memory ([`mir::REGISTERS_END`]), where no object of the program lies. A direct
    /// access (type 14, PGR 9-53) takes no index register.
    fn register_addr(&self, p: Value) -> Option<u32> {
        let number = |v: Value| self.const_of(v);
        let made_of = |v: Value| {
            let (b, k) = *self.defs.get(&v)?;
            let i = &self.f.blocks[b as usize].insts[k];
            (i.op == Opcode::Bitcast).then(|| number(i.args[0]))?
        };
        let n = u32::try_from(number(p).or_else(|| made_of(p))?).ok()?;
        let below = n < mir::REGISTERS_END && crate::target::cpu().low_registers();
        below.then_some(n)
    }

    // TRLC-LINKS: REQ-TC-052
    fn addr_of_ptr_add(&mut self, p: Value, i: &Inst, pm: bool) -> Option<Addr> {
        // A pointer stepped in place (`in_place_param`): its base register already holds the
        // sum, so an offset from it would count the step twice (random seed 81 with -fegraph:
        // `R2 = DM(I0, 1); R4 = DM(1, I0)` for p, p + 1).
        if let Some(r) = self.inplace_ptr_reg(p, i.args[0]) {
            return Some(Addr::Off(r, 0));
        }
        if let Some(c) = self.const_of(i.args[1]) {
            return Some(self.addr_of_const_ptr_add(i.args[0], c));
        }
        if !self.addr_only.contains(&p) {
            return None;
        }
        let base = self.one(i.args[0]);
        let index = self.same_word_source(i.args[1]).unwrap_or(i.args[1]);
        if let Some(&m) = self.index_mods.get(&(index, pm)) {
            return Some(Addr::PreM(base, m));
        }
        let n = self.as_r(i.args[1]);
        let m = self.m_reg(pm);
        self.emit(MI::Mov(None, m, n));
        // Fixed scratch modifiers can be overwritten by the next access.
        if m.is_virtual() {
            self.index_mods.insert((index, pm), m);
        }
        Some(Addr::PreM(base, m))
    }

    // TRLC-LINKS: REQ-TC-052
    /// The unsigned word that `v` only reinterprets as a signed one.
    fn same_word_source(&self, v: Value) -> Option<Value> {
        let &(b, k) = self.defs.get(&v)?;
        let conv = &self.f.blocks[b as usize].insts[k];
        let signed = conv.op == Opcode::Conv && conv.ty == Some(Type::I32);
        (signed && self.ty(conv.args[0]) == Type::U32).then(|| conv.args[0])
    }

    // TRLC-LINKS: REQ-TC-052
    fn inplace_ptr_reg(&self, p: Value, base: Value) -> Option<Reg> {
        let VR::One(r) = *self.vals.get(&p)? else {
            return None;
        };
        (self.vals.get(&base) == Some(&VR::One(r))).then_some(r)
    }

    // TRLC-LINKS: REQ-TC-052
    fn addr_of_const_ptr_add(&self, base_v: Value, c: i64) -> Addr {
        if !space_pm(self.ty(base_v)) {
            if let Some(&slot) = self.stack_slots.get(&base_v) {
                return Addr::Slot(slot, c as i32);
            }
        }
        if let Some((s, o)) = self.data_sym_addr(base_v) {
            return Addr::Abs(s, (o + c) as i32);
        }
        Addr::Off(self.one(base_v), c as i32)
    }

    // TRLC-LINKS: REQ-TC-052
    fn data_sym_addr(&self, v: Value) -> Option<(String, i64)> {
        let (b, k) = *self.defs.get(&v)?;
        let j = &self.f.blocks[b as usize].insts[k];
        match (j.op, &j.imm) {
            (Opcode::Addr, sir::Imm::Sym(s, o)) if self.m.func(s).is_none() => {
                Some((s.clone(), *o))
            }
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// A cast to a word integer preserves the relocation, including an array
    /// index before the cast and a wrapping integer offset after it.
    pub(super) fn integer_address(&self, cast: &Inst, delta: i32) -> Option<mir::Imm> {
        if !self.mf.opt_size
            || cast.op != Opcode::Bitcast
            || !matches!(cast.ty, Some(Type::I32 | Type::U32))
        {
            return None;
        }
        let p = cast.args[0];
        let &(b, k) = self.defs.get(&p)?;
        let inst = &self.f.blocks[b as usize].insts[k];
        let (base, index) = if inst.op == Opcode::PtrAdd {
            (inst.args[0], self.const_of(inst.args[1])? as i32)
        } else {
            (p, 0)
        };
        let (sym, off) = self.data_sym_addr(base)?;
        Some(mir::Imm::Sym(
            sym,
            (off as i32).wrapping_add(index).wrapping_add(delta),
        ))
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-170
    /// Selects a single SIR instruction in the current block.
    pub(super) fn inst(&mut self, i: &Inst) -> Result<(), Unsupported> {
        use Opcode::*;
        let at: Vec<Type> = i.args.iter().map(|a| self.ty(*a)).collect();
        if self.inst_skipped_or_ring(i) {
            return Ok(());
        }
        match i.op {
            Const | Addr | Stack | Load | Store | PtrAdd | PtrDiff => {
                self.inst_mem_or_const(i, &at)
            }
            Cmp | Select | Bitcast | Conv | Call | CallInd | Intrin => {
                self.inst_ctrl_or_conv(i, &at)
            }
            CircNew | CircAdd | CircPtr | AccZero | AccMac | AccRnd | AccSat | AccGet => {
                self.inst_dsp(i);
                Ok(())
            }
            VSplat | VBuild | VGet => {
                self.inst_vec(i);
                Ok(())
            }
            _ => self.arith_any(i, &at, i.ty.unwrap()),
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn inst_skipped_or_ring(&mut self, i: &Inst) -> bool {
        if let Some(r) = i.result {
            if self.inst_result_handled(r) {
                return true;
            }
        }
        self.ring_inst(i)
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn inst_result_handled(&mut self, r: Value) -> bool {
        if self.deferred.contains_key(&r) || self.cond_ops.contains(&r) || self.chain_inner(r) {
            return true;
        }
        if self.chain(r) {
            return true;
        }
        if let Some(li) = self
            .loops
            .values()
            .find(|l| l.dead_inc == Some(r))
            .map(|l| l.i)
        {
            // The counter lives in LCNTR; keep the parameter's register (unchanged).
            let vr = self.vr(li);
            self.set(r, vr);
            return true;
        }
        false
    }

    // TRLC-LINKS: REQ-TC-052
    fn inst_mem_or_const(&mut self, i: &Inst, at: &[Type]) -> Result<(), Unsupported> {
        use Opcode::*;
        match i.op {
            Const => self.inst_const(i)?,
            Addr => self.inst_addr(i),
            Stack => self.inst_stack(i),
            Load => self.inst_load(i),
            Store => self.inst_store(i),
            PtrAdd => self.inst_ptr_add(i, at),
            _ => self.inst_ptr_diff(i),
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    fn inst_const(&mut self, i: &Inst) -> Result<(), Unsupported> {
        let n = match i.imm {
            sir::Imm::Int(n) => n,
            _ => 0,
        };
        let t = i.ty.unwrap();
        let vr = self.new_vr(t);
        // (the word of a native 40-bit object is the bits of its float: a conversion of a
        // constant folds to a constant of that type)
        let f40 = matches!(t, Type::F40 | Type::N40);
        match vr {
            // 40 bits through PX (PGR 2-10, "Immediate 40-bit Data Register Load"). An
            // immediate load clears the 8 low bits (PGR 2-2): it does for a value without them.
            VR::One(r) if f40 && n & 0xFF != 0 => {
                let n = n as u64 & 0xFF_FFFF_FFFF;
                self.emit(MI::Li(Reg::Sys(Sys::Px2), mir::Imm::Num((n >> 8) as u32)));
                self.emit(MI::Li(
                    Reg::Sys(Sys::Px1),
                    mir::Imm::Num(((n & 0xFF) << 24) as u32),
                ));
                self.emit(MI::Mov(None, r, Reg::Sys(Sys::Px)));
            }
            VR::One(r) if f40 => self.emit(MI::Li(r, mir::Imm::Num((n >> 8) as u32))),
            VR::One(r) => self.emit(MI::Li(r, mir::Imm::Num(n as u32))),
            VR::Two(a, b) => {
                self.emit(MI::Li(a, mir::Imm::Num(n as u32)));
                self.emit(MI::Li(b, mir::Imm::Num((n as u64 >> 32) as u32)));
            }
            _ => {
                return Err(Unsupported(format!(
                    "constant ({})",
                    sir::text::inst_str(i)
                )))
            }
        }
        self.set(i.result.unwrap(), vr);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    fn inst_addr(&mut self, i: &Inst) {
        let (s, o) = match &i.imm {
            sir::Imm::Sym(s, o) => (s.clone(), *o),
            _ => unreachable!(),
        };
        let vr = self.new_vr(i.ty.unwrap());
        let r = vr.regs()[0];
        self.emit(MI::Li(r, mir::Imm::Sym(s, o as i32)));
        self.set(i.result.unwrap(), vr);
    }

    // TRLC-LINKS: REQ-TC-052
    fn inst_stack(&mut self, i: &Inst) {
        let n = match i.imm {
            sir::Imm::Int(n) => n as u32,
            _ => 1,
        };
        if i.flags.al {
            return self.inst_stack_aligned(i, n);
        }
        let slot = self.mf.slot(n);
        let res = i.result.unwrap();
        if self.cur_block == 0 {
            self.stack_slots.insert(res, slot);
            if stack_direct_only(self.f, res) {
                return;
            }
        }
        let vr = self.new_vr(i.ty.unwrap());
        self.emit(MI::SlotAddr(vr.regs()[0], slot, 0));
        self.set(res, vr);
    }

    // TRLC-LINKS: REQ-TC-1523
    /// `stack.al N`: an object at an even address. The frame pointer's parity is not known
    /// (docs/abi.md: the stack pointer is any word at a call), so the slot has one word more
    /// and the object starts at its first even word, computed here once: `p = (slot + 1)
    /// with bit 0 cleared`. Every access goes through that pointer.
    fn inst_stack_aligned(&mut self, i: &Inst, n: u32) {
        let slot = self.mf.slot(n + 1);
        let vr = self.new_vr(i.ty.unwrap());
        let p = vr.regs()[0];
        let (t, u, v) = (self.r(), self.r(), self.r());
        let p0 = self.mf.vreg(Class::I1);
        self.emit(MI::SlotAddr(p0, slot, 0));
        self.emit(MI::Mov(None, t, p0));
        self.comp(Comp::Op1(Op1::Inc, u, t));
        self.comp(Comp::Op1(Op1::BclrI(0), v, u));
        self.emit(MI::Mov(None, p, v));
        self.set(i.result.unwrap(), vr);
    }

    // TRLC-LINKS: REQ-TC-052
    fn inst_load(&mut self, i: &Inst) {
        let t = i.ty.unwrap();
        let (pm, a) = self.addr_of(i.args[0]);
        let vr = self.new_vr(t);
        let regs = vr.regs();
        if t == Type::F40 && i.flags.al && self.long_word(i.args[0], &a) {
            self.emit_load_f40_lw(regs[0], pm, a);
        } else if t == Type::F40 {
            self.emit_load_f40(regs[0], pm, a);
        } else if t == Type::Acc {
            self.inst_load_acc(regs[0], pm, a);
        } else {
            for (k, r) in regs.iter().enumerate() {
                self.emit_access(MI::Ld(*r, pm, add_off(&a, k as i32)));
            }
        }
        self.set(i.result.unwrap(), vr);
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    /// MR0, MR1, MR2 words through a data register (PGR 3-15).
    fn inst_load_acc(&mut self, acc: Reg, pm: bool, a: Addr) {
        self.comp(Comp::MrClear(acc));
        for k in 0..3u8 {
            let tr = self.r();
            self.emit_access(MI::Ld(tr, pm, add_off(&a, k as i32)));
            self.comp(Comp::MrWrite(acc, k, tr));
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn inst_store(&mut self, i: &Inst) {
        let (pm, a) = self.addr_of(i.args[0]);
        let v = i.args[1];
        match self.ty(v) {
            Type::Acc => self.inst_store_acc(v, pm, a),
            Type::F40 if i.flags.al && self.long_word(i.args[0], &a) => {
                let r = self.one(v);
                self.emit_store_f40_lw(r, pm, a);
            }
            Type::F40 => {
                let r = self.one(v);
                self.emit_store_f40(r, pm, a);
            }
            Type::I1 => {
                let r = self.one(v);
                self.emit_access(MI::St(r, pm, a));
            }
            _ => {
                for (k, r) in self.vr(v).regs().iter().enumerate() {
                    self.emit_access(MI::St(*r, pm, add_off(&a, k as i32)));
                }
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn inst_store_acc(&mut self, v: Value, pm: bool, a: Addr) {
        let acc = self.one(v);
        for k in 0..3u8 {
            let tr = self.r();
            self.comp(Comp::MrRead(tr, acc, k));
            self.emit_access(MI::St(tr, pm, add_off(&a, k as i32)));
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn inst_ptr_add(&mut self, i: &Inst, at: &[Type]) {
        let res = i.result.unwrap();
        let p = self.one(i.args[0]);
        // Keep vreg allocation ahead of early returns so register numbering stays unchanged.
        let d = self.new_vr(i.ty.unwrap()).regs()[0];
        if let Some(c) = self.const_of(i.args[1]) {
            self.inst_ptr_add_const(i, (p, d), c as i32);
            return;
        }
        self.inst_ptr_add_var(i, (p, d), (res, space_pm(at[0])));
    }

    // TRLC-LINKS: REQ-TC-052
    fn inst_ptr_add_const(&mut self, i: &Inst, (p, d): (Reg, Reg), c: i32) {
        let res = i.result.unwrap();
        if let Some(ip) = self.in_place_param(i.args[0], res, self.cur_pos) {
            // Loop-carried pointer stepped in place (post-modify folding then merges it into
            // the access).
            self.emit(MI::Modify(ip, ip, c));
            self.set(res, VR::One(ip));
            return;
        }
        // Relocations carry a word addend. Materialise the final address
        // directly rather than loading the base then issuing MODIFY.
        if let Some((sym, off)) = self.data_sym_addr(i.args[0]) {
            self.emit(MI::Li(d, mir::Imm::Sym(sym, (off as i32).wrapping_add(c))));
        } else {
            self.emit(MI::Modify(d, p, c));
        }
        self.set(res, VR::One(d));
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn inst_ptr_add_var(&mut self, i: &Inst, (p, d): (Reg, Reg), (res, pm): (Value, bool)) {
        if self.addr_only.contains(&res) {
            // Folded into each access (`addr_of`).
            self.set(res, VR::One(d));
            return;
        }
        if self.circ_pos.contains(&res) {
            let (a, n) = (self.as_r(i.args[0]), self.as_r(i.args[1]));
            let sum = self.op2(Op2::Add, a, n);
            self.set(res, VR::One(sum));
            return;
        }
        let n = self.as_r(i.args[1]);
        let m = self.m_reg(pm);
        self.emit(MI::Mov(None, m, n));
        let d = self
            .in_place_param(i.args[0], res, self.cur_pos)
            .unwrap_or(d);
        self.emit(MI::ModifyM(d, p, m));
        self.set(res, VR::One(d));
    }

    // TRLC-LINKS: REQ-TC-052
    fn inst_ptr_diff(&mut self, i: &Inst) {
        let a = self.as_r(i.args[0]);
        let b = self.as_r(i.args[1]);
        let d = self.op2(Op2::Sub, a, b);
        self.set(i.result.unwrap(), VR::One(d));
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-170
    fn inst_ctrl_or_conv(&mut self, i: &Inst, at: &[Type]) -> Result<(), Unsupported> {
        use Opcode::*;
        match i.op {
            Cmp => {
                self.inst_cmp(i);
                Ok(())
            }
            Select => self.select_value(i),
            Bitcast => {
                self.inst_bitcast(i);
                Ok(())
            }
            Conv => self.conv_any(i, at[0], i.ty.unwrap()),
            Call | CallInd => self.call(i),
            _ => self.intrin(i),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn inst_cmp(&mut self, i: &Inst) {
        let c = match i.imm {
            sir::Imm::Cond(c) => c,
            _ => unreachable!(),
        };
        // Materialize 0/1: d = 0; compare; IF cc d = d + 1.
        let d = self.r();
        self.emit(MI::Li(d, mir::Imm::Num(0)));
        let cc = self.compare(c, i.args[0], i.args[1]);
        self.emit(MI::Comp(Some(cc), Comp::Op1(Op1::Inc, d, d)));
        self.set(i.result.unwrap(), VR::One(d));
    }

    // TRLC-LINKS: REQ-TC-052
    fn inst_bitcast(&mut self, i: &Inst) {
        let src = self.vr(i.args[0]);
        let vr = self.new_vr(i.ty.unwrap());
        // A data address is already a word number. Load the relocation into
        // the integer destination instead of bouncing through a DAG register.
        if let Some(addr) = self.integer_address(i, 0) {
            self.emit(MI::Li(vr.regs()[0], addr));
            self.set(i.result.unwrap(), vr);
            return;
        }
        if matches!(i.ty, Some(Type::Ptr(_))) && matches!(self.ty(i.args[0]), Type::U32 | Type::I32)
        {
            let key = (i.args[0], space_pm(i.ty.unwrap()));
            if let Some(prev) = self.reusable_pointer(key) {
                self.set(i.result.unwrap(), prev);
                return;
            }
            self.pointer_casts.insert(key, (self.cur_block, vr));
        }
        for (d, s) in vr.regs().iter().zip(src.regs()) {
            self.emit(MI::Mov(None, *d, s));
        }
        self.set(i.result.unwrap(), vr);
    }

    // TRLC-LINKS: REQ-TC-052
    /// Repeated field accesses can cast the same word address to a fresh pointer each time.
    /// Only a dominating copy is reused, never a sibling branch's index.
    fn reusable_pointer(&self, (word, pm): (Value, bool)) -> Option<VR> {
        let &(block, prev) = self.pointer_casts.get(&(word, pm))?;
        if block == 0 || block == self.cur_block {
            return Some(prev);
        }
        // Across wide asm, a long-lived object base can displace its
        // hot field cursor from DAG1 to PM. Keep local field reuse.
        let tight = self.tight_dm && !pm && !self.defs.contains_key(&word);
        let (from, here) = (sir::Block(block), sir::Block(self.cur_block));
        (!tight && sir::verify::dominates(&self.idom, from, here)).then_some(prev)
    }

    // TRLC-LINKS: REQ-TC-053
    fn inst_dsp(&mut self, i: &Inst) {
        use Opcode::*;
        match i.op {
            CircNew => self.inst_circ_new(i),
            CircAdd => self.inst_circ_add(i),
            CircPtr => self.inst_circ_ptr(i),
            AccZero => {
                let a = self.mf.vreg(Class::Mr);
                self.comp(Comp::MrClear(a));
                self.set(i.result.unwrap(), VR::One(a));
            }
            AccGet => self.inst_acc_get(i),
            _ => self.inst_acc_update(i),
        }
    }

    // TRLC-LINKS: REQ-TC-053
    fn inst_circ_new(&mut self, i: &Inst) {
        let b = self.as_r(i.args[0]);
        let l = self.as_r(i.args[1]);
        let p = self.as_r(i.args[2]);
        let (pr, br, lr) = (self.r(), self.r(), self.r());
        self.emit(MI::Mov(None, pr, p));
        self.emit(MI::Mov(None, br, b));
        self.emit(MI::Mov(None, lr, l));
        self.set(i.result.unwrap(), VR::Three(pr, br, lr));
    }

    // TRLC-LINKS: REQ-TC-053
    fn inst_circ_add(&mut self, i: &Inst) {
        let (p, b, l) = match self.vr(i.args[0]) {
            VR::Three(p, b, l) => (p, b, l),
            _ => unreachable!(),
        };
        if let Some(vr) = self.circ_add_masked(i, (p, b, l)) {
            self.set(i.result.unwrap(), vr);
            return;
        }
        let m = self.as_r(i.args[1]);
        // n = p + m; if n >= b + l: n -= l; if n < b: n += l (PGR 6-22). With |m| < l only
        // one of the two corrections can apply; with l = 0 neither.
        let n = self.op2(Op2::Add, p, m);
        let e = self.op2(Op2::Add, b, l);
        let n2 = self.r();
        self.emit(MI::Mov(None, n2, n));
        let z = self.r();
        self.comp(Comp::Op1(Op1::Pass, z, l));
        let skip = self.mf.new_label();
        self.emit(MI::Jump(Some(Cc::Eq), skip, false));
        self.comp(Comp::Comp(n, e));
        self.emit(MI::Comp(Some(Cc::Ge), Comp::Op2(Op2::Sub, n2, n, l)));
        self.comp(Comp::Comp(n, b));
        self.emit(MI::Comp(Some(Cc::Lt), Comp::Op2(Op2::Add, n2, n, l)));
        self.emit(MI::Label(skip));
        let (b2, l2) = (self.r(), self.r());
        self.emit(MI::Mov(None, b2, b));
        self.emit(MI::Mov(None, l2, l));
        self.set(i.result.unwrap(), VR::Three(n2, b2, l2));
    }

    // TRLC-LINKS: REQ-TC-053
    fn inst_circ_ptr(&mut self, i: &Inst) {
        let p = match self.vr(i.args[0]) {
            VR::Three(p, ..) => p,
            _ => unreachable!(),
        };
        let d = self.new_vr(i.ty.unwrap()).regs()[0];
        self.emit(MI::Mov(None, d, p));
        self.set(i.result.unwrap(), VR::One(d));
    }

    // TRLC-LINKS: REQ-TC-053
    fn inst_acc_update(&mut self, i: &Inst) {
        let fmt = mulfmt(i);
        let acc = self.acc_dest_for(i.args[0], i.result);
        match i.op {
            Opcode::AccMac => {
                let x = self.one(i.args[1]);
                let y = self.one(i.args[2]);
                self.comp(Comp::MrMac(acc, x, y, fmt, i.flags.sub, i.flags.rnd));
            }
            Opcode::AccRnd => self.comp(Comp::MrRnd(acc, fmt)),
            _ => self.comp(Comp::MrSat(acc, fmt)),
        }
        self.set(i.result.unwrap(), VR::One(acc));
    }

    // TRLC-LINKS: REQ-TC-053
    fn inst_acc_get(&mut self, i: &Inst) {
        let fmt = mulfmt(i);
        let acc = self.one(i.args[0]);
        let d = self.r();
        // Bits 63..32 (fractional) = MR1, bits 31..0 (integer) = MR0.
        self.comp(Comp::MrRead(d, acc, if fmt.frac { 1 } else { 0 }));
        self.set(i.result.unwrap(), VR::One(d));
    }

    // TRLC-LINKS: REQ-TC-052
    fn inst_vec(&mut self, i: &Inst) {
        match i.op {
            Opcode::VSplat => {
                let x = self.one(i.args[0]);
                let (a, b) = (self.r(), self.r());
                self.emit(MI::Mov(None, a, x));
                self.emit(MI::Mov(None, b, x));
                self.set(i.result.unwrap(), VR::Two(a, b));
            }
            Opcode::VBuild => {
                let x = self.one(i.args[0]);
                let y = self.one(i.args[1]);
                let (a, b) = (self.r(), self.r());
                self.emit(MI::Mov(None, a, x));
                self.emit(MI::Mov(None, b, y));
                self.set(i.result.unwrap(), VR::Two(a, b));
            }
            _ => {
                let (a, b) = self.two(i.args[0]);
                let lane = matches!(i.imm, sir::Imm::Int(1));
                let d = self.r();
                self.emit(MI::Mov(None, d, if lane { b } else { a }));
                self.set(i.result.unwrap(), VR::One(d));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn param_location(&self, v: Value) -> Option<(u32, usize)> {
        self.f.blocks.iter().enumerate().find_map(|(bi, b)| {
            b.params
                .iter()
                .position(|p| *p == v)
                .map(|k| (bi as u32, k))
        })
    }

    // TRLC-LINKS: REQ-TC-053
    /// Like [`Self::acc_dest`], but also updates a loop-carried accumulator in place when the
    /// result is what the loop's back edge passes for it and every other use of the old value,
    /// this one in another round of an inner loop included, is reached only through the loop
    /// header (after the parameter is re-bound).
    fn acc_dest_for(&mut self, a: Value, res: Option<Value>) -> Reg {
        if let Some(reg) = res.and_then(|r| self.acc_loop_inplace(a, r)) {
            return reg;
        }
        self.acc_dest(a)
    }

    // TRLC-LINKS: REQ-TC-053
    fn acc_loop_inplace(&self, a: Value, r: Value) -> Option<Reg> {
        let (h, pos) = self.param_location(a)?;
        if h == self.cur_block || !self.passed_back(h, pos, r) {
            return None;
        }
        self.acc_only_here_or_after_header(a, h)
            .then(|| self.one(a))
    }

    // TRLC-LINKS: REQ-TC-053
    fn acc_only_here_or_after_header(&self, a: Value, h: u32) -> bool {
        let cur = self.cur_block;
        let read_again = self.f.blocks.iter().enumerate().any(|(bi, b)| {
            let used = bi as u32 != h && block_uses_of(b, a) > 0;
            used && self.reaches_avoiding(cur, bi as u32, h)
        });
        !read_again && block_uses_of(&self.f.blocks[cur as usize], a) == 1
    }

    // TRLC-LINKS: REQ-TC-052
    /// For an instruction at `pos` in the current block computing `res` from the block
    /// parameter `p`: if `res` is passed back for `p` on the loop's back edge and no later
    /// use can still need the old `p`, not even this instruction in another round of an inner
    /// loop, the result may overwrite `p`'s register.
    pub(super) fn in_place_param(&self, p: Value, res: Value, pos: usize) -> Option<Reg> {
        let (h, k) = self.param_location(p)?;
        if h == self.cur_block || !self.passed_back(h, k, res) {
            return None;
        }
        let fam = self.family(p, res);
        if self.fam_used_in_tail(&fam, pos) {
            return None;
        }
        // The result must not be used anywhere except as the back-edge argument (its register
        // is p's from now on, which is what the header sees).
        (!self.fam_used_before_header(&fam, h)).then(|| self.one(p))
    }

    // TRLC-LINKS: REQ-TC-052
    fn fam_used_in_tail(&self, fam: &BTreeSet<Value>, pos: usize) -> bool {
        let blk = &self.f.blocks[self.cur_block as usize];
        blk.insts[pos + 1..].iter().any(|i| inst_uses_fam(i, fam)) || term_uses_fam(&blk.term, fam)
    }

    // TRLC-LINKS: REQ-TC-052
    /// Whether the code after the current block reads `fam` before it comes to the header `h`,
    /// where the uses see the re-bound parameter. The current block, which reads the
    /// parameter, is such code when an inner loop runs it again.
    fn fam_used_before_header(&self, fam: &BTreeSet<Value>, h: u32) -> bool {
        self.f.blocks.iter().enumerate().any(|(bi, b)| {
            let used = b.insts.iter().any(|i| inst_uses_fam(i, fam)) || term_uses_fam(&b.term, fam);
            bi as u32 != h && used && self.reaches_avoiding(self.cur_block, bi as u32, h)
        })
    }

    // TRLC-LINKS: REQ-TC-052
    /// Whether some branch passes `res` for parameter `k` of block `h`.
    fn passed_back(&self, h: u32, k: usize, res: Value) -> bool {
        self.f.blocks.iter().any(|b| {
            b.term
                .targets()
                .iter()
                .any(|t| t.block.0 == h && t.args.get(k) == Some(&res))
        })
    }

    // TRLC-LINKS: REQ-TC-052
    /// `p` and the values other than `res` whose uses read `p`'s register: the pointers derived
    /// from it by `ptradd` (address-only ones are folded into each access as an offset from it,
    /// `addr_of`, so a later access through `ptradd p, 1` would see the stepped register), and
    /// what is selected at its use ([`Self::selected_late`]) from one of them.
    fn family(&self, p: Value, res: Value) -> BTreeSet<Value> {
        let mut fam: BTreeSet<Value> = [p].into();
        loop {
            let reads = |i: &Inst, v: Value| {
                if i.op == Opcode::PtrAdd && fam.contains(&i.args[0]) {
                    return true;
                }
                self.selected_late(v) && inst_uses_fam(i, &fam)
            };
            let insts = self.f.blocks.iter().flat_map(|b| &b.insts);
            let more: Vec<Value> = insts
                .filter_map(|i| Some((i, i.result.filter(|v| *v != res)?)))
                .filter(|(i, v)| !fam.contains(v) && reads(i, *v))
                .map(|(_, v)| v)
                .collect();
            if more.is_empty() {
                return fam;
            }
            fam.extend(more);
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Whether `v` has no code where it stands: the instruction that uses it reads the registers
    /// of its operands. A compare, a computation done by its select, a variable index of an
    /// address, a conversion done by its scaling and the inside of a flag chain.
    fn selected_late(&self, v: Value) -> bool {
        let sets = [&self.cond_ops, &self.addr_only, &self.scaled_convs];
        sets.iter().any(|s| s.contains(&v)) || self.deferred.contains_key(&v) || self.chain_inner(v)
    }

    // TRLC-LINKS: REQ-TC-052
    /// True if block `to` is reachable from `from` without passing through `avoid`.
    fn reaches_avoiding(&self, from: u32, to: u32, avoid: u32) -> bool {
        let mut seen = vec![false; self.f.blocks.len()];
        let mut stack: Vec<u32> = self.f.blocks[from as usize]
            .term
            .targets()
            .iter()
            .map(|t| t.block.0)
            .collect();
        while let Some(x) = stack.pop() {
            if x == to {
                return true;
            }
            if x == avoid || seen[x as usize] {
                continue;
            }
            seen[x as usize] = true;
            stack.extend(
                self.f.blocks[x as usize]
                    .term
                    .targets()
                    .iter()
                    .map(|t| t.block.0),
            );
        }
        false
    }

    // TRLC-LINKS: REQ-TC-053
    /// The accumulator register an in-place MR operation may update: the input itself when its
    /// only use is here and it is defined in this block (or every cycle passes the def),
    /// otherwise a copy.
    fn acc_dest(&mut self, a: Value) -> Reg {
        let r = self.one(a);
        let def_block = match self.defs.get(&a) {
            Some((b, _)) => *b,
            None => self
                .f
                .blocks
                .iter()
                .position(|b| b.params.contains(&a))
                .unwrap_or(0) as u32,
        };
        // Updating in place is safe when the single use cannot run again without the
        // definition running first: every cycle through this block passes the def.
        let safe = def_block == self.cur_block
            || !self.reaches_avoiding(self.cur_block, self.cur_block, def_block);
        if self.uses.get(&a) == Some(&1) && safe {
            return r;
        }
        let n = self.mf.vreg(Class::Mr);
        let t = self.r();
        self.emit(MI::MrCopy(n, r, t));
        n
    }
}

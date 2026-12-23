// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Instruction selection for function entry, direct and indirect calls, intrinsics, and
//! inline assembly with operands.

use super::{arg_locs_split, arg_words, ArgLoc, Sel, VR};
use crate::legalize::Unsupported;
use crate::mir::{Addr, AsmBlock, AsmOperand, Class, Comp, Reg, Sys, MI};
use sir::{Inst, Opcode, Space, Type, Value};

struct AsmParsed {
    ops: Vec<AsmOperand>,
    ins: Vec<Reg>,
    out: Option<Reg>,
}

// TRLC-LINKS: REQ-TC-052
fn asm_class(c: &str) -> Class {
    if c.ends_with('i') {
        Class::I1
    } else {
        Class::R
    }
}

// TRLC-LINKS: REQ-TC-052
fn next_asm_arg(args: &mut std::slice::Iter<'_, Value>) -> Result<Value, Unsupported> {
    args.next()
        .copied()
        .ok_or_else(|| Unsupported("asm: missing operand".into()))
}

// TRLC-LINKS: REQ-TC-052
fn parse_asm_clobbers(clob: &str) -> Result<Vec<Reg>, Unsupported> {
    let mut clobbers = Vec::new();
    for c in clob.split(',').map(|c| c.trim()).filter(|c| !c.is_empty()) {
        if let Some(r) = parse_clobber_reg(c)? {
            clobbers.push(r);
        }
    }
    Ok(clobbers)
}

// TRLC-LINKS: REQ-TC-052
fn parse_clobber_reg(c: &str) -> Result<Option<Reg>, Unsupported> {
    let up = c.to_ascii_uppercase();
    match up.as_str() {
        "MEMORY" | "CC" => Ok(None),
        "MRF" => Ok(Some(Reg::Mr(false))),
        "MRB" => Ok(Some(Reg::Mr(true))),
        _ => parse_numbered_clobber(&up, c).map(Some),
    }
}

// TRLC-LINKS: REQ-TC-052
fn parse_numbered_clobber(up: &str, raw: &str) -> Result<Reg, Unsupported> {
    let num = |p: &str| up.strip_prefix(p).and_then(|n| n.parse::<u8>().ok());
    if let Some(n) = num("R").or_else(|| num("F")).filter(|n| *n < 16) {
        return Ok(Reg::R(n));
    }
    // I6/I7 (frame and stack), DAG1 I4/M4 are reserved (docs/abi.md), as are the constant M
    // registers.
    if let Some(n) = num("I").filter(|n| *n < 16 && !matches!(n, 6 | 7)) {
        return Ok(Reg::I(n));
    }
    if let Some(n) = num("M").filter(|n| *n < 16 && !matches!(n, 5 | 6 | 7 | 13 | 14 | 15)) {
        return Ok(Reg::M(n));
    }
    Err(Unsupported(format!("asm: cannot clobber \"{}\"", raw)))
}

// TRLC-LINKS: REQ-TC-052
fn call_callee_args(i: &Inst) -> (Option<String>, Vec<Value>) {
    match (&i.op, &i.imm) {
        (Opcode::Call, sir::Imm::Sym(s, _)) => (Some(s.clone()), i.args.clone()),
        _ => (None, i.args[1..].to_vec()),
    }
}

impl Sel<'_> {
    // TRLC-LINKS: REQ-TC-052
    /// Emits function entry parameter moves, stack loads, ABI live-in defs, and varargs offset.
    pub(super) fn entry(&mut self) -> Result<(), Unsupported> {
        let params: Vec<Value> = self.f.params().to_vec();
        if self.f.attrs.interrupt && !params.is_empty() {
            return Err(Unsupported("interrupt handler with parameters".into()));
        }
        let words: Vec<(u32, u32)> = params.iter().map(|p| arg_words(self.ty(*p))).collect();
        let locs = arg_locs_split(&words, params.len());
        self.emit_entry_defs(&locs);
        let mut max_stack = 0;
        for (k, (p, ls)) in params.iter().zip(&locs).enumerate() {
            max_stack = max_stack.max(self.load_entry_param(k as u32, *p, ls));
        }
        self.mf.in_stack_args = max_stack;
        if self.f.sig.variadic {
            self.mf.va_offset = Some(max_stack);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    fn emit_entry_defs(&mut self, locs: &[Vec<ArgLoc>]) {
        let mut used: Vec<Reg> = locs
            .iter()
            .flatten()
            .filter_map(|l| match l {
                ArgLoc::Reg(r) => Some(Reg::R(*r)),
                ArgLoc::Stack(_) => None,
            })
            .collect();
        if self.f.attrs.fast_interrupt {
            // DAG1 high half stays primary (shared with the interrupted code): I4 and I5 are
            // kept away from the allocator by a live range over the whole handler (the matching
            // Use is at each return), M4 becomes M3 after allocation.
            used.extend([Reg::I(4), Reg::I(5)]);
        }
        self.emit(MI::Def(used));
    }

    // TRLC-LINKS: REQ-TC-052
    fn load_entry_param(&mut self, idx: u32, p: Value, ls: &[ArgLoc]) -> u32 {
        let regs = self.vr(p).regs();
        if let (Some(w), [r], [ArgLoc::Reg(_)]) = (self.f.attrs.noalias_of(idx), &regs[..], ls) {
            self.mf.noalias.insert(*r, w);
        }
        let object = self.f.attrs.objects.iter().find(|(k, _)| *k == idx);
        if let (Some((_, g)), [r]) = (object, &regs[..]) {
            self.mf.objects.insert(*r, g.clone());
        }
        if let (Type::F40, [ArgLoc::Stack(k), ArgLoc::Stack(_)]) = (self.ty(p), ls) {
            // Two stack words in the memory layout, through PX (PGR 2-10).
            self.emit_load_f40(regs[0], false, Addr::Off(Reg::I(6), 1 + *k as i32));
            return k + 2;
        }
        self.load_entry_words(&regs, ls)
    }

    // TRLC-LINKS: REQ-TC-052
    fn load_entry_words(&mut self, regs: &[Reg], ls: &[ArgLoc]) -> u32 {
        let mut max_stack = 0;
        for (r, l) in regs.iter().zip(ls) {
            match l {
                ArgLoc::Reg(n) => self.emit(MI::Mov(None, *r, Reg::R(*n))),
                ArgLoc::Stack(k) => {
                    self.emit(MI::Ld(*r, false, Addr::Off(Reg::I(6), 1 + *k as i32)));
                    max_stack = max_stack.max(k + 1);
                }
            }
        }
        max_stack
    }

    // TRLC-LINKS: REQ-TC-052
    /// Selects a direct (`Call`) or indirect (`CallInd`) function call per docs/abi.md.
    pub(super) fn call(&mut self, i: &Inst) -> Result<(), Unsupported> {
        let (callee, args) = call_callee_args(i);
        let fixed = match &callee {
            Some(s) => self.m.sig_of(s).map_or(args.len(), |sig| sig.params.len()),
            None => args.len(),
        };
        let words: Vec<(u32, u32)> = args.iter().map(|a| arg_words(self.ty(*a))).collect();
        let locs = arg_locs_split(&words, fixed);
        let (stack_words, used) = self.pass_call_args(&args, &locs);
        self.mf.out_args = self.mf.out_args.max(stack_words);
        self.emit_call_target(callee, i.args.first().copied(), used);
        if let (Some(r), Some(t)) = (i.result, i.ty) {
            self.receive_call_result(r, t);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    fn pass_call_args(&mut self, args: &[Value], locs: &[Vec<ArgLoc>]) -> (u32, Vec<Reg>) {
        let mut stack_words = 0;
        let mut used = Vec::new();
        for (a, ls) in args.iter().zip(locs) {
            let sw = self.pass_call_arg(*a, ls, &mut used);
            stack_words = stack_words.max(sw);
        }
        (stack_words, used)
    }

    // TRLC-LINKS: REQ-TC-052
    fn pass_call_arg(&mut self, a: Value, ls: &[ArgLoc], used: &mut Vec<Reg>) -> u32 {
        let t = self.ty(a);
        if let (Type::F40, [ArgLoc::Stack(k), ..]) = (t, ls) {
            // Two words in the memory layout (sir::arith::f40_words) through PX.
            let r = self.one(a);
            self.emit_store_f40(r, false, Addr::Off(Reg::I(7), 1 + *k as i32));
            return k + 2;
        }
        let regs = self.call_arg_regs(a, t);
        self.place_call_arg_words(&regs, ls, used)
    }

    // TRLC-LINKS: REQ-TC-052
    fn call_arg_regs(&mut self, a: Value, t: Type) -> Vec<Reg> {
        if t != Type::Acc {
            return self.vr(a).regs();
        }
        let acc = self.one(a);
        (0..3u8)
            .map(|k| {
                let tr = self.r();
                self.comp(Comp::MrRead(tr, acc, k));
                tr
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-052
    fn place_call_arg_words(&mut self, regs: &[Reg], ls: &[ArgLoc], used: &mut Vec<Reg>) -> u32 {
        let mut stack_words = 0;
        for (r, l) in regs.iter().zip(ls) {
            match l {
                ArgLoc::Reg(n) => {
                    self.emit(MI::Mov(None, Reg::R(*n), *r));
                    used.push(Reg::R(*n));
                }
                ArgLoc::Stack(k) => {
                    self.emit(MI::St(*r, false, Addr::Off(Reg::I(7), 1 + *k as i32)));
                    stack_words = stack_words.max(k + 1);
                }
            }
        }
        stack_words
    }

    // TRLC-LINKS: REQ-TC-052
    fn emit_call_target(
        &mut self,
        callee: Option<String>,
        target: Option<Value>,
        mut used: Vec<Reg>,
    ) {
        match callee {
            Some(s) => {
                self.emit(MI::Use(used));
                self.emit(MI::Call(s));
            }
            None => {
                let p = self.one(target.unwrap());
                self.emit(MI::Mov(None, Reg::I(13), p));
                used.push(Reg::I(13));
                self.emit(MI::Use(used));
                self.emit(MI::CallInd(Reg::I(13)));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn receive_call_result(&mut self, r: Value, t: Type) {
        let vr = self.new_vr(t);
        if t == Type::Acc {
            self.receive_acc_result(vr.regs()[0]);
        } else {
            self.receive_reg_result(&vr.regs());
        }
        self.set(r, vr);
    }

    // TRLC-LINKS: REQ-TC-052
    fn receive_acc_result(&mut self, acc: Reg) {
        self.emit(MI::Def(vec![Reg::Mr(false)]));
        self.comp(Comp::MrClear(acc));
        for k in 0..3u8 {
            let tr = self.r();
            self.comp(Comp::MrRead(tr, Reg::Mr(false), k));
            self.comp(Comp::MrWrite(acc, k, tr));
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn receive_reg_result(&mut self, regs: &[Reg]) {
        let phys: Vec<Reg> = (0..regs.len()).map(|k| Reg::R(k as u8)).collect();
        self.emit(MI::Def(phys.clone()));
        for (d, p) in regs.iter().zip(phys) {
            self.emit(MI::Mov(None, *d, p));
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// `asm` with operands, intrinsic `asmop:<constraints>:<clobbers>:<template>` (cfront):
    /// constraints in operand order, outputs first (`=r`/`+r` data register, `=i`/`+i`
    /// DAG1 index register), then inputs (`r`, `i`, `n` constant); the intrinsic's arguments
    /// are the input values (and the old values of `+` outputs, in order), its result the
    /// output. Clobbers: register names (`R0`-`R15`/`F0`-`F15`, `I0`-`I5`, `I8`-`I15`,
    /// `M0`-`M3`, `M8`-`M11`, `MRF`, `MRB`), `memory`, `cc`. Outputs never share a
    /// register with inputs or clobbers (inputs stay live across the statement).
    fn asm_operands(&mut self, i: &Inst, spec: &str) -> Result<(), Unsupported> {
        let mut it = spec.splitn(3, ':');
        let cons = it.next().unwrap_or("");
        let clob = it.next().unwrap_or("");
        let template = it.next().unwrap_or("").to_string();
        let parsed = self.parse_asm_constraints(cons, &i.args)?;
        let clobbers = parse_asm_clobbers(clob)?;
        self.emit(MI::Asm(Box::new(AsmBlock {
            template,
            ops: parsed.ops,
            clobbers,
        })));
        if !parsed.ins.is_empty() {
            self.emit(MI::Use(parsed.ins));
        }
        if let (Some(res), Some(r)) = (i.result, parsed.out) {
            self.set(res, VR::One(r));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    fn parse_asm_constraints(
        &mut self,
        cons: &str,
        args: &[Value],
    ) -> Result<AsmParsed, Unsupported> {
        let mut arg_it = args.iter();
        let mut parsed = AsmParsed {
            ops: Vec::new(),
            ins: Vec::new(),
            out: None,
        };
        for c in cons.split(',').filter(|c| !c.is_empty()) {
            self.add_asm_operand(c, &mut arg_it, &mut parsed)?;
        }
        Ok(parsed)
    }

    // TRLC-LINKS: REQ-TC-052
    fn add_asm_operand(
        &mut self,
        c: &str,
        args: &mut std::slice::Iter<'_, Value>,
        parsed: &mut AsmParsed,
    ) -> Result<(), Unsupported> {
        match c {
            "=r" | "=i" => {
                let r = self.mf.vreg(asm_class(c));
                parsed.ops.push(AsmOperand::Out(r));
                parsed.out = Some(r);
            }
            "+r" | "+i" => self.add_asm_inout(c, next_asm_arg(args)?, parsed),
            "r" | "i" => self.add_asm_in(c, next_asm_arg(args)?, parsed),
            "n" => self.add_asm_imm(next_asm_arg(args)?, parsed)?,
            _ => {
                return Err(Unsupported(format!(
                    "asm: unsupported constraint \"{}\"",
                    c
                )))
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    fn add_asm_inout(&mut self, c: &str, v: Value, parsed: &mut AsmParsed) {
        let src = self.one(v);
        let r = self.mf.vreg(asm_class(c));
        self.mf.copy_width(r, src);
        self.emit(MI::Mov(None, r, src));
        parsed.ops.push(AsmOperand::InOut(r));
        parsed.out = Some(r);
    }

    // TRLC-LINKS: REQ-TC-052
    fn add_asm_in(&mut self, c: &str, v: Value, parsed: &mut AsmParsed) {
        let src = self.one(v);
        let cls = asm_class(c);
        let r = if self.mf.class_of(src) == Some(cls) {
            src
        } else {
            let r = self.mf.vreg(cls);
            self.emit(MI::Mov(None, r, src));
            r
        };
        parsed.ops.push(AsmOperand::In(r));
        parsed.ins.push(r);
    }

    // TRLC-LINKS: REQ-TC-052
    fn add_asm_imm(&self, v: Value, parsed: &mut AsmParsed) -> Result<(), Unsupported> {
        let k = self
            .const_of(v)
            .ok_or_else(|| Unsupported("asm: an \"n\" operand must be a constant".into()))?;
        parsed.ops.push(AsmOperand::Imm(k as i32 as i64));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    /// Selects compiler intrinsics (nop, idle, varargs, system registers, inline asm, locations).
    pub(super) fn intrin(&mut self, i: &Inst) -> Result<(), Unsupported> {
        let name = match &i.imm {
            sir::Imm::Name(n) => n.as_str(),
            _ => unreachable!(),
        };
        match name {
            "nop" => self.emit(MI::Nop),
            "idle" => self.emit(MI::Idle),
            "va.start" => self.intrin_va_start(i),
            "sysreg.read" | "sysreg.write" | "sysreg.set" | "sysreg.clr" | "sysreg.tgl" => {
                self.intrin_sysreg(i, name)?;
            }
            "asm" => {}
            _ => self.intrin_prefixed(i, name)?,
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    fn intrin_va_start(&mut self, i: &Inst) {
        let off = self.mf.va_offset.unwrap_or(0);
        let d = self.new_vr(Type::Ptr(Space::Dm)).regs()[0];
        self.emit(MI::Modify(d, Reg::I(6), 1 + off as i32));
        self.set(i.result.unwrap(), VR::One(d));
    }

    // TRLC-LINKS: REQ-TC-052
    fn sysreg_arg(&self, i: &Inst, name: &str) -> Result<Sys, Unsupported> {
        self.const_of(i.args[0])
            .and_then(|n| Sys::from_index(n as u32))
            .ok_or_else(|| {
                Unsupported(format!(
                    "{}: system register must be a known constant",
                    name
                ))
            })
    }

    // TRLC-LINKS: REQ-TC-052
    fn intrin_sysreg(&mut self, i: &Inst, name: &str) -> Result<(), Unsupported> {
        let s = self.sysreg_arg(i, name)?;
        match name {
            "sysreg.read" => {
                let d = self.r();
                self.emit(MI::Mov(None, d, Reg::Sys(s)));
                self.set(i.result.unwrap(), VR::One(d));
            }
            "sysreg.write" => {
                let v = self.as_r(i.args[1]);
                self.emit(MI::Mov(None, Reg::Sys(s), v));
                self.emit(MI::Nop);
            }
            _ => {
                let mask = self
                    .const_of(i.args[1])
                    .ok_or_else(|| Unsupported("sysreg bit mask must be a constant".into()))?;
                let op = match name {
                    "sysreg.set" => "SET",
                    "sysreg.clr" => "CLR",
                    _ => "TGL",
                };
                self.emit(MI::Bit(op, s, mask as u32));
                self.emit(MI::Nop);
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    fn intrin_prefixed(&mut self, i: &Inst, name: &str) -> Result<(), Unsupported> {
        if let Some(raw) = name.strip_prefix("asm:") {
            self.emit(MI::Raw(raw.to_string()));
        } else if let Some(spec) = name.strip_prefix("asmop:") {
            self.asm_operands(i, spec)?;
        } else if let Some(loc) = name.strip_prefix("loc:") {
            self.intrin_loc(loc);
        } else {
            return Err(Unsupported(format!("intrinsic {}", name)));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    fn intrin_loc(&mut self, loc: &str) {
        let mut it = loc.splitn(3, ':');
        let line = it.next().and_then(|x| x.parse().ok()).unwrap_or(0);
        let col = it.next().and_then(|x| x.parse().ok()).unwrap_or(0);
        let file = it.next().unwrap_or("").to_string();
        self.emit(MI::Loc(file, line, col));
    }
}

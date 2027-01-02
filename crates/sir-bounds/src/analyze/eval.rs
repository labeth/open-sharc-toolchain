// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! Transfer functions: the abstract value of each instruction (calls in `calls`), with
//! the bounds check of each load and store.

use std::collections::BTreeMap;

use sir::{Cond, Imm, Inst, Opcode, Space, Type, Value};

use super::intops::{int_op, products};
use super::memfacts::meet_arrays;
use super::refine::decide;
use super::{
    abs_int, abs_ptr, any_circ, asm_text, coerce, is_intlike, to_ptr, AccessKind, Analyzer, At,
    Vals, Verdict,
};
use crate::dom::*;
use crate::link::{c_name, loc_of};
use crate::mem::{Init, Kind, Region, ABS_DM, ABS_PM};
use crate::order::Query;

// TRLC-LINKS: REQ-TC-120
/// The space a pointer type addresses (data memory for anything else).
fn ptr_space(t: Type) -> Space {
    match t {
        Type::Ptr(s) => s,
        _ => Space::Dm,
    }
}

// TRLC-LINKS: REQ-TC-120
/// The integer immediate of an instruction (0 if it has none).
fn imm_int(inst: &Inst) -> i64 {
    match inst.imm {
        Imm::Int(n) => n,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-120
/// The value of a constant.
fn const_val(inst: &Inst) -> AbsVal {
    let n = imm_int(inst);
    match inst.ty {
        Some(Type::U32) => AbsVal::Int(Int::konst(n as u32 as i128)),
        Some(Type::I32) => AbsVal::Int(Int::konst(n as i32 as i128)),
        Some(Type::I1) => AbsVal::Int(Int::konst((n & 1) as i128)),
        Some(Type::I64) => AbsVal::Int(Int::konst(n as i128)),
        Some(Type::U64) => AbsVal::Int(Int::konst(n as u64 as i128)),
        Some(Type::Ptr(s)) => abs_ptr(s, &Int::konst(n as u32 as i128)),
        _ => AbsVal::Data,
    }
}

// TRLC-LINKS: REQ-TC-120
/// A loaded integer met with the fact about its word along the path.
fn meet_int_fact(x: &Int, m: &Int) -> Option<Int> {
    let mut r = x.clamp(m.lo, m.hi);
    if let (Some(xs), Some(ms)) = (x.values(), m.values()) {
        r = Int::from_set(xs.iter().copied().filter(|z| ms.contains(z)).collect());
    }
    if r.is_bot() {
        return None;
    }
    r.ub = r.ub.or(m.ub);
    r.lb = r.lb.or(m.lb);
    Some(r)
}

// TRLC-LINKS: REQ-TC-120
/// The offset of a loaded pointer's target met with the pointer the word holds.
fn clamp_target(x: &Ptr, reg: RegionId, mo: &Int) -> Option<Int> {
    if x.any {
        return Some(mo.clone());
    }
    let c = x.targets.get(&reg)?.clamp(mo.lo, mo.hi);
    (!c.is_bot()).then_some(c)
}

// TRLC-LINKS: REQ-TC-120
/// A loaded pointer met with the pointer the word holds (a null test, or the stored
/// pointer).
fn meet_ptr_fact(x: &Ptr, m: &Ptr) -> Option<Ptr> {
    let mut r = Ptr {
        targets: BTreeMap::new(),
        null: x.null && m.null,
        any: false,
        arrays: meet_arrays(x, m),
        room: x.room.or(m.room),
    };
    for (reg, mo) in &m.targets {
        if let Some(c) = clamp_target(x, *reg, mo) {
            r.targets.insert(*reg, c);
        }
    }
    (!r.is_bot()).then_some(r)
}

// TRLC-LINKS: REQ-TC-120
/// A loaded value with the fact about its word along the path (a test of an earlier
/// load, or a store).
fn with_fact(v: AbsVal, fact: Option<&AbsVal>) -> AbsVal {
    let met = match (&v, fact) {
        (AbsVal::Int(x), Some(AbsVal::Int(m))) => meet_int_fact(x, m).map(AbsVal::Int),
        (AbsVal::Ptr(x), Some(AbsVal::Ptr(m))) if !m.any => meet_ptr_fact(x, m).map(AbsVal::Ptr),
        _ => None,
    };
    met.unwrap_or(v)
}

// TRLC-LINKS: REQ-TC-120
/// The target and offset of a pointer with one target, neither null nor unknown.
fn single_offset(p: &Ptr) -> Option<(RegionId, &Int)> {
    if p.targets.len() != 1 || p.null || p.any {
        return None;
    }
    p.targets.iter().next().map(|(r, o)| (*r, o))
}

// TRLC-LINKS: REQ-TC-120
/// Whether a circular pointer starts inside its buffer.
fn circ_inside((base, len): (&Ptr, &Int), cur: &Ptr, syms: &Syms) -> bool {
    let plain = |p: &Ptr| p.targets.len() == 1 && !p.any;
    if !plain(base) || !plain(cur) || cur.null {
        return false;
    }
    let (rb, ob) = base.targets.iter().next().unwrap();
    let (rc, oc) = cur.targets.iter().next().unwrap();
    let Some(b0) = ob.as_const() else {
        return false;
    };
    rb == rc && oc.lo >= b0 && oc.max_with_syms(syms) - b0 < len.lo
}

// TRLC-LINKS: REQ-TC-120
/// An integer cast to `i1`.
fn to_bool(x: AbsVal) -> AbsVal {
    let AbsVal::Int(i) = x else {
        return AbsVal::Int(Int::range(0, 1));
    };
    AbsVal::Int(match i.as_const() {
        Some(k) => Int::konst((k != 0) as i128),
        None if !i.contains(0) && i.values().is_some() => Int::konst(1),
        None if i.lo > 0 || i.hi < 0 => Int::konst(1),
        None => Int::range(0, 1),
    })
}

// TRLC-LINKS: REQ-TC-120
/// An integer converted (`fit`) or reinterpreted (`bitcast`) as integer type `t`.
fn int_conv(x: AbsVal, (t, bitcast): (Type, bool)) -> AbsVal {
    match x {
        AbsVal::Int(i) if bitcast => AbsVal::Int(reinterpret(&i, t)),
        AbsVal::Int(i) => AbsVal::Int(fit(i, t)),
        AbsVal::Bot => AbsVal::Bot,
        _ => AbsVal::Int(int_top(t)),
    }
}

// TRLC-LINKS: REQ-TC-120
/// The range of an add, multiply or shift computed without wrapping.
fn wide_range(op: Opcode, x: &Int, y: &Int) -> (i128, i128) {
    match op {
        Opcode::Add => (x.lo + y.lo, x.hi + y.hi),
        Opcode::Mul => products(x, y),
        _ => match y.as_const() {
            Some(k) if (0..32).contains(&k) => (x.lo << k, x.hi << k),
            _ => (0, 0),
        },
    }
}

// TRLC-LINKS: REQ-TC-120
/// The size of the array that `bitcast.<words>` marks its argument as the start of.
fn array_words(inst: &Inst) -> Option<u32> {
    match (inst.op, &inst.imm) {
        (Opcode::Bitcast, Imm::Int(n)) => (*n).try_into().ok(),
        _ => None,
    }
}

impl Analyzer<'_> {
    // TRLC-LINKS: REQ-TC-120
    pub(super) fn eval(&mut self, at: At, inst: &Inst, vals: Vals) -> AbsVal {
        use Opcode::*;
        match inst.op {
            Const | Addr | Stack | Load | Store => self.eval_mem(at, inst, vals),
            PtrAdd | PtrDiff | CircNew | CircAdd | CircPtr => self.eval_ptr(inst, vals),
            Call | CallInd => self.eval_call(at, inst, vals),
            Intrin => self.intrin(at, inst),
            Bitcast | Conv => self.eval_conv(at, inst, vals),
            Cmp => self.eval_cmp(at, inst, vals),
            _ => self.eval_value(at, inst, vals),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Constants, addresses, stack slots, loads and stores.
    fn eval_mem(&mut self, at: At, inst: &Inst, vals: Vals) -> AbsVal {
        match inst.op {
            Opcode::Const => const_val(inst),
            Opcode::Addr => self.addr_val(inst),
            Opcode::Stack => self.stack_slot(at, inst),
            Opcode::Load => self.eval_load(at, inst, vals),
            _ => {
                self.eval_store(at, inst, vals);
                AbsVal::Bot
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Pointer arithmetic and circular buffers.
    fn eval_ptr(&mut self, inst: &Inst, vals: Vals) -> AbsVal {
        match inst.op {
            Opcode::PtrAdd => self.ptr_add(inst, vals),
            Opcode::PtrDiff => self.ptr_diff(inst, vals),
            Opcode::CircNew => self.circ_new(inst, vals),
            Opcode::CircAdd => self.circ_add(inst, vals),
            _ => self.circ_ptr(inst, vals),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Selects, integer operations, anything else.
    fn eval_value(&mut self, at: At, inst: &Inst, vals: Vals) -> AbsVal {
        match inst.op {
            Opcode::Select => self.eval_select(at.fi, inst, vals),
            _ if inst.ty.is_some_and(is_intlike) => self.eval_int(at, inst, vals),
            _ => self.top_or_bot(inst.ty),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// `select c, x, y`: the arm the condition settles, else the join of the arms, each
    /// refined by the compare that defines `c` (`select (a < b), a, b` is at most b).
    fn eval_select(&self, fi: usize, inst: &Inst, vals: Vals) -> AbsVal {
        let c = inst.args[0];
        let (x, y) = (inst.args[1], inst.args[2]);
        match vals.get(c).as_int().and_then(|i| i.as_const()) {
            Some(1) => vals.get(x),
            Some(0) => vals.get(y),
            _ => {
                let ax = self.select_arm((fi, c, true), x, vals);
                let ay = self.select_arm((fi, c, false), y, vals);
                ax.join(&ay, &self.syms)
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn addr_val(&self, inst: &Inst) -> AbsVal {
        let Imm::Sym(s, o) = &inst.imm else {
            return AbsVal::Top;
        };
        match self.regions.get(&format!("g:{}", s)) {
            Some(r) => AbsVal::Ptr(Ptr::to(r, Int::konst(*o as i128))),
            None => AbsVal::Ptr(Ptr::any()),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn stack_slot(&mut self, at: At, inst: &Inst) -> AbsVal {
        let n = imm_int(inst);
        let f = &self.m.funcs[at.fi];
        let r = self.regions.add(
            &format!("s:{}:{}:{}:{}", at.fi, at.b, at.ii, at.ci),
            Region {
                kind: Kind::Stack,
                name: format!("stack slot of {} ({} words)", c_name(&f.name), n),
                space: Space::Dm,
                size: Some(Int::konst(n as i128)),
                init: Init::None,
            },
        );
        AbsVal::Ptr(Ptr::to(r, Int::konst(0)))
    }

    // TRLC-LINKS: REQ-TC-120
    fn eval_load(&mut self, at: At, inst: &Inst, vals: Vals) -> AbsVal {
        let rt = inst.ty;
        let p = self.sharpened((at.fi, at.b), inst.args[0], vals);
        let words = rt.map(|t| t.words()).unwrap_or(1);
        let space = ptr_space(self.m.funcs[at.fi].ty(inst.args[0]));
        self.check(at, (&p, words, space), (AccessKind::Load, vals.st));
        self.regions.stride = self.stride_of(at.fi, inst.args[0], vals);
        // a volatile word may be written from outside the program: any value
        let v = match inst.flags.vol {
            true => AbsVal::Top,
            false => self.load(&p, words, rt.unwrap_or(Type::U32)),
        };
        self.regions.stride = None;
        let v = coerce(v, rt.unwrap_or(Type::U32));
        let key = self.mem_key(at.fi, inst.args[0], vals);
        match (inst.flags.vol, key) {
            (false, Some(k)) => with_fact(v, vals.st.get(&k)),
            _ => v,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn eval_store(&mut self, at: At, inst: &Inst, vals: Vals) {
        let m = self.m;
        let f = &m.funcs[at.fi];
        let p = self.sharpened((at.fi, at.b), inst.args[0], vals);
        let words = f.ty(inst.args[1]).words();
        let space = ptr_space(f.ty(inst.args[0]));
        self.check(at, (&p, words, space), (AccessKind::Store, vals.st));
        self.check_write(at, &p, (AccessKind::Store, words));
        self.note_write(at.fi, &p, words as i128);
        let v = self.stored_value((at.fi, at.b), inst, vals);
        self.regions.thresholds = self.cmp_th[at.fi].clone();
        if self.dump.is_some() {
            self.regions.who = format!(
                "{} {}",
                c_name(&f.name),
                loc_of(f, at.b, at.ii).unwrap_or_default()
            );
        }
        if self.overwritten(at, inst) {
            return;
        }
        if let AbsVal::Ptr(p) = &p {
            self.note_dma_store(p, &v);
            self.regions.stride = self.stride_of(at.fi, inst.args[0], vals);
            self.store_words(p, &v, words);
            self.regions.stride = None;
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Whether a later store of the block replaces what this one writes before anything can read
    /// it (the zeros of a structure that its initialiser then fills).
    fn overwritten(&self, at: At, inst: &Inst) -> bool {
        let f = &self.m.funcs[at.fi];
        let place = |i: &Inst| {
            let l = self.rels[at.fi].plin[i.args[0].0 as usize];
            let known = l.var.is_none() && l.inv.is_none() && !i.flags.vol;
            known.then_some((l.base, l.off, f.ty(i.args[1]).words()))
        };
        let Some(own) = place(inst) else {
            return false;
        };
        for i in &f.blocks[at.b].insts[at.ii + 1..] {
            match (i.op, &i.imm) {
                (Opcode::Store, _) if place(i) == Some(own) => return true,
                (Opcode::Load, _) if self.own_and_other(at.fi, own.0, i.args[0]) => {}
                (Opcode::Intrin, Imm::Name(n)) if n.starts_with("loc:") => {}
                (Opcode::Load | Opcode::Call | Opcode::CallInd | Opcode::Intrin, _) => {
                    return false
                }
                _ => {}
            }
        }
        false
    }

    // TRLC-LINKS: REQ-TC-120
    /// Whether `slot` is a stack slot of this call and `p` points into something else: the caller
    /// cannot know the slot, and two objects have no word in common.
    fn own_and_other(&self, fi: usize, slot: Value, p: Value) -> bool {
        let base = self.rels[fi].plin[p.0 as usize].base;
        let op = |v: Value| self.def_of(fi, v).map(|d| d.op);
        let given = self.m.funcs[fi].blocks[0].params.contains(&base);
        let other = given || matches!(op(base), Some(Opcode::Stack | Opcode::Addr));
        op(slot) == Some(Opcode::Stack) && base != slot && other
    }

    // TRLC-LINKS: REQ-TC-120
    /// The value a store writes to the heap: without local facts; a stored address (also
    /// one cast to an integer) tied to its loop counter, as at an access: the stored word is
    /// no loop value, so the meet cannot stop growth; data for wide or float values.
    fn stored_value(&self, (fi, b): (usize, usize), inst: &Inst, vals: Vals) -> AbsVal {
        let vt = self.m.funcs[fi].ty(inst.args[1]);
        let vsrc = self
            .ptr_cast_source(fi, inst.args[1])
            .unwrap_or(inst.args[1]);
        let mut v = self.strip(&vals.get(inst.args[1]));
        if let (AbsVal::Ptr(_), AbsVal::Ptr(sv)) = (&v, self.sharpened((fi, b), vsrc, vals)) {
            v = self.strip(&AbsVal::Ptr(sv));
        }
        if vt.words() > 1 || vt.is_float() || vt.is_fract() {
            v = AbsVal::Data;
        }
        v
    }

    // TRLC-LINKS: REQ-TC-120
    /// A store to a DMA register: the value programmed (for the DMA extent check).
    fn note_dma_store(&mut self, p: &Ptr, v: &AbsVal) {
        let Some(addr) = p.targets.get(&ABS_DM).and_then(|o| o.as_const()) else {
            return;
        };
        if !self.dma_addrs.contains(&(addr as u64)) {
            return;
        }
        let e = self.dma_stores.entry(addr as u64).or_insert(AbsVal::Bot);
        *e = e.join(v, &self.syms);
    }

    // TRLC-LINKS: REQ-TC-120
    /// Stores `v` (of `words` words) through every target of `p`.
    fn store_words(&mut self, p: &Ptr, v: &AbsVal, words: u32) {
        let top = AbsVal::Top;
        let stored = if words > 1 && !matches!(v, AbsVal::Data) {
            &top
        } else {
            v
        };
        for (r, off) in p.targets.clone() {
            self.regions.store((r, &off), (words, stored), &self.syms);
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn ptr_add(&self, inst: &Inst, vals: Vals) -> AbsVal {
        match (vals.get(inst.args[0]), vals.get(inst.args[1])) {
            (AbsVal::Ptr(p), AbsVal::Int(n)) => AbsVal::Ptr(p.add(&n, &self.syms)),
            (AbsVal::Ptr(p), _) => AbsVal::Ptr(p.add(&int_top(Type::I32), &self.syms)),
            (AbsVal::Bot, _) | (_, AbsVal::Bot) => AbsVal::Bot,
            _ => AbsVal::Ptr(Ptr::any()),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn ptr_diff(&self, inst: &Inst, vals: Vals) -> AbsVal {
        let top = AbsVal::Int(int_top(Type::I32));
        let (AbsVal::Ptr(p), AbsVal::Ptr(q)) = (vals.get(inst.args[0]), vals.get(inst.args[1]))
        else {
            return top;
        };
        match (single_offset(&p), single_offset(&q)) {
            (Some((rp, op)), Some((rq, oq))) if rp == rq => {
                AbsVal::Int(fit(add_int(op, &neg_int(oq), &self.syms), Type::I32))
            }
            _ => top,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn circ_new(&self, inst: &Inst, vals: Vals) -> AbsVal {
        let (base, len, p) = (
            vals.get(inst.args[0]),
            vals.get(inst.args[1]),
            vals.get(inst.args[2]),
        );
        let (AbsVal::Ptr(base), AbsVal::Int(len)) = (base, len) else {
            return any_circ();
        };
        let cur = match &p {
            AbsVal::Ptr(q) => q.clone(),
            _ => Ptr::any(),
        };
        let inside = inst.args[0] == inst.args[2] && len.lo >= 1
            || circ_inside((&base, &len), &cur, &self.syms);
        AbsVal::Circ(Box::new(Circ {
            base,
            len,
            inside,
            cur,
        }))
    }

    // TRLC-LINKS: REQ-TC-120
    fn circ_add(&self, inst: &Inst, vals: Vals) -> AbsVal {
        match (vals.get(inst.args[0]), vals.get(inst.args[1])) {
            (AbsVal::Circ(c), AbsVal::Int(step)) => {
                let mag = step.lo.abs().max(step.hi.abs());
                let mut c = *c;
                // PGR 6-21: the wrap keeps the pointer in [B, B+L) when |M| <= L
                if !(c.inside && mag <= c.len.lo) {
                    c.inside = false;
                    c.cur = c.cur.add(&step, &self.syms);
                }
                AbsVal::Circ(Box::new(c))
            }
            (AbsVal::Circ(c), _) => {
                let mut c = *c;
                c.inside = false;
                c.cur = Ptr::any();
                AbsVal::Circ(Box::new(c))
            }
            _ => AbsVal::Bot,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn circ_ptr(&self, inst: &Inst, vals: Vals) -> AbsVal {
        match vals.get(inst.args[0]) {
            AbsVal::Circ(c) if c.inside && c.len.lo >= 1 => {
                let mut off = Int::range(0, c.len.hi - 1);
                off.ub = c.len.ub.map(|(s, k)| (s, k - 1));
                AbsVal::Ptr(c.base.add(&off, &self.syms))
            }
            AbsVal::Circ(c) => AbsVal::Ptr(c.cur.clone()),
            AbsVal::Bot => AbsVal::Bot,
            _ => AbsVal::Ptr(Ptr::any()),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// An intrinsic: inline assembly is reported (it may touch memory).
    fn intrin(&mut self, at: At, inst: &Inst) -> AbsVal {
        if let Some(n) = asm_text(inst) {
            let what = if n.starts_with("asmop:") {
                "asm with operands"
            } else {
                "inline asm"
            };
            let text: String = n.chars().take(60).collect();
            let v = Verdict::Needs(
                [format!(
                    "A-ASM: {} `{}` touches no memory outside its operands",
                    what, text
                )]
                .into(),
            );
            self.record_access(at, (AccessKind::Unmodelled, 0), (v, String::new()));
        }
        self.top_or_bot(inst.ty)
    }

    // TRLC-LINKS: REQ-TC-120
    fn eval_conv(&mut self, at: At, inst: &Inst, vals: Vals) -> AbsVal {
        self.note_wrap_conv(at.fi, inst);
        let x = vals.get(inst.args[0]);
        let from = self.m.funcs[at.fi].ty(inst.args[0]);
        let to = inst.ty.unwrap();
        match (from, to) {
            (_, Type::Ptr(s)) if is_intlike(from) => to_ptr(x, s),
            (Type::Ptr(_), t) if is_intlike(t) => self.ptr_to_int(x, t),
            (Type::Ptr(_), Type::Ptr(_)) => self.marked(x, inst),
            (_, Type::I1) if is_intlike(from) => to_bool(x),
            (fr, t) if is_intlike(fr) && is_intlike(t) => {
                int_conv(x, (t, inst.op == Opcode::Bitcast))
            }
            (_, t) => self.top_of_plain(t),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The pointer `x`, at the start of an array when the cast marks one.
    fn marked(&self, x: AbsVal, inst: &Inst) -> AbsVal {
        match x {
            AbsVal::Ptr(p) => AbsVal::Ptr(self.at_mark(p, inst)),
            x => x,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// [`Self::marked`] for a pointer.
    pub(super) fn at_mark(&self, p: Ptr, inst: &Inst) -> Ptr {
        match array_words(inst) {
            Some(n) => p.in_array(n, &self.syms),
            None => p,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// A conversion of a value that may wrap may wrap too (recording pass).
    fn note_wrap_conv(&mut self, fi: usize, inst: &Inst) {
        if !self.record {
            return;
        }
        if let (Some(r), Some(x)) = (inst.result, inst.args.first()) {
            if self.wraps.contains(&(fi, x.0)) {
                self.wraps.insert((fi, r.0));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn ptr_to_int(&self, x: AbsVal, t: Type) -> AbsVal {
        match x {
            AbsVal::Ptr(p) if !p.any && p.targets.keys().all(|r| *r <= ABS_PM) => {
                AbsVal::Int(fit(abs_int(&p, &self.syms), t))
            }
            // an address held in an integer keeps its provenance (DMA set-up: index
            // registers and TCB words); arithmetic on it gives any integer
            AbsVal::Ptr(p) if !p.any && (t == Type::U32 || t == Type::I32) => AbsVal::Ptr(p),
            AbsVal::Bot => AbsVal::Bot,
            _ => AbsVal::Int(int_top(t)),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn eval_cmp(&mut self, at: At, inst: &Inst, vals: Vals) -> AbsVal {
        let ty = self.m.funcs[at.fi].ty(inst.args[0]);
        let Imm::Cond(c) = inst.imm else {
            return AbsVal::Int(Int::range(0, 1));
        };
        if ty.is_float() || !is_intlike(ty) && !matches!(ty, Type::Ptr(_)) {
            return AbsVal::Int(Int::range(0, 1));
        }
        self.note_wrap_compares(at, inst, (ty, c, vals));
        match (vals.get(inst.args[0]), vals.get(inst.args[1])) {
            (AbsVal::Int(x), AbsVal::Int(y)) => AbsVal::Int(decide(&x, &y, c)),
            (AbsVal::Bot, _) | (_, AbsVal::Bot) => AbsVal::Bot,
            _ => AbsVal::Int(Int::range(0, 1)),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Reports an ordered compare of a value that may wrap (recording pass).
    fn note_wrap_compares(&mut self, at: At, inst: &Inst, (ty, c, vals): (Type, Cond, Vals)) {
        if !self.record || matches!(c, Cond::Eq | Cond::Ne) {
            return;
        }
        for v in inst.args.iter().take(2) {
            if !self.wraps.contains(&(at.fi, v.0)) {
                continue;
            }
            let why = format!(
                "compare of a value that may wrap ({} computed by an add, multiply or shift beyond {}): a length check overflow can defeat",
                self.show(&vals.get(*v)),
                ty
            );
            let path = self.path(Some((at.fi, at.ci)));
            let verdict = Verdict::Oob(why, path);
            self.record_access(at, (AccessKind::WrapCompare, 0), (verdict, String::new()));
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn eval_int(&mut self, at: At, inst: &Inst, vals: Vals) -> AbsVal {
        let m = self.m;
        let f = &m.funcs[at.fi];
        let t = inst.ty.unwrap();
        let args: Vec<AbsVal> = inst.args.iter().map(|v| vals.get(*v)).collect();
        if args.iter().any(|x| matches!(x, AbsVal::Bot)) {
            return AbsVal::Bot;
        }
        let ints: Vec<Int> = args
            .iter()
            .zip(&inst.args)
            .map(|(x, v)| match x {
                AbsVal::Int(i) => self.named(at.fi, *v, i),
                _ => int_top(f.ty(*v)),
            })
            .collect();
        let wide = matches!(t, Type::I32 | Type::U32);
        if self.record && wide && matches!(inst.op, Opcode::Add | Opcode::Mul | Opcode::Shl) {
            self.note_wrap_op(at.fi, inst, &ints);
        }
        AbsVal::Int(self.int_result(at, inst, (vals, &ints)))
    }

    // TRLC-LINKS: REQ-TC-120
    /// The result of an integer instruction: the tightest of what is known about it.
    fn int_result(&self, at: At, inst: &Inst, (vals, ints): (Vals, &[Int])) -> Int {
        let r = int_op((inst.op, inst.ty.unwrap()), ints, &self.syms);
        let mut r = self.sub_bound(at.fi, inst, (ints, r));
        if let Some((lo, hi)) = self.tested_difference((at.fi, at.b), inst, (vals, ints)) {
            r = r.clamp(lo, hi);
        }
        if let Some(d) = self.const_remainder(at.fi, inst, vals) {
            r = r.clamp(0, d - 1);
        }
        match self.exact_of_one_input(at.fi, inst, vals) {
            Some(mut e) if e.hi - e.lo < r.hi - r.lo => {
                (e.ub, e.lb) = (r.ub, r.lb);
                e
            }
            _ => r,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The value `i` of `v`, bounded by the symbol of `v` where it has no other bound.
    pub(super) fn named(&self, fi: usize, v: Value, i: &Int) -> Int {
        let own = self.lsyms[fi].get(&v.0).map(|s| (*s, 0));
        let own = own.filter(|_| !i.is_bot());
        Int {
            ub: i.ub.or(own),
            lb: i.lb.or(own),
            ..i.clone()
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// An add, multiply or shift that may wrap (or of a value that may) may wrap.
    fn note_wrap_op(&mut self, fi: usize, inst: &Inst, ints: &[Int]) {
        let (lo, hi) = wide_range(inst.op, &ints[0], &ints[1]);
        let (t_lo, t_hi) = type_range(inst.ty.unwrap());
        let wrapped_input = inst.args.iter().any(|v| self.wraps.contains(&(fi, v.0)));
        let overflow = lo < t_lo || hi > t_hi || wrapped_input;
        if let (true, Some(r)) = (overflow, inst.result) {
            self.wraps.insert((fi, r.0));
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// (w + c) - y with y <= w + d: at least c - d (no wrap when the upper end stays in
    /// the type).
    fn sub_bound(&self, fi: usize, inst: &Inst, (ints, r): (&[Int], Int)) -> Int {
        let t = inst.ty.unwrap();
        if inst.op != Opcode::Sub || !matches!(t, Type::I32 | Type::U32) {
            return r;
        }
        let (x, y) = (&ints[0], &ints[1]);
        let lx = self.rels[fi].ilin[inst.args[0].0 as usize];
        let (Some((s, d)), Some(w), 1) = (y.ub, lx.root, lx.k) else {
            return r;
        };
        if self.lsyms[fi].get(&w.0) != Some(&s) {
            return r;
        }
        let (t_lo, t_hi) = type_range(t);
        let lo = (lx.c - d).max(x.lo - y.hi);
        let hi = x.hi - y.lo;
        if lo >= t_lo && hi <= t_hi && lo <= hi {
            Int::range(lo, hi)
        } else {
            r
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The range of `x - y` where the tests on the way say `x >= y`: nothing wraps.
    fn tested_difference(
        &self,
        (fi, b): (usize, usize),
        inst: &Inst,
        (vals, ints): (Vals, &[Int]),
    ) -> Option<(i128, i128)> {
        if inst.op != Opcode::Sub || inst.ty != Some(Type::U32) {
            return None;
        }
        let most = |v: Value| self.most_of(v, vals);
        let q = self.order_at(fi, &most);
        let known = q.at_least(b, (inst.args[0], inst.args[1]));
        let (x, y) = (&ints[0], &ints[1]);
        known.then(|| ((x.lo - y.hi).max(0), (x.hi - y.lo).max(0)))
    }

    // TRLC-LINKS: REQ-TC-120
    /// The largest value of `v` where it is defined.
    pub(super) fn most_of(&self, v: Value, vals: Vals) -> Option<i128> {
        vals.env[v.0 as usize].as_int().map(|i| i.hi)
    }

    // TRLC-LINKS: REQ-TC-120
    /// The relations of two values in function `fi`.
    pub(super) fn order_at<'a>(
        &'a self,
        fi: usize,
        most: &'a dyn Fn(Value) -> Option<i128>,
    ) -> Query<'a> {
        Query {
            f: &self.m.funcs[fi],
            order: &self.orders[fi],
            most,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    pub(super) fn load(&mut self, p: &AbsVal, words: u32, rt: Type) -> AbsVal {
        let AbsVal::Ptr(p) = p else {
            return AbsVal::Top;
        };
        let mut v = if p.any { AbsVal::Top } else { AbsVal::Bot };
        for (r, off) in &p.targets {
            let x = self.load_target((*r, off), words, rt);
            v = v.join(&x, &self.syms);
        }
        if p.null && v == AbsVal::Bot {
            v = AbsVal::Top;
        }
        v
    }

    // TRLC-LINKS: REQ-TC-120
    /// The words of one target; a pointer read from an object of unknown contents points
    /// to an object of its own (derived from the word's place).
    fn load_target(&mut self, (r, off): (RegionId, &Int), words: u32, rt: Type) -> AbsVal {
        let (kind, unknown_init) = {
            let i = self.regions.info(r);
            (i.kind.clone(), matches!(i.init, Init::Unknown))
        };
        let x = self.regions.load((r, off), words, &self.syms);
        let derive = kind == Kind::Unknown || unknown_init && kind != Kind::Abs;
        let Type::Ptr(s) = rt else { return x };
        if !derive || !(matches!(x, AbsVal::Top) || kind == Kind::Unknown) {
            return x;
        }
        let d = self.derived_region((r, off), s);
        let derived = AbsVal::Ptr(Ptr::to(d, Int::konst(0)));
        match x {
            AbsVal::Top => derived,
            o => o.join(&derived, &self.syms),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The object a pointer loaded from an unknown word points to.
    fn derived_region(&mut self, (r, off): (RegionId, &Int), s: Space) -> RegionId {
        let rname = &self.regions.info(r).name;
        let key = match off.as_const() {
            Some(k) => format!("u:*({}+{})", rname, k),
            None => format!("u:*({}+?)", rname),
        };
        let name = key[2..].to_string();
        self.regions.add(
            &key,
            Region {
                kind: Kind::Unknown,
                name,
                space: s,
                size: None,
                init: Init::Unknown,
            },
        )
    }
}

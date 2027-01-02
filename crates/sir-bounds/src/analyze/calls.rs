// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! Calls: direct and indirect targets, allocators, defined functions (in a context, with
//! their postconditions), assembly functions with contracts, and functions without either.

use std::collections::BTreeMap;
use std::ops::ControlFlow;

use sir::{Imm, Inst, Opcode, Space, Type, Value};

use super::{coerce, scale, AccessKind, Analyzer, At, CondGroup, MemKey, PostKey, Vals, Verdict};
use crate::config::{Alloc, AsmAccess, Bound, Scope};
use crate::dom::*;
use crate::link::c_name;
use crate::mem::{Init, Kind, Region};

/// The callees of a call with its arguments, or the call's value when it is settled
/// without calling.
type Callees = ControlFlow<AbsVal, (Vec<String>, Vec<AbsVal>)>;

// TRLC-LINKS: REQ-TC-120
fn extern_name(e: &sir::Extern) -> String {
    match e {
        sir::Extern::Func(n, _) | sir::Extern::Data(n, _) => n.clone(),
    }
}

impl Analyzer<'_> {
    // TRLC-LINKS: REQ-TC-120
    pub(super) fn eval_call(&mut self, at: At, inst: &Inst, vals: Vals) -> AbsVal {
        let (targets, args) = match self.callees(at, inst, vals) {
            ControlFlow::Break(v) => return v,
            ControlFlow::Continue(c) => c,
        };
        let mut ret = AbsVal::Bot;
        let single = targets.len() == 1 && inst.op == Opcode::Call;
        for name in targets {
            self.last_ctx = None;
            let r = self.call_named((at, inst), &name, args.clone());
            ret = ret.join(&r, &self.syms);
        }
        // the callee's postconditions, in the caller's words (applied at a test of the result)
        if let (true, Some(res), Some(ctx)) = (single, inst.result, self.last_ctx) {
            self.translate_posts((at.fi, inst), (res, ctx), vals);
        }
        match inst.ty {
            Some(t) => coerce(ret, t),
            None => ret,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The postcondition groups of the callee's context in the caller's memory-word keys.
    fn translate_posts(
        &self,
        (fi, inst): (usize, &Inst),
        (res, (cf, cc)): (Value, (usize, usize)),
        vals: Vals,
    ) {
        let posts = self.ctxs[cf][cc].posts.clone();
        let tr: Vec<CondGroup> = posts
            .into_iter()
            .map(|(ri, facts)| {
                let v = facts
                    .into_iter()
                    .filter_map(|(k, val)| Some((self.post_word((fi, inst), k, vals)?, val)))
                    .collect();
                (ri, v)
            })
            .collect();
        self.conds.borrow_mut().insert((fi, res.0), tr);
    }

    // TRLC-LINKS: REQ-TC-120
    /// The caller's key of a postcondition's word.
    fn post_word(&self, (fi, inst): (usize, &Inst), k: PostKey, vals: Vals) -> Option<Value> {
        match k {
            PostKey::Glob(r, o) => Some(self.intern(MemKey::Glob(r, o))),
            PostKey::Param(j, o) => inst
                .args
                .get(j)
                .and_then(|a| self.mem_key_at((fi, *a, o), vals)),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The functions a call may call, with the arguments: a pointer that moves with a loop is
    /// tied to its counter, as at an access (the callee's values are not the loop's, so this
    /// cannot stop their growth).
    fn callees(&mut self, at: At, inst: &Inst, vals: Vals) -> Callees {
        if inst.op == Opcode::Call {
            let Imm::Sym(s, _) = &inst.imm else {
                return ControlFlow::Break(AbsVal::Top);
            };
            let args = inst.args.iter();
            let args = args
                .map(|v| self.sharpened((at.fi, at.b), *v, vals))
                .collect();
            return ControlFlow::Continue((vec![s.clone()], args));
        }
        let fp = vals.get(inst.args[0]);
        let args = inst.args[1..].iter();
        let args: Vec<AbsVal> = args
            .map(|v| self.sharpened((at.fi, at.b), *v, vals))
            .collect();
        let mut t = match &fp {
            AbsVal::Ptr(p) if !p.any => self.pointer_targets(at, p),
            AbsVal::Bot => return ControlFlow::Break(AbsVal::Bot),
            _ => self.any_targets(at.fi, args.len()),
        };
        t.retain(|n| !n.is_empty());
        if !t.is_empty() && t.iter().all(|n| self.class_methods.contains(n)) {
            return ControlFlow::Break(self.class_boundary(at.fi, (&t, inst.ty)));
        }
        ControlFlow::Continue((t, args))
    }

    // TRLC-LINKS: REQ-TC-120
    /// The functions a function pointer points to; a data pointer is reported.
    fn pointer_targets(&mut self, at: At, p: &Ptr) -> Vec<String> {
        let mut t = Vec::new();
        for r in p.targets.keys() {
            let info = self.regions.info(*r);
            if info.kind == Kind::Func {
                t.push(self.func_named(*r));
                continue;
            }
            let why = format!("indirect call through a data pointer ({})", info.name);
            let v = Verdict::Oob(why, self.path(Some((at.fi, at.ci))));
            self.record_access(at, (AccessKind::Unmodelled, 0), (v, String::new()));
        }
        t
    }

    // TRLC-LINKS: REQ-TC-120
    /// The function (or external function) a function region stands for.
    fn func_named(&self, r: RegionId) -> String {
        let info = self.regions.info(r);
        let m = self.m;
        m.funcs
            .iter()
            .map(|f| f.name.clone())
            .chain(m.externs.iter().map(extern_name))
            .find(|n| c_name(n) == info.name && self.regions.get(&format!("g:{}", n)) == Some(r))
            .unwrap_or_default()
    }

    // TRLC-LINKS: REQ-TC-120
    /// Any function whose address is taken, with the same number of arguments.
    fn any_targets(&mut self, fi: usize, n: usize) -> Vec<String> {
        let m = self.m;
        let t = self
            .addr_taken
            .iter()
            .filter(|k| m.funcs[**k].sig.params.len() == n)
            .map(|k| m.funcs[*k].name.clone())
            .collect();
        self.notes.insert(format!(
            "{}: indirect call target unknown; every address-taken function with {} arguments assumed",
            c_name(&m.funcs[fi].name),
            n
        ));
        t
    }

    // TRLC-LINKS: REQ-TC-120
    /// The block-class contract boundary: the methods are analysed as entries.
    fn class_boundary(&mut self, fi: usize, (t, ty): (&[String], Option<Type>)) -> AbsVal {
        self.notes.insert(format!(
            "{}: indirect calls of block-class methods are the contract boundary (A-BLOCK)",
            c_name(&self.m.funcs[fi].name)
        ));
        for n in t {
            if let Some(&k) = self.fidx.get(n) {
                self.merge_writes(fi, k);
            }
        }
        self.top_or_bot(ty)
    }

    // TRLC-LINKS: REQ-TC-120
    fn call_named(&mut self, (at, inst): (At, &Inst), name: &str, args: Vec<AbsVal>) -> AbsVal {
        let cfg = self.cfg;
        if let Some(a) = cfg.alloc(name) {
            return self.allocate(at, a, &args);
        }
        if let Some(&callee) = self.fidx.get(name) {
            self.cur_site = Some((at.fi, at.b, at.ii, at.ci));
            let r = self.call(callee, args, (Some((at.fi, at.ci)), ""));
            self.merge_writes(at.fi, callee);
            return r;
        }
        if let Some(contract) = cfg.asm_contract(name) {
            for acc in contract {
                self.asm_access(at, (name, acc), &args);
            }
            return self.top_or_bot(inst.ty);
        }
        self.unmodelled_call(at, name, &args);
        self.top_or_bot(inst.ty)
    }

    // TRLC-LINKS: REQ-TC-120
    /// A call of an allocator: a fresh object of the size argument, or null.
    fn allocate(&mut self, at: At, alloc: &Alloc, args: &[AbsVal]) -> AbsVal {
        let size = match args.get(alloc.size) {
            Some(AbsVal::Int(i)) => i.clone(),
            _ => int_top(Type::U32),
        };
        let key = format!("a:{}:{}:{}:{}", at.fi, at.b, at.ii, at.ci);
        let region = Region {
            kind: Kind::Alloc,
            name: format!("{} in {}", alloc.name, self.path(Some((at.fi, at.ci)))),
            space: Space::Dm,
            size: Some(size.clone()),
            init: if alloc.zeroed {
                Init::Zero
            } else {
                Init::Unknown
            },
        };
        let r = self.regions.add(&key, region);
        // a merged context may call with a larger size: keep the smallest known size
        let info = self.regions.info_mut(r);
        if let Some(old) = &info.size {
            if *old != size {
                let j = old.join(&size, &self.syms);
                info.size = Some(j);
            }
        }
        if !alloc.zeroed {
            info.init = Init::Fill(AbsVal::Top);
        }
        let mut p = Ptr::to(r, Int::konst(0));
        p.null = true;
        let asked = &self.m.funcs[at.fi].blocks[at.b].insts[at.ii].args;
        let words = asked.get(alloc.size);
        p.room = words.and_then(|n| Some((*self.lsyms[at.fi].get(&n.0)?, 0)));
        let p = AbsVal::Ptr(p);
        if let Some(slot) = alloc.slot.and_then(|k| args.get(k)) {
            self.store_slot(at, slot, &p);
        }
        p
    }

    // TRLC-LINKS: REQ-TC-120
    /// The allocator's own store of its result in the word the caller gave.
    fn store_slot(&mut self, at: At, slot: &AbsVal, p: &AbsVal) {
        let facts = BTreeMap::new();
        self.check(at, (slot, 1, Space::Dm), (AccessKind::AsmCall, &facts));
        if let AbsVal::Ptr(q) = slot {
            for (r, off) in &q.targets {
                self.regions.store((*r, off), (1, p), &self.syms);
            }
        }
        self.note_write(at.fi, slot, 1);
    }

    // TRLC-LINKS: REQ-TC-120
    /// The largest word index of an object (1 when unknown).
    fn obj_hi(&self, r: RegionId) -> i128 {
        self.regions
            .info(r)
            .size
            .as_ref()
            .map(|z| z.hi)
            .unwrap_or(1)
    }

    // TRLC-LINKS: REQ-TC-121
    /// One access of an assembly function's contract.
    fn asm_access(&mut self, at: At, (name, acc): (&str, &AsmAccess), args: &[AbsVal]) {
        if acc.scope != Scope::Range {
            self.asm_object_writes(at.fi, acc, args);
            return;
        }
        let Some(AbsVal::Ptr(p)) = args.get(acc.arg).cloned() else {
            let why = format!("{}: argument {} is not a pointer", c_name(name), acc.arg);
            let v = Verdict::Oob(why, self.path(Some((at.fi, at.ci))));
            self.record_access(at, (AccessKind::AsmCall, 0), (v, String::new()));
            return;
        };
        let (lo, hi) = (
            self.bound_value(acc.lo, args),
            self.bound_value(acc.hi, args),
        );
        if hi.max_with_syms(&self.syms) < lo.lo {
            return; // empty range (n = 0)
        }
        // the accessed span [lo, hi] as offsets: lo at its minimum, hi at its bound
        let mut span = Int::range(lo.lo, hi.hi.max(lo.lo));
        span.ub = hi.ub;
        let q = AbsVal::Ptr(p.add(&span, &self.syms));
        let space = p
            .targets
            .keys()
            .next()
            .map(|r| self.regions.info(*r).space)
            .unwrap_or(Space::Dm);
        self.check(at, (&q, 1, space), (AccessKind::AsmCall, &BTreeMap::new()));
        if acc.write {
            self.check_write(at, &q, (AccessKind::AsmCall, 1));
            self.asm_write((&p, &span), acc.zero);
            self.note_write(at.fi, &q, 1);
        }
    }

    // TRLC-LINKS: REQ-TC-121
    /// A write of an assembly function's contract range: the words `span` after the pointer,
    /// for each place it may point to (their union would cover what lies between them).
    fn asm_write(&mut self, (p, span): (&Ptr, &Int), zero: bool) {
        let val = if zero {
            AbsVal::Int(Int::konst(0))
        } else {
            AbsVal::Top
        };
        for (r, off) in &p.targets {
            let places = match off.values() {
                Some(v) => v.iter().map(|x| Int::konst(*x)).collect(),
                None => vec![off.clone()],
            };
            for at in places {
                let words = add_int(&at, span, &self.syms);
                self.regions.store((*r, &words), (1, &val), &self.syms);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-121
    /// Whole objects: no extent to check (A-ASMC), the objects are written.
    fn asm_object_writes(&mut self, fi: usize, acc: &AsmAccess, args: &[AbsVal]) {
        let Some(AbsVal::Ptr(p)) = args.get(acc.arg).cloned() else {
            return;
        };
        let objs: Vec<RegionId> = if acc.scope == Scope::Object {
            p.targets.keys().copied().collect()
        } else {
            self.via_objects(&p)
        };
        for r in objs {
            let all = Int::range(0, self.obj_hi(r).max(1) - 1);
            self.regions.store((r, &all), (1, &AbsVal::Top), &self.syms);
            self.note_write(fi, &AbsVal::Ptr(Ptr::to(r, all)), 1);
        }
    }

    // TRLC-LINKS: REQ-TC-121
    /// The objects whose addresses the words `p` points to hold. Words of unknown origin
    /// in the table (addresses from an image) add nothing: what such a write hits is the
    /// contract's (A-ASMC).
    fn via_objects(&mut self, p: &Ptr) -> Vec<RegionId> {
        let mut objs = Vec::new();
        for (r, off) in &p.targets {
            let size = self.obj_hi(*r);
            let lo = off.lo.max(0);
            let span = Int::range(lo, (lo + size - 1).max(lo));
            if let AbsVal::Ptr(q) = self.regions.load((*r, &span), 1, &self.syms) {
                objs.extend(q.targets.keys().copied());
            }
        }
        objs
    }

    // TRLC-LINKS: REQ-TC-121
    /// A bound of a contract at a call: a constant, `aN + c` or `m * aN + c`.
    fn bound_value(&self, bd: Bound, args: &[AbsVal]) -> Int {
        let c_of = |c: i64| Int::konst(c as i128);
        match bd {
            Bound::Const(c) => c_of(c),
            Bound::Arg(k, c) => match args.get(k) {
                Some(AbsVal::Int(i)) => add_int(i, &c_of(c), &self.syms),
                _ => int_top(Type::I32),
            },
            Bound::ArgMul(k, m, c) => match args.get(k) {
                Some(AbsVal::Int(i)) => add_int(&scale(i, m as i128), &c_of(c), &self.syms),
                _ => int_top(Type::I32),
            },
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// A call of a function with no definition and no contract: reported; the objects its
    /// arguments point into may be written.
    fn unmodelled_call(&mut self, at: At, name: &str, args: &[AbsVal]) {
        let ptr_args = args.iter().any(|a| matches!(a, AbsVal::Ptr(_)));
        if ptr_args {
            self.note_arg_writes(at.fi, args);
        }
        let v = if ptr_args {
            Verdict::Oob(
                format!(
                    "call of {} (no definition, no contract) with pointer arguments",
                    c_name(name)
                ),
                self.path(Some((at.fi, at.ci))),
            )
        } else {
            Verdict::Needs(
                [format!(
                    "A-EXT: {} (no definition, no contract) accesses no memory of the program",
                    c_name(name)
                )]
                .into(),
            )
        };
        self.record_access(at, (AccessKind::Unmodelled, 0), (v, String::new()));
    }

    // TRLC-LINKS: REQ-TC-120
    fn note_arg_writes(&mut self, fi: usize, args: &[AbsVal]) {
        let ptrs = args.iter().filter_map(|a| match a {
            AbsVal::Ptr(p) => Some(p),
            _ => None,
        });
        for p in ptrs {
            for r in p.targets.keys().copied() {
                let all = Int::range(0, self.obj_hi(r).max(1) - 1);
                self.note_write(fi, &AbsVal::Ptr(Ptr::to(r, all)), 1);
            }
        }
    }
}

// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! Facts about memory words along a path (keys, postconditions applied at tests, the
//! facts a store or call kills), write sets, and pointer sharpening by linear relations.

use std::collections::{BTreeMap, HashMap};

use sir::{Inst, Opcode, Type, Value};

use super::{
    add_iv, add_ivs, asm_text, is_intlike, kill_debug, scale, Analyzer, Ivs, MemKey, St, Vals,
    MEMKEY,
};
use crate::dom::*;
use crate::link::c_name;
use crate::linrel::PLin;
use crate::mem::Kind;

// TRLC-LINKS: REQ-TC-120
/// Whether a postcondition group's return values meet the tested range.
fn meets(g: &Int, range: &Int) -> bool {
    match (g.values(), range.values()) {
        (Some(a), Some(b)) => a.iter().any(|x| b.contains(x)),
        (Some(a), None) => a.iter().any(|x| range.lo <= *x && *x <= range.hi),
        (None, Some(b)) => b.iter().any(|x| g.lo <= *x && *x <= g.hi),
        (None, None) => g.lo <= range.hi && range.lo <= g.hi,
    }
}

// TRLC-LINKS: REQ-TC-120
/// A fact narrowing the value already known for its word (if they meet).
fn narrowed(old: Option<&AbsVal>, acc: AbsVal) -> AbsVal {
    match (old, &acc) {
        (Some(AbsVal::Int(old)), AbsVal::Int(n)) => {
            let m = old.clamp(n.lo, n.hi);
            if m.is_bot() {
                acc
            } else {
                AbsVal::Int(m)
            }
        }
        _ => acc,
    }
}

// TRLC-LINKS: REQ-TC-120
/// Drops every memory fact (a call or assembly that may write anything).
fn kill_all(st: &mut St, dbg: &Option<String>) {
    if let (Some(what), true) = (dbg, st.keys().any(|k| k.0 >= MEMKEY)) {
        eprintln!("kill: all facts at {}", what);
    }
    st.retain(|k, _| k.0 < MEMKEY)
}

// TRLC-LINKS: REQ-TC-120
/// The offset range of a target met with the one the linear relation gives.
fn meet_off(o: &Int, po: Option<&Int>, any: bool) -> Option<Int> {
    let Some(po) = po else {
        return any.then(|| o.clone());
    };
    let mut m = o.clamp(po.lo, po.hi);
    if m.is_bot() {
        return None;
    }
    if m.ub.is_none() {
        m.ub = po.ub;
    }
    Some(m)
}

// TRLC-LINKS: REQ-TC-120
/// The arrays of `p`, their offsets met with those another description of the pointer gives.
pub(super) fn meet_arrays(p: &Ptr, alt: &Ptr) -> BTreeMap<Array, Int> {
    // (where the one cannot tell the array from others of its size, the other may)
    let sized = |n: &Array| {
        let of_size = alt.arrays.iter().filter(|(a, _)| a.words == n.words);
        let mut of_size = of_size.map(|(_, o)| o);
        of_size
            .next()
            .filter(|_| n.at.is_none() && of_size.next().is_none())
    };
    let met = |(n, o): (&Array, &Int)| {
        let a = alt.arrays.get(n).or_else(|| sized(n));
        let m = a.and_then(|a| meet_off(a, Some(o), false));
        (*n, m.unwrap_or_else(|| o.clone()))
    };
    p.arrays.iter().map(met).collect()
}

// TRLC-LINKS: REQ-TC-120
/// The meet of a pointer with the one its linear relation gives: regions in both, offset
/// ranges intersected (both are sound). `None` when nothing is left.
fn meet_ptr(p: &Ptr, alt: &Ptr) -> Option<Ptr> {
    let mut r = Ptr {
        targets: BTreeMap::new(),
        null: p.null && alt.null,
        any: false,
        arrays: meet_arrays(p, alt),
        room: p.room.or(alt.room),
    };
    for (reg, o) in &alt.targets {
        if let Some(m) = meet_off(o, p.targets.get(reg), p.any) {
            r.targets.insert(*reg, m);
        }
    }
    (!r.is_bot()).then_some(r)
}

// TRLC-LINKS: REQ-TC-120
/// The single target of a pointer that is neither null nor of unknown origin.
fn single_target(pv: &Ptr) -> Option<(RegionId, &Int)> {
    if pv.targets.len() != 1 || pv.null {
        return None;
    }
    pv.targets.iter().next().map(|(r, o)| (*r, o))
}

impl Analyzer<'_> {
    // TRLC-LINKS: REQ-TC-120
    /// The memory word a pointer names exactly, as a refinement key: a global's word by
    /// region and offset (one object), any other object's word by the pointer's base value
    /// and offset (a region may stand for many objects; one SSA base is one object).
    pub(super) fn mem_key(&self, fi: usize, p: Value, vals: Vals) -> Option<Value> {
        self.mem_key_at((fi, p, 0), vals)
    }

    // TRLC-LINKS: REQ-TC-120
    /// The key of the word `extra` words after the one `p` names exactly.
    pub(super) fn mem_key_at(
        &self,
        (fi, p, extra): (usize, Value, i128),
        vals: Vals,
    ) -> Option<Value> {
        let AbsVal::Ptr(pv) = vals.get(p) else {
            return None;
        };
        if !self.keyable(&pv) {
            return None;
        }
        let key = match self.glob_key(&pv, extra) {
            Some(k) => k,
            None => self.rel_key((fi, p, extra), &pv)?,
        };
        Some(self.intern(key))
    }

    // TRLC-LINKS: REQ-TC-120
    /// Whether a pointer can name a word: known targets, none absolute or a function.
    fn keyable(&self, pv: &Ptr) -> bool {
        let odd = |r: &RegionId| matches!(self.regions.info(*r).kind, Kind::Abs | Kind::Func);
        !pv.any && !pv.targets.is_empty() && !pv.targets.keys().any(odd)
    }

    // TRLC-LINKS: REQ-TC-120
    fn is_global(&self, r: RegionId) -> bool {
        matches!(self.regions.info(r).kind, Kind::Global { .. })
    }

    // TRLC-LINKS: REQ-TC-120
    /// A word of one global at a constant offset.
    fn glob_key(&self, pv: &Ptr, extra: i128) -> Option<MemKey> {
        let (r, off) = single_target(pv)?;
        let o = off.as_const().filter(|_| self.is_global(r))?;
        Some(MemKey::Glob(r, o + extra))
    }

    // TRLC-LINKS: REQ-TC-120
    /// A word by the pointer's linear relation: base value and offset, `object + off + k *
    /// var`, or the word the value itself names.
    fn rel_key(&self, (fi, p, extra): (usize, Value, i128), pv: &Ptr) -> Option<MemKey> {
        let l = self.unmarked(fi, self.rels[fi].plin[p.0 as usize]);
        if let Some(k) = self.base_key(&l, extra, pv) {
            return Some(k);
        }
        if l.var.is_some() && l.inv.is_none() {
            // object + off + k * var (an address recomputed from the same counter)
            return Some(self.lin_key(fi, &l, extra));
        }
        // any other pointer: the word the value itself names
        (extra == 0).then_some(MemKey::Val(p))
    }

    // TRLC-LINKS: REQ-TC-120
    /// The relation `l` from the object itself, when it is from the marked start of an array in
    /// it: each use of the array has a mark of its own, and all name the same words.
    fn unmarked(&self, fi: usize, mut l: PLin) -> PLin {
        let marked = |d: &&Inst| matches!((d.op, &d.imm), (Opcode::Bitcast, sir::Imm::Int(_)));
        while let Some(mark) = self.def_of(fi, l.base).filter(marked) {
            let from = mark.args[0];
            let start = self.rels[fi].plin[from.0 as usize];
            if start.var.is_some() || start.inv.is_some() {
                break;
            }
            (l.base, l.off) = (start.base, start.off + l.off);
        }
        l
    }

    // TRLC-LINKS: REQ-TC-120
    /// The word at a constant offset from the pointer's base value (one object, not a
    /// global).
    fn base_key(&self, l: &PLin, extra: i128, pv: &Ptr) -> Option<MemKey> {
        let (r, _) = pv.targets.iter().next()?;
        let single = pv.targets.len() == 1 && !pv.null;
        let plain = l.var.is_none() && l.inv.is_none();
        (single && plain && !self.is_global(*r)).then_some(MemKey::Base(l.base, l.off + extra))
    }

    // TRLC-LINKS: REQ-TC-120
    fn lin_key(&self, fi: usize, l: &PLin, extra: i128) -> MemKey {
        let (var, k) = l.var.unwrap();
        let global = self.def_of(fi, l.base).and_then(|d| match (&d.op, &d.imm) {
            (Opcode::Addr, sir::Imm::Sym(sym, o)) => self
                .regions
                .get(&format!("g:{}", sym))
                .map(|r| (r, *o as i128)),
            _ => None,
        });
        match global {
            Some((r, o)) => MemKey::Lin(Some(r), Value(u32::MAX), o + l.off + extra, var, k),
            None => MemKey::Lin(None, l.base, l.off + extra, var, k),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Applies the postconditions of the call that computed `v` (or that `v` converts) to
    /// the edge where `v` lies in `range`: the facts common to every return group whose
    /// values meet `range`. Only when the test follows the call in its block with no store
    /// or call between (nothing can have changed the words).
    pub(super) fn apply_conds(
        &self,
        (fi, cmp_block): (usize, usize),
        (v, range): (Value, &Int),
        st: &mut St,
    ) {
        let r = self.converted_from(fi, v);
        let conds = self.conds.borrow();
        let Some(groups) = conds.get(&(fi, r.0)) else {
            return;
        };
        if !self.clean_after(fi, r, cmp_block) {
            return;
        }
        let sel: Vec<&Vec<(Value, AbsVal)>> = groups
            .iter()
            .filter(|g| meets(&g.0, range))
            .map(|g| &g.1)
            .collect();
        let Some(first) = sel.first() else { return };
        for (k, val) in first.iter() {
            let Some(acc) = self.common_fact(k, val, &sel[1..]) else {
                continue;
            };
            let new = narrowed(st.get(k), acc);
            st.insert(*k, new);
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The value `v` converts (`conv`/`bitcast`), or `v` itself.
    fn converted_from(&self, fi: usize, v: Value) -> Value {
        match self.def_of(fi, v) {
            Some(d) if matches!(d.op, Opcode::Conv | Opcode::Bitcast) => d.args[0],
            _ => v,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Whether `r` is defined in `block` with no store, call or assembly after it there.
    fn clean_after(&self, fi: usize, r: Value, block: usize) -> bool {
        let Some((cb, ci)) = self.defs[fi][r.0 as usize] else {
            return false;
        };
        if cb != block {
            return false;
        }
        self.m.funcs[fi].blocks[cb].insts[ci + 1..].iter().all(|i| {
            !matches!(i.op, Opcode::Store | Opcode::Call | Opcode::CallInd) && asm_text(i).is_none()
        })
    }

    // TRLC-LINKS: REQ-TC-120
    /// The fact for word `k` joined over the other groups (none if one lacks it).
    fn common_fact(
        &self,
        k: &Value,
        val: &AbsVal,
        rest: &[&Vec<(Value, AbsVal)>],
    ) -> Option<AbsVal> {
        let mut acc = val.clone();
        for g in rest {
            let (_, w) = g.iter().find(|(k2, _)| k2 == k)?;
            acc = acc.join(w, &self.syms);
        }
        Some(acc)
    }

    // TRLC-LINKS: REQ-TC-120
    /// Adds a write of `p` (words from each offset) to the write set of `fi`.
    pub(super) fn note_write(&mut self, fi: usize, p: &AbsVal, words: i128) {
        if matches!(p, AbsVal::Bot) {
            return;
        }
        let Some(w) = &mut self.writes[fi] else {
            return;
        };
        // a store through a pointer of unknown origin is reported itself and, like the heap
        // (which it does not change either), the write set assumes it fixed: only the known
        // targets count
        let AbsVal::Ptr(p) = p else { return };
        let mut grew = false;
        for (r, o) in p.targets.iter().filter(|(_, o)| !o.is_bot()) {
            grew |= add_iv(w.entry(*r).or_default(), o.lo, o.hi + words - 1);
        }
        self.ret_changed |= grew;
    }

    // TRLC-LINKS: REQ-TC-120
    /// Merges the write set of `callee` into `fi`'s.
    pub(super) fn merge_writes(&mut self, fi: usize, callee: usize) {
        if fi == callee {
            return;
        }
        let Some(cw) = self.writes[callee].clone() else {
            if self.writes[fi].is_some() {
                self.writes[fi] = None;
                self.ret_changed = true;
            }
            return;
        };
        let Some(w) = &mut self.writes[fi] else {
            return;
        };
        let mut grew = false;
        for (r, ivs) in cw {
            grew |= add_ivs(w.entry(r).or_default(), &ivs);
        }
        self.ret_changed |= grew;
    }

    // TRLC-LINKS: REQ-TC-120
    /// The write set of a call instruction: the union over its possible callees (`None`: any).
    fn call_writes(&self, inst: &Inst, vals: Vals) -> Option<HashMap<RegionId, Ivs>> {
        let names = self.callee_names(inst, vals)?;
        let args: Vec<AbsVal> = inst.args.iter().map(|a| vals.get(*a)).collect();
        let mut out: HashMap<RegionId, Ivs> = HashMap::new();
        for n in names {
            self.callee_writes(&n, &args, &mut out)?;
        }
        Some(out)
    }

    // TRLC-LINKS: REQ-TC-120
    /// The functions a call may call (`None`: unknown).
    fn callee_names(&self, inst: &Inst, vals: Vals) -> Option<Vec<String>> {
        if inst.op == Opcode::Call {
            let sir::Imm::Sym(s, _) = &inst.imm else {
                return None;
            };
            return Some(vec![s.clone()]);
        }
        let AbsVal::Ptr(p) = vals.get(inst.args[0]) else {
            return None;
        };
        if p.any {
            if kill_debug() {
                eprintln!("kill-why: indirect call through an unknown pointer");
            }
            return None;
        }
        p.targets.keys().map(|r| self.func_of_region(*r)).collect()
    }

    // TRLC-LINKS: REQ-TC-120
    /// The function a region stands for.
    fn func_of_region(&self, r: RegionId) -> Option<String> {
        if self.regions.info(r).kind != Kind::Func {
            return None;
        }
        let f = self
            .m
            .funcs
            .iter()
            .find(|f| self.regions.get(&format!("g:{}", f.name)) == Some(r))?;
        Some(f.name.clone())
    }

    // TRLC-LINKS: REQ-TC-120
    /// Adds what callee `n` may write to `out` (`None`: anything).
    fn callee_writes(
        &self,
        n: &str,
        args: &[AbsVal],
        out: &mut HashMap<RegionId, Ivs>,
    ) -> Option<()> {
        if self.cfg.alloc(n).is_some() {
            return Some(()); // writes only the fresh object
        }
        if let Some(&k) = self.fidx.get(n) {
            return self.func_writes((k, n), out);
        }
        self.asm_writes(self.cfg.asm_contract(n)?, args, out)
    }

    // TRLC-LINKS: REQ-TC-120
    /// Adds the write set of defined function `k` (named `n`) to `out`.
    fn func_writes(&self, (k, n): (usize, &str), out: &mut HashMap<RegionId, Ivs>) -> Option<()> {
        if self.writes[k].is_none() && kill_debug() {
            eprintln!("kill-why: callee {} writes anything", c_name(n));
        }
        for (r, ivs) in self.writes[k].as_ref()? {
            add_ivs(out.entry(*r).or_default(), ivs);
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-121
    /// Adds the objects an assembly function's contract writes to `out`.
    fn asm_writes(
        &self,
        c: &[crate::config::AsmAccess],
        args: &[AbsVal],
        out: &mut HashMap<RegionId, Ivs>,
    ) -> Option<()> {
        for acc in c.iter().filter(|a| a.write) {
            let AbsVal::Ptr(p) = args.get(acc.arg)? else {
                return None;
            };
            if p.any {
                return None;
            }
            for r in p.targets.keys() {
                out.insert(*r, vec![(i128::MIN / 4, i128::MAX / 4)]);
            }
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-120
    /// The stride of an access through `p` = `base + off + k*i` into one object at a
    /// constant base offset: (|k|, residue of the offsets mod |k|).
    pub(super) fn stride_of(&self, fi: usize, p: Value, vals: Vals) -> Option<(i128, i128)> {
        let l = self.rels[fi].plin[p.0 as usize];
        let (_, k) = l.var?;
        if l.inv.is_some() || k.abs() < 2 {
            return None;
        }
        let AbsVal::Ptr(b) = vals.get(l.base) else {
            return None;
        };
        if b.any || b.targets.len() != 1 {
            return None;
        }
        let c = b.targets.values().next()?.as_const()?;
        Some((k.abs(), (c + l.off).rem_euclid(k.abs())))
    }

    // TRLC-LINKS: REQ-TC-120
    /// The regions and offsets of the word a fact key names, at this point.
    fn key_cells(&self, mk: MemKey, vals: Vals) -> Option<Vec<(RegionId, Int)>> {
        let ptr_cells = |v: Value, o: &Int| -> Option<Vec<(RegionId, Int)>> {
            match vals.get(v) {
                AbsVal::Ptr(bp) if !bp.any => Some(
                    bp.targets
                        .iter()
                        .map(|(r, x)| (*r, add_int(x, o, &self.syms)))
                        .collect(),
                ),
                _ => None,
            }
        };
        match mk {
            MemKey::Glob(r, o) => Some(vec![(r, Int::konst(o))]),
            MemKey::Base(bv, o) => ptr_cells(bv, &Int::konst(o)),
            MemKey::Val(pv) => ptr_cells(pv, &Int::konst(0)),
            MemKey::Lin(reg, bv, o, var, kk) => {
                let AbsVal::Int(vi) = vals.get(var) else {
                    return None;
                };
                let off = add_int(&scale(&vi, kk), &Int::konst(o), &self.syms);
                match reg {
                    Some(r) => Some(vec![(r, off)]),
                    None => ptr_cells(bv, &off),
                }
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Drops the memory facts keyed by a base value being redefined.
    pub(super) fn drop_base(&self, st: &mut St, vals: &[Value]) {
        if !st.keys().any(|k| k.0 >= MEMKEY) {
            return;
        }
        let tbl = self.memkeys.borrow();
        let based = |mk: MemKey| match mk {
            MemKey::Base(b, _) | MemKey::Val(b) => vals.contains(&b),
            MemKey::Lin(_, b, _, v, _) => vals.contains(&b) || vals.contains(&v),
            MemKey::Glob(..) => false,
        };
        st.retain(|k, _| k.0 < MEMKEY || !based(tbl.1[(k.0 & !MEMKEY) as usize]));
    }

    // TRLC-LINKS: REQ-TC-120
    /// Memory facts after an instruction: a store kills the facts of every word it may
    /// write and sets the fact of the word it writes exactly; calls and assembly kill all.
    pub(super) fn mem_effects(&self, fi: usize, inst: &Inst, (env, st): (&[AbsVal], &mut St)) {
        let dbg = self.kill_text(fi, inst, Vals { env, st });
        match inst.op {
            Opcode::Call | Opcode::CallInd => self.call_effects(inst, (env, st), &dbg),
            Opcode::Intrin if asm_text(inst).is_some() => kill_all(st, &dbg),
            Opcode::Store => self.store_effects((fi, inst), (env, st), &dbg),
            _ => {}
        }
    }

    /// What an instruction is, when `SIR_BOUNDS_KILL` names this function.
    fn kill_text(&self, fi: usize, inst: &Inst, vals: Vals) -> Option<String> {
        let on = std::env::var("SIR_BOUNDS_KILL")
            .ok()
            .is_some_and(|f| f == c_name(&self.m.funcs[fi].name));
        if !on {
            return None;
        }
        Some(match inst.op {
            Opcode::CallInd => format!("calli through {}", self.show(&vals.get(inst.args[0]))),
            _ => format!("{:?} {:?}", inst.op, inst.imm),
        })
    }

    // TRLC-LINKS: REQ-TC-120
    /// Drops the facts of the words `hit` says may be written (and of those whose word is
    /// unknown here).
    fn kill_facts(
        &self,
        (env, st): (&[AbsVal], &mut St),
        hit: impl Fn(MemKey, &[(RegionId, Int)]) -> bool,
    ) {
        let keys: Vec<Value> = st.keys().copied().filter(|k| k.0 >= MEMKEY).collect();
        let tbl = self.memkeys.borrow();
        for k in keys {
            let mk = tbl.1[(k.0 & !MEMKEY) as usize];
            let gone = match self.key_cells(mk, Vals { env, st }) {
                None => true,
                Some(cells) => hit(mk, &cells),
            };
            if gone {
                st.remove(&k);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn call_effects(&self, inst: &Inst, (env, st): (&[AbsVal], &mut St), dbg: &Option<String>) {
        let Some(w) = self.call_writes(inst, Vals { env, st }) else {
            kill_all(st, dbg);
            return;
        };
        self.kill_facts((env, st), |_, cells| {
            cells.iter().any(|(r, c)| {
                w.get(r)
                    .is_some_and(|ivs| ivs.iter().any(|(lo, hi)| *lo <= c.hi && c.lo <= *hi))
            })
        });
    }

    // TRLC-LINKS: REQ-TC-120
    fn store_effects(
        &self,
        (fi, inst): (usize, &Inst),
        (env, st): (&[AbsVal], &mut St),
        dbg: &Option<String>,
    ) {
        let words = self.m.funcs[fi].ty(inst.args[1]).words() as i128;
        let p = self.sharpened(fi, inst.args[0], Vals { env, st });
        let AbsVal::Ptr(pv) = &p else {
            kill_all(st, dbg);
            return;
        };
        if pv.any {
            kill_all(st, dbg);
            return;
        }
        self.kill_facts((env, &mut *st), |mk, cells| {
            // the regions and offsets of the fact's word
            let hit = cells.iter().any(|(r, c)| {
                pv.targets
                    .get(r)
                    .is_some_and(|so| so.lo <= c.hi && c.lo < so.hi + words)
            });
            if hit && dbg.is_some() {
                eprintln!("kill: {:?} by store {}", mk, self.show(&p));
            }
            hit
        });
        self.store_fact((fi, inst), (env, st));
    }

    // TRLC-LINKS: REQ-TC-120
    /// The word written exactly now holds the stored value.
    fn store_fact(&self, (fi, inst): (usize, &Inst), (env, st): (&[AbsVal], &mut St)) {
        let vt = self.m.funcs[fi].ty(inst.args[1]);
        let scalar = is_intlike(vt) || matches!(vt, Type::Ptr(_));
        if inst.flags.vol || vt.words() != 1 || !scalar {
            return;
        }
        let vals = Vals { env, st };
        let Some(k) = self.mem_key(fi, inst.args[0], vals) else {
            return;
        };
        match vals.get(inst.args[1]) {
            AbsVal::Int(x) => {
                st.insert(k, AbsVal::Int(self.named(fi, inst.args[1], &x)));
            }
            AbsVal::Ptr(q) if !q.any => {
                st.insert(k, self.strip(&AbsVal::Ptr(q)));
            }
            _ => {
                st.remove(&k);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The pointer of an access, met with its linear relation (only at accesses: in transfer
    /// functions the meet with a loop value still growing would stop its growth).
    pub(super) fn sharpened(&self, fi: usize, v: Value, vals: Vals) -> AbsVal {
        let x = vals.get(v);
        let AbsVal::Ptr(p) = &x else { return x };
        let Some(alt) = self.lin_ptr(fi, v, vals) else {
            return x;
        };
        match meet_ptr(p, &alt) {
            Some(r) => AbsVal::Ptr(r),
            None => x,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The pointer `v`'s linear relation `B + O + k * I` gives at this point.
    pub(super) fn lin_ptr(&self, fi: usize, v: Value, vals: Vals) -> Option<Ptr> {
        let l = self.rels[fi].plin.get(v.0 as usize)?;
        // (a sum `P + x` with two steps, a counter's and `x`, is its own base)
        let Some((iv, k)) = l.var else {
            let base = self.def_of(fi, l.base)?;
            if base.op == Opcode::Bitcast {
                // (a constant place in a marked array: the mark stands on a stepped row)
                let row = self.stepped(fi, l.base, vals)?;
                return self.moved(&row, &Int::konst(0), l.off);
            }
            let sum = Some(base).filter(|d| d.op == Opcode::PtrAdd)?;
            let AbsVal::Int(x) = vals.get(sum.args[1]) else {
                return None;
            };
            let row = self.stepped(fi, sum.args[0], vals)?;
            return self.moved(&row, &x, l.off);
        };
        let (AbsVal::Ptr(b), AbsVal::Int(i)) = (vals.get(l.base), vals.get(iv)) else {
            return None;
        };
        let b = self.stepped(fi, l.base, vals).unwrap_or(b);
        if i.is_bot() {
            return None;
        }
        let ki = self.lin_offset(fi, (l, &i, k), vals)?;
        self.moved(&b, &ki, l.off)
    }

    // TRLC-LINKS: REQ-TC-120
    /// The pointer `b + x + off`.
    fn moved(&self, b: &Ptr, x: &Int, off: i128) -> Option<Ptr> {
        let known = !b.any && !b.targets.is_empty() && !x.is_bot();
        known.then(|| b.add(&add_int(x, &Int::konst(off), &self.syms), &self.syms))
    }

    // TRLC-LINKS: REQ-TC-120
    /// The base `b` of a relation by its own relation: the address of a row, stepped by the loop
    /// (strength reduction) and marked as the start of an array, to which another value is the
    /// index.
    fn stepped(&self, fi: usize, b: Value, vals: Vals) -> Option<Ptr> {
        let AbsVal::Ptr(own) = vals.get(b) else {
            return None;
        };
        let cast = self.def_of(fi, b).filter(|d| d.op == Opcode::Bitcast);
        let alt = match cast {
            Some(d) => self
                .stepped(fi, d.args[0], vals)
                .map(|p| self.at_mark(p, d)),
            None if self.rels[fi].plin.get(b.0 as usize)?.base == b => None,
            None => self.lin_ptr(fi, b, vals),
        };
        Some(alt.and_then(|a| meet_ptr(&own, &a)).unwrap_or(own))
    }

    // TRLC-LINKS: REQ-TC-120
    /// The offset `k * I` (plus the invariant term) of a linear relation (exact modulo 2^32;
    /// the value range of I is the current one).
    fn lin_offset(&self, fi: usize, (l, i, k): (&PLin, &Int, i128), vals: Vals) -> Option<Int> {
        let mut ki = scale(i, k);
        if k == 1 {
            ki.ub = i.ub;
            ki.lb = i.lb;
        }
        let Some((w, kw)) = l.inv else {
            return Some(ki);
        };
        let AbsVal::Int(wi) = vals.get(w) else {
            return None;
        };
        // V - I with I <= V + d: at least -d (relational), else intervals
        let rel = match (kw, k, i.ub, self.lsyms[fi].get(&w.0)) {
            (1, -1, Some((s, d)), Some(ls)) if s == *ls => Some(Int::range(-d, wi.hi - i.lo)),
            _ => None,
        };
        Some(rel.unwrap_or_else(|| add_int(&scale(&wi, kw), &ki, &self.syms)))
    }

    // TRLC-LINKS: REQ-TC-120
    /// Widening thresholds for these values: `base` plus, for pointers, the last word of
    /// each target object (a pointer widened to its object's end stays in bounds for a
    /// one-word access there).
    pub(super) fn size_th(&self, base: &[i128], vals: &[AbsVal]) -> Vec<i128> {
        let ptrs = || {
            vals.iter().filter_map(|v| match v {
                AbsVal::Ptr(p) => Some(p),
                _ => None,
            })
        };
        let extra: Vec<i128> = ptrs()
            .flat_map(|p| p.targets.keys())
            .filter_map(|r| self.regions.info(*r).size.as_ref())
            .flat_map(|z| [z.lo - 1, z.lo])
            .chain(ptrs().flat_map(|p| p.arrays.keys().flat_map(Array::ends)))
            .collect();
        if extra.is_empty() {
            return base.to_vec();
        }
        let mut t: Vec<i128> = base.iter().copied().chain(extra).collect();
        t.sort_unstable();
        t.dedup();
        t
    }

    // TRLC-LINKS: REQ-TC-120
    /// The value without facts about local symbols (for calls, returns, the heap).
    pub(super) fn strip(&self, v: &AbsVal) -> AbsVal {
        let si = |i: &Int| -> Int {
            let mut r = i.clone();
            if r.ub.is_some_and(|(s, _)| self.local.contains(&s)) {
                r.ub = None;
            }
            if r.lb.is_some_and(|(s, _)| self.local.contains(&s)) {
                r.lb = None;
            }
            r
        };
        let sp = |p: &Ptr| -> Ptr {
            let mut q = p.clone();
            for o in q.offsets_mut() {
                *o = si(o);
            }
            q.room = q.room.filter(|(s, _)| !self.local.contains(s));
            q
        };
        match v {
            AbsVal::Int(i) => AbsVal::Int(si(i)),
            AbsVal::Ptr(p) => AbsVal::Ptr(sp(p)),
            AbsVal::Circ(c) => AbsVal::Circ(Box::new(Circ {
                base: sp(&c.base),
                len: si(&c.len),
                inside: c.inside,
                cur: sp(&c.cur),
            })),
            o => o.clone(),
        }
    }
}

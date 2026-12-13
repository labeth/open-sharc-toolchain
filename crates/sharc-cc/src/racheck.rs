// ENGMODEL-OWNER-UNIT: FU-TC-CC-REGALLOC
//! Independent check of a whole register allocation: the spill, split and
//! rematerialisation rewriting as well as the final register assignment
//! (docs/translation-validation.md, "The register allocation checker").
//!
//! The checker compares the code the allocator was given (`original`) with the code it
//! produced (`fin`, still with virtual registers) and the assignment of those to physical
//! registers. It does not use the allocator's liveness, intervals or spill decisions. In the
//! manner of Rideau and Leroy ("Validating register allocation and spilling", CC 2010), it is
//! a forward must-analysis over both programs at once. Each location (a physical register,
//! the PEy complement of a data or accumulator register, a word of a spill slot) has a set of
//! facts about what it holds:
//!
//! - `X(v)`: the current value of the original program's virtual register `v`, `Y(v)`: its PEy
//!   half (SIMD regions, PGR 3-40), `P(p)`: the current value of physical register `p` in the
//!   original program;
//! - `Imm(i)`: the constant `i`; `Part(v, k)`: word `k` of `v` (accumulators: MR0-MR2,
//!   40-bit values: PX2 and PX1), and the partly written accumulators of a reload.
//!
//! The allocator supplies an alignment, untrusted: for each final instruction, the original
//! instruction it is, or none if it was inserted. The checker accepts only if
//!
//! - the kept instructions are the original ones in their order, equal up to the renaming of
//!   virtual registers;
//! - every original instruction left out is a constant load or a copy between virtual
//!   registers (rematerialised constants, coalesced copies), whose effect on the original
//!   values the analysis applies;
//! - every inserted instruction is spill code: a load or store of a spill slot (a slot the
//!   original code never names, so nothing else reads or writes it), an immediate load, a
//!   register move, or an accumulator or PX transfer. None of these changes the flags or other
//!   memory, writes a B or L register, or reads a circular-buffer index (`MI::CircSet`: its
//!   B and L belong to the physical index register, so the value never moves). In a SIMD
//!   region (where the trial allocations of the SIMD decision may put them; the decision
//!   then rejects the region, `simd::regions_clean`) a data register write also writes the
//!   PEy complement, and a slot access is refused: it would move the next word too, which the
//!   later frame layout decides (a neighbouring slot, a saved register, the return address);
//! - a kept write of a B register redefines its I register too (PGR 6-23,
//!   `MI::defs_uses`), so a value held there does not survive it;
//! - every read of an original register by a kept instruction finds its value in the
//!   location the final instruction reads, and the PEy half too where it is observed (a
//!   `FromS` read-back, a store in SIMD mode).
//!
//! Inserted and left-out instructions change no control flow, so both programs have the same
//! control-flow graph as their merge; the analysis runs over that graph (all paths, DO loops
//! included) and intersects facts where paths meet. A call keeps the callee-saved registers
//! (32 bits: a 40-bit value does not survive in one, docs/abi.md) and the spill slots, and
//! gives both programs the same new values in the registers it may write. The result holds
//! as far as `MI::defs_uses` lists every register an instruction reads and writes.

use crate::mir::{Addr, Comp, Imm, MFunc, Reg, Sys, MI};
use crate::regalloc::{cfg, clobbered_by, Cfg};
use crate::spillhome::{Home, Oracle, Touch};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Fact {
    X(u32),
    Y(u32),
    P(Reg),
    Imm(Imm),
    Part(u32, u8),
    /// An accumulator just cleared (`MRF = 0`), before its words are written back.
    Cleared,
    /// An accumulator whose words in the mask hold those of `v`.
    Acc(u32, u8),
    /// At a home location: the original program's current content of that memory word.
    Mem,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Loc {
    R(Reg),
    /// The PEy complement of a data or accumulator register.
    S(Reg),
    Slot(u32, i32),
    /// A memory word the spill code uses as a spill location ([`MFunc::spill_homes`]).
    Home(u32),
}

#[derive(Clone, PartialEq, Eq, Default)]
struct State {
    facts: BTreeMap<Loc, BTreeSet<Fact>>,
    /// Original registers whose current value is a known constant (a constant load, kept or
    /// left out): any location holding that constant holds them.
    consts: BTreeMap<u32, Imm>,
    /// Original registers whose PEy half is a known constant (a constant load in SIMD mode,
    /// which writes both halves): any PEy location holding that constant holds it.
    yconsts: BTreeMap<u32, Imm>,
}

// TRLC-LINKS: REQ-TC-219
fn has_pey(r: Reg) -> bool {
    matches!(r, Reg::R(_) | Reg::Mr(_))
}

impl State {
    // TRLC-LINKS: REQ-TC-219, REQ-TC-516
    fn get(&self, l: Loc) -> BTreeSet<Fact> {
        match self.facts.get(&l) {
            Some(s) => s.clone(),
            // A physical register not written yet holds its value at entry.
            None => match l {
                Loc::R(p) => BTreeSet::from([Fact::P(p)]),
                // A home word not written yet holds the original program's word.
                Loc::Home(_) => BTreeSet::from([Fact::Mem]),
                _ => BTreeSet::new(),
            },
        }
    }
    // TRLC-LINKS: REQ-TC-219, REQ-TC-516
    fn has(&self, l: Loc, f: &Fact) -> bool {
        match self.facts.get(&l) {
            Some(s) => s.contains(f),
            None => match (l, f) {
                (Loc::R(p), Fact::P(q)) => p == *q,
                (Loc::Home(_), Fact::Mem) => true,
                _ => false,
            },
        }
    }
    /// Location `l` holds the current value of original register `v`.
    // TRLC-LINKS: REQ-TC-219
    fn holds(&self, l: Loc, v: u32) -> bool {
        self.has(l, &Fact::X(v))
            || self
                .consts
                .get(&v)
                .is_some_and(|i| self.has(l, &Fact::Imm(i.clone())))
    }
    /// PEy location `l` holds the current PEy half of original register `v`.
    // TRLC-LINKS: REQ-TC-219
    fn holds_y(&self, l: Loc, v: u32) -> bool {
        self.has(l, &Fact::Y(v))
            || self
                .yconsts
                .get(&v)
                .is_some_and(|i| self.has(l, &Fact::Imm(i.clone())))
    }
    /// The PEy half of original register `v` has changed: no location holds the old one.
    // TRLC-LINKS: REQ-TC-219
    fn kill_y(&mut self, v: u32) {
        self.kill(&Fact::Y(v));
        self.yconsts.remove(&v);
    }
    // TRLC-LINKS: REQ-TC-219
    fn set(&mut self, l: Loc, s: BTreeSet<Fact>) {
        self.facts.insert(l, s);
    }
    /// The original value a fact names has changed: no location holds the old one.
    // TRLC-LINKS: REQ-TC-219
    fn kill(&mut self, f: &Fact) {
        // Untouched physical registers hold `P(p)` implicitly.
        if let Fact::P(p) = f {
            self.facts
                .entry(Loc::R(*p))
                .or_insert_with(|| BTreeSet::from([Fact::P(*p)]));
        }
        for s in self.facts.values_mut() {
            s.remove(f);
        }
    }
    /// Original register `v` gets a new value: no location holds the old one, nor any word
    /// of it.
    // TRLC-LINKS: REQ-TC-219
    fn redefine(&mut self, v: u32) {
        for s in self.facts.values_mut() {
            s.retain(|f| !matches!(f, Fact::X(w) | Fact::Part(w, _) | Fact::Acc(w, _) if *w == v));
        }
        self.consts.remove(&v);
    }
    /// After the original copy `d = s`: wherever a fact about the value of `s` holds (the
    /// whole value, a word of it, accumulator parts; PEy halves in SIMD mode), it holds for
    /// `d` too.
    // TRLC-LINKS: REQ-TC-219
    fn alias(&mut self, d: u32, s: u32, simd: bool) {
        for (l, set) in self.facts.iter_mut() {
            let y_ok = simd && matches!(l, Loc::S(_));
            let add: Vec<Fact> = set
                .iter()
                .filter_map(|f| renamed(f, s, d))
                .filter(|g| y_ok || !matches!(g, Fact::Y(_)))
                .collect();
            set.extend(add);
        }
        match self.consts.get(&s).cloned() {
            Some(i) => self.consts.insert(d, i),
            None => self.consts.remove(&d),
        };
        match self.yconsts.get(&s).cloned().filter(|_| simd) {
            Some(i) => self.yconsts.insert(d, i),
            None => self.yconsts.remove(&d),
        };
    }
    // TRLC-LINKS: REQ-TC-219
    fn meet(&self, o: &State) -> State {
        let keys: BTreeSet<Loc> = self.facts.keys().chain(o.facts.keys()).copied().collect();
        let mut facts = BTreeMap::new();
        for k in keys {
            let a = self.get(k);
            let b = o.get(k);
            facts.insert(k, a.intersection(&b).cloned().collect());
        }
        let consts = self
            .consts
            .iter()
            .filter(|(v, i)| o.consts.get(v) == Some(i))
            .map(|(v, i)| (*v, i.clone()))
            .collect();
        let yconsts = self
            .yconsts
            .iter()
            .filter(|(v, i)| o.yconsts.get(v) == Some(i))
            .map(|(v, i)| (*v, i.clone()))
            .collect();
        State {
            facts,
            consts,
            yconsts,
        }
    }
}

/// The fact `f` about the value of `s` said of `d` instead (None if `f` is not about `s`).
// TRLC-LINKS: REQ-TC-219
fn renamed(f: &Fact, s: u32, d: u32) -> Option<Fact> {
    match f {
        Fact::X(v) if *v == s => Some(Fact::X(d)),
        Fact::Part(v, k) if *v == s => Some(Fact::Part(d, *k)),
        Fact::Acc(v, m) if *v == s => Some(Fact::Acc(d, *m)),
        Fact::Y(v) if *v == s => Some(Fact::Y(d)),
        _ => None,
    }
}

/// PX and its halves share bits (PGR 2-10): a write of one changes the others.
// TRLC-LINKS: REQ-TC-219
fn aliases(p: Reg) -> &'static [Reg] {
    match p {
        Reg::Sys(Sys::Px) => &[Reg::Sys(Sys::Px1), Reg::Sys(Sys::Px2)],
        Reg::Sys(Sys::Px1) | Reg::Sys(Sys::Px2) => &[Reg::Sys(Sys::Px)],
        _ => &[],
    }
}

/// Every register operand in visiting order.
// TRLC-LINKS: REQ-TC-219
fn operands(mi: &MI) -> Vec<Reg> {
    let mut v = Vec::new();
    let mut c = mi.clone();
    c.map_regs(&mut |r, _| {
        v.push(r);
        r
    });
    v
}

/// The final instruction is the original one with its virtual registers renamed.
// TRLC-LINKS: REQ-TC-219
fn same_shape(o: &MI, f: &MI) -> bool {
    let (ro, rf) = (operands(o), operands(f));
    if ro.len() != rf.len() {
        return false;
    }
    for (a, b) in ro.iter().zip(&rf) {
        match (a, b) {
            (Reg::V(_), Reg::V(_)) => {}
            _ if a == b => {}
            _ => return false,
        }
    }
    let mut k = 0;
    let mut o2 = o.clone();
    o2.map_regs(&mut |_, _| {
        let r = rf[k];
        k += 1;
        r
    });
    o2 == *f
}

// TRLC-LINKS: REQ-TC-219
fn slot_of(a: &Addr) -> Option<u32> {
    match a {
        Addr::Slot(s, _) => Some(*s),
        _ => None,
    }
}

/// Slots the original code names: everything else is a spill slot.
// TRLC-LINKS: REQ-TC-219
fn original_slots(orig: &[MI]) -> BTreeSet<u32> {
    let mut out = BTreeSet::new();
    // TRLC-LINKS: REQ-TC-219
    fn walk(mi: &MI, out: &mut BTreeSet<u32>) {
        match mi {
            MI::Ld(_, _, a) | MI::St(_, _, a) | MI::LdC(_, _, a) | MI::StC(_, _, a) => {
                out.extend(slot_of(a));
            }
            MI::SlotAddr(_, s, _) => {
                out.insert(*s);
            }
            MI::Multi(v) => v.iter().for_each(|m| walk(m, out)),
            _ => {}
        }
    }
    orig.iter().for_each(|m| walk(m, &mut out));
    out
}

// TRLC-LINKS: REQ-TC-053
/// The original registers started as circular buffers (`MI::CircSet`).
fn circ_indices(orig: &[MI]) -> BTreeSet<u32> {
    orig.iter()
        .filter_map(|m| match m {
            MI::CircSet(Reg::V(v), ..) => Some(*v),
            _ => None,
        })
        .collect()
}

/// One step of the merged program.
#[derive(Clone, Copy)]
enum Ev {
    /// Final instruction `j` is original instruction `k`.
    Kept(usize, usize),
    /// Final instruction `j` was inserted by the allocator.
    Ins(usize),
    /// Original instruction `k` was left out.
    Drop(usize),
}

struct Ctx<'a> {
    orig: &'a [MI],
    fin: &'a [MI],
    mf: &'a MFunc,
    assign: &'a BTreeMap<u32, Reg>,
    wide: &'a BTreeSet<u32>,
    orig_slots: BTreeSet<u32>,
    /// Original registers a circular-buffer pseudo starts (`MI::CircSet`): their B and L
    /// registers belong to the physical index register, so no spill code may move them.
    circ: BTreeSet<u32>,
    /// The home words of the spill code and what the original code says about them.
    homes: &'a [Home],
    oracle: Oracle<'a>,
}

impl Ctx<'_> {
    /// Where a final register lives (unassigned virtual registers become R0, as the
    /// renaming does).
    // TRLC-LINKS: REQ-TC-219
    fn loc(&self, r: Reg) -> Reg {
        match r {
            Reg::V(n) => self.assign.get(&n).copied().unwrap_or(Reg::R(0)),
            p => p,
        }
    }

    // TRLC-LINKS: REQ-TC-219
    fn spill_slot(&self, a: &Addr) -> Option<Loc> {
        match a {
            Addr::Slot(s, k) if !self.orig_slots.contains(s) => Some(Loc::Slot(*s, *k)),
            _ => None,
        }
    }

    /// Writes `facts` to the physical register `p` as inserted code does (no original value
    /// changes), keeping PX and its halves consistent.
    // TRLC-LINKS: REQ-TC-219
    fn ins_write(&self, st: &mut State, p: Reg, facts: BTreeSet<Fact>) {
        st.set(Loc::R(p), facts.clone());
        let px1 = Reg::Sys(Sys::Px1);
        let px2 = Reg::Sys(Sys::Px2);
        match p {
            Reg::Sys(Sys::Px) => {
                let part = |k: u8| -> BTreeSet<Fact> {
                    facts
                        .iter()
                        .filter_map(|f| match f {
                            Fact::X(v) => Some(Fact::Part(*v, k)),
                            _ => None,
                        })
                        .collect()
                };
                st.set(Loc::R(px2), part(0));
                st.set(Loc::R(px1), part(1));
            }
            Reg::Sys(Sys::Px1) | Reg::Sys(Sys::Px2) => {
                let (hi, lo) = (st.get(Loc::R(px2)), st.get(Loc::R(px1)));
                let whole = hi
                    .iter()
                    .filter_map(|f| match f {
                        Fact::Part(v, 0) if lo.contains(&Fact::Part(*v, 1)) => Some(Fact::X(*v)),
                        _ => None,
                    })
                    .collect();
                st.set(Loc::R(Reg::Sys(Sys::Px)), whole);
            }
            _ => {}
        }
    }

    /// Facts a 32-bit store keeps: not the whole of a 40-bit value.
    // TRLC-LINKS: REQ-TC-219
    fn word(&self, s: BTreeSet<Fact>) -> BTreeSet<Fact> {
        s.into_iter()
            .filter(|f| !matches!(f, Fact::X(v) if self.wide.contains(v)))
            .collect()
    }

    /// The error for an inserted instruction that is not spill code.
    // TRLC-LINKS: REQ-TC-219
    fn not_spill(&self, mi: &MI) -> String {
        format!(
            "inserted instruction is not spill code: {}",
            mi.asm(&self.mf.name)
        )
    }

    /// An inserted instruction: spill code that changes no original value.
    // TRLC-LINKS: REQ-TC-219, REQ-TC-516
    fn inserted(&self, st: &mut State, mi: &MI, simd: bool) -> Result<(), String> {
        if simd {
            return self.inserted_simd(st, mi);
        }
        self.circ_untouched(st, mi)?;
        match mi {
            MI::Ld(t, false, a) => self
                .ins_load(st, (*t, a))
                .ok_or_else(|| self.not_spill(mi))?,
            MI::St(x, false, a) => self
                .ins_store(st, (*x, a))
                .ok_or_else(|| self.not_spill(mi))?,
            MI::Li(t, i) => {
                self.ins_write(st, self.loc(*t), BTreeSet::from([Fact::Imm(i.clone())]))
            }
            MI::Mov(None, d, s) => {
                let f = st.get(Loc::R(self.loc(*s)));
                self.ins_write(st, self.loc(*d), f);
            }
            MI::Comp(None, c) => return self.acc_spill(st, mi, c),
            _ => return Err(self.not_spill(mi)),
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-219, REQ-TC-516
    /// An inserted reload of `t` from a spill slot or home at `a`; `None` if `a` is neither.
    fn ins_load(&self, st: &mut State, (t, a): (Reg, &Addr)) -> Option<()> {
        let l = self.spill_slot(a).or_else(|| self.home_at(st, a))?;
        let mut f = st.get(l);
        f.remove(&Fact::Mem);
        self.ins_write(st, self.loc(t), f);
        Some(())
    }

    // TRLC-LINKS: REQ-TC-219, REQ-TC-516
    /// An inserted spill store of `x` to a home or spill slot at `a`; `None` if `a` is neither.
    fn ins_store(&self, st: &mut State, (x, a): (Reg, &Addr)) -> Option<()> {
        let new = self.word(st.get(Loc::R(self.loc(x))));
        if let Some(l) = self.home_at(st, a) {
            let old = st.get(l);
            store_home(st, l, (new, &old));
            return Some(());
        }
        st.set(self.spill_slot(a)?, new);
        Some(())
    }

    /// SIMD mode: the PEy complement of a written data register gets the PEy half of the
    /// source (moves) or the same immediate (immediate loads write both halves, PGR 9-62, as
    /// the broadcast immediates of `slpblock::bdcst` rely on). A spill slot access moves
    /// the next word too (PGR table 6-4), which the frame layout decides later: a neighbouring
    /// slot, a saved register or the return address. It is refused.
    // TRLC-LINKS: REQ-TC-219, REQ-TC-053, REQ-TC-386
    fn inserted_simd(&self, st: &mut State, mi: &MI) -> Result<(), String> {
        if let Some(r) = self.pair_spill(st, mi) {
            return r;
        }
        if matches!(mi, MI::Ld(..) | MI::St(..)) {
            return Err(format!(
                "spill code in SIMD mode moves two words: {}",
                mi.asm(&self.mf.name)
            ));
        }
        let (d, _) = mi.defs_uses();
        let ys = match mi {
            MI::Mov(None, _, s) if has_pey(self.loc(*s)) => st.get(Loc::S(self.loc(*s))),
            MI::Li(_, i) => BTreeSet::from([Fact::Imm(i.clone())]),
            _ => BTreeSet::new(),
        };
        self.inserted(st, mi, false)?;
        for r in d {
            let p = self.loc(r);
            if has_pey(p) {
                st.set(Loc::S(p), ys.clone());
            }
        }
        Ok(())
    }

    /// With SIMD pair spills on (crate::pairspill): an inserted SIMD-mode load or store of a
    /// data register at word 0 of a 1-word spill slot moves a lane pair, PEx's half to word 0
    /// and PEy's to word 1, both words owned by the slot once it is placed in the pair-spill
    /// area (each pair slot gets 2 words there). A SIMD reload whose word 1 a SISD store left
    /// stale finds no PEy fact, so a use that observes the PEy half is refused. None for any
    /// other instruction.
    // TRLC-LINKS: REQ-TC-219, REQ-TC-385, REQ-TC-386
    fn pair_spill(&self, st: &mut State, mi: &MI) -> Option<Result<(), String>> {
        if !crate::pairspill::enabled() {
            return None;
        }
        let (r, a) = match mi {
            MI::Ld(r, false, a @ Addr::Slot(_, 0)) | MI::St(r, false, a @ Addr::Slot(_, 0)) => {
                (*r, a)
            }
            _ => return None,
        };
        let Some(Loc::Slot(s, 0)) = self.spill_slot(a) else {
            return None;
        };
        let p = self.loc(r);
        if !matches!(p, Reg::R(_)) || self.mf.slots.get(s as usize) != Some(&1) {
            return None;
        }
        if let Err(e) = self.circ_untouched(st, mi) {
            return Some(Err(e));
        }
        let (x, y) = (Loc::Slot(s, 0), Loc::Slot(s, 1));
        if matches!(mi, MI::St(..)) {
            let new = self.word(st.get(Loc::R(p)));
            let newy = self.word(st.get(Loc::S(p)));
            st.set(x, new);
            st.set(y, newy);
        } else {
            let mut f = st.get(x);
            f.remove(&Fact::Mem);
            let mut fy = st.get(y);
            fy.remove(&Fact::Mem);
            self.ins_write(st, p, f);
            st.set(Loc::S(p), fy);
        }
        Some(Ok(()))
    }

    /// An inserted accumulator transfer `mi` (computation `c`): clearing an accumulator,
    /// reading one of its words, or writing one back.
    // TRLC-LINKS: REQ-TC-219
    fn acc_spill(&self, st: &mut State, mi: &MI, c: &Comp) -> Result<(), String> {
        match c {
            Comp::MrClear(t) => self.ins_write(st, self.loc(*t), BTreeSet::from([Fact::Cleared])),
            Comp::MrRead(r, t, k) => {
                let f = st
                    .get(Loc::R(self.loc(*t)))
                    .into_iter()
                    .filter_map(|f| match f {
                        Fact::X(v) => Some(Fact::Part(v, *k)),
                        _ => None,
                    })
                    .collect();
                self.ins_write(st, self.loc(*r), f);
            }
            Comp::MrWrite(t, k, r) if *k < 3 => self.mr_write(st, (*t, *k, *r)),
            _ => return Err(self.not_spill(mi)),
        }
        Ok(())
    }

    /// An inserted write of word `k` of accumulator `t` from `r`: the accumulator holds the
    /// words of a value written so far, and the whole value once all three are.
    // TRLC-LINKS: REQ-TC-219
    fn mr_write(&self, st: &mut State, (t, k, r): (Reg, u8, Reg)) {
        let src = st.get(Loc::R(self.loc(r)));
        let mut new = BTreeSet::new();
        for f in st.get(Loc::R(self.loc(t))) {
            new.extend(acc_step(&f, &src, k));
        }
        let whole: Vec<Fact> = new
            .iter()
            .filter_map(|f| match f {
                Fact::Acc(v, 7) => Some(Fact::X(*v)),
                _ => None,
            })
            .collect();
        new.extend(whole);
        self.ins_write(st, self.loc(t), new);
    }

    // TRLC-LINKS: REQ-TC-053
    /// Spill code writes no B or L register (a B write also loads its I register, PGR 6-23)
    /// and reads no circular-buffer index: one moved to another register or a stack slot
    /// would leave its B and L behind.
    fn circ_untouched(&self, st: &State, mi: &MI) -> Result<(), String> {
        let (d, u) = mi.defs_uses();
        if d.iter()
            .any(|r| matches!(r, Reg::Sys(Sys::B(_) | Sys::L(_))))
        {
            return Err(format!(
                "spill code writes a circular buffer register: {}",
                mi.asm(&self.mf.name)
            ));
        }
        let held = |r: &Reg| {
            let l = Loc::R(self.loc(*r));
            self.circ.iter().any(|v| st.holds(l, *v))
        };
        if u.iter().any(held) {
            return Err(format!(
                "spill code moves a circular buffer index register: {}",
                mi.asm(&self.mf.name)
            ));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-516
    /// The error for an original instruction left out that may not be.
    fn not_dropped(&self, mi: &MI) -> String {
        format!("original instruction left out: {}", mi.asm(&self.mf.name))
    }

    // TRLC-LINKS: REQ-TC-516
    /// The home an inserted access through `a` names: `DM(off, b)` with `b` holding the
    /// original value of the home's root.
    fn home_at(&self, st: &State, a: &Addr) -> Option<Loc> {
        let Addr::Off(b, k) = a else { return None };
        let l = Loc::R(self.loc(*b));
        self.homes
            .iter()
            .position(|h| h.off == *k && st.holds(l, h.root))
            .map(|i| Loc::Home(i as u32))
    }

    // TRLC-LINKS: REQ-TC-516
    /// The home an original access through `a` names exactly.
    fn exact_home(&self, a: &Addr) -> Option<Loc> {
        let h = self.oracle.home_of(a)?;
        let i = self.homes.iter().position(|x| *x == h)?;
        Some(Loc::Home(i as u32))
    }

    // TRLC-LINKS: REQ-TC-516
    /// Before kept original instruction `k`: every home it may read must hold the original
    /// word (checked with `check`), one it may write keeps only that; returns the homes it
    /// stores or loads exactly (their facts change after it, [`Ctx::homes_after`]).
    fn homes_before(
        &self,
        st: &mut State,
        (k, simd, check): (usize, bool, bool),
    ) -> Result<Vec<u32>, String> {
        let mut exact = Vec::new();
        for (i, h) in self.homes.iter().enumerate() {
            let l = Loc::Home(i as u32);
            let t = self.oracle.touch(k, *h, simd);
            if check {
                self.home_read_ok(st, (l, t), k)?;
            }
            let mem = st.has(l, &Fact::Mem);
            match t {
                Touch::Store => exact.push(i as u32),
                Touch::Load if mem => exact.push(i as u32),
                Touch::MayWrite => st.set(l, mem.then_some(Fact::Mem).into_iter().collect()),
                _ => {}
            }
        }
        Ok(exact)
    }

    // TRLC-LINKS: REQ-TC-516
    /// Original instruction `k`, relating to home `l` by `t`, reads it only while it holds
    /// the original word.
    fn home_read_ok(&self, st: &State, (l, t): (Loc, Touch), k: usize) -> Result<(), String> {
        let reads = !matches!(t, Touch::No | Touch::Store);
        if !reads || st.has(l, &Fact::Mem) {
            return Ok(());
        }
        Err(format!(
            "home word {:?} does not hold the original value at: {}",
            l,
            self.orig[k].asm(&self.mf.name)
        ))
    }

    // TRLC-LINKS: REQ-TC-516
    /// After kept access `f` of exactly the homes `exact`: a store makes them hold the
    /// stored register's value, which is now also the original word; a load of the original
    /// word gives its register the home's content, which the home keeps.
    fn homes_after(&self, st: &mut State, f: &MI, exact: &[u32]) {
        for i in exact {
            let l = Loc::Home(*i);
            match f {
                MI::St(x, ..) => {
                    let mut new = self.word(st.get(Loc::R(self.loc(*x))));
                    new.insert(Fact::Mem);
                    st.set(l, new);
                }
                MI::Ld(x, ..) => {
                    let mut new = st.get(l);
                    new.extend(self.word(st.get(Loc::R(self.loc(*x)))));
                    st.set(l, new);
                }
                _ => {}
            }
        }
    }

    /// A left-out original instruction: its effect on the original values only.
    // TRLC-LINKS: REQ-TC-219, REQ-TC-516
    fn dropped(&self, st: &mut State, mi: &MI, simd: bool) -> Result<(), String> {
        match mi {
            MI::Li(Reg::V(v), i) => drop_const(st, (*v, i), simd),
            MI::Mov(None, Reg::V(d), Reg::V(s))
            | MI::Modify(Reg::V(d), Reg::V(s), 0)
            | MI::MrCopy(Reg::V(d), Reg::V(s), _) => {
                let (d, s) = (*d, *s);
                if d != s {
                    st.redefine(d);
                    st.kill_y(d);
                    st.alias(d, s, simd);
                }
                if let MI::MrCopy(_, _, Reg::V(t)) = mi {
                    st.redefine(*t);
                }
            }
            // A store back to a home word that already holds the value.
            MI::St(Reg::V(v), false, a) if !simd => {
                let l = self.exact_home(a).ok_or_else(|| self.not_dropped(mi))?;
                if !st.holds(l, *v) {
                    return Err(self.not_dropped(mi));
                }
                let mut f = st.get(l);
                f.insert(Fact::Mem);
                st.set(l, f);
            }
            _ => {
                return Err(format!(
                    "original instruction left out: {}",
                    mi.asm(&self.mf.name)
                ))
            }
        }
        Ok(())
    }

    /// A kept swap `Rx <-> Sy` (PGR 9-22, the same in SISD and SIMD mode) reads the PEx half
    /// of `x` and the PEy half of `y`: both must hold the original values (`o`: original
    /// operands, `fr`: final ones), checked against the state before the instruction.
    // TRLC-LINKS: REQ-TC-219
    fn swap_check(
        &self,
        st: &State,
        (o, fr): ((Reg, Reg), (Reg, Reg)),
        f: &MI,
    ) -> Result<(), String> {
        let ((ox, oy), (px, py)) = (o, (self.loc(fr.0), self.loc(fr.1)));
        let err = |what: String| Err(format!("{}: {}", what, f.asm(&self.mf.name)));
        if !matches!(px, Reg::R(_)) || !matches!(py, Reg::R(_)) {
            return err("swap operand not a data register".into());
        }
        let x_ok = match ox {
            Reg::V(n) => st.holds(Loc::R(px), n),
            q => st.has(Loc::R(q), &Fact::P(q)),
        };
        if !x_ok {
            return err(format!(
                "{:?} swapped from {:?}, which does not hold it",
                ox, px
            ));
        }
        if !matches!(oy, Reg::V(n) if st.holds_y(Loc::S(py), n)) {
            return err(format!("PEy half of {:?} swapped but not held", oy));
        }
        Ok(())
    }

    /// The swap's effect: it exchanges exactly the PEx location of `x` and the PEy location
    /// of `y`. `x` gets a new PEx value and `y` a new PEy value, named after the original
    /// registers they now belong to; `x`'s PEy half and `y`'s PEx half keep theirs.
    // TRLC-LINKS: REQ-TC-219
    fn swap_apply(&self, st: &mut State, o: (Reg, Reg), fr: (Reg, Reg)) {
        let ((ox, oy), (px, py)) = (o, (self.loc(fr.0), self.loc(fr.1)));
        let mut xf = BTreeSet::new();
        match ox {
            Reg::V(n) => {
                st.redefine(n);
                xf.insert(Fact::X(n));
            }
            q => st.kill(&Fact::P(q)),
        }
        let mut yf = BTreeSet::new();
        if let Reg::V(n) = oy {
            st.kill_y(n);
            yf.insert(Fact::Y(n));
        }
        st.set(Loc::R(px), xf);
        st.set(Loc::S(py), yf);
    }

    /// A kept swap: the check (the operand kinds always; the values when `check`), then the
    /// effect.
    // TRLC-LINKS: REQ-TC-219
    fn swap(
        &self,
        st: &mut State,
        (o, fr): ((Reg, Reg), (Reg, Reg)),
        (check, f): (bool, &MI),
    ) -> Result<(), String> {
        if check {
            self.swap_check(st, (o, fr), f)?;
        } else if !matches!((self.loc(fr.0), self.loc(fr.1)), (Reg::R(_), Reg::R(_))) {
            return Err(format!(
                "swap operand not a data register: {}",
                f.asm(&self.mf.name)
            ));
        }
        self.swap_apply(st, o, fr);
        Ok(())
    }

    /// A kept bundle holding a swap. Its parts read the registers as they were before it
    /// (parallel semantics, `mirsim`); if `bundle::finalize` later splits it, the parts run
    /// in their listed order. Both readings agree when no other part writes the swap's
    /// registers and no part listed after the swap names them: required here, so the swap's
    /// effect can follow the other parts'.
    // TRLC-LINKS: REQ-TC-219
    fn kept_multi_swap(
        &self,
        st: &mut State,
        (a, b, f): (&[MI], &[MI], &MI),
        (simd, check): (bool, bool),
    ) -> Result<(), String> {
        let k = b
            .iter()
            .position(|p| matches!(p, MI::Swap(..)))
            .unwrap_or(0);
        let (MI::Swap(ox, oy), MI::Swap(fx, fy)) = (&a[k], &b[k]) else {
            return Err(format!("bundle parts differ: {}", f.asm(&self.mf.name)));
        };
        let regs = [self.loc(*fx), self.loc(*fy)];
        let clash = b
            .iter()
            .enumerate()
            .any(|(j, p)| j != k && self.conflicts(p, &regs, j > k));
        if clash {
            return Err(format!(
                "bundle part conflicts with its swap: {}",
                f.asm(&self.mf.name)
            ));
        }
        if check {
            self.swap_check(st, ((*ox, *oy), (*fx, *fy)), f)?;
        }
        let rest = |v: &[MI]| {
            MI::Multi(
                v.iter()
                    .enumerate()
                    .filter(|(j, _)| *j != k)
                    .map(|(_, p)| p.clone())
                    .collect(),
            )
        };
        self.kept(st, (&rest(a), &rest(b)), (simd, check))?;
        self.swap(st, ((*ox, *oy), (*fx, *fy)), (false, f))
    }

    /// Bundle part `p` conflicts with the swap of registers `regs`: another swap, a write of
    /// one of them, or (listed `after` the swap) any use of them.
    // TRLC-LINKS: REQ-TC-219
    fn conflicts(&self, p: &MI, regs: &[Reg; 2], after: bool) -> bool {
        let (d, u) = p.defs_uses();
        let writes = d.iter().any(|r| regs.contains(&self.loc(*r)));
        let names = after && u.iter().any(|r| regs.contains(&self.loc(*r)));
        matches!(p, MI::Swap(..)) || writes || names
    }

    /// A kept swap, or a kept bundle holding one; None for other instructions.
    // TRLC-LINKS: REQ-TC-219
    fn kept_swap(
        &self,
        st: &mut State,
        (o, f): (&MI, &MI),
        (simd, check): (bool, bool),
    ) -> Option<Result<(), String>> {
        match (o, f) {
            (MI::Swap(ox, oy), MI::Swap(fx, fy)) => {
                Some(self.swap(st, ((*ox, *oy), (*fx, *fy)), (check, f)))
            }
            (MI::Multi(a), MI::Multi(b))
                if a.len() == b.len() && b.iter().any(|p| matches!(p, MI::Swap(..))) =>
            {
                Some(self.kept_multi_swap(st, (a, b, f), (simd, check)))
            }
            _ => None,
        }
    }

    /// PX and its halves PX1, PX2 change together in both programs (`fd`: the registers the
    /// final instruction writes).
    // TRLC-LINKS: REQ-TC-219
    fn px_halves(&self, st: &mut State, fd: &[Reg]) {
        let wrote = |r: Reg| fd.iter().any(|b| self.loc(*b) == r);
        if wrote(PX1) || wrote(PX2) {
            px_from_halves(st);
        }
        if wrote(PX) && st.has(Loc::R(PX), &Fact::P(PX)) {
            halves_from_px(st);
        }
    }

    /// A kept instruction: `o` in the original, `f` in the final code.
    // TRLC-LINKS: REQ-TC-219
    fn kept(
        &self,
        st: &mut State,
        (o, f): (&MI, &MI),
        (simd, check): (bool, bool),
    ) -> Result<(), String> {
        if let Some(r) = self.kept_swap(st, (o, f), (simd, check)) {
            return r;
        }
        let (od, ou) = o.defs_uses();
        let (fd, fu) = f.defs_uses();
        if od.len() != fd.len() || ou.len() != fu.len() {
            return Err(format!("operands differ: {}", f.asm(&self.mf.name)));
        }
        if check {
            self.check_uses(st, (&ou, &fu), f)?;
            self.check_pey(st, (o, f), simd)?;
        }
        // PEy halves of the results in SIMD mode, before the values change.
        let ynew = if simd {
            self.pey_results(st, (o, f))
        } else {
            Vec::new()
        };
        self.simd_on(st, (o, f));
        self.call_effect(st, f);
        let cp = self.copy_src(st, (o, f));
        // Definitions: every original register written gets a new value.
        redefine_all(st, &od);
        let written = self.written(st, (&od, &fd));
        for (p, fs) in written {
            let s = self.result_facts(o, &cp, (p, fs));
            st.set(Loc::R(p), s);
        }
        self.px_halves(st, &fd);
        copy_consts(st, o, &cp);
        set_pey(st, ynew);
        pey_const(st, o, simd);
        Ok(())
    }

    /// The error of the final instruction `f` breaking a rule.
    // TRLC-LINKS: REQ-TC-219
    fn at(&self, f: &MI, what: String) -> String {
        format!("{}: {}", what, f.asm(&self.mf.name))
    }

    /// Every read of an original register (`ou`) finds its value in the location the final
    /// instruction `f` reads (`fu`).
    // TRLC-LINKS: REQ-TC-219
    fn check_uses(&self, st: &State, (ou, fu): (&[Reg], &[Reg]), f: &MI) -> Result<(), String> {
        ou.iter()
            .zip(fu)
            .try_for_each(|(a, b)| self.check_use(st, (*a, *b), f))
    }

    /// The read of original register `a` through final register `b` finds its value.
    // TRLC-LINKS: REQ-TC-219
    fn check_use(&self, st: &State, (a, b): (Reg, Reg), f: &MI) -> Result<(), String> {
        let p = self.loc(b);
        match a {
            Reg::V(n) if !st.holds(Loc::R(p), n) => {
                trace_facts(st);
                Err(self.at(
                    f,
                    format!("%v{} read from {:?}, which does not hold it", n, p),
                ))
            }
            Reg::V(_) => Ok(()),
            q if !st.has(Loc::R(q), &Fact::P(q)) => {
                Err(self.at(f, format!("{:?} read, but it does not hold its value", q)))
            }
            _ => Ok(()),
        }
    }

    /// The PEy halves where they become visible: a `FromS` read-back, a store in SIMD mode.
    // TRLC-LINKS: REQ-TC-219
    fn check_pey(&self, st: &State, (o, f): (&MI, &MI), simd: bool) -> Result<(), String> {
        let ypart = |r: &Reg, fr: &Reg| match r {
            Reg::V(n) if has_pey(self.loc(*fr)) => st.holds_y(Loc::S(self.loc(*fr)), *n),
            _ => true,
        };
        match (o, f) {
            (MI::FromS(_, y), MI::FromS(_, fy)) if !ypart(y, fy) => {
                Err(self.at(f, format!("PEy half of {:?} not held", y)))
            }
            (MI::St(x, ..) | MI::StC(x, ..), MI::St(fx, ..) | MI::StC(fx, ..))
                if simd && !ypart(x, fx) =>
            {
                Err(self.at(f, format!("PEy half of {:?} stored but not held", x)))
            }
            _ => Ok(()),
        }
    }

    /// The PEy halves of the results in SIMD mode: a result's PEy half is valid if the PEy
    /// halves of its part's operands were.
    // TRLC-LINKS: REQ-TC-219
    fn pey_results(&self, st: &State, (o, f): (&MI, &MI)) -> Vec<(Reg, Option<u32>)> {
        let parts: Vec<(&MI, &MI)> = match (o, f) {
            (MI::Multi(a), MI::Multi(b)) => a.iter().zip(b.iter()).collect(),
            _ => vec![(o, f)],
        };
        let mut ynew = Vec::new();
        for part in parts {
            self.pey_part(st, part, &mut ynew);
        }
        ynew
    }

    /// [`Ctx::pey_results`] for one part (`po` original, `pf` final), added to `out`.
    // TRLC-LINKS: REQ-TC-219
    fn pey_part(&self, st: &State, (po, pf): (&MI, &MI), out: &mut Vec<(Reg, Option<u32>)>) {
        let (pod, pou) = po.defs_uses();
        let (pfd, pfu) = pf.defs_uses();
        let valid = pou.iter().zip(&pfu).all(|(a, b)| match a {
            Reg::V(n) if has_pey(self.loc(*b)) => st.holds_y(Loc::S(self.loc(*b)), *n),
            _ => true,
        });
        for (a, b) in pod.iter().zip(&pfd) {
            let p = self.loc(*b);
            if !has_pey(p) {
                continue;
            }
            let y = match a {
                Reg::V(n) if valid => Some(*n),
                _ => None,
            };
            out.push((p, y));
        }
    }

    /// A kept `SimdOn`: its copies give the PEy complements new values.
    // TRLC-LINKS: REQ-TC-219
    fn simd_on(&self, st: &mut State, (o, f): (&MI, &MI)) {
        let (MI::SimdOn(po, _), MI::SimdOn(pf, _)) = (o, f) else {
            return;
        };
        for ((d, _), (fdr, _)) in po.iter().zip(pf) {
            if let Reg::V(n) = d {
                st.kill_y(*n);
                st.set(Loc::S(self.loc(*fdr)), BTreeSet::from([Fact::Y(*n)]));
            }
        }
    }

    /// A kept call keeps the callee-saved registers (32 bits: no 40-bit value) and the spill
    /// slots, and gives both programs the same new values in the registers it may write.
    // TRLC-LINKS: REQ-TC-219
    fn call_effect(&self, st: &mut State, f: &MI) {
        if !matches!(f, MI::Call(_) | MI::CallInd(_)) {
            return;
        }
        let mut all: Vec<Reg> = (0..16u8)
            .flat_map(|n| [Reg::R(n), Reg::I(n), Reg::M(n)])
            .collect();
        all.extend([Reg::Mr(false), Reg::Mr(true)]);
        for p in all {
            if clobbered_by(self.mf, f, p) {
                st.kill(&Fact::P(p));
                st.set(Loc::R(p), BTreeSet::from([Fact::P(p)]));
            }
        }
        for v in self.wide {
            st.kill(&Fact::X(*v));
        }
        // A callee may use SIMD mode: no PEy half survives.
        st.facts.retain(|l, _| !matches!(l, Loc::S(_)));
    }

    /// A kept copy (`o` original, `f` final) with what its source holds before it.
    // TRLC-LINKS: REQ-TC-219
    fn copy_src(&self, st: &State, (o, f): (&MI, &MI)) -> CopySrc {
        let copy = match (o, f) {
            (
                MI::Mov(None, x, y) | MI::Modify(x, y, 0) | MI::MrCopy(x, y, _),
                MI::Mov(None, fx, fy) | MI::Modify(fx, fy, 0) | MI::MrCopy(fx, fy, _),
            ) => Some((*x, *y, *fx, *fy)),
            _ => None,
        };
        let src_facts = copy.map(|(_, _, _, fy)| st.get(Loc::R(self.loc(fy))));
        let src_const = match copy {
            Some((_, Reg::V(y), _, _)) => st.consts.get(&y).cloned(),
            _ => None,
        };
        CopySrc {
            copy,
            src_facts,
            src_const,
        }
    }

    /// The registers the kept instruction writes (`od` original, `fd` final) with the facts
    /// the results name; the registers sharing bits with them lose their values.
    // TRLC-LINKS: REQ-TC-219
    fn written(&self, st: &mut State, (od, fd): (&[Reg], &[Reg])) -> BTreeMap<Reg, Vec<Fact>> {
        let mut written: BTreeMap<Reg, Vec<Fact>> = BTreeMap::new();
        for (a, b) in od.iter().zip(fd) {
            let p = self.loc(*b);
            for q in aliases(p) {
                st.kill(&Fact::P(*q));
                st.set(Loc::R(*q), BTreeSet::new());
            }
            written.entry(p).or_default().push(fact_of(a));
        }
        written
    }

    /// What register `p` holds after the kept instruction `o` wrote the results `fs` there:
    /// several results in one register leave none of them for sure; a copy's destination
    /// also holds what its source held, a constant load's its constant.
    // TRLC-LINKS: REQ-TC-219
    fn result_facts(&self, o: &MI, cp: &CopySrc, (p, fs): (Reg, Vec<Fact>)) -> BTreeSet<Fact> {
        let mut s: BTreeSet<Fact> = BTreeSet::new();
        let distinct: BTreeSet<&Fact> = fs.iter().collect();
        if distinct.len() != 1 {
            return s;
        }
        s.insert(fs[0].clone());
        if self.copy_reaches(cp, &fs[0], p) {
            s.extend(cp.src_facts.iter().flatten().cloned());
        }
        match (o, &fs[0]) {
            (MI::Li(Reg::V(n), i), Fact::X(m)) if n == m => {
                s.insert(Fact::Imm(i.clone()));
            }
            _ => {}
        }
        s
    }

    /// The copy `cp` writes `fact` to register `p` (its destination).
    // TRLC-LINKS: REQ-TC-219
    fn copy_reaches(&self, cp: &CopySrc, fact: &Fact, p: Reg) -> bool {
        match cp.copy {
            Some((x, _, fx, _)) => {
                cp.src_facts.is_some() && fact_of(&x) == *fact && self.loc(fx) == p
            }
            None => false,
        }
    }
}

/// A kept copy: (original destination, original source, final destination, final source),
/// what the final source held before it, and the constant the original source held.
struct CopySrc {
    copy: Option<(Reg, Reg, Reg, Reg)>,
    src_facts: Option<BTreeSet<Fact>>,
    src_const: Option<Imm>,
}

/// The fact naming the value of original register `r`.
// TRLC-LINKS: REQ-TC-219
fn fact_of(r: &Reg) -> Fact {
    match r {
        Reg::V(n) => Fact::X(*n),
        p => Fact::P(*p),
    }
}

/// Every original register in `od` gets a new value.
// TRLC-LINKS: REQ-TC-219
fn redefine_all(st: &mut State, od: &[Reg]) {
    for a in od {
        match a {
            Reg::V(n) => st.redefine(*n),
            p => st.kill(&Fact::P(*p)),
        }
    }
}

/// The constants of a kept constant load or copy, and (a copy between original registers)
/// every fact about the source holds for the destination too (the destination's own
/// register got the source's facts already).
// TRLC-LINKS: REQ-TC-219
fn copy_consts(st: &mut State, o: &MI, cp: &CopySrc) {
    if let MI::Li(Reg::V(n), i) = o {
        st.consts.insert(*n, i.clone());
    }
    if let (Some((Reg::V(x), _, _, _)), Some(c)) = (cp.copy, &cp.src_const) {
        st.consts.insert(x, c.clone());
    }
    match cp.copy {
        Some((Reg::V(x), Reg::V(y), _, _)) if x != y => st.alias(x, y, false),
        _ => {}
    }
}

/// A left-out constant load `v = i`: `v` is that constant (in SIMD mode its PEy half too).
// TRLC-LINKS: REQ-TC-219, REQ-TC-386
fn drop_const(st: &mut State, (v, i): (u32, &Imm), simd: bool) {
    st.redefine(v);
    st.consts.insert(v, i.clone());
    if simd {
        st.kill_y(v);
        st.yconsts.insert(v, i.clone());
    }
}

/// In SIMD mode a kept constant load `mi` writes the PEy half too (a broadcast immediate):
/// the PEy half of its register is that constant (the old PEy half is gone already).
// TRLC-LINKS: REQ-TC-219, REQ-TC-386
fn pey_const(st: &mut State, mi: &MI, simd: bool) {
    if let (true, MI::Li(Reg::V(n), i)) = (simd, mi) {
        st.yconsts.insert(*n, i.clone());
    }
}

/// The new PEy halves of the results (`ynew`: [`Ctx::pey_results`]).
// TRLC-LINKS: REQ-TC-219
fn set_pey(st: &mut State, ynew: Vec<(Reg, Option<u32>)>) {
    for (p, y) in ynew {
        if let Some(n) = y {
            st.kill_y(n);
        }
        st.set(Loc::S(p), y.map(Fact::Y).into_iter().collect());
    }
}

/// Prints the facts (`SHARC_CC_RACHECK_TRACE`).
// TRLC-LINKS: REQ-TC-219
fn trace_facts(st: &State) {
    if std::env::var_os("SHARC_CC_RACHECK_TRACE").is_none() {
        return;
    }
    for (l, f) in &st.facts {
        eprintln!("  {:?}: {:?}", l, f);
    }
}

/// The facts of an accumulator word write (word `k` from a register holding `src`) given a
/// fact `f` of the accumulator before it.
// TRLC-LINKS: REQ-TC-219
fn acc_step(f: &Fact, src: &BTreeSet<Fact>, k: u8) -> Vec<Fact> {
    let bit = 1u8 << k;
    match f {
        Fact::Cleared => src
            .iter()
            .filter_map(|g| match g {
                Fact::Part(v, j) if *j == k => Some(Fact::Acc(*v, bit)),
                _ => None,
            })
            .collect(),
        Fact::Acc(v, m) if src.contains(&Fact::Part(*v, k)) => vec![Fact::Acc(*v, m | bit)],
        _ => Vec::new(),
    }
}

/// The kept instruction `j` (original `k`) is in order (`next`: the first original
/// instruction not yet placed) and is the original with its registers renamed.
// TRLC-LINKS: REQ-TC-219
fn check_kept_at(
    orig: &[MI],
    mf: &MFunc,
    (j, k, next): (usize, usize, usize),
) -> Result<(), String> {
    let fin = &mf.insts;
    if k < next || k >= orig.len() {
        return Err(format!(
            "instruction {} out of order: {}",
            k,
            fin[j].asm(&mf.name)
        ));
    }
    if !same_shape(&orig[k], &fin[j]) {
        return Err(format!(
            "changed instruction: {} became {}",
            orig[k].asm(&mf.name),
            fin[j].asm(&mf.name)
        ));
    }
    Ok(())
}

/// The start of the run of inserted instructions just before position `i`.
// TRLC-LINKS: REQ-TC-219
fn gap_start(evs: &[Ev], i: usize) -> usize {
    let mut s = i;
    while s > 0 && matches!(evs[s - 1], Ev::Ins(_)) {
        s -= 1;
    }
    s
}

/// The merged program: left-out originals right after the kept instruction before them,
/// each left-out run before the inserted instructions that precede it in its gap.
// TRLC-LINKS: REQ-TC-219
fn merge(orig: &[MI], mf: &MFunc, origin: &[Option<usize>]) -> Result<Vec<Ev>, String> {
    let mut evs: Vec<Ev> = Vec::with_capacity(mf.insts.len() + 8);
    let mut next = 0usize;
    for (j, o) in origin.iter().enumerate() {
        let Some(k) = *o else {
            evs.push(Ev::Ins(j));
            continue;
        };
        check_kept_at(orig, mf, (j, k, next))?;
        evs.extend((next..k).map(Ev::Drop));
        evs.push(Ev::Kept(j, k));
        next = k + 1;
    }
    // Left-out instructions after the last kept one go before the inserted ones after it.
    let tail: Vec<Ev> = (next..orig.len()).map(Ev::Drop).collect();
    let at = evs
        .iter()
        .rposition(|e| matches!(e, Ev::Kept(..)))
        .map_or(0, |p| p + 1);
    evs.splice(at..at, tail);
    // Move each left-out run before the inserted instructions that precede it in its gap.
    let mut i = 0;
    while i < evs.len() {
        if let Ev::Drop(_) = evs[i] {
            let s = gap_start(&evs, i);
            let e = evs.remove(i);
            evs.insert(s, e);
        }
        i += 1;
    }
    Ok(evs)
}

/// SIMD mode at each step of the merged program, along the control flow
/// (`simd::simd_states`; program order is not enough: a pipelined loop's copies may follow
/// a region's end and jump back into it). SimdOn itself executes in SISD mode; its copies
/// are modelled separately. Where paths of both modes meet (`mixed`), an unknown mode counts
/// as SIMD (stricter).
// TRLC-LINKS: REQ-TC-219
fn simd_modes(merged: &MFunc) -> Vec<bool> {
    let (flow, mixed) = crate::simd::simd_states(merged);
    merged
        .insts
        .iter()
        .enumerate()
        .map(|(n, mi)| flow[n].unwrap_or(mixed) && !matches!(mi, MI::SimdOn(..)))
        .collect()
}

/// The analysis over the merged program: its events, their SIMD modes and instructions.
struct Run<'a> {
    cx: &'a Ctx<'a>,
    evs: &'a [Ev],
    simd: &'a [bool],
    merged: &'a MFunc,
    trace: bool,
}

impl Run<'_> {
    /// One step of the merged program (`check`: also check the reads).
    // TRLC-LINKS: REQ-TC-219, REQ-TC-516
    fn step(&self, st: &mut State, n: usize, check: bool) -> Result<(), String> {
        if self.trace {
            self.trace_step(st, n);
        }
        let cx = self.cx;
        let simd = self.simd[n];
        match self.evs[n] {
            Ev::Kept(j, k) => {
                let exact = cx.homes_before(st, (k, simd, check))?;
                cx.kept(st, (&cx.orig[k], &cx.fin[j]), (simd, check))?;
                cx.homes_after(st, &cx.fin[j], &exact);
                Ok(())
            }
            Ev::Ins(j) => cx.inserted(st, &cx.fin[j], simd),
            Ev::Drop(k) => cx.dropped(st, &cx.orig[k], simd),
        }
    }

    /// Prints step `n` with the slot and system register facts (`SHARC_CC_RACHECK_TRACE`).
    // TRLC-LINKS: REQ-TC-219
    fn trace_step(&self, st: &State, n: usize) {
        let sl: Vec<String> = st
            .facts
            .iter()
            .filter(|(l, _)| matches!(l, Loc::Slot(..) | Loc::R(Reg::Sys(_))))
            .map(|(l, f)| format!("{:?}={:?}", l, f))
            .collect();
        eprintln!(
            "{:4} {:40} | {}",
            n,
            self.merged.insts[n].asm(&self.cx.mf.name),
            sl.join(" ")
        );
    }

    /// The states at the block entries: the forward must-analysis to its fixed point.
    // TRLC-LINKS: REQ-TC-219
    fn fixpoint(&self, g: &Cfg) -> Result<Vec<Option<State>>, String> {
        let mut ins: Vec<Option<State>> = vec![None; g.blocks.len()];
        ins[0] = Some(State::default());
        let mut work: BTreeSet<usize> = BTreeSet::from([0]);
        while let Some(b) = work.pop_first() {
            let mut st = ins[b].clone().unwrap_or_default();
            (g.blocks[b].0..g.blocks[b].1).try_for_each(|n| self.step(&mut st, n, false))?;
            let changed = g.succs[b]
                .iter()
                .copied()
                .filter(|&s| propagate(&mut ins, s, &st));
            work.extend(changed.collect::<Vec<_>>());
        }
        Ok(ins)
    }

    /// The checking pass over every reached block from its entry state.
    // TRLC-LINKS: REQ-TC-219
    fn check_blocks(&self, g: &Cfg, ins: &[Option<State>]) -> Result<(), String> {
        for (b, inb) in ins.iter().enumerate() {
            let Some(mut st) = inb.clone() else {
                continue;
            };
            (g.blocks[b].0..g.blocks[b].1).try_for_each(|n| self.step(&mut st, n, true))?;
        }
        Ok(())
    }
}

/// Meets `st` into the entry state of block `s`; whether that changed it.
// TRLC-LINKS: REQ-TC-219
fn propagate(ins: &mut [Option<State>], s: usize, st: &State) -> bool {
    let new = match &ins[s] {
        None => st.clone(),
        Some(old) => old.meet(st),
    };
    if ins[s].as_ref() == Some(&new) {
        return false;
    }
    ins[s] = Some(new);
    true
}

/// The allocation of one function as [`check`] reads it.
#[derive(Debug)]
pub struct Allocation<'a> {
    /// The code the allocator was given.
    pub orig: &'a [MI],
    /// The 40-bit values of `orig`.
    pub orig_wide: &'a BTreeSet<u32>,
    /// The final code before renaming.
    pub mf: &'a MFunc,
    /// For final instruction `j`, the original instruction it is (`None`: inserted).
    pub origin: &'a [Option<usize>],
    /// The register of every final virtual register.
    pub assign: &'a BTreeMap<u32, Reg>,
}

/// Checks the allocation `a` of one function.
// TRLC-LINKS: REQ-TC-219, REQ-TC-516
pub fn check(a: &Allocation) -> Result<(), String> {
    let Allocation {
        orig,
        orig_wide,
        mf,
        origin,
        assign,
    } = *a;
    let fin = &mf.insts;
    if origin.len() != fin.len() {
        return Err(format!(
            "alignment has {} entries for {} instructions",
            origin.len(),
            fin.len()
        ));
    }
    let shadow = crate::spillhome::shadow_of(mf, orig);
    let cx = Ctx {
        orig,
        fin,
        mf,
        assign,
        wide: orig_wide,
        orig_slots: original_slots(orig),
        circ: circ_indices(orig),
        homes: &mf.spill_homes,
        oracle: Oracle::new(&shadow),
    };
    let evs = merge(orig, mf, origin)?;
    let mi_of = |e: &Ev| -> MI {
        match e {
            Ev::Kept(j, _) | Ev::Ins(j) => fin[*j].clone(),
            Ev::Drop(_) => MI::Nop,
        }
    };
    let merged = MFunc {
        name: mf.name.clone(),
        insts: evs.iter().map(mi_of).collect(),
        ..Default::default()
    };
    let simd = simd_modes(&merged);
    let g = cfg(&merged);
    if g.blocks.is_empty() {
        return Ok(());
    }
    let run = Run {
        cx: &cx,
        evs: &evs,
        simd: &simd,
        merged: &merged,
        trace: std::env::var_os("SHARC_CC_RACHECK_TRACE").is_some(),
    };
    let ins = run.fixpoint(&g)?;
    run.check_blocks(&g, &ins)
}

const PX: Reg = Reg::Sys(Sys::Px);
const PX1: Reg = Reg::Sys(Sys::Px1);
const PX2: Reg = Reg::Sys(Sys::Px2);

// TRLC-LINKS: REQ-TC-516
/// Spill code stores a register with facts `new` to home `l` (facts `old`): the home holds
/// that value, and still the original word if the register held the home's content already.
fn store_home(st: &mut State, l: Loc, (mut new, old): (BTreeSet<Fact>, &BTreeSet<Fact>)) {
    let same = old.contains(&Fact::Mem) && new.iter().any(|f| old.contains(f));
    if same {
        new.insert(Fact::Mem);
    }
    st.set(l, new);
}

/// PX1 or PX2 written: PX holds its own value only if both halves still hold theirs.
// TRLC-LINKS: REQ-TC-219
fn px_from_halves(st: &mut State) {
    st.kill(&Fact::P(PX));
    if st.has(Loc::R(PX1), &Fact::P(PX1)) && st.has(Loc::R(PX2), &Fact::P(PX2)) {
        st.set(Loc::R(PX), BTreeSet::from([Fact::P(PX)]));
    }
}

/// PX written with its own value: so are both halves.
// TRLC-LINKS: REQ-TC-219
fn halves_from_px(st: &mut State) {
    for q in [PX1, PX2] {
        st.kill(&Fact::P(q));
        st.set(Loc::R(q), BTreeSet::from([Fact::P(q)]));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-386
    /// A value loaded and stored back, its register spilled to slot 0 and reloaded between
    /// (the original code names no slot): (original, final, alignment, assignment), the final
    /// code in SIMD mode when `simd`.
    fn spilled(simd: bool) -> (Vec<MI>, MFunc, Vec<Option<usize>>, BTreeMap<u32, Reg>) {
        let (ld, st) = (
            MI::Ld(Reg::V(1), false, Addr::Off(Reg::I(4), 3)),
            MI::St(Reg::V(1), false, Addr::Off(Reg::I(4), 1)),
        );
        let mut orig = vec![ld.clone(), st];
        let mut fin = vec![
            ld,
            MI::St(Reg::V(1), false, Addr::Slot(0, 0)),
            MI::Ld(Reg::V(2), false, Addr::Slot(0, 0)),
            MI::St(Reg::V(2), false, Addr::Off(Reg::I(4), 1)),
        ];
        let mut origin = vec![Some(0), None, None, Some(1)];
        if simd {
            orig.insert(0, MI::SimdOn(Vec::new(), 0));
            orig.push(MI::SimdOff(0));
            fin.insert(0, MI::SimdOn(Vec::new(), 0));
            fin.push(MI::SimdOff(0));
            origin = vec![Some(0), Some(1), None, None, Some(2), Some(3)];
        }
        let mf = MFunc {
            name: "f".into(),
            insts: fin,
            ..Default::default()
        };
        let assign = BTreeMap::from([(1, Reg::R(0)), (2, Reg::R(15))]);
        (orig, mf, origin, assign)
    }

    // TRLC-LINKS: REQ-TC-386
    /// Seeded: spill code in SIMD mode (the trk latch-copy allocation of agent/integ7, whose
    /// spill store also wrote the return address) is refused; the same spill code in SISD
    /// mode is accepted.
    #[test]
    fn spill_code_in_simd_mode_is_refused() {
        let (orig, mf, origin, assign) = spilled(false);
        assert_eq!(
            check(&Allocation {
                orig: &orig,
                orig_wide: &BTreeSet::new(),
                mf: &mf,
                origin: &origin,
                assign: &assign,
            }),
            Ok(())
        );
        let (orig, mf, origin, assign) = spilled(true);
        let e = check(&Allocation {
            orig: &orig,
            orig_wide: &BTreeSet::new(),
            mf: &mf,
            origin: &origin,
            assign: &assign,
        })
        .unwrap_err();
        assert!(e.contains("SIMD mode"), "{e}");
    }

    /// `orig`, `fin` and `origin` checked with the assignment of [`spilled`] and one 1-word
    /// spill slot.
    fn check_slot(orig: &[MI], fin: Vec<MI>, origin: &[Option<usize>]) -> Result<(), String> {
        let mf = MFunc {
            name: "f".into(),
            insts: fin,
            slots: vec![1],
            ..Default::default()
        };
        let assign = BTreeMap::from([(1, Reg::R(0)), (2, Reg::R(15))]);
        check(&Allocation {
            orig,
            orig_wide: &BTreeSet::new(),
            mf: &mf,
            origin,
            assign: &assign,
        })
    }

    // TRLC-LINKS: REQ-TC-385, REQ-TC-386
    /// With pair spills (crate::pairspill): a SIMD-mode store and reload of a 1-word spill
    /// slot move the lane pair, so a SIMD store of the reloaded value is accepted; a SIMD
    /// reload after a SISD spill store finds a stale PEy word and is refused.
    #[test]
    fn pair_spill_moves_both_lanes() {
        crate::pairspill::with_pairspill(true, || {
            let (_, mf, origin, _) = spilled(true);
            let (orig, _, _, _) = spilled(true);
            assert_eq!(check_slot(&orig, mf.insts, &origin), Ok(()));
            let (ld, st) = (
                MI::Ld(Reg::V(1), false, Addr::Off(Reg::I(4), 3)),
                MI::St(Reg::V(1), false, Addr::Off(Reg::I(4), 1)),
            );
            let on = || MI::SimdOn(Vec::new(), 0);
            let orig = vec![on(), ld.clone(), MI::SimdOff(0), on(), st, MI::SimdOff(0)];
            let fin = vec![
                on(),
                ld,
                MI::SimdOff(0),
                MI::St(Reg::V(1), false, Addr::Slot(0, 0)),
                on(),
                MI::Ld(Reg::V(2), false, Addr::Slot(0, 0)),
                MI::St(Reg::V(2), false, Addr::Off(Reg::I(4), 1)),
                MI::SimdOff(0),
            ];
            let origin = [
                Some(0),
                Some(1),
                Some(2),
                None,
                Some(3),
                None,
                Some(4),
                Some(5),
            ];
            assert!(check_slot(&orig, fin, &origin).is_err());
        });
    }
}

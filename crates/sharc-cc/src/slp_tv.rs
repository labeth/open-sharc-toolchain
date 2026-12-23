// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Translation validation of lane pairing ([`crate::slp`]), independent of how the pairing
//! was found: a proof that the SIMD loop computes what the original loop computed, for every
//! input and every trip count, or a reason it could not be shown (the loop is then left
//! alone).
//!
//! Both loop bodies run once symbolically. Values are terms: the registers' values at the
//! loop header (`In(r)`, original program), computations as uninterpreted functions keyed by
//! the operation (so two lanes computing "the same operation on the same inputs" give the
//! same term, whatever the operation does), addresses as a base term plus a word offset, and
//! memory as a chain of stores: a load skips stores that certainly hit another word (same
//! base, different offset, or bases rooted at different globals, [`crate::ptr_roots`]) and
//! otherwise reads the chain up to the store it may see, and
//! adjacent stores to certainly different words are kept in a canonical order. The SIMD
//! side has two lanes per data register (R in PEx, S in PEy): a computation runs in both on
//! their own operands, a data access moves the word at the address for PEx and the next word
//! for PEy (PGR table 6-4), or the same word for both when it is a broadcast load (I1 with
//! BDCST1 from DM, I9 with BDCST9 from PM, PGR 6-28), and a DAG update happens once.
//!
//! The proof is a simulation relation at the loop header: SIMD-side locations (R or S of a
//! register) equal to original-side registers or constants. The candidates are what the
//! code before the loop sets up (a register keeps its value in R; `Sd = Rs` puts `s` in
//! the S lane of `d`; moves and constant loads), and every candidate that one iteration of
//! the two bodies does not re-establish is dropped (Houdini) until the rest is inductive;
//! memory must be equal after the iteration. The relation then holds after any number of
//! iterations, and at the exit the code after the loop (`FromS`, pointer moves) must give
//! every register live there its original value.

use crate::mir::{Addr, Cc, Class, Comp, MFunc, Op2, Reg, Sys, BDCST1, BDCST9, MI};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum T {
    /// Original-side register value at the loop header.
    In(Reg),
    /// A SIMD-side location with no known relation.
    Unk(bool, Reg),
    Const(i64),
    /// Uninterpreted operation (key) of operands.
    Op(String, Vec<T>),
    /// Address: base plus word offset.
    At(Box<T>, i64),
    /// Load of an address from memory (the chain of stores it may see).
    Load(Vec<(T, T)>, Box<T>),
    /// Address of a stack slot created by the pairing (the invariant pool, crate::slp): a
    /// fresh object no pointer of the original loop can reach.
    Slot(u32),
}

/// Location on the SIMD side: (PEy lane, register).
type Loc = (bool, Reg);

fn at(t: &T, c: i64) -> T {
    match t {
        T::At(b, o) => T::At(b.clone(), o + c),
        T::Const(n) => T::Const(n + c),
        x => T::At(Box::new(x.clone()), c),
    }
}

fn split(t: &T) -> (T, i64) {
    match t {
        T::At(b, o) => ((**b).clone(), *o),
        x => (x.clone(), 0),
    }
}

thread_local! {
    /// The globals the registers of the function under check point into (crate::ptr_roots).
    static ROOTS: std::cell::RefCell<BTreeMap<Reg, String>> = const {
        std::cell::RefCell::new(BTreeMap::new())
    };
}

// TRLC-LINKS: REQ-TC-241, REQ-TC-1605
/// Records the roots of the pointer registers of `mf` for [`disjoint`]; with `objects`, also
/// the globals the parameters of a specialised copy point into ([`MFunc::objects`]).
fn set_roots(mf: &MFunc, regs: &BTreeSet<Reg>, objects: bool) {
    let root = |r: Reg| match objects {
        true => crate::ptr_roots::root_by_objects(mf, r),
        false => crate::ptr_roots::root(mf, r),
    };
    let roots = regs
        .iter()
        .filter_map(|r| root(*r).map(|s| (*r, s)))
        .collect();
    ROOTS.with(|x| *x.borrow_mut() = roots);
}

/// The combined PX register: a long-word access moves it, in either mode (PGR 7-48).
const PX: Reg = Reg::Sys(Sys::Px);

// TRLC-LINKS: REQ-TC-1605
/// The term `outer(x)`, or `v` when `x` is `inner(v)`: the two are inverses in that order.
fn undo(outer: &str, inner: &str, x: T) -> T {
    match x {
        T::Op(k, mut args) if k == inner && args.len() == 1 => args.remove(0),
        x => T::Op(outer.into(), vec![x]),
    }
}

// TRLC-LINKS: REQ-TC-1605
/// The long word of the two memory words `lo` and `hi`: the value whose halves they are, if
/// they are the halves of one value.
fn long_word(lo: T, hi: T) -> T {
    match (&lo, &hi) {
        (T::Op(a, x), T::Op(b, y)) if a == "lw0" && b == "lw1" && x == y => x[0].clone(),
        _ => T::Op("lw".into(), vec![lo, hi]),
    }
}

// TRLC-LINKS: REQ-TC-1605
/// The half `k` (0 or 1) of the long word `v`, as the memory word a store of PX writes.
fn half(v: &T, k: usize) -> T {
    match v {
        T::Op(n, args) if n == "lw" => args[k].clone(),
        v => T::Op(format!("lw{k}"), vec![v.clone()]),
    }
}

// TRLC-LINKS: REQ-TC-1605
/// `PX = DM(a) (LW)`: both words of the long word into PX, which has no complement.
fn load_long(st: &mut State, a: &Addr) -> Result<(), String> {
    let (ad, upd) = address(st, a)?;
    let v = long_word(word(st, &ad)?, word(st, &at(&ad, 1))?);
    st.set((false, PX), v);
    if let Some((p, n)) = upd {
        st.set((false, p), n);
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-1605
/// `DM(a) = PX (LW)`: the two words of PX, in either mode.
fn store_long(st: &mut State, a: &Addr) -> Result<(), String> {
    let (ad, upd) = address(st, a)?;
    if pool_word(&ad).is_some() {
        return Err("a long word stored to the invariant pool".into());
    }
    let v = st.get((false, PX));
    st.mem.store(ad.clone(), half(&v, 0));
    st.mem.store(at(&ad, 1), half(&v, 1));
    if let Some((p, n)) = upd {
        st.set((false, p), n);
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-241
/// The global a base term points into: an original register's value at the loop header.
fn root_of(t: &T) -> Option<String> {
    match t {
        T::In(r) => ROOTS.with(|x| x.borrow().get(r).cloned()),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-241
/// Certainly different words: one base at different offsets, or bases rooted at different
/// globals.
fn disjoint(a: &T, b: &T) -> bool {
    let ((x, o), (y, p)) = (split(a), split(b));
    if x == y {
        return o != p;
    }
    matches!((root_of(&x), root_of(&y)), (Some(r), Some(q)) if r != q)
}

fn same(a: &T, b: &T) -> bool {
    split(a) == split(b)
}

/// The term nodes a load's store chain may have (REQ-TC-863). A load that may see stores
/// carries them, and a store of such a value puts the chain into the next one: code that
/// goes back and forth between stores and loads through bases not known to be apart
/// doubles the terms with every step. Beyond the budget the code is not validated.
const CHAIN_NODES: usize = 1 << 18;

// TRLC-LINKS: REQ-TC-863
/// Whether term `t` has at most `left` nodes; `left` is reduced by those counted.
fn fits(t: &T, left: &mut usize) -> bool {
    if *left == 0 {
        return false;
    }
    *left -= 1;
    match t {
        T::Op(_, args) => args.iter().all(|x| fits(x, left)),
        T::At(b, _) => fits(b, left),
        T::Load(chain, a) => chain_fits(chain, left) && fits(a, left),
        T::In(_) | T::Unk(..) | T::Const(_) | T::Slot(_) => true,
    }
}

// TRLC-LINKS: REQ-TC-863
/// [`fits`] for the stores of `chain`.
fn chain_fits(chain: &[(T, T)], left: &mut usize) -> bool {
    chain.iter().all(|(a, v)| fits(a, left) && fits(v, left))
}

// TRLC-LINKS: REQ-TC-863
/// The load of address `a` that may see the stores of `chain`, within the budget.
fn carried(chain: &[(T, T)], a: T) -> Result<T, String> {
    match chain_fits(chain, &mut CHAIN_NODES.clone()) {
        true => Ok(T::Load(chain.to_vec(), Box::new(a))),
        false => Err("the stores a load may see are too many terms".into()),
    }
}

#[derive(Clone, Default)]
struct Mem(Vec<(T, T)>);

impl Mem {
    // TRLC-LINKS: REQ-TC-147
    fn store(&mut self, a: T, v: T) {
        let a = at(&a, 0);
        let mut k = self.0.len();
        while k > 0 {
            let (pa, _) = &self.0[k - 1];
            // Only stores to other words lie between: this one is overwritten.
            if same(pa, &a) {
                self.0[k - 1].1 = v;
                return;
            }
            if disjoint(pa, &a) && *pa > a {
                k -= 1;
                continue;
            }
            break;
        }
        self.0.insert(k, (a, v));
    }
    // TRLC-LINKS: REQ-TC-147, REQ-TC-863
    /// The word at `a`: the value of the last store to it, or a load that carries the
    /// stores it may see; an error when those are more than [`CHAIN_NODES`] term nodes.
    fn load(&self, a: T) -> Result<T, String> {
        let a = at(&a, 0);
        for k in (0..self.0.len()).rev() {
            let (pa, v) = &self.0[k];
            if same(pa, &a) {
                return Ok(v.clone());
            }
            if !disjoint(pa, &a) {
                return carried(&self.0[..=k], a);
            }
        }
        Ok(T::Load(Vec::new(), Box::new(a)))
    }
}

#[derive(Clone)]
struct State {
    regs: BTreeMap<Loc, T>,
    mem: Mem,
    /// MODE1 broadcast bits in effect.
    mask: u32,
    /// Default for unknown locations: `In` (original side and code before the loop) or
    /// `Unk` (SIMD side at the header, outside the relation).
    unknown_is_in: bool,
    /// Words of the invariant pool (slot, word): written before the loop only.
    pool: BTreeMap<(u32, i64), T>,
    /// Symbolic ALU flags (`ASTATx` / `ASTATy`) per PE lane.
    flags_alu: [Option<T>; 2],
    /// Symbolic shifter flags (`SZ`) per PE lane.
    flags_shf: [Option<T>; 2],
}

/// The value of a modify register with a fixed value by the ABI (M5/M13 = 0, M6/M14 = 1,
/// M7/M15 = -1).
// TRLC-LINKS: REQ-TC-147
fn fixed_m(r: Reg) -> Option<T> {
    match r {
        Reg::M(5 | 13) => Some(T::Const(0)),
        Reg::M(6 | 14) => Some(T::Const(1)),
        Reg::M(7 | 15) => Some(T::Const(-1)),
        _ => None,
    }
}

impl State {
    /// A state with no register or memory known; `unknown_is_in` as the field.
    // TRLC-LINKS: REQ-TC-147
    fn fresh(unknown_is_in: bool) -> State {
        State {
            regs: BTreeMap::new(),
            mem: Mem::default(),
            mask: 0,
            unknown_is_in,
            pool: BTreeMap::new(),
            flags_alu: [None, None],
            flags_shf: [None, None],
        }
    }
    // TRLC-LINKS: REQ-TC-597
    fn flag_for(&self, y: bool, cc: Cc) -> Result<T, String> {
        let slot = if matches!(cc, Cc::Sz | Cc::NotSz) {
            &self.flags_shf[y as usize]
        } else {
            &self.flags_alu[y as usize]
        };
        slot.clone()
            .ok_or_else(|| format!("undefined flags for condition {:?}", cc))
    }
    // TRLC-LINKS: REQ-TC-147
    fn get(&self, l: Loc) -> T {
        if let Some(t) = fixed_m(l.1) {
            return t;
        }
        match self.regs.get(&l) {
            Some(t) => t.clone(),
            None if self.unknown_is_in && !l.0 => T::In(l.1),
            None => T::Unk(l.0, l.1),
        }
    }
    fn set(&mut self, l: Loc, t: T) {
        self.regs.insert(l, t);
    }
}

// TRLC-LINKS: REQ-TC-147, REQ-TC-382
/// The key, destination and operands of a computation the validator models as a function of
/// its operands. `Rx + Ry + CI` and `Rx - Ry + CI - 1` also read the carry of the PE's ASTAT
/// (PGR 11-5, 11-6), which the terms do not carry: refused.
fn op_key(c: &Comp) -> Option<(String, Reg, Vec<Reg>)> {
    match c {
        Comp::Op2(Op2::AddCi | Op2::SubCi, ..) => None,
        Comp::Op2(op, d, a, b) => Some((format!("{:?}", op), *d, vec![*a, *b])),
        Comp::Op1(op, d, a) => Some((format!("{:?}", op), *d, vec![*a])),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-147
/// Address and pointer update of an access, on lane `x` registers (DAG registers are read
/// from the R side: the DAGs are shared).
fn address(st: &State, a: &Addr) -> Result<(T, Option<(Reg, T)>), String> {
    let num = |m: &Reg| match st.get((false, *m)) {
        T::Const(n) => Ok(n),
        t => Err(format!(
            "modify register {:?} not a known constant: {:?}",
            m, t
        )),
    };
    Ok(match a {
        Addr::Off(p, o) => (at(&st.get((false, *p)), *o as i64), None),
        Addr::PostImm(p, c) => {
            let b = st.get((false, *p));
            (at(&b, 0), Some((*p, at(&b, *c as i64))))
        }
        Addr::Post(p, m) => {
            let b = st.get((false, *p));
            (at(&b, 0), Some((*p, at(&b, num(m)?))))
        }
        Addr::Slot(s, o) => (T::At(Box::new(T::Slot(*s)), *o as i64), None),
        Addr::PreM(b, i) => (sum(&st.get((false, *b)), &st.get((false, *i))), None),
        _ => return Err(format!("address form {:?}", a)),
    })
}

// TRLC-LINKS: REQ-TC-353
/// The address `a + b` of a pre-modify access: constant parts folded into the offset, the
/// rest an uninterpreted sum (operands in a fixed order: the sum commutes).
fn sum(a: &T, b: &T) -> T {
    let ((x, o), (y, p)) = (split(a), split(b));
    match (x, y) {
        (T::Const(c), t) | (t, T::Const(c)) => at(&t, c + o + p),
        (x, y) => {
            let mut v = vec![x, y];
            v.sort();
            T::At(Box::new(T::Op("+".into(), v)), o + p)
        }
    }
}

fn base(a: &Addr) -> Option<Reg> {
    match a {
        Addr::Off(p, _) | Addr::Post(p, _) | Addr::PostImm(p, _) | Addr::PreM(p, _) => Some(*p),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-147
/// The pool word an address names, if it is one.
fn pool_word(a: &T) -> Option<(u32, i64)> {
    match split(a) {
        (T::Slot(s), o) => Some((s, o)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-147
/// A store of register `r` to `a` (both lanes' words in SIMD mode), for [`step`].
fn store(st: &mut State, (r, a): (Reg, &Addr), simd: bool) -> Result<(), String> {
    let (ad, upd) = address(st, a)?;
    let v = st.get((false, r));
    if let Some(w) = pool_word(&ad) {
        // Only the SISD code before the loop fills the pool (its state is `In`-based).
        if simd || !st.unknown_is_in || upd.is_some() {
            return Err("store to the invariant pool in the loop".into());
        }
        st.pool.insert(w, v);
        return Ok(());
    }
    st.mem.store(ad.clone(), v);
    if simd {
        let w = st.get((true, r));
        st.mem.store(at(&ad, 1), w);
    }
    if let Some((p, n)) = upd {
        st.set((false, p), n);
    }
    Ok(())
}

/// Whether a load through `a` (from PM when `pm`) is a broadcast load: I1 from DM with
/// BDCST1, or I9 from PM with BDCST9 (PGR 6-28).
// TRLC-LINKS: REQ-TC-147
fn broadcast(st: &State, a: &Addr, pm: bool) -> bool {
    match (base(a), pm) {
        (Some(Reg::I(1)), false) => st.mask & BDCST1 != 0,
        (Some(Reg::I(9)), true) => st.mask & BDCST9 != 0,
        _ => false,
    }
}

/// The word at address `a`: from the invariant pool or from memory.
// TRLC-LINKS: REQ-TC-147
fn word(st: &State, a: &T) -> Result<T, String> {
    match pool_word(a) {
        Some(w) => st
            .pool
            .get(&w)
            .cloned()
            .ok_or_else(|| format!("pool word {:?} not written", w)),
        None => st.mem.load(a.clone()),
    }
}

/// Symbolic execution of the instructions of `mf`; `simd`: both lanes.
#[derive(Clone, Copy)]
struct Exec<'a> {
    mf: &'a MFunc,
    simd: bool,
}

impl Exec<'_> {
    /// The lanes a computation runs in.
    // TRLC-LINKS: REQ-TC-147
    fn lanes(self) -> &'static [bool] {
        if self.simd {
            &[false, true]
        } else {
            &[false]
        }
    }

    /// Whether `r` is a data register.
    // TRLC-LINKS: REQ-TC-147
    fn data(self, r: Reg) -> bool {
        self.mf.class_of(r) == Some(Class::R)
    }

    /// One instruction.
    // TRLC-LINKS: REQ-TC-147
    fn step(self, st: &mut State, mi: &MI) -> Result<(), String> {
        match mi {
            MI::Loc(..) | MI::Nop | MI::Use(_) => Ok(()),
            MI::Comp(cc, c) => self.comp_cond(st, *cc, c),
            MI::Ld(PX, _, a) => load_long(st, a),
            MI::St(PX, _, a) => store_long(st, a),
            MI::Ld(r, pm, a) => self.load(st, (*r, *pm, a)),
            MI::St(r, _, a) => store(st, (*r, a), self.both(*r)),
            m => self.step_move(st, m),
        }
    }

    // TRLC-LINKS: REQ-TC-1605
    /// Whether an access of `r` also moves the next word for PEy: in SIMD mode, unless `r`
    /// holds a 40-bit word (only the explicit access happens, PGR 7-44).
    fn both(self, r: Reg) -> bool {
        self.simd && !self.mf.is_wide(r)
    }

    /// Register moves and immediates ([`Exec::step`]).
    // TRLC-LINKS: REQ-TC-147
    fn step_move(self, st: &mut State, mi: &MI) -> Result<(), String> {
        match mi {
            MI::Mov(None, d, s) => self.mov(st, *d, *s),
            MI::Mov(Some(cc), d, s) => return self.mov_cond(st, *cc, (*d, *s)),
            MI::Li(d, crate::mir::Imm::Num(n)) => self.li(st, *d, *n),
            MI::Modify(d, s, c) => {
                let v = at(&st.get((false, *s)), *c as i64);
                st.set((false, *d), v);
            }
            MI::SlotAddr(d, s, o) => st.set((false, *d), T::At(Box::new(T::Slot(*s)), *o as i64)),
            m => return self.step_mode(st, m),
        }
        Ok(())
    }

    /// An immediate load: in SIMD mode a data register's PEy complement takes the value too
    /// (PGR 3-40; type 17 in SIMD mode, the sharc simulator's exec_load_imm).
    // TRLC-LINKS: REQ-TC-147, REQ-TC-381
    fn li(self, st: &mut State, d: Reg, n: u32) {
        let both = self.simd && self.data(d);
        for y in [false, true].into_iter().filter(|y| !*y || both) {
            st.set((y, d), T::Const(n as i32 as i64));
        }
    }

    /// SIMD mode changes and lane transfers ([`Exec::step`]).
    // TRLC-LINKS: REQ-TC-147
    fn step_mode(self, st: &mut State, mi: &MI) -> Result<(), String> {
        match mi {
            MI::SimdOn(copies, mask) => {
                for (d, s) in copies {
                    let v = st.get((false, *s));
                    st.set((true, *d), v);
                }
                st.mask |= mask;
            }
            MI::SimdOff(mask) => st.mask &= !mask,
            MI::FromS(d, s) => self.move_from_s(st, *d, *s),
            // `Rx <-> Sy` exchanges lanes, in either mode (PGR 9-22).
            MI::Swap(x, y) => {
                let (a, b) = (st.get((false, *x)), st.get((true, *y)));
                st.set((false, *x), b);
                st.set((true, *y), a);
            }
            m => return Err(format!("instruction {:?}", m)),
        }
        Ok(())
    }

    /// A computation (unconditional or conditional), in each lane on its own operands and
    /// flags (`ASTATx`/`ASTATy`).
    // TRLC-LINKS: REQ-TC-147, REQ-TC-597
    fn comp_cond(self, st: &mut State, cc: Option<Cc>, c: &Comp) -> Result<(), String> {
        if cc.is_none() && self.flag_only_comp(st, c) {
            return Ok(());
        }
        let (k, d, us) = op_key(c).ok_or_else(|| format!("computation {:?}", c))?;
        let comm = matches!(c, Comp::Op2(op, ..) if crate::slpblock::commutes(op));
        let fw = crate::sched::flags_written(&MI::Comp(None, c.clone()));
        for &y in self.lanes() {
            let mut args: Vec<T> = us.iter().map(|u| st.get((y, *u))).collect();
            if comm {
                // Either operand order gives the same word (slpblock::commutes).
                args.sort();
            }
            let res = T::Op(k.clone(), args.clone());
            let cond_t = match cc {
                Some(c) => Some(T::Op(format!("Cc:{c:?}"), vec![st.flag_for(y, c)?])),
                None => None,
            };
            let val = match &cond_t {
                Some(ct) => T::Op("Select".into(), vec![ct.clone(), res, st.get((y, d))]),
                None => res,
            };
            st.set((y, d), val);
            update_flags(st, y, (fw, &k, &args, cond_t.as_ref()));
        }
        Ok(())
    }

    /// Flag-setting compare/bit-test computations (`COMP`, `COMPU`, `FCOMP`, `BTST`).
    // TRLC-LINKS: REQ-TC-597
    fn flag_only_comp(self, st: &mut State, c: &Comp) -> bool {
        let (shf, tag, ops): (bool, String, Vec<Reg>) = match c {
            Comp::Comp(a, b) => (false, "Comp".into(), vec![*a, *b]),
            Comp::CompU(a, b) => (false, "CompU".into(), vec![*a, *b]),
            Comp::FComp(a, b) => (false, "FComp".into(), vec![*a, *b]),
            Comp::Btst(a, imm) => (true, format!("Btst:{imm}"), vec![*a]),
            _ => return false,
        };
        for &y in self.lanes() {
            let args: Vec<T> = ops.iter().map(|u| st.get((y, *u))).collect();
            let ft = Some(T::Op(tag.clone(), args));
            if shf {
                st.flags_shf[y as usize] = ft;
            } else {
                st.flags_alu[y as usize] = ft;
            }
        }
        true
    }

    /// Conditional data-register move `IF cc Rd = Rs` (per-PE condition in SIMD mode, PGR
    /// table 4-50).
    // TRLC-LINKS: REQ-TC-597
    fn mov_cond(self, st: &mut State, cc: Cc, (d, s): (Reg, Reg)) -> Result<(), String> {
        if !self.data(d) || !self.data(s) {
            return Err(format!(
                "conditional move on non-data regs {:?} = {:?}",
                d, s
            ));
        }
        for &y in self.lanes() {
            let ct = T::Op(format!("Cc:{cc:?}"), vec![st.flag_for(y, cc)?]);
            let val = T::Op("Select".into(), vec![ct, st.get((y, s)), st.get((y, d))]);
            st.set((y, d), val);
        }
        Ok(())
    }

    /// `d = s` (type 5). In SIMD mode a data destination's complement takes the complement of
    /// the source, or the source itself when it has none (a DAG or system register, PGR tables
    /// 4-40..4-44); a destination without a complement is written in PEx only.
    // TRLC-LINKS: REQ-TC-147, REQ-TC-381
    fn mov(self, st: &mut State, d: Reg, s: Reg) {
        // A transfer with PX keeps the 40 bits of a data register and no more of PX: a
        // register stored through PX and loaded again is itself, PX through a register is not.
        let x = match (d == PX, s == PX) {
            (true, false) => T::Op("px".into(), vec![st.get((false, s))]),
            (false, true) => undo("f40", "px", st.get((false, s))),
            _ => st.get((false, s)),
        };
        if self.simd && self.data(d) {
            let y = if self.data(s) {
                st.get((true, s))
            } else {
                x.clone()
            };
            st.set((true, d), y);
        }
        st.set((false, d), x);
    }

    /// A load of register `r` from `a` (from PM when `pm`).
    // TRLC-LINKS: REQ-TC-147
    fn load(self, st: &mut State, (r, pm, a): (Reg, bool, &Addr)) -> Result<(), String> {
        let (ad, upd) = address(st, a)?;
        let bd = broadcast(st, a, pm);
        let v = word(st, &ad)?;
        st.set((false, r), v.clone());
        // (a 40-bit word reaches both elements only when broadcast, PGR figure 7-26)
        if self.both(r) || bd {
            // PEy: the next word, or the same one when broadcast (also in SISD, PGR 6-28).
            let w = if bd { v } else { word(st, &at(&ad, 1))? };
            st.set((true, r), w);
        }
        if let Some((p, n)) = upd {
            st.set((false, p), n);
        }
        Ok(())
    }

    /// `Rd = Ss`: in SIMD mode the complement transfer happens too: PEy's `d` takes PEx's
    /// `s` (data registers only, PGR 2-6).
    // TRLC-LINKS: REQ-TC-147
    fn move_from_s(self, st: &mut State, d: Reg, s: Reg) {
        let (x, y) = (st.get((false, s)), st.get((true, s)));
        st.set((false, d), y);
        if self.simd && self.data(d) {
            st.set((true, d), x);
        }
    }

    // TRLC-LINKS: REQ-TC-147
    fn run(self, st: &mut State, code: &[MI]) -> Result<(), String> {
        for mi in code {
            self.step(st, mi)?;
        }
        Ok(())
    }
}

// TRLC-LINKS: REQ-TC-597
/// Updates symbolic ALU / shifter flags of lane `y` after a computation (`cond_t` `Some`:
/// conditional computation updates flags only when its condition holds).
fn update_flags(st: &mut State, y: bool, (fw, k, args, cond_t): (&[u8], &str, &[T], Option<&T>)) {
    let apply = |slot: &mut Option<T>| {
        let new_f = T::Op(format!("Flags:{k}"), args.to_vec());
        *slot = match cond_t {
            Some(ct) => slot
                .clone()
                .map(|old| T::Op("Select".into(), vec![ct.clone(), new_f, old])),
            None => Some(new_f),
        };
    };
    if fw.contains(&crate::sched::FLAG_ALU) {
        apply(&mut st.flags_alu[y as usize]);
    }
    if fw.contains(&crate::sched::FLAG_SHF) {
        apply(&mut st.flags_shf[y as usize]);
    }
}

// TRLC-LINKS: REQ-TC-147
/// A relation candidate at the loop header: an original register's value, a constant, or
/// (in PEx) the invariant pool's address.
fn candidate(pey: bool, v: &T) -> bool {
    matches!(v, T::In(_) | T::Const(_)) || (!pey && pool_word(v).is_some())
}

/// The code of a lane-paired loop: the original body, and the SIMD body with the code that
/// enters (`prologue`, ending in `SimdOn`) and leaves (`epilogue`, with `SimdOff`) it.
#[derive(Debug)]
pub struct LoopCode<'a> {
    pub before: &'a [MI],
    pub prologue: &'a [MI],
    pub after: &'a [MI],
    pub epilogue: &'a [MI],
}

/// What the prologue leaves at the loop header for the SIMD side: the broadcast bits and
/// the invariant pool.
struct Header {
    mask: u32,
    pool: BTreeMap<(u32, i64), T>,
}

impl Header {
    /// The SIMD-side state at the loop header under relation `rel`.
    // TRLC-LINKS: REQ-TC-147
    fn state(&self, rel: &BTreeMap<Loc, T>) -> State {
        let mut a = State::fresh(false);
        a.mask = self.mask;
        a.pool = self.pool.clone();
        for (l, v) in rel {
            a.set(*l, v.clone());
        }
        a
    }
}

// TRLC-LINKS: REQ-TC-1605
/// Whether `mi` moves a 40-bit value to or from memory: a native word or the long word of PX.
fn moves_40(mf: &MFunc, mi: &MI) -> bool {
    matches!(mi, MI::Ld(r, ..) | MI::St(r, ..) if *r == PX || mf.is_wide(*r))
}

/// The registers the loop code and the exit mention.
// TRLC-LINKS: REQ-TC-147
fn loop_regs(code: &LoopCode, live_after: &BTreeSet<Reg>) -> BTreeSet<Reg> {
    let all = code.before.iter().chain(code.after);
    let mut regs: BTreeSet<Reg> = BTreeSet::new();
    for mi in all.chain(code.prologue).chain(code.epilogue) {
        let (d, u) = mi.defs_uses();
        regs.extend(d.into_iter().chain(u));
    }
    regs.extend(live_after.iter().copied());
    regs
}

/// The candidate relation: what the prologue establishes in either lane of `regs`.
// TRLC-LINKS: REQ-TC-147
fn candidates(pre: &State, regs: &BTreeSet<Reg>) -> BTreeMap<Loc, T> {
    regs.iter()
        .flat_map(|r| [(false, *r), (true, *r)])
        .filter_map(|l| {
            let v = pre.get(l);
            candidate(l.0, &v).then_some((l, v))
        })
        .collect()
}

/// One iteration of both bodies from relation `rel`: the locations it does not
/// re-establish, or an error when memory differs.
// TRLC-LINKS: REQ-TC-147
fn not_inductive(
    (mf, code): (&MFunc, &LoopCode),
    hd: &Header,
    rel: &BTreeMap<Loc, T>,
) -> Result<Vec<Loc>, String> {
    let mut a = hd.state(rel);
    let mut b = State::fresh(true);
    Exec { mf, simd: false }.run(&mut b, code.before)?;
    Exec { mf, simd: true }.run(&mut a, code.after)?;
    if a.mem.0 != b.mem.0 {
        return Err(format!(
            "memory differs after an iteration:\n  original {:?}\n  SIMD {:?}",
            b.mem.0, a.mem.0
        ));
    }
    let expect = |t: &T| match t {
        T::In(r) => b.get((false, *r)),
        t => t.clone(),
    };
    Ok(rel
        .iter()
        .filter(|(l, t)| a.get(**l) != expect(t))
        .map(|(l, _)| *l)
        .collect())
}

// TRLC-LINKS: REQ-TC-147, REQ-TC-380
/// The code around the loop (`what`) may fill the invariant pool but store nowhere else: the
/// relation assumes memory equal at the header and compares it only over the iterations.
fn no_stores(what: &str, st: &State) -> Result<(), String> {
    match st.mem.0.first() {
        Some((a, _)) => Err(format!("the {} stores to {:?}", what, a)),
        None => Ok(()),
    }
}

/// At the exit: the epilogue, from state `a`, gives every live register its original value
/// and leaves broadcast mode; it stores nowhere ([`no_stores`]).
// TRLC-LINKS: REQ-TC-147, REQ-TC-380
fn check_exit(
    (mf, epilogue): (&MFunc, &[MI]),
    mut a: State,
    live_after: &BTreeSet<Reg>,
) -> Result<(), String> {
    Exec { mf, simd: false }.run(&mut a, epilogue)?;
    no_stores("epilogue", &a)?;
    if a.mask != 0 {
        return Err("broadcast mode left on after the loop".into());
    }
    let fixed = |r: &&Reg| matches!(r, Reg::M(5..=7) | Reg::M(13..=15));
    for r in live_after.iter().filter(|r| !fixed(r)) {
        let v = a.get((false, *r));
        if v != T::In(*r) {
            return Err(format!("{:?} after the loop: {:?}", r, v));
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-147, REQ-TC-241, REQ-TC-380
/// Checks that `prologue; DO { after } ; epilogue` (the body in SIMD mode, which the
/// prologue's `SimdOn` enters and the epilogue's `SimdOff` leaves) equals `DO { before }`
/// for every trip count of at least 1, for the registers in `live_after` and memory.
pub fn check_loop(mf: &MFunc, code: &LoopCode, live_after: &BTreeSet<Reg>) -> Result<(), String> {
    // Candidate relation: what the prologue establishes, from the common pre-loop state.
    let mut pre = State::fresh(true);
    Exec { mf, simd: false }.run(&mut pre, code.prologue)?;
    no_stores("prologue", &pre)?;
    let regs = loop_regs(code, live_after);
    set_roots(mf, &regs, code.before.iter().any(|m| moves_40(mf, m)));
    let mut rel = candidates(&pre, &regs);
    let hd = Header {
        mask: pre.mask,
        pool: pre.pool,
    };
    // Houdini: drop what one iteration does not re-establish.
    loop {
        let drop = not_inductive((mf, code), &hd, &rel)?;
        if drop.is_empty() {
            break;
        }
        for l in drop {
            rel.remove(&l);
        }
    }
    // Exit: from the relation state, the epilogue gives every live register its value.
    check_exit((mf, code.epilogue), hd.state(&rel), live_after)
}

/// Runs straight-line code with SIMD regions (from `SimdOn` to `SimdOff`) on state `a`; it
/// must leave SIMD mode.
// TRLC-LINKS: REQ-TC-175
fn run_regions(mf: &MFunc, a: &mut State, code: &[MI]) -> Result<(), String> {
    let mut simd = false;
    for mi in code {
        let ex = Exec {
            mf,
            simd: simd && !matches!(mi, MI::SimdOff(_)),
        };
        ex.step(a, mi)?;
        match mi {
            MI::SimdOn(..) => simd = true,
            MI::SimdOff(_) => simd = false,
            _ => {}
        }
    }
    if simd || a.mask != 0 {
        return Err("SIMD mode left on".into());
    }
    Ok(())
}

/// Straight-line code and its SIMD form ([`check_straight`]): the original operations of both
/// lanes in program order, and the code replacing them.
#[derive(Debug)]
pub struct StraightCode<'a> {
    pub before: &'a [MI],
    pub after: &'a [MI],
}

// TRLC-LINKS: REQ-TC-175
/// Checks that the straight-line code `after` (SISD code, a SIMD region from `SimdOn` to
/// `SimdOff`, read-backs; [`crate::slpblock`]) equals `before` (the original operations of
/// both lanes in program order) from any common state: the same memory, and the same value
/// in every register of `live_after`. PEy halves start unknown, so a region that reads one it
/// did not set is refused.
pub fn check_straight(
    mf: &MFunc,
    code: &StraightCode,
    live_after: &BTreeSet<Reg>,
) -> Result<(), String> {
    let StraightCode { before, after } = *code;
    let (mut a, mut b) = (State::fresh(true), State::fresh(true));
    seed_unique_consts(mf, before, (&mut a, &mut b));
    Exec { mf, simd: false }.run(&mut b, before)?;
    run_regions(mf, &mut a, after)?;
    if a.mem.0 != b.mem.0 {
        return Err(format!(
            "memory differs:\n  original {:?}\n  SIMD {:?}",
            b.mem.0, a.mem.0
        ));
    }
    match live_after
        .iter()
        .find(|r| a.get((false, **r)) != b.get((false, **r)))
    {
        Some(r) => Err(format!("{:?} differs after the region", r)),
        None => Ok(()),
    }
}

// TRLC-LINKS: REQ-TC-175
/// Seeds virtual registers defined once in `mf` by a plain numeric `MI::Li` outside `before`
/// to their constant term on both sides so in-SIMD immediate broadcasts validate soundly.
fn seed_unique_consts(mf: &MFunc, before: &[MI], (a, b): (&mut State, &mut State)) {
    let counts = virtual_def_counts(mf);
    let before_defs: BTreeSet<Reg> = before.iter().flat_map(|m| m.defs_uses().0).collect();
    for (r, n) in unique_numeric_imms(mf, &counts) {
        if !before_defs.contains(&r) {
            let t = T::Const(n as i32 as i64);
            a.set((false, r), t.clone());
            b.set((false, r), t);
        }
    }
}

// TRLC-LINKS: REQ-TC-175
fn virtual_def_counts(mf: &MFunc) -> BTreeMap<Reg, usize> {
    let mut counts = BTreeMap::new();
    for d in mf.insts.iter().flat_map(|mi| mi.defs_uses().0) {
        if d.is_virtual() {
            *counts.entry(d).or_insert(0) += 1;
        }
    }
    counts
}

// TRLC-LINKS: REQ-TC-175
fn unique_numeric_imms(mf: &MFunc, counts: &BTreeMap<Reg, usize>) -> Vec<(Reg, u32)> {
    mf.insts
        .iter()
        .filter_map(|mi| match mi {
            MI::Li(r, crate::mir::Imm::Num(n)) if r.is_virtual() && counts.get(r) == Some(&1) => {
                Some((*r, *n))
            }
            _ => None,
        })
        .collect()
}

/// The registers live into any of the blocks `succs`.
// TRLC-LINKS: REQ-TC-147
fn live_into(succs: &[usize], live_in: &[BTreeSet<Reg>]) -> BTreeSet<Reg> {
    succs
        .iter()
        .flat_map(|s| live_in[*s].iter().copied())
        .collect()
}

/// Registers live right after instruction `k` (backward data flow over [`crate::regalloc::cfg`]).
// TRLC-LINKS: REQ-TC-147
pub fn live_after(mf: &MFunc, k: usize) -> BTreeSet<Reg> {
    let g = crate::regalloc::cfg(mf);
    let nb = g.blocks.len();
    let mut live_in: Vec<BTreeSet<Reg>> = vec![BTreeSet::new(); nb];
    let block_of = |i: usize| g.blocks.iter().position(|(s, e)| *s <= i && i < *e);
    let transfer = |b: usize, out: &BTreeSet<Reg>, from: usize| -> BTreeSet<Reg> {
        let mut l = out.clone();
        let (s, e) = g.blocks[b];
        for i in (s.max(from)..e).rev() {
            let (d, u) = mf.insts[i].defs_uses();
            for r in d {
                l.remove(&r);
            }
            l.extend(u);
        }
        l
    };
    let mut changed = true;
    while changed {
        changed = false;
        for b in (0..nb).rev() {
            let l = transfer(b, &live_into(&g.succs[b], &live_in), 0);
            changed |= l != live_in[b];
            live_in[b] = l;
        }
    }
    let Some(b) = block_of(k) else {
        return BTreeSet::new();
    };
    transfer(b, &live_into(&g.succs[b], &live_in), k + 1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::Op1;

    fn r_func(n: usize) -> (MFunc, Vec<Reg>) {
        let mut mf = MFunc::default();
        let regs = (0..n).map(|_| mf.vreg(Class::R)).collect();
        (mf, regs)
    }

    // TRLC-LINKS: REQ-TC-863
    /// Stores and loads in turn through two bases not known to be apart: every load
    /// carries the stores before it and is stored itself, so the terms double. The
    /// memory refuses the load whose stores exceed the budget (and the ones before it
    /// stay small enough to build).
    #[test]
    fn a_chain_beyond_the_budget_is_refused() {
        let (_, regs) = r_func(2);
        let (p, q) = (T::In(regs[0]), T::In(regs[1]));
        let mut mem = Mem::default();
        let mut steps = 0;
        let refused = loop {
            let v = match mem.load(at(&q, steps)) {
                Ok(v) => v,
                Err(why) => break why,
            };
            mem.store(at(&p, steps), v.clone());
            mem.store(at(&q, steps + 100), v);
            steps += 1;
            assert!(steps < 64, "the terms double per step");
        };
        assert!(refused.contains("too many terms"), "{refused}");
        assert!(steps > 4, "small chains are loaded: {steps}");
    }

    // TRLC-LINKS: REQ-TC-597
    #[test]
    fn check_straight_accepts_per_pe_conditional_select() {
        let (mf, r) = r_func(8);
        let (a0, b0, d0, a1, b1, d1) = (r[0], r[1], r[2], r[3], r[4], r[5]);
        let before = vec![
            MI::Mov(None, d0, a0),
            MI::Comp(None, Comp::FComp(a0, b0)),
            MI::Mov(Some(Cc::Lt), d0, b0),
            MI::Mov(None, d1, a1),
            MI::Comp(None, Comp::FComp(a1, b1)),
            MI::Mov(Some(Cc::Lt), d1, b1),
        ];
        let after = vec![
            MI::SimdOn(vec![(a0, a1), (b0, b1)], 0),
            MI::Mov(None, d0, a0),
            MI::Comp(None, Comp::FComp(a0, b0)),
            MI::Mov(Some(Cc::Lt), d0, b0),
            MI::SimdOff(0),
            MI::FromS(d1, d0),
        ];
        let live = BTreeSet::from([d0, d1]);
        let code = StraightCode {
            before: &before,
            after: &after,
        };
        assert!(check_straight(&mf, &code, &live).is_ok());
    }

    // TRLC-LINKS: REQ-TC-597
    #[test]
    fn check_straight_rejects_clobbered_and_undefined_flags() {
        let (mf, r) = r_func(8);
        let (a0, b0, d0, a1, b1, d1, t0) = (r[0], r[1], r[2], r[3], r[4], r[5], r[6]);
        let before = vec![
            MI::Mov(None, d0, a0),
            MI::Comp(None, Comp::FComp(a0, b0)),
            MI::Mov(Some(Cc::Lt), d0, b0),
            MI::Mov(None, d1, a1),
            MI::Comp(None, Comp::FComp(a1, b1)),
            MI::Mov(Some(Cc::Lt), d1, b1),
        ];
        // Clobbered ALU flags between FComp and IF LT.
        let clobbered = vec![
            MI::SimdOn(vec![(a0, a1), (b0, b1)], 0),
            MI::Mov(None, d0, a0),
            MI::Comp(None, Comp::FComp(a0, b0)),
            MI::Comp(None, Comp::Op1(Op1::Pass, t0, b0)),
            MI::Mov(Some(Cc::Lt), d0, b0),
            MI::SimdOff(0),
            MI::FromS(d1, d0),
        ];
        let live = BTreeSet::from([d0, d1]);
        let code = StraightCode {
            before: &before,
            after: &clobbered,
        };
        assert!(check_straight(&mf, &code, &live).is_err());

        // Conditional move reading undefined pre-region flags must be rejected.
        let undef = vec![MI::Mov(Some(Cc::Lt), d0, b0)];
        let bad = StraightCode {
            before: &undef,
            after: &undef,
        };
        assert!(check_straight(&mf, &bad, &BTreeSet::from([d0])).is_err());
    }

    /// Registers of a loop of two channels: the pointers `p` and `q` (lane 0's and lane
    /// 1's), the coefficient pointer `k`, and the 40-bit registers `[a, b, c, d, t, g]`.
    fn stereo_func() -> (MFunc, [Reg; 3], [Reg; 6]) {
        let mut mf = MFunc::default();
        let ptrs = [(); 3].map(|()| mf.vreg(Class::I1));
        let vals = [(); 6].map(|()| mf.vreg(Class::R));
        for v in vals {
            if let Reg::V(n) = v {
                mf.wide.insert(n);
            }
        }
        (mf, ptrs, vals)
    }

    fn fmul(d: Reg, a: Reg, b: Reg) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FMul, d, a, b))
    }

    /// Whether the paired pass `after` (with `mask` of broadcast bits, the prologue
    /// `setup`) is accepted for the pass `before`.
    fn accepted(mf: &MFunc, (before, after): (&[MI], &[MI]), (setup, mask): (&[MI], u32)) -> bool {
        let mut prologue = setup.to_vec();
        prologue.push(MI::SimdOn(Vec::new(), mask));
        let code = LoopCode {
            before,
            prologue: &prologue,
            after,
            epilogue: &[MI::SimdOff(mask)],
        };
        check_loop(mf, &code, &BTreeSet::new()).is_ok()
    }

    // TRLC-LINKS: REQ-TC-1605
    /// A native 40-bit word moves by the explicit access only (PGR 7-44): PEy's value is
    /// loaded and exchanged into its lane, and exchanged back to be stored. A pass that
    /// takes PEy's value from the one load, as a 32-bit access would give it, is refused,
    /// and so is one that stores PEx's value twice.
    #[test]
    fn native_words_move_one_a_time_in_simd_mode() {
        let (mf, [p, q, _], [a, b, c, d, t, _]) = stereo_func();
        let (ld, st) = (
            |r, p, o| MI::Ld(r, false, Addr::Off(p, o)),
            |r, p, o| MI::St(r, false, Addr::Off(p, o)),
        );
        let step = [MI::Modify(p, p, 2), MI::Modify(q, q, 2)];
        let pass = |ops: &[MI]| [ops, &step[..]].concat();
        let before = pass(&[
            ld(a, p, 0),
            ld(b, q, 0),
            fmul(c, a, a),
            fmul(d, b, b),
            st(c, p, 1),
            st(d, q, 1),
        ]);
        let load = [ld(a, p, 0), ld(t, q, 0), MI::Swap(t, a), fmul(c, a, a)];
        let good = pass(&[&load[..], &[st(c, p, 1), MI::Swap(c, c), st(c, q, 1)]].concat());
        let one_load = pass(&[
            ld(a, p, 0),
            fmul(c, a, a),
            st(c, p, 1),
            MI::Swap(c, c),
            st(c, q, 1),
        ]);
        let one_value = pass(&[&load[..], &[st(c, p, 1), st(c, q, 1)]].concat());
        let ok = |after: &[MI]| accepted(&mf, (&before, after), (&[], 0));
        assert_eq!(
            [ok(&good), ok(&one_load), ok(&one_value)],
            [true, false, false]
        );
    }

    // TRLC-LINKS: REQ-TC-1602, REQ-TC-1605
    /// A native 40-bit word loaded through I1 with BDCST1 set reaches both elements
    /// (PGR figure 7-26); through another pointer, or without the bit, PEx only.
    #[test]
    fn a_broadcast_load_of_a_native_word_fills_both_elements() {
        let (mf, [p, q, k], [a, b, c, d, t, g]) = stereo_func();
        let (ld, st) = (
            |r, p, o| MI::Ld(r, false, Addr::Off(p, o)),
            |r, p, o| MI::St(r, false, Addr::Off(p, o)),
        );
        let i1 = Reg::I(1);
        let before = [
            ld(g, k, 0),
            ld(a, p, 0),
            ld(b, q, 0),
            fmul(c, a, g),
            fmul(d, b, g),
            st(c, p, 1),
            st(d, q, 1),
        ];
        let after = |kp: Reg| {
            vec![
                ld(g, kp, 0),
                ld(a, p, 0),
                ld(t, q, 0),
                MI::Swap(t, a),
                fmul(c, a, g),
                st(c, p, 1),
                MI::Swap(c, c),
                st(c, q, 1),
            ]
        };
        let setup = [MI::Mov(None, i1, k)];
        let through_i1 = accepted(&mf, (&before, &after(i1)), (&setup, BDCST1));
        let no_bit = accepted(&mf, (&before, &after(i1)), (&setup, 0));
        let other_pointer = accepted(&mf, (&before, &after(k)), (&[], BDCST1));
        assert_eq!([through_i1, no_bit, other_pointer], [true, false, false]);
    }

    // TRLC-LINKS: REQ-TC-1602, REQ-TC-1605
    /// The long word of the default form goes through the one PX: `Rx = PX` fills both
    /// elements (PGR table 4-43), `PX = Rx` reads PEx (table 4-44). PEy's value is stored
    /// after an exchange; without it PEx's value would be stored twice.
    #[test]
    fn long_words_move_through_the_one_px() {
        let (mf, [p, q, _], [a, b, c, d, t, _]) = stereo_func();
        let ld = |r, p, o| [MI::Ld(PX, false, Addr::Off(p, o)), MI::Mov(None, r, PX)];
        let st = |r, p, o| [MI::Mov(None, PX, r), MI::St(PX, false, Addr::Off(p, o))];
        let before = [
            &ld(a, p, 0)[..],
            &ld(b, q, 0)[..],
            &[fmul(c, a, a), fmul(d, b, b)],
            &st(c, p, 2)[..],
            &st(d, q, 2)[..],
        ]
        .concat();
        let load = [
            &ld(a, p, 0)[..],
            &ld(t, q, 0)[..],
            &[MI::Swap(t, a), fmul(c, a, a)],
            &st(c, p, 2)[..],
        ]
        .concat();
        let good = [&load[..], &[MI::Swap(c, c)], &st(c, q, 2)[..]].concat();
        let no_exchange = [&load[..], &st(c, q, 2)[..]].concat();
        // A value both lanes read is loaded once: its transfer from PX fills both.
        let shared_before = [&ld(a, p, 0)[..], &[fmul(c, a, a), fmul(d, a, a)]].concat();
        let shared_after = [&ld(a, p, 0)[..], &[fmul(c, a, a)]].concat();
        let ok = |b: &[MI], after: &[MI]| accepted(&mf, (b, after), (&[], 0));
        assert_eq!(
            [
                ok(&before, &good),
                ok(&before, &no_exchange),
                ok(&shared_before, &shared_after)
            ],
            [true, false, true]
        );
    }

    // TRLC-LINKS: REQ-TC-1605
    /// The halves of a long word that was stored are the value again, and no other two
    /// words are; a register through PX is itself, PX through a register is not.
    #[test]
    fn long_word_terms_fold_only_their_own_halves() {
        let (v, w) = (T::Const(1), T::Const(2));
        let whole = long_word(half(&v, 0), half(&v, 1));
        let mixed = long_word(half(&v, 0), half(&w, 1));
        let px = T::Op("px".into(), vec![v.clone()]);
        let key = |t: &T| match t {
            T::Op(k, _) => k.clone(),
            _ => String::new(),
        };
        assert_eq!((whole, key(&mixed)), (v.clone(), "lw".into()));
        assert_eq!(half(&mixed, 1), half(&w, 1));
        assert_eq!(undo("f40", "px", px), v);
        assert_eq!(key(&undo("f40", "px", w)), "f40");
    }
}

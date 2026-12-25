// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Pairing the iterations of a loop that moves 40-bit values to or from memory
//! (docs/design/simd40.md, ADR-TC-SIMD40).
//!
//! A 40-bit access moves one value per instruction in SIMD mode too: in a block of 40-bit
//! words only the explicit access happens (PGR 7-44, PRM 7-29), and the long word of the
//! default form goes through the one PX register (PGR 7-48: the same in SISD and SIMD
//! mode). So the two processing elements cannot be fed two values at once. What they can do
//! at once is compute. A loop whose kernel is as long as its computations, not as its memory
//! moves, runs two iterations a pass in one of two forms, and the form is chosen by the
//! kernel the modulo scheduler plans for each ([`crate::sched::planned_len`]):
//!
//! - **lanes** (*selective vectorisation*, Larsen, Rabbah and Amarasinghe, MICRO 2005): the
//!   computations of iterations 2k and 2k + 1 run in PEx and PEy, the memory moves stay one
//!   per value. PEx's value moves as in the plain loop. PEy's is loaded into the PEx half
//!   of a temporary and exchanged into its lane (`Rt <-> Sx`, type 5, the same in both
//!   modes, PGR 2-7), and stored after an exchange brings it back. A transfer `Rx = PX` in
//!   SIMD mode fills both lanes (PX has no complement, PGR table 4-43) and `PX = Rx` reads
//!   PEx's only (table 4-44), so both forms of a 40-bit value in memory use the same
//!   exchange.
//! - **unrolled**: the body twice in SISD mode, as it is, with the registers local to an
//!   iteration renamed in the second copy. Where the additions of a float reduction may be
//!   reassociated (`-ffast-math`, [`MFunc::reassoc`]) the second copy adds into a partial
//!   sum of its own, which halves the recurrence: on SHARC+ a floating-point result takes
//!   two cycles (PRM table 4-36), so `acc = acc + t` bounds a plain loop at two cycles an
//!   iteration whatever its memory moves take.
//!
//! ```text
//! lanes:                                        unrolled:
//!     pointer tests (as crate::simd)                pairs = n >> 1;  if pairs == 0 goto tail
//!     pairs = n >> 1;  if pairs == 0 goto tail      acc2 = 0
//!     Sx = Rx (invariants), Sacc = 0                LCNTR = pairs, DO: body; body'
//!     BIT SET MODE1 PEYEN;  NOP                     acc = acc + acc2
//!     LCNTR = pairs, DO:                        tail:
//!         x = DM(0, p)        (PEx's value)         if n & 1: the body once
//!         t = DM(s, p);  t <-> S(x)
//!         computations (both elements)
//!         DM(0, q) = y;  y <-> S(y);  DM(s, q) = y
//!         MODIFY(p, 2 s);  MODIFY(q, 2 s)
//!     BIT CLR MODE1 PEYEN;  NOP
//!     acc = acc + S(acc)
//! tail:
//!     if n & 1: the body once (SISD)
//! ```
//!
//! Memory order (lanes): PEy's moves of an operation follow PEx's, and operations keep their
//! order, so iteration 2k + 1's earlier accesses run before iteration 2k's later ones (and
//! the moves of a value through PX end after its last one). Every pair of accesses whose
//! order changes and of which one is a store must touch different words: decided here for
//! one pointer, by the objects the pointers point into ([`crate::ptr_roots`]), or by a test
//! before the loop with the original loop as the fallback. The unrolled form keeps the order
//! of the source. Without reassociable additions both forms compute every value with the
//! operations of the source in their order: the results are the same bits.

use super::analyse::{analyse, is_conditional, reductions, BodyAnalysis, Reduction, PX};
use super::emit::{
    block_copies, const_trip, exact_trip, non_red_defs, used_outside, LoopSite, UNKNOWN_TRIP,
};
use super::is_r;
use crate::mir::{Addr, Cc, Class, Comp, Imm, MFunc, Op1, Op2, Reg, Sys, MI};
use std::collections::{BTreeMap, BTreeSet};

/// The two forms of a paired 40-bit loop (module doc).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Form {
    Unrolled,
    Lanes,
}

impl Form {
    // TRLC-LINKS: REQ-TC-1591
    /// The form's bit in [`MFunc::no_pair40`].
    fn bit(self) -> u8 {
        match self {
            Form::Unrolled => 1,
            Form::Lanes => 2,
        }
    }
}

/// Cycles a form must save over the loop's passes (a constant count, else
/// [`UNKNOWN_TRIP`]) to pay for its set-up: the pair count and its test, the odd-count test
/// and, for lanes, MODE1 on and off with their effect latency, the copies to PEy and the
/// pointer tests.
const SETUP_UNROLLED: i64 = 6;
const SETUP_LANES: i64 = 12;

// TRLC-LINKS: REQ-TC-1590
/// Whether `r` is PX or one of its halves.
fn px_any(r: Reg) -> bool {
    matches!(r, Reg::Sys(Sys::Px | Sys::Px1 | Sys::Px2))
}

// TRLC-LINKS: REQ-TC-1590
/// Whether `body` moves a 40-bit value to or from memory: a load or store of a 40-bit
/// register (a native word), or anything through PX. Only such bodies are paired here; every
/// other body is [`super::emit`]'s as before.
pub(super) fn is_wide_body(mf: &MFunc, body: &[MI]) -> bool {
    body.iter().any(|mi| match mi {
        MI::Ld(r, ..) | MI::St(r, ..) => px_any(*r) || mf.is_wide(*r),
        m => {
            let (d, u) = m.defs_uses();
            d.iter().chain(&u).any(|r| px_any(*r))
        }
    })
}

// TRLC-LINKS: REQ-TC-1591
/// Whether a paired kernel of `len` instructions (two iterations) against a plain one of
/// `sisd` saves more than `form`'s set-up over the loop's passes.
fn pays(form: Form, (sisd, len): (i32, i32), trip: Option<u32>) -> bool {
    let passes = i64::from(trip.unwrap_or(UNKNOWN_TRIP) / 2);
    let setup = match form {
        Form::Unrolled => SETUP_UNROLLED,
        Form::Lanes => SETUP_LANES,
    };
    let saved = i64::from(2 * sisd - len);
    saved > 0 && saved * passes >= setup
}

// TRLC-LINKS: REQ-TC-1590, REQ-TC-1593
/// The definition that can write the destination of the copy `p = x` at `j` of `ops`
/// directly: `x` is defined once in the body, by an unconditional operation that defines
/// nothing else, and read only by the copy; nothing between the two names `p`. Returns the
/// definition's index.
fn folds_into(ops: &[MI], j: usize, (p, x): (Reg, Reg)) -> Option<usize> {
    let k = (0..j).find(|&k| ops[k].defs_uses().0.contains(&x))?;
    let others = ops.iter().enumerate().filter(|(n, _)| *n != k && *n != j);
    let alone = others
        .into_iter()
        .all(|(_, m)| !names(std::slice::from_ref(m), x));
    let free = writes_only(&ops[k], x) && !names(&ops[k + 1..j], p);
    (alone && free).then_some(k)
}

// TRLC-LINKS: REQ-TC-1590, REQ-TC-1593
/// The registers `(p, x)` of a copy `p = x` between two different virtual data registers of
/// one width.
fn data_copy(mf: &MFunc, mi: &MI) -> Option<(Reg, Reg)> {
    let MI::Mov(None, p, x) = *mi else {
        return None;
    };
    let reg = |r: Reg| r.is_virtual() && is_r(mf, r);
    let alike = p != x && mf.is_wide(p) == mf.is_wide(x);
    (reg(p) && reg(x) && alike).then_some((p, x))
}

// TRLC-LINKS: REQ-TC-1590, REQ-TC-1593
/// Whether `mi` is an unconditional computation, load or transfer that defines `x`, nothing
/// else, and does not read it.
fn writes_only(mi: &MI, x: Reg) -> bool {
    let simple = matches!(
        mi,
        MI::Comp(None, Comp::Op1(..) | Comp::Op2(..)) | MI::Ld(..) | MI::Mov(None, ..)
    );
    if !simple || is_conditional(mi) {
        return false;
    }
    let (d, u) = mi.defs_uses();
    d == [x] && !u.contains(&x)
}

// TRLC-LINKS: REQ-TC-1590, REQ-TC-1593
/// The copy at `j` of `ops` that can be folded ([`folds_into`]): the definition's index and
/// the copy's registers `(p, x)`. A source that the code after the loop `span` reads stays.
fn fold_at(
    mf: &MFunc,
    ops: &[MI],
    (j, span): (usize, (usize, usize)),
) -> Option<(usize, Reg, Reg)> {
    let (p, x) = data_copy(mf, &ops[j])?;
    let k = folds_into(ops, j, (p, x))?;
    (!used_outside(mf, &BTreeSet::from([x]), span)).then_some((k, p, x))
}

// TRLC-LINKS: REQ-TC-1593
/// Whether every definition of `p` outside the loop `span` is a copy or a constant.
fn only_copied(mf: &MFunc, p: Reg, span: (usize, usize)) -> bool {
    let outside = mf.insts[..span.0].iter().chain(&mf.insts[span.1..]);
    outside
        .filter(|m| m.defs_uses().0.contains(&p))
        .all(|m| matches!(m, MI::Mov(None, ..) | MI::Li(..)))
}

// TRLC-LINKS: REQ-TC-1590, REQ-TC-1593
/// `body` with the copies folded that instruction selection leaves behind a 40-bit result
/// (`t = acc + x; acc = t`, the word of a native object and its float): the operation writes
/// the copy's destination. The forms and their analysis (a reduction is `acc = acc + x`) are
/// built from this body; a register that the code after the loop `span` reads stays. Also
/// returns the destinations that now hold a sum whose additions may be reassociated
/// ([`MFunc::reassoc`] names the folded register): only registers that nothing else in the
/// function computes.
fn folded(mf: &MFunc, body: &[MI], span: (usize, usize)) -> (Vec<MI>, Vec<Reg>) {
    let mut ops = body.to_vec();
    let mut sums = Vec::new();
    let mut j = 0;
    while j < ops.len() {
        let Some((k, p, x)) = fold_at(mf, &ops, (j, span)) else {
            j += 1;
            continue;
        };
        ops[k].map_regs(&mut |r, is_def| if is_def && r == x { p } else { r });
        ops.remove(j);
        if mf.reassoc.contains(&x) && only_copied(mf, p, span) {
            sums.push(p);
        }
    }
    // (a register the body still defines otherwise is no sum of one operation)
    sums.retain(|p| ops.iter().filter(|m| m.defs_uses().0.contains(p)).count() == 1);
    (ops, sums)
}

// TRLC-LINKS: REQ-TC-1590, REQ-TC-1591
/// Pairs the iterations of the loop at `site` (exit label `exit`, body `body`, a 40-bit one,
/// line markers `locs`) in the form whose planned kernel is the shortest per
/// iteration, if that is shorter than the plain loop's by more than the set-up; `None`
/// leaves the loop alone. Records the choice in [`MFunc::pair40`]: the driver compares the
/// kernel the allocation achieved with the plain loop's and refuses a form that is no shorter
/// (`crate::pair40_slower`, [`MFunc::no_pair40`]).
pub(super) fn transform(
    mf: &mut MFunc,
    site: LoopSite,
    (exit, body, locs): (u32, Vec<MI>, Vec<MI>),
) -> Option<u32> {
    if switched_off(mf) || exact_trip(mf, site.d, site.cnt).is_some_and(|n| n < 2) {
        return None;
    }
    let sisd = crate::sched::planned_len(mf, site.end)?;
    let (body, sums) = folded(mf, &body, (site.d, site.e));
    let src = Src {
        site,
        exit,
        body: &body,
        locs: &locs,
    };
    let refused = mf.no_pair40.get(&site.end).copied().unwrap_or(0);
    let forms = [Form::Unrolled, Form::Lanes]
        .into_iter()
        .filter(|f| refused & f.bit() == 0);
    let tried: Vec<Tried> = forms
        .filter_map(|f| try_form(mf, &src, (f, sisd, &sums)))
        .collect();
    // (the first of two forms of one length: the unrolled one, which has no fallback loop)
    let best = tried.into_iter().min_by_key(|t| t.len)?;
    *mf = best.mf;
    Some(best.fe)
}

// TRLC-LINKS: REQ-TC-1591
/// Whether pairing is off for `mf`: the driver's unpaired compile, `-Os`, or
/// `SHARC_CC_NO_PAIR40` (a switch for measurements, as SHARC_CC_SLP_DEBUG is).
fn switched_off(mf: &MFunc) -> bool {
    let env = std::env::var_os("SHARC_CC_NO_PAIR40").is_some();
    mf.pair40_off || mf.opt_size || env
}

/// A form that was built and pays: its planned kernel (two iterations), the function with
/// the form in place and the end label of its fallback loop.
struct Tried {
    len: i32,
    mf: MFunc,
    fe: u32,
}

// TRLC-LINKS: REQ-TC-1591
/// `form` of the loop `src` built on a copy of `mf` (`sums`: registers whose additions may
/// be reassociated, [`folded`]), if it can be built and its planned kernel is shorter than
/// two plain ones of `sisd` by more than its set-up.
fn try_form(mf: &MFunc, src: &Src, (form, sisd, sums): (Form, i32, &[Reg])) -> Option<Tried> {
    let site = src.site;
    let mut m = mf.clone();
    m.reassoc.extend(sums.iter().copied());
    let fe = match form {
        Form::Unrolled => build_unrolled(&mut m, src),
        Form::Lanes => build_lanes(&mut m, src),
    }?;
    // (recorded before the plan: the scheduler places a paired loop's step loads by it)
    m.pair40.insert(site.end, (2 * sisd, form.bit()));
    let len = crate::sched::planned_len(&m, site.end)?;
    dump_plan(&m, site.end, (form, len, sisd));
    let trip = const_trip(mf, site.d, site.cnt);
    pays(form, (sisd, len), trip).then_some(Tried { len, mf: m, fe })
}

// TRLC-LINKS: REQ-TC-1591
/// `SHARC_CC_DUMP`: the planned kernel of a form; with `SHARC_CC_DUMP_PAIR40` its listing.
fn dump_plan(m: &MFunc, end: u32, (form, len, sisd): (Form, i32, i32)) {
    if std::env::var_os("SHARC_CC_DUMP").is_none() {
        return;
    }
    eprintln!(
        "{}: 40-bit loop {end}: {form:?} kernel {len} for two iterations, plain {sisd}",
        m.name
    );
    if std::env::var_os("SHARC_CC_DUMP_PAIR40").is_some() {
        eprintln!("{}", m.listing());
    }
}

/// The loop a form is built from.
struct Src<'a> {
    site: LoopSite,
    exit: u32,
    body: &'a [MI],
    locs: &'a [MI],
}

impl Src<'_> {
    // TRLC-LINKS: REQ-TC-1590
    /// The loop's markers for the timing analysis (they stay in the loop) and its other line
    /// markers (they go before it).
    fn marks(&self) -> (Vec<MI>, Vec<MI>) {
        self.locs
            .iter()
            .cloned()
            .partition(|m| m.wcet_loop().is_some())
    }
}

// TRLC-LINKS: REQ-TC-1590
/// A fresh register of the class of `r`, a 40-bit one if `r` is.
fn like(mf: &mut MFunc, r: Reg) -> Reg {
    let n = mf.vreg(mf.class_of(r).unwrap_or(Class::R));
    if let (true, Reg::V(v)) = (mf.is_wide(r), n) {
        mf.wide.insert(v);
    }
    n
}

// TRLC-LINKS: REQ-TC-1590
/// A fresh 40-bit data register.
fn wide_tmp(mf: &mut MFunc) -> Reg {
    let n = mf.vreg(Class::R);
    if let Reg::V(v) = n {
        mf.wide.insert(v);
    }
    n
}

// TRLC-LINKS: REQ-TC-1590, REQ-TC-1593
/// A copy of `body` with a fresh register (40-bit where the old one is) for each register of
/// `fresh` from its unconditional definitions on, and the registers of `subst` replaced.
fn copy_body(
    mf: &mut MFunc,
    body: &[MI],
    (fresh, subst): (&BTreeSet<Reg>, &BTreeMap<Reg, Reg>),
) -> Vec<MI> {
    let mut map = subst.clone();
    let mut out = Vec::with_capacity(body.len());
    for mi in body {
        let mut m = mi.clone();
        // The registers this operation gives a new name: its unconditional definitions.
        let mut renew = mi.defs_uses().0;
        renew.retain(|r| fresh.contains(r) && !is_conditional(mi));
        m.map_regs(&mut |r, is_def| {
            if is_def && renew.contains(&r) {
                let n = like(mf, r);
                map.insert(r, n);
                n
            } else {
                map.get(&r).copied().unwrap_or(r)
            }
        });
        out.push(m);
    }
    out
}

/// The code of a form under construction.
struct Build<'a> {
    mf: &'a mut MFunc,
    out: Vec<MI>,
    /// The loop's exact trip count, when known ([`exact_trip`]).
    trip: Option<u32>,
}

impl Build<'_> {
    // TRLC-LINKS: REQ-TC-1590
    /// `pairs = n >> 1`, with the jump to `tail` when there is none (LSHIFT sets SZ); a known
    /// count of at least two needs no test.
    fn pair_count(&mut self, cnt: Reg, tail: u32) -> Reg {
        let pairs = self.mf.vreg(Class::R);
        self.out
            .push(MI::Comp(None, Comp::Op1(Op1::LshiftI(-1), pairs, cnt)));
        if self.trip.is_none() {
            self.out.push(MI::Jump(Some(Cc::Sz), tail, false));
        }
        pairs
    }

    // TRLC-LINKS: REQ-TC-1590, REQ-TC-1594
    /// The odd-count iteration at `tail`: `body` once in SISD mode when the count is odd (no
    /// test for a known count), then the jump to `exit`.
    fn odd_tail(&mut self, (cnt, tail, exit): (Reg, u32, u32), body: Vec<MI>) {
        self.out.push(MI::Label(tail));
        let runs = match self.trip {
            Some(n) => n & 1 == 1,
            None => {
                self.out.push(MI::Comp(None, Comp::Btst(cnt, 0)));
                self.out.push(MI::Jump(Some(Cc::Sz), exit, false));
                true
            }
        };
        if runs {
            self.out.extend(body);
        }
        self.out.push(MI::Jump(None, exit, false));
    }

    // TRLC-LINKS: REQ-TC-1593
    /// The partial sums of the second copy of an unrolled body, set to zero before the loop:
    /// the register of each sum of `split`.
    fn zero_sums(&mut self, split: &[Reduction]) -> BTreeMap<Reg, Reg> {
        let mut subst: BTreeMap<Reg, Reg> = BTreeMap::new();
        for x in split {
            let z = like(self.mf, x.acc);
            self.out.push(MI::Li(z, Imm::Num(0)));
            subst.insert(x.acc, z);
        }
        subst
    }

    // TRLC-LINKS: REQ-TC-1593
    /// The pass of the unrolled form: `body` twice, addressed from the pointers of the pass
    /// ([`rebased`]), the second copy with its own registers for `local` and the partial
    /// sums `subst`, then one step a pointer.
    fn two_copies(&mut self, body: &[MI], (local, subst): (&BTreeSet<Reg>, &BTreeMap<Reg, Reg>)) {
        let steps = stepped(body);
        self.out.extend(rebased(body, &steps, 0));
        let second = copy_body(self.mf, &rebased(body, &steps, 1), (local, subst));
        self.out.extend(second);
        for (p, s) in &steps {
            self.out.push(MI::Modify(*p, *p, (2 * s) as i32));
        }
    }

    // TRLC-LINKS: REQ-TC-1593
    /// After the unrolled loop: the partial sums `subst` added to the sums of `split`.
    fn join_sums(&mut self, split: &[Reduction], subst: &BTreeMap<Reg, Reg>) {
        // (the scheduler pipelines a loop that a jump follows: its exit)
        let join = self.mf.new_label();
        self.out.push(MI::Jump(None, join, false));
        self.out.push(MI::Label(join));
        for x in split {
            let sum = Comp::Op2(Op2::FAdd, x.acc, x.acc, subst[&x.acc]);
            self.out.push(MI::Comp(None, sum));
        }
    }

    // TRLC-LINKS: REQ-TC-1590
    /// The loop of the lanes form: the invariants of `info` copied to PEy and PEy's partial
    /// sums set to zero as SIMD mode goes on, `code` (the pass) `pairs` times, and after the
    /// loop PEy's sums added to PEx's.
    fn simd_loop(&mut self, info: &BodyAnalysis, (pairs, end): (Reg, u32), code: Vec<MI>) {
        let mut to_pey: Vec<(Reg, Reg)> = info.invariants.iter().map(|&r| (r, r)).collect();
        if !info.reds.is_empty() {
            let z = self.mf.vreg(Class::R);
            self.out.push(MI::Li(z, Imm::Num(0)));
            to_pey.extend(info.reds.iter().map(|x| (x.acc, z)));
        }
        self.out.push(MI::SimdOn(to_pey, 0));
        self.out.push(MI::Do(pairs, end));
        self.out.extend(code);
        self.out.push(MI::LoopEnd(end));
        self.out.push(MI::SimdOff(0));
        for x in &info.reds {
            let t = like(self.mf, x.acc);
            self.out.push(MI::FromS(t, x.acc));
            let op = if x.float { Op2::FAdd } else { Op2::Add };
            self.out
                .push(MI::Comp(None, Comp::Op2(op, x.acc, x.acc, t)));
        }
    }

    // TRLC-LINKS: REQ-TC-1595
    /// The loop of `src` as it was at `fb`, entered only from the pointer tests (`fe`: its
    /// end label; `marks`: its timing markers; `fresh`: registers that get new names): a
    /// versioning guard for the timing analysis, as crate::simd's.
    fn fallback(
        &mut self,
        src: &Src,
        (fb, fe): (u32, u32),
        (marks, fresh): (Vec<MI>, &BTreeSet<Reg>),
    ) {
        self.out.push(MI::Label(fb));
        self.mf.guards.push((fb, 2));
        self.out.push(MI::Do(src.site.cnt, fe));
        self.out.extend(marks);
        let again = copy_body(self.mf, src.body, (fresh, &BTreeMap::new()));
        self.out.extend(again);
        self.out.push(MI::LoopEnd(fe));
    }
}

// TRLC-LINKS: REQ-TC-1593
/// The registers of `body` local to an iteration of the loop `span`: data registers whose
/// first reference in the body is an unconditional definition by an operation that does not
/// read them, and that nothing outside the loop reads.
fn locals(mf: &MFunc, body: &[MI], span: (usize, usize)) -> BTreeSet<Reg> {
    let in_place = updated_in_place(body);
    let kept = |r: &Reg| !in_place.contains(r) && !used_outside(mf, &BTreeSet::from([*r]), span);
    first_defined(mf, body).into_iter().filter(kept).collect()
}

// TRLC-LINKS: REQ-TC-1593
/// The virtual data registers whose first reference in `body` is an unconditional definition
/// by an operation that does not read them.
fn first_defined(mf: &MFunc, body: &[MI]) -> BTreeSet<Reg> {
    let mut seen: BTreeSet<Reg> = BTreeSet::new();
    let mut local: BTreeSet<Reg> = BTreeSet::new();
    for mi in body {
        let (d, u) = mi.defs_uses();
        seen.extend(u);
        let first: Vec<Reg> = d.into_iter().filter(|r| seen.insert(*r)).collect();
        if !is_conditional(mi) {
            local.extend(first.into_iter().filter(|r| is_r(mf, *r) && r.is_virtual()));
        }
    }
    local
}

// TRLC-LINKS: REQ-TC-1593
/// The registers an operation of `body` updates in place otherwise than a computation, a
/// load or a transfer does (an exchange, an accumulation in MR): they keep their name in a
/// copy of the body, which is right in any case (the copies run one after the other).
fn updated_in_place(body: &[MI]) -> BTreeSet<Reg> {
    let plain = |mi: &MI| {
        matches!(
            mi,
            MI::Comp(_, Comp::Op1(..) | Comp::Op2(..)) | MI::Ld(..) | MI::Mov(..) | MI::Li(..)
        )
    };
    let mut out = BTreeSet::new();
    for mi in body.iter().filter(|m| !plain(m)) {
        let (d, u) = mi.defs_uses();
        out.extend(d.into_iter().filter(|r| u.contains(r)));
    }
    out
}

// TRLC-LINKS: REQ-TC-1593
/// The pointer, constant offset and constant post-modify of an address, if it has that form.
fn const_addr(a: &Addr) -> Option<(Reg, i64, i64)> {
    match *a {
        Addr::Off(p, o) => Some((p, i64::from(o), 0)),
        Addr::PostImm(p, c) => Some((p, 0, i64::from(c))),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1593
/// The virtual pointer that `mi` steps by a constant or addresses a load or store with (of
/// another register), and the step.
fn pointer_use(mi: &MI) -> Option<(Reg, i64)> {
    let (p, c) = match mi {
        MI::Modify(p, q, c) if p == q => (*p, i64::from(*c)),
        MI::Ld(r, _, a) | MI::St(r, _, a) => {
            let (p, _, post) = const_addr(a).filter(|x| x.0 != *r)?;
            (p, post)
        }
        _ => return None,
    };
    p.is_virtual().then_some((p, c))
}

// TRLC-LINKS: REQ-TC-1593
/// The pointers of `body` that the unrolled form steps once a pass, with their step an
/// iteration: virtual registers that the body names only as the pointer of a load or store
/// at a constant offset or with a constant post-modify, and in unconditional constant steps.
fn stepped(body: &[MI]) -> BTreeMap<Reg, i64> {
    let mut steps: BTreeMap<Reg, i64> = BTreeMap::new();
    let mut other: BTreeSet<Reg> = BTreeSet::new();
    for mi in body {
        let (d, u) = mi.defs_uses();
        let mut named: BTreeSet<Reg> = d.into_iter().chain(u).collect();
        if let Some((p, c)) = pointer_use(mi) {
            *steps.entry(p).or_default() += c;
            named.remove(&p);
        }
        other.extend(named);
    }
    steps.retain(|p, s| *s != 0 && !other.contains(p));
    steps
}

// TRLC-LINKS: REQ-TC-1593
/// `body` for copy `k` (0 or 1) of a pass: the accesses through the pointers of `steps`
/// addressed from the pointer as it is at the start of the pass, their steps left out (one
/// step a pass follows the copies, so the scheduler sees one chain a pointer).
fn rebased(body: &[MI], steps: &BTreeMap<Reg, i64>, k: i64) -> Vec<MI> {
    let mut cum: BTreeMap<Reg, i64> = BTreeMap::new();
    let mut out = Vec::with_capacity(body.len());
    for mi in body {
        match mi {
            MI::Modify(p, _, c) if steps.contains_key(p) => {
                *cum.entry(*p).or_default() += i64::from(*c)
            }
            MI::Ld(..) | MI::St(..) => out.push(rebased_access(mi, steps, (&mut cum, k))),
            _ => out.push(mi.clone()),
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-1593
/// The load or store `mi` of copy `k` addressed from its pointer as it is at the start of the
/// pass, when the pointer is one of `steps`; `cum` holds the steps of the copy so far.
fn rebased_access(
    mi: &MI,
    steps: &BTreeMap<Reg, i64>,
    (cum, k): (&mut BTreeMap<Reg, i64>, i64),
) -> MI {
    let mut m = mi.clone();
    let (MI::Ld(_, _, a) | MI::St(_, _, a)) = &mut m else {
        return m;
    };
    let Some((p, off, post)) = const_addr(a) else {
        return m;
    };
    if let Some(s) = steps.get(&p) {
        let at = cum.entry(p).or_default();
        *a = Addr::Off(p, (*at + off + k * s) as i32);
        *at += post;
    }
    m
}

// TRLC-LINKS: REQ-TC-1593, REQ-TC-1594
/// The unrolled form (module doc) in place of the loop; returns a label nothing uses (the
/// form has no fallback loop).
fn build_unrolled(mf: &mut MFunc, src: &Src) -> Option<u32> {
    let (site, body) = (src.site, src.body);
    let split: Vec<Reduction> = reductions(mf, body)
        .into_iter()
        .filter(|x| x.float)
        .collect();
    let mut local = locals(mf, body, (site.d, site.e));
    local.retain(|r| split.iter().all(|x| x.acc != *r));
    let (tail, unused) = (mf.new_label(), mf.new_label());
    let (marks, locs) = src.marks();
    let trip = exact_trip(mf, site.d, site.cnt);
    let mut b = Build {
        mf,
        out: locs,
        trip,
    };
    let pairs = b.pair_count(site.cnt, tail);
    let subst = b.zero_sums(&split);
    b.out.push(MI::Do(pairs, site.end));
    b.out.extend(marks);
    b.two_copies(body, (&local, &subst));
    b.out.push(MI::LoopEnd(site.end));
    b.join_sums(&split, &subst);
    b.odd_tail((site.cnt, tail, src.exit), body.to_vec());
    let new = b.out;
    mf.insts.splice(site.d..=site.e, new);
    Some(unused)
}

/// One value's way through PX in a body: the operation that writes PX (a long-word load or a
/// transfer from a data register) and the operations that read that value (transfers to data
/// registers, long-word stores).
struct Web {
    writer: usize,
    readers: Vec<usize>,
}

// TRLC-LINKS: REQ-TC-1592
/// The role of `mi` for PX: `Some(true)` writes the whole register, `Some(false)` reads it,
/// `None` does not name it. `Err`: a half of PX, or PX in another operation.
fn px_role(mi: &MI) -> Result<Option<bool>, ()> {
    let (d, u) = mi.defs_uses();
    if !d.iter().chain(&u).any(|r| px_any(*r)) {
        return Ok(None);
    }
    // The two ends of the move (`None`: memory).
    let (dst, src) = match mi {
        MI::Ld(r, ..) => (Some(*r), None),
        MI::St(r, ..) => (None, Some(*r)),
        MI::Mov(None, x, y) => (Some(*x), Some(*y)),
        _ => return Err(()),
    };
    px_ends(dst, src).map(Some)
}

// TRLC-LINKS: REQ-TC-1592
/// Whether a move between the ends `dst` and `src` (`None`: memory), one of which names PX,
/// writes the whole of PX (`false`: reads it). `Err`: a half of PX, or PX at both ends or
/// neither.
fn px_ends(dst: Option<Reg>, src: Option<Reg>) -> Result<bool, ()> {
    let half = |r: Option<Reg>| r.is_some_and(|r| px_any(r) && r != PX);
    let (writes, reads) = (dst == Some(PX), src == Some(PX));
    if half(dst) || half(src) || writes == reads {
        return Err(());
    }
    Ok(writes)
}

// TRLC-LINKS: REQ-TC-1592
/// Whether an operation of `ops` names `r`.
fn names(ops: &[MI], r: Reg) -> bool {
    ops.iter().any(|m| {
        let (d, u) = m.defs_uses();
        d.contains(&r) || u.contains(&r)
    })
}

// TRLC-LINKS: REQ-TC-1592
/// Whether PEy's moves of web `w` can follow its last reader: until then nothing names a
/// register the web loads (its PEy half is still PEx's value) and nothing writes the
/// register it stores.
fn web_movable(body: &[MI], w: &Web) -> bool {
    let Some(&last) = w.readers.last() else {
        return false;
    };
    let loaded_free = w.readers.iter().all(|&k| match &body[k] {
        MI::Mov(None, x, _) => !names(&body[k + 1..=last], *x),
        _ => true,
    });
    let stored_kept = match &body[w.writer] {
        MI::Mov(None, _, r) => !body[w.writer + 1..=last]
            .iter()
            .any(|m| m.defs_uses().0.contains(r)),
        _ => true,
    };
    loaded_free && stored_kept
}

// TRLC-LINKS: REQ-TC-1592
/// The webs of `body`, in order; `None` when PX is read before the body writes it, a write
/// has no reader, a half of PX is named, or a web's PEy moves cannot follow it
/// ([`web_movable`]).
fn px_webs(body: &[MI]) -> Option<Vec<Web>> {
    let mut webs: Vec<Web> = Vec::new();
    for (k, mi) in body.iter().enumerate() {
        match px_role(mi).ok()? {
            Some(true) => webs.push(Web {
                writer: k,
                readers: Vec::new(),
            }),
            Some(false) => webs.last_mut()?.readers.push(k),
            None => {}
        }
    }
    webs.iter().all(|w| web_movable(body, w)).then_some(webs)
}

/// A memory access of the paired body as it was laid out: the iteration (0 or 1) and
/// operation index it comes from, its pointer, word offset from the pointer's value at the
/// start of the pass, words and whether it is a store.
#[derive(Clone, Copy)]
struct Placed {
    lane: i64,
    k: usize,
    ptr: Reg,
    off: i64,
    words: i64,
    store: bool,
}

/// A test before the loop: fall back when `pb - pa` is in `lo .. lo + span`.
type Test = (Reg, Reg, i64, i64);

struct Lanes<'a> {
    b: Build<'a>,
    body: &'a [MI],
    info: &'a BodyAnalysis,
    placed: Vec<Placed>,
}

impl Lanes<'_> {
    // TRLC-LINKS: REQ-TC-1590
    /// The address of the 40-bit access at operation `k` for iteration `lane` of the pass,
    /// from its pointer as it is at the start of the pass; the access is noted.
    fn addr(&mut self, k: usize, lane: i64) -> Addr {
        let a = *self
            .info
            .wide
            .iter()
            .find(|a| a.k == k)
            .expect("analysed 40-bit access");
        let off = a.off + lane * self.info.wstep[&a.ptr];
        self.placed.push(Placed {
            lane,
            k,
            ptr: a.ptr,
            off,
            words: a.words,
            store: a.store,
        });
        Addr::Off(a.ptr, off as i32)
    }

    // TRLC-LINKS: REQ-TC-1590
    /// A register whose PEx half holds PEy's value of `r` after operation `last`: `r` itself
    /// for a loop invariant (both halves are the same); `r` after `Rr <-> Sr` when nothing
    /// names it later in the iteration; else a copy exchanged in itself.
    fn pey_value(&mut self, r: Reg, last: usize) -> Reg {
        if self.info.invariants.contains(&r) {
            return r;
        }
        if !names(&self.body[last + 1..], r) {
            self.b.out.push(MI::Swap(r, r));
            return r;
        }
        let t = wide_tmp(self.b.mf);
        self.b.out.push(MI::Mov(None, t, r));
        self.b.out.push(MI::Swap(t, t));
        t
    }

    // TRLC-LINKS: REQ-TC-1590
    /// PEy's value into the PEy half of `x`, from the PEx half of the temporary `t` that the
    /// instruction before loaded.
    fn exchange_to_pey(&mut self, t: Reg, x: Reg) {
        self.b.out.push(MI::Swap(t, x));
    }

    // TRLC-LINKS: REQ-TC-1592
    /// PEy's moves of the web `w`, after its last reader: the long word of the next
    /// iteration into PX (or PEy's value of the stored register), then each reader's move.
    fn pey_web(&mut self, w: &Web) {
        let last = *w.readers.last().expect("a web has a reader");
        match self.body[w.writer].clone() {
            MI::Ld(_, pm, _) => {
                let a = self.addr(w.writer, 1);
                self.b.out.push(MI::Ld(PX, pm, a));
            }
            MI::Mov(None, _, r) => {
                let v = self.pey_value(r, last);
                self.b.out.push(MI::Mov(None, PX, v));
            }
            _ => unreachable!("a web's writer"),
        }
        for &k in &w.readers {
            match self.body[k].clone() {
                MI::St(_, pm, _) => {
                    let a = self.addr(k, 1);
                    self.b.out.push(MI::St(PX, pm, a));
                }
                MI::Mov(None, x, _) => {
                    let t = wide_tmp(self.b.mf);
                    self.b.out.push(MI::Mov(None, t, PX));
                    self.exchange_to_pey(t, x);
                }
                _ => unreachable!("a web's reader"),
            }
        }
    }

    // TRLC-LINKS: REQ-TC-1590, REQ-TC-1592
    /// Operation `k` of the body for both iterations of the pass: a computation or register
    /// move as it is (both processing elements), a 40-bit access for PEx as it is and for
    /// PEy through the exchange, a move through PX for PEx (PEy's follow the web,
    /// [`Self::pey_web`]); the pointer steps are left to [`Self::steps`].
    fn op(&mut self, k: usize) {
        let mi = self.body[k].clone();
        match mi {
            MI::Modify(..) => {}
            MI::Ld(r, pm, _) if r == PX => {
                let a = self.addr(k, 0);
                self.b.out.push(MI::Ld(PX, pm, a));
            }
            MI::St(r, pm, _) if r == PX => {
                let a = self.addr(k, 0);
                self.b.out.push(MI::St(PX, pm, a));
            }
            MI::Ld(r, pm, _) => {
                let a0 = self.addr(k, 0);
                self.b.out.push(MI::Ld(r, pm, a0));
                let t = wide_tmp(self.b.mf);
                let a1 = self.addr(k, 1);
                self.b.out.push(MI::Ld(t, pm, a1));
                self.exchange_to_pey(t, r);
            }
            MI::St(r, pm, _) => {
                let a0 = self.addr(k, 0);
                self.b.out.push(MI::St(r, pm, a0));
                let v = self.pey_value(r, k);
                let a1 = self.addr(k, 1);
                self.b.out.push(MI::St(v, pm, a1));
            }
            other => self.b.out.push(other),
        }
    }

    // TRLC-LINKS: REQ-TC-1590
    /// The pointer steps of the pass: twice an iteration's, once each, after every access
    /// (the scheduler's post-modify chains fold them into the accesses, crate::sched).
    fn steps(&mut self) {
        for (p, s) in &self.info.wstep {
            if *s != 0 {
                self.b.out.push(MI::Modify(*p, *p, (2 * s) as i32));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-1590, REQ-TC-1592
    /// The body of the pass.
    fn pass(&mut self, webs: &[Web]) {
        for k in 0..self.body.len() {
            self.op(k);
            if let Some(w) = webs.iter().find(|w| w.readers.last() == Some(&k)) {
                self.pey_web(w);
            }
        }
        self.steps();
    }
}

// TRLC-LINKS: REQ-TC-1595
/// Whether the words of `x` and `y` (offsets from one pointer) overlap.
fn overlap(x: &Placed, y: &Placed) -> bool {
    x.off < y.off + y.words && y.off < x.off + x.words
}

// TRLC-LINKS: REQ-TC-1595
/// Finds the tests that keep the memory order of a pass as it was laid out (in the order of
/// the code): one for every two accesses whose order differs from the source's (iteration,
/// then operation) and of which one is a store. No pairing when two such accesses through
/// one pointer (or through copies of one pointer that step alike, `copies`) meet, or their
/// pointers step by different amounts and are not known to point into different objects.
struct Orders<'a> {
    mf: &'a MFunc,
    info: &'a BodyAnalysis,
    copies: &'a BTreeMap<Reg, Reg>,
}

/// What two accesses of a pass need to keep the memory order of the source.
enum Order {
    /// Nothing: in the source's order, two loads, or known to touch different words.
    Free,
    /// They can meet and no test tells: the loop is not paired.
    Never,
    /// A test before the loop.
    Test(Test),
}

// TRLC-LINKS: REQ-TC-1595
/// Whether `x`, placed before `y`, follows it in the source's order (iteration, then
/// operation) and one of the two is a store.
fn reordered(x: &Placed, y: &Placed) -> bool {
    let swapped = (x.lane, x.k) > (y.lane, y.k);
    swapped && (x.store || y.store)
}

impl Orders<'_> {
    // TRLC-LINKS: REQ-TC-1595
    /// What `x`, placed before `y`, and `y` need.
    fn pair(&self, x: &Placed, y: &Placed) -> Order {
        let root = |p: Reg| self.copies.get(&p).copied().unwrap_or(p);
        if !reordered(x, y) {
            return Order::Free;
        }
        let same_step = self.info.wstep[&x.ptr] == self.info.wstep[&y.ptr];
        if same_step && root(x.ptr) == root(y.ptr) {
            return if overlap(x, y) {
                Order::Never
            } else {
                Order::Free
            };
        }
        if crate::ptr_roots::apart_by_objects(self.mf, x.ptr, y.ptr) {
            return Order::Free;
        }
        if !same_step {
            return Order::Never;
        }
        // The words meet iff `py - px` is in `lo .. lo + span`.
        let lo = x.off - y.off - y.words + 1;
        Order::Test((x.ptr, y.ptr, lo, x.words + y.words - 1))
    }

    // TRLC-LINKS: REQ-TC-1595
    /// The tests for the pass laid out as `placed`; `None` when it cannot be paired.
    fn tests(&self, placed: &[Placed]) -> Option<Vec<Test>> {
        let mut tests: Vec<Test> = Vec::new();
        let pairs = placed
            .iter()
            .enumerate()
            .flat_map(|(j, y)| placed[..j].iter().map(move |x| (x, y)));
        for (x, y) in pairs {
            match self.pair(x, y) {
                Order::Never => return None,
                Order::Test(t) if !tests.contains(&t) => tests.push(t),
                _ => {}
            }
        }
        Some(tests)
    }
}

// TRLC-LINKS: REQ-TC-1595
/// The pointer tests `tests` before the loop: a jump to `fb` when two accesses would meet.
fn emit_tests(b: &mut Build, tests: &[Test], fb: u32) {
    let mut ptrs: BTreeMap<Reg, Reg> = BTreeMap::new();
    for &(pa, pb, lo, span) in tests {
        let mut as_r = |b: &mut Build, p: Reg| {
            *ptrs.entry(p).or_insert_with(|| {
                let r = b.mf.vreg(Class::R);
                b.out.push(MI::Mov(None, r, p));
                r
            })
        };
        let (ra, rb) = (as_r(b, pa), as_r(b, pb));
        let num = |b: &mut Build, c: i64| {
            let r = b.mf.vreg(Class::R);
            b.out.push(MI::Li(r, Imm::Num(c as i32 as u32)));
            r
        };
        let diff = b.mf.vreg(Class::R);
        b.out
            .push(MI::Comp(None, Comp::Op2(Op2::Sub, diff, rb, ra)));
        let klo = num(b, lo);
        if span == 1 {
            b.out.push(MI::Comp(None, Comp::Comp(diff, klo)));
            b.out.push(MI::Jump(Some(Cc::Eq), fb, false));
            continue;
        }
        // Unsigned `(py - px) - lo < span`.
        let adj = b.mf.vreg(Class::R);
        b.out
            .push(MI::Comp(None, Comp::Op2(Op2::Sub, adj, diff, klo)));
        let kspan = num(b, span);
        b.out.push(MI::Comp(None, Comp::CompU(adj, kspan)));
        b.out.push(MI::Jump(Some(Cc::Lt), fb, false));
    }
}

// TRLC-LINKS: REQ-TC-1590, REQ-TC-1592
/// Whether the lanes form takes `body`: no 40-bit window of an inline division and no
/// division fix-up (they belong to loops of 32-bit floats), and 40-bit accesses only
/// (the analysis).
fn lanes_body(body: &[MI]) -> bool {
    !body
        .iter()
        .any(|m| m.is_rnd_window_op() || matches!(m, MI::Comp(_, Comp::Fixup(..))))
}

// TRLC-LINKS: REQ-TC-1590, REQ-TC-1592, REQ-TC-1594, REQ-TC-1595
/// The lanes form (module doc) in place of the loop; returns the end label of the fallback
/// loop (made when a pointer test is needed).
fn build_lanes(mf: &mut MFunc, src: &Src) -> Option<u32> {
    let (site, body) = (src.site, src.body);
    if !lanes_body(body) {
        return None;
    }
    let info = analyse(mf, body).filter(|i| !i.wide.is_empty())?;
    let fresh = non_red_defs(mf, body, &info.reds);
    if used_outside(mf, &fresh, (site.d, site.e)) {
        return None;
    }
    let webs = px_webs(body)?;
    let (fb, tail, fe) = (mf.new_label(), mf.new_label(), mf.new_label());
    let (marks, locs) = src.marks();
    let trip = exact_trip(mf, site.d, site.cnt);
    let copies = block_copies(mf, site.d);
    // The pass first (its layout decides the tests), then the code around it.
    let (mut b, mut pass, placed) = lanes_pass(mf, trip, (body, &info, &webs));
    let orders = Orders {
        mf: &*b.mf,
        info: &info,
        copies: &copies,
    };
    let tests = orders.tests(&placed)?;
    b.out = locs;
    emit_tests(&mut b, &tests, fb);
    let pairs = b.pair_count(site.cnt, tail);
    pass.splice(0..0, marks.iter().cloned());
    b.simd_loop(&info, (pairs, site.end), pass);
    let once = copy_body(b.mf, body, (&fresh, &BTreeMap::new()));
    b.odd_tail((site.cnt, tail, src.exit), once);
    if !tests.is_empty() {
        b.fallback(src, (fb, fe), (marks, &fresh));
    }
    let new = b.out;
    mf.insts.splice(site.d..=site.e, new);
    Some(fe)
}

// TRLC-LINKS: REQ-TC-1590, REQ-TC-1592
/// The pass of the lanes form for `body` (its analysis and PX webs): the builder, the code
/// of the pass and the accesses as they were laid out.
fn lanes_pass<'a>(
    mf: &'a mut MFunc,
    trip: Option<u32>,
    (body, info, webs): (&'a [MI], &'a BodyAnalysis, &[Web]),
) -> (Build<'a>, Vec<MI>, Vec<Placed>) {
    let b = Build {
        mf,
        out: Vec::new(),
        trip,
    };
    let mut lanes = Lanes {
        b,
        body,
        info,
        placed: Vec::new(),
    };
    lanes.pass(webs);
    let pass = std::mem::take(&mut lanes.b.out);
    (lanes.b, pass, lanes.placed)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn placed((lane, k): (i64, usize), ptr: Reg, (off, words, store): (i64, i64, bool)) -> Placed {
        Placed {
            lane,
            k,
            ptr,
            off,
            words,
            store,
        }
    }

    fn info(steps: &[(Reg, i64)]) -> BodyAnalysis {
        BodyAnalysis {
            accesses: Vec::new(),
            invariants: Vec::new(),
            steps: Vec::new(),
            reds: Vec::new(),
            down: Vec::new(),
            wide: Vec::new(),
            wstep: steps.iter().copied().collect(),
        }
    }

    // TRLC-LINKS: REQ-TC-1591
    /// A form pays when the cycles it saves over the passes cover its set-up: one cycle a
    /// pass is enough for an unknown count, not for four passes of lanes.
    #[test]
    fn a_form_pays_for_its_setup() {
        let cases = [
            (Form::Lanes, (8, 15), None, true),
            (Form::Lanes, (8, 16), None, false),
            (Form::Lanes, (8, 15), Some(8), false),
            (Form::Lanes, (8, 10), Some(8), true),
            (Form::Unrolled, (2, 3), Some(16), true),
            (Form::Unrolled, (2, 3), Some(8), false),
        ];
        for (form, lens, trip, want) in cases {
            assert_eq!(pays(form, lens, trip), want, "{form:?} {lens:?} {trip:?}");
        }
    }

    // TRLC-LINKS: REQ-TC-1595
    /// A load of iteration 1 placed before a store of iteration 0 needs a test of the two
    /// pointers over the words of both (two-word long words: three distances); through one
    /// pointer the words decide; accesses in the order of the source need none.
    #[test]
    fn swapped_accesses_are_tested() {
        let mf = MFunc::default();
        let (p, q) = (Reg::V(1), Reg::V(2));
        let i = info(&[(p, 2), (q, 2)]);
        let none = BTreeMap::new();
        let order_tests = |info, lay: &[Placed], copies| {
            let mf = &mf;
            Orders { mf, info, copies }.tests(lay)
        };
        // x0 = [p]; x1 = [p + 2]; [q] = y0; [q + 2] = y1.
        let lay = [
            placed((0, 0), p, (0, 2, false)),
            placed((1, 0), p, (2, 2, false)),
            placed((0, 5), q, (0, 2, true)),
            placed((1, 5), q, (2, 2, true)),
        ];
        // The load of iteration 1 at p + 2 meets the store of iteration 0 at q when
        // q - p is 1, 2 or 3.
        assert_eq!(order_tests(&i, &lay, &none), Some(vec![(p, q, 1, 3)]));
        // In place (one pointer): different words, no test; the same words, no pairing.
        let same: BTreeMap<Reg, Reg> = [(q, p)].into_iter().collect();
        assert_eq!(order_tests(&i, &lay, &same), Some(Vec::new()));
        let mut back = lay;
        back[1].off = 0;
        assert_eq!(order_tests(&i, &back, &same), None);
        // Two loads never need one; different steps cannot be tested once.
        let loads = [lay[0], lay[1]];
        assert_eq!(order_tests(&i, &loads, &none), Some(Vec::new()));
        let j = info(&[(p, 2), (q, 1)]);
        assert_eq!(order_tests(&j, &lay, &none), None);
    }

    // TRLC-LINKS: REQ-TC-1593
    /// The registers local to an iteration: first defined by an operation that does not read
    /// them; not a sum, and not a register an exchange updates in place.
    #[test]
    fn locals_of_a_body() {
        let mut mf = MFunc::default();
        let v: Vec<Reg> = (0..5).map(|_| mf.vreg(Class::R)).collect();
        let (acc, x, y, z) = (v[0], v[1], v[2], v[3]);
        let body = vec![
            MI::Ld(x, false, Addr::Off(Reg::I(0), 0)),
            MI::Comp(None, Comp::Op2(Op2::FMul, y, x, x)),
            MI::Comp(None, Comp::Op2(Op2::FAdd, acc, acc, y)),
            MI::Ld(z, false, Addr::Off(Reg::I(0), 1)),
            MI::Swap(z, z),
        ];
        mf.insts = body.clone();
        let l = locals(&mf, &body, (0, body.len() - 1));
        assert_eq!(l, [x, y].into_iter().collect());
    }

    // TRLC-LINKS: REQ-TC-1593
    /// The second copy of an unrolled body addresses its words one step on from the pointer
    /// of the pass; a pointer that something else names keeps its own steps.
    #[test]
    fn copies_address_from_the_pass_pointer() {
        let (p, q, x) = (Reg::V(1), Reg::V(2), Reg::V(3));
        let body = vec![
            MI::Ld(x, false, Addr::Off(p, 0)),
            MI::St(x, false, Addr::PostImm(q, 1)),
            MI::Modify(p, p, 2),
        ];
        let steps = stepped(&body);
        assert_eq!(steps, [(p, 2), (q, 1)].into_iter().collect());
        let second = rebased(&body, &steps, 1);
        assert_eq!(second.len(), 2);
        assert!(matches!(second[0], MI::Ld(_, _, Addr::Off(r, 2)) if r == p));
        assert!(matches!(second[1], MI::St(_, _, Addr::Off(r, 1)) if r == q));
        let mut named = body.clone();
        named.push(MI::Mov(None, x, p));
        assert_eq!(stepped(&named), [(q, 1)].into_iter().collect());
    }

    // TRLC-LINKS: REQ-TC-1593
    /// `t = acc + x; acc = t` becomes `acc = acc + x`, and a loaded word's copy the load's
    /// register; a copy whose source is read again stays.
    #[test]
    fn copies_after_results_are_folded() {
        let mut mf = MFunc::default();
        let v: Vec<Reg> = (0..6).map(|_| mf.vreg(Class::R)).collect();
        let (acc, t, x, w, q) = (v[0], v[1], v[2], v[3], v[4]);
        let body = vec![
            MI::Ld(w, false, Addr::Off(Reg::I(0), 0)),
            MI::Mov(None, x, w),
            MI::Comp(None, Comp::Op2(Op2::FAdd, t, acc, x)),
            MI::Mov(None, acc, t),
        ];
        mf.reassoc.insert(t);
        let (got, sums) = folded(&mf, &body, (0, 0));
        assert_eq!((got.len(), sums), (2, vec![acc]));
        assert!(matches!(got[0], MI::Ld(r, ..) if r == x));
        assert!(
            matches!(got[1], MI::Comp(None, Comp::Op2(Op2::FAdd, d, a, _)) if d == acc && a == acc)
        );
        let mut twice = body.clone();
        twice.push(MI::Comp(None, Comp::Op2(Op2::FMul, q, t, t)));
        assert_eq!(folded(&mf, &twice, (0, 0)).0.len(), 4);
    }

    // TRLC-LINKS: REQ-TC-1592
    /// The webs of a load, a computation and a store through PX; a value read before the
    /// body writes PX, a half of PX and a loaded register used inside its web are refused.
    #[test]
    fn webs_of_a_body() {
        let (p, q, x, y) = (Reg::V(1), Reg::V(2), Reg::V(3), Reg::V(4));
        let body = vec![
            MI::Ld(PX, false, Addr::Off(p, 0)),
            MI::Mov(None, x, PX),
            MI::Comp(None, Comp::Op2(Op2::FMul, y, x, x)),
            MI::Mov(None, PX, y),
            MI::St(PX, false, Addr::Off(q, 0)),
        ];
        let w = px_webs(&body).unwrap();
        assert_eq!(w.len(), 2);
        assert_eq!((w[0].writer, w[0].readers.clone()), (0, vec![1]));
        assert_eq!((w[1].writer, w[1].readers.clone()), (3, vec![4]));
        assert!(px_webs(&body[1..]).is_none());
        let mut halves = body.clone();
        halves[4] = MI::St(Reg::Sys(Sys::Px1), false, Addr::Off(q, 0));
        assert!(px_webs(&halves).is_none());
        // `x` is used between its transfer and the web's last reader.
        let inside = vec![
            body[0].clone(),
            body[1].clone(),
            body[2].clone(),
            MI::St(PX, false, Addr::Off(q, 0)),
        ];
        assert!(px_webs(&inside).is_none());
    }
}

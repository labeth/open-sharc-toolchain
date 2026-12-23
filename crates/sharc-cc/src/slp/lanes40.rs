// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Lane pairing of a loop body that moves 40-bit values (docs/design/simd40.md, "Two results
//! in one iteration"; ADR-TC-LANES40): two results computed by the same operations, for
//! example two channels through one filter with shared coefficients, run in PEx and PEy.
//!
//! The pairing is that of [`super`]: the same seeds, the same isomorphism, the same roles.
//! What differs is memory. A 40-bit value moves one an instruction in SIMD mode too: in a
//! block of 40-bit words only the explicit access happens (PGR 7-44), and the long word of
//! the default form goes through the one PX register (PGR 7-48). So:
//!
//! - the two lanes of a load or a store are any two 40-bit values of one kind, not two
//!   neighbouring words: a state array per channel pairs as well as an interleaved one;
//! - lane 0's value moves as it did. Lane 1's is loaded into the PEx half of a temporary
//!   and exchanged into its lane (`Rt <-> Sx`, the same in both modes, PGR 2-7), and
//!   stored after an exchange brings it to PEx, right after lane 0's move;
//! - a value both lanes read is loaded once for both: a native word by a broadcast load
//!   (I1 with BDCST1, I9 with BDCST9: the same 40 bits to Rx and Sx, PGR 6-24 and figure
//!   7-26) where its pointer is free for that, else once for each element; a long word by
//!   its transfer `Rx = PX`, which fills both elements (PX has no complement, PGR table
//!   4-43);
//! - the same word loaded again in the other lane (a coefficient read once per channel) is
//!   that one load, when no store between the two can write it.
//!
//! ```text
//!     I9 = k;  Sa = Rb (carried pair);  BIT SET MODE1 PEYEN | BDCST9;  NOP
//!     LCNTR = n, DO:
//!         c = PM(I9, ..)                      (both elements)
//!         x = DM(0, l);  t = DM(0, r);  t <-> S(x)
//!         computations                        (both elements)
//!         DM(0, l) = y;  y <-> S(y);  DM(0, r) = y
//!     BIT CLR MODE1 PEYEN | BDCST9;  NOP
//!     k = I9;  b = S(a)
//! ```
//!
//! Lane 1's moves cost one or two instructions more than they did, the computations half.
//! Whether that is shorter is decided as for the paired iterations of [`crate::simd`]: the
//! modulo scheduler plans the kernel of the loop as it is and of the paired one
//! ([`crate::sched::planned_len`]), and after allocation the driver compares the body the
//! paired loop got with the body of the same loop unpaired (`crate::pair40_slower`,
//! [`MFunc::no_pair40`]). The paired code is validated against the loop like any lane
//! pairing ([`crate::slp_tv`]). Every lane runs the operations of its result in their order,
//! so the results are the same bits, with or without `-ffast-math`.

use super::{
    access_step, append_carried_copies, build_invariants, carried_pairs, check_body_inst,
    convert_post_imms, emit_epilogue, find_carried, has_gather, is_rv, lane1_step, mconst,
    pm_broadcast, record_defs, refuse, roles_complete, setup_broadcasts, validate_simd_loop,
    Access, Body, Kind, Lanes, LoopSpan, Plan, Role, State, GATHER, UNSUPPORTED,
};
use crate::mir::{Addr, Class, MFunc, Reg, Sys, MI};
use std::collections::{BTreeMap, BTreeSet};

const PX: Reg = Reg::Sys(Sys::Px);

/// The bit of this form in [`MFunc::pair40`] and [`MFunc::no_pair40`] (crate::simd's forms
/// are 1 and 2).
pub(crate) const FORM: u8 = 4;

/// Cycles the paired loop must save over its passes: MODE1 on and off with their effect
/// latency, the copies to PEy and the read-backs.
const SETUP: i64 = 8;
/// The passes assumed for a loop whose count is not a constant: the sections of a short
/// filter cascade.
const UNKNOWN_PASSES: i64 = 4;

const PX_SHAPE: &str =
    "a move through PX that is not a load into or a store from a 40-bit register";
const NOT_ISOMORPHIC: &str =
    "not isomorphic: a carried value or a store of a 40-bit value without a partner";

// TRLC-LINKS: REQ-TC-1600
/// Whether `r` is PX or one of its halves.
fn px_any(r: Reg) -> bool {
    matches!(r, Reg::Sys(Sys::Px | Sys::Px1 | Sys::Px2))
}

// TRLC-LINKS: REQ-TC-1600
/// Whether `mi` moves a 40-bit value to or from memory or names PX.
fn moves_40(mf: &MFunc, mi: &MI) -> bool {
    let native = matches!(mi, MI::Ld(r, ..) | MI::St(r, ..) if mf.is_wide(*r));
    let (d, u) = mi.defs_uses();
    native || d.iter().chain(&u).any(|r| px_any(*r))
}

// TRLC-LINKS: REQ-TC-1600
/// Whether the body of the loop `span` moves 40-bit values: such a loop is paired here, by
/// the rules of this module, and every other loop by [`super`] as before.
pub(super) fn wanted(mf: &MFunc, span: LoopSpan) -> bool {
    let body = &mf.insts[span.d + 1..span.e];
    body.iter()
        .flat_map(crate::mi_parts)
        .any(|m| moves_40(mf, m))
}

// TRLC-LINKS: REQ-TC-1601
/// Why the loop ending at `end` is not paired at all: the driver's unpaired compile, `-Os`,
/// the measurement switch `SHARC_CC_NO_PAIR40`, a form the driver refused for its kernel
/// ([`MFunc::no_pair40`]), or the tests' switch.
fn switched_off(mf: &MFunc, end: u32) -> Option<&'static str> {
    let env = std::env::var_os("SHARC_CC_NO_PAIR40").is_some();
    let refused = mf.no_pair40.get(&end).is_some_and(|f| f & FORM != 0);
    let off = [
        mf.pair40_off,
        mf.opt_size,
        env,
        crate::hooks::inject::on("lanes40_off"),
    ];
    if off.contains(&true) {
        return Some("pairing of 40-bit loops is off");
    }
    refused.then_some("its kernel came out no shorter than the unpaired loop's")
}

// TRLC-LINKS: REQ-TC-1600, REQ-TC-1601
/// Lane-pairs the loop `span`, whose body moves 40-bit values; `Some` if it did. The loop is
/// recorded in [`MFunc::pair40`] with the kernel planned for it unpaired.
pub(super) fn transform(mf: &mut MFunc, span: LoopSpan) -> Option<()> {
    if let Some(why) = switched_off(mf, span.end) {
        return refuse(mf, span.end, why);
    }
    if super::pooled(span.end) {
        return refuse(mf, span.end, "no pool of 40-bit invariants");
    }
    let sisd = crate::sched::planned_len(mf, span.end)?;
    // The form on a copy: it is kept only if its planned kernel is shorter.
    let mut m = mf.clone();
    let new = build(&mut m, span)?;
    validate_simd_loop(&m, span, &new)?;
    m.insts.splice(span.d..=span.e, new);
    m.pair40.insert(span.end, (sisd, FORM));
    chosen(mf, &m, (span, sisd))?;
    *mf = m;
    Some(())
}

// TRLC-LINKS: REQ-TC-1603
/// The tests' switch `lanes40_always`: every loop that can be paired is, whatever its kernel
/// (the paired code of loops that pairing does not make faster runs on the simulator too).
pub(crate) fn always() -> bool {
    crate::hooks::inject::on("lanes40_always")
}

// TRLC-LINKS: REQ-TC-1601
/// Whether the paired loop `m` of `mf`'s loop `span` (planned kernel `sisd`) is planned
/// shorter by more than its set-up, and no longer per iteration than the loop with its
/// iterations paired ([`crate::simd::planned_pairs`]), which then gets its turn.
fn chosen(mf: &MFunc, m: &MFunc, (span, sisd): (LoopSpan, i32)) -> Option<()> {
    let len = crate::sched::planned_len(m, span.end)?;
    dump_plan(m, span.end, (len, sisd));
    if always() {
        return Some(());
    }
    let passes = crate::simd::passes(mf, span.d).map_or(UNKNOWN_PASSES, i64::from);
    if i64::from(sisd - len) * passes < SETUP {
        return refuse(mf, span.end, "the planned kernel is not shorter");
    }
    match crate::simd::planned_pairs(mf, span) {
        Some(two) if two < 2 * len => refuse(mf, span.end, "its paired iterations are shorter"),
        _ => Some(()),
    }
}

// TRLC-LINKS: REQ-TC-1601
/// `SHARC_CC_DUMP`: the planned kernels of the loop ending at `end`, paired (`len`) and as
/// it is (`sisd`); with `SHARC_CC_DUMP_PAIR40` the listing of the function with the pairing.
fn dump_plan(m: &MFunc, end: u32, (len, sisd): (i32, i32)) {
    if std::env::var_os("SHARC_CC_DUMP").is_none() {
        return;
    }
    eprintln!(
        "{}: 40-bit loop {end}: lanes of one iteration kernel {len}, plain {sisd}",
        m.name
    );
    if std::env::var_os("SHARC_CC_DUMP_PAIR40").is_some() {
        eprintln!("{}", m.listing());
    }
}

// TRLC-LINKS: REQ-TC-1600
/// The paired loop in place of the loop `span` of `m` (which gains its registers), or the
/// refusal.
fn build(m: &mut MFunc, span: LoopSpan) -> Option<Vec<MI>> {
    // The analysis reads a snapshot; the rewrite adds registers to `m`.
    let snap = m.clone();
    let (plan, twice) = plan_loop(&snap, span)?;
    Some(emit_loop(m, (&plan, &twice), span))
}

/// A checked pairing and its shared native loads that no broadcast pointer serves.
type Planned<'a> = (Plan<'a>, BTreeSet<usize>);

// TRLC-LINKS: REQ-TC-1600
/// Analyses the loop `span` of `snap`: a validated pairing, or the refusal.
fn plan_loop<'a>(snap: &'a MFunc, span: LoopSpan) -> Option<Planned<'a>> {
    let MI::Do(cnt, _) = snap.insts[span.d] else {
        return None;
    };
    let Some((mut ops, locs)) = crate::sched::body_ops_pub(snap, span.d, span.e) else {
        return refuse(
            snap,
            span.end,
            "body has control flow or unsupported instructions",
        );
    };
    crate::sched::fold_post_modify_pub(snap, &mut ops);
    let body = match prepared(snap, ops, span) {
        Ok(b) => b,
        Err(why) => return refuse(snap, span.end, why),
    };
    let Some(st) = seed(&body) else {
        return refuse(snap, span.end, NOT_ISOMORPHIC);
    };
    let (bc, carried_pairs) = checked(snap, (&body, &st), span)?;
    let plan = Plan {
        cnt,
        locs,
        body,
        st,
        bptr: bc.bptr,
        to_pm: bc.to_pm,
        carried_pairs,
    };
    Some((plan, bc.twice))
}

// TRLC-LINKS: REQ-TC-1600, REQ-TC-1602
/// The body of `ops` for pairing: each move through PX one operation, and the loads of a
/// word an earlier load already made dropped.
fn prepared<'a>(mf: &'a MFunc, ops: Vec<MI>, span: LoopSpan) -> Result<Body<'a>, &'static str> {
    let (ops, long) = canonical(mf, ops)?;
    let (ops, long) = forwarded(mf, (ops, long), span);
    let first = body(mf, ops, &long)?;
    let again = repeats(&first, span);
    if again.is_empty() {
        return Ok(first);
    }
    let (ops, long) = merged(&first, &long, &again);
    body(mf, ops, &long)
}

// TRLC-LINKS: REQ-TC-1600
/// The move of a 40-bit value through PX that starts `at`, as one operation on its
/// register: `PX = DM(a) (LW); x = PX` is the load `x = DM(a)`, `PX = x; DM(a) = PX (LW)`
/// the store. Any other operation that names PX (a half, a value moved from memory to
/// memory, two readers) is refused.
fn px_move(mf: &MFunc, at: &[MI]) -> Result<Option<MI>, &'static str> {
    let wide = |x: &Reg| is_rv(mf, *x) && mf.is_wide(*x);
    match at {
        [MI::Ld(PX, pm, a), MI::Mov(None, x, PX), ..] if wide(x) => {
            Ok(Some(MI::Ld(*x, *pm, a.clone())))
        }
        [MI::Mov(None, PX, x), MI::St(PX, pm, a), ..] if wide(x) => {
            Ok(Some(MI::St(*x, *pm, a.clone())))
        }
        [m, ..] if moves_px(m) => Err(PX_SHAPE),
        _ => Ok(None),
    }
}

// TRLC-LINKS: REQ-TC-1600
/// Whether `mi` names PX or one of its halves.
fn moves_px(mi: &MI) -> bool {
    let (d, u) = mi.defs_uses();
    d.iter().chain(&u).any(|r| px_any(*r))
}

// TRLC-LINKS: REQ-TC-1600
/// `ops` with every move through PX as one operation ([`px_move`]), and for each operation
/// whether it is one.
fn canonical(mf: &MFunc, ops: Vec<MI>) -> Result<(Vec<MI>, Vec<bool>), &'static str> {
    let mut out = Vec::with_capacity(ops.len());
    let mut long = Vec::with_capacity(ops.len());
    let mut k = 0;
    while k < ops.len() {
        let joined = px_move(mf, &ops[k..])?;
        long.push(joined.is_some());
        k += 1 + usize::from(joined.is_some());
        out.push(joined.unwrap_or_else(|| ops[k - 1].clone()));
    }
    Ok((out, long))
}

// TRLC-LINKS: REQ-TC-1601
/// The copy `d = s` of `ops[k]` when `s` can stand for `d` in the pass: two 40-bit data
/// registers, `d` set only here, read only after it and not after the loop, and `s` not set
/// from here on.
fn forwardable(mf: &MFunc, (ops, k): (&[MI], usize), span: LoopSpan) -> Option<(Reg, Reg)> {
    let MI::Mov(None, d, s) = ops[k] else {
        return None;
    };
    let wide = |r: Reg| is_rv(mf, r) && mf.is_wide(r);
    let sets = |m: &MI, r: Reg| m.defs_uses().0.contains(&r);
    let reads = |m: &MI, r: Reg| m.defs_uses().1.contains(&r);
    let d_once = ops.iter().filter(|m| sets(m, d)).count() == 1;
    let d_local = !ops[..k].iter().any(|m| reads(m, d)) && !read_outside(mf, d, span);
    let s_kept = !ops[k..].iter().any(|m| sets(m, s));
    let fits = [wide(d), wide(s), d != s, d_once, d_local, s_kept];
    fits.iter().all(|x| *x).then_some((d, s))
}

// TRLC-LINKS: REQ-TC-1601
/// `ops` without the copies whose source can stand for them ([`forwardable`]): register
/// allocation would join the two, and the plan of the kernel counts what will be there.
fn forwarded(
    mf: &MFunc,
    (mut ops, mut long): (Vec<MI>, Vec<bool>),
    span: LoopSpan,
) -> (Vec<MI>, Vec<bool>) {
    let next =
        |ops: &[MI]| (0..ops.len()).find_map(|k| Some((k, forwardable(mf, (ops, k), span)?)));
    while let Some((k, (d, s))) = next(&ops) {
        ops.remove(k);
        long.remove(k);
        let renamed = |r: Reg| if r == d { s } else { r };
        ops.iter_mut()
            .for_each(|m| m.map_regs(&mut |r, _| renamed(r)));
    }
    (ops, long)
}

// TRLC-LINKS: REQ-TC-1600
/// What the access `mi` moves when it moves a 40-bit register (`long`: through PX).
fn kind_of(mf: &MFunc, mi: &MI, long: bool) -> Option<Kind> {
    let (MI::Ld(r, ..) | MI::St(r, ..)) = mi else {
        return None;
    };
    let wide = is_rv(mf, *r) && mf.is_wide(*r);
    wide.then_some(if long { Kind::Long } else { Kind::Wide })
}

// TRLC-LINKS: REQ-TC-1600
/// Validates one operation of the body and returns its access if any ([`check_body_inst`]
/// for everything but the 40-bit accesses).
fn access(
    mf: &MFunc,
    (mi, long): (&MI, bool),
    cum: &mut BTreeMap<Reg, i64>,
) -> Result<Option<Access>, &'static str> {
    let Some(kind) = kind_of(mf, mi, long) else {
        return check_body_inst(mf, mi, cum);
    };
    let (MI::Ld(_, pm, a) | MI::St(_, pm, a)) = mi else {
        return Err(UNSUPPORTED);
    };
    let (ptr, off) = access_step(a, cum)?;
    Ok(Some(Access {
        ptr,
        off,
        store: matches!(mi, MI::St(..)),
        pm: *pm,
        kind,
    }))
}

// TRLC-LINKS: REQ-TC-1600
/// The body of the operations `ops` (`long`: the moves through PX), if every one is
/// supported: those of [`Body::new`] and 40-bit loads and stores.
fn body<'a>(mf: &'a MFunc, ops: Vec<MI>, long: &[bool]) -> Result<Body<'a>, &'static str> {
    if has_gather(&ops) {
        return Err(GATHER);
    }
    let mut def = BTreeMap::new();
    let mut mem = Vec::with_capacity(ops.len());
    let mut cum: BTreeMap<Reg, i64> = BTreeMap::new();
    for (k, mi) in ops.iter().enumerate() {
        mem.push(access(mf, (mi, long[k]), &mut cum)?);
        record_defs(mf, &mut def, (k, mi))?;
    }
    let carried = find_carried(&ops, &def);
    Ok(Body {
        mf,
        ops,
        def,
        carried,
        mem,
    })
}

// TRLC-LINKS: REQ-TC-1604
/// The words an access moves.
fn words(a: &Access) -> i64 {
    if a.kind == Kind::Long {
        2
    } else {
        1
    }
}

// TRLC-LINKS: REQ-TC-1604
/// Two accesses certainly touch different words: one pointer at words that do not overlap,
/// or pointers into different objects ([`crate::ptr_roots`], the globals a specialised
/// copy's parameters point into included).
fn apart(mf: &MFunc, a: &Access, c: &Access) -> bool {
    if a.ptr == c.ptr {
        let overlap = a.off < c.off + words(c) && c.off < a.off + words(a);
        return a.pm == c.pm && !overlap;
    }
    crate::ptr_roots::apart_by_objects(mf, a.ptr, c.ptr)
}

// TRLC-LINKS: REQ-TC-1602
/// Whether the code outside the loop `span` of `mf` reads `r`.
fn read_outside(mf: &MFunc, r: Reg, span: LoopSpan) -> bool {
    let outside = |k: usize| k < span.d || k > span.e;
    let reads = |mi: &MI| mi.defs_uses().1.contains(&r);
    mf.insts
        .iter()
        .enumerate()
        .any(|(k, mi)| outside(k) && reads(mi))
}

// TRLC-LINKS: REQ-TC-1602
/// The earlier load that `k` repeats: the same 40-bit word, with no store between the two
/// that may write it. `taken`: the loads that are repeats themselves.
fn first_load(b: &Body, taken: &BTreeMap<usize, usize>, k: usize) -> Option<usize> {
    let a = b.mem[k].filter(|a| !a.store && a.kind != Kind::Word)?;
    let same =
        |c: &Access| !c.store && (c.ptr, c.off, c.pm, c.kind) == (a.ptr, a.off, a.pm, a.kind);
    let kept = |s: usize| b.mem[s].is_none_or(|c| !c.store || apart(b.mf, &c, &a));
    (0..k)
        .filter(|j| !taken.contains_key(j))
        .find(|j| b.mem[*j].is_some_and(|c| same(&c)) && (j + 1..k).all(kept))
}

// TRLC-LINKS: REQ-TC-1602
/// The register the load `k` of `b` defines.
fn loaded(b: &Body, k: usize) -> Option<Reg> {
    match &b.ops[k] {
        MI::Ld(x, ..) => Some(*x),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1602
/// The loads of the body that repeat an earlier load of the same 40-bit word (a shared
/// coefficient read once for each channel), with that load: their register is used only in
/// its own iteration, so the earlier load's register can stand for it.
fn repeats(b: &Body, span: LoopSpan) -> BTreeMap<usize, usize> {
    let mut out: BTreeMap<usize, usize> = BTreeMap::new();
    for k in 0..b.ops.len() {
        let Some(x) = loaded(b, k) else { continue };
        if b.carried.contains(&x) || read_outside(b.mf, x, span) {
            continue;
        }
        if let Some(j) = first_load(b, &out, k) {
            out.insert(k, j);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-1602
/// The operations of `b` (`long`: its moves through PX) without the repeated loads `again`
/// (only their pointer steps stay), their registers renamed to the first load's.
fn merged(b: &Body, long: &[bool], again: &BTreeMap<usize, usize>) -> (Vec<MI>, Vec<bool>) {
    let pairs = again
        .iter()
        .filter_map(|(k, j)| loaded(b, *k).zip(loaded(b, *j)));
    let name: BTreeMap<Reg, Reg> = pairs.collect();
    let mut out = Vec::with_capacity(b.ops.len());
    let mut kept = Vec::with_capacity(b.ops.len());
    for (k, mi) in b.ops.iter().enumerate() {
        let repeat = again.contains_key(&k);
        let m = if repeat {
            lane1_step(mi)
        } else {
            Some(mi.clone())
        };
        let Some(mut m) = m else { continue };
        m.map_regs(&mut |r, _| *name.get(&r).unwrap_or(&r));
        kept.push(long[k] && !repeat);
        out.push(m);
    }
    (out, kept)
}

// TRLC-LINKS: REQ-TC-1600
/// The store that pairs with the store `k` (access `a`) from the pairing `st`: for a 32-bit
/// word the one at the next word, for a 40-bit value the first unpaired store of its kind
/// whose value is computed by the same operations, in either orientation.
fn store_pair(b: &Body, st: &State, (k, a): (usize, Access)) -> Option<State> {
    let pair = |(x, y): (usize, usize)| {
        let mut t = st.clone();
        b.pair_ops(&mut t, x, y).then_some(t)
    };
    if a.kind == Kind::Word {
        return pair((k, b.find_store_partner(st, a)?));
    }
    let free = |j: &usize| *j != k && !st.role.contains_key(j);
    let alike = |j: &usize| b.mem[*j].is_some_and(|c| c.store && c.kind == a.kind);
    let mut cands = (0..b.ops.len()).filter(free).filter(alike);
    cands.find_map(|j| pair((k, j)).or_else(|| pair((j, k))))
}

// TRLC-LINKS: REQ-TC-1600
/// Pairs the seeds: the carried registers as [`Body::seed`] does, then every store with its
/// partner ([`store_pair`]).
fn seed(b: &Body) -> Option<State> {
    let mut st = State::default();
    if !b.seed_carried(&mut st) {
        return None;
    }
    for k in 0..b.ops.len() {
        let Some(a) = b.mem[k].filter(|a| a.store && !st.role.contains_key(&k)) else {
            continue;
        };
        st = store_pair(b, &st, (k, a))?;
    }
    Some(st)
}

/// How the shared loads of a pairing reach both elements: the broadcast pointers (DM, PM),
/// whether the DM one moved to PM ([`pm_broadcast`]), and the native loads made once for
/// each element.
struct Shared {
    bptr: [Option<Reg>; 2],
    to_pm: bool,
    twice: BTreeSet<usize>,
}

// TRLC-LINKS: REQ-TC-1602
/// Whether every access through `p` is a shared load, all in one space: the pointer can be
/// a broadcast pointer.
fn broadcast_only(b: &Body, st: &State, p: Reg) -> bool {
    let through = |k: &usize| b.mem[*k].is_some_and(|a| a.ptr == p);
    let ks: Vec<usize> = (0..b.ops.len()).filter(through).collect();
    let shared = |k: &usize| st.role.get(k) == Some(&Role::Shared);
    let pm = |k: &usize| b.mem[*k].is_some_and(|a| a.pm);
    ks.iter().all(shared) && (ks.iter().all(pm) || !ks.iter().any(pm))
}

// TRLC-LINKS: REQ-TC-1602
/// The shared loads of `b` by kind `kind`: (operation, access).
fn shared_loads<'x>(
    b: &'x Body,
    st: &'x State,
    kind: Kind,
) -> impl Iterator<Item = (usize, Access)> + 'x {
    let shared = move |k: &usize| st.role.get(k) == Some(&Role::Shared);
    let of_kind = move |k: usize| b.mem[k].filter(|a| a.kind == kind).map(|a| (k, a));
    (0..b.ops.len()).filter(shared).filter_map(of_kind)
}

// TRLC-LINKS: REQ-TC-1602
/// The broadcast pointers (DM, PM) of the shared 32-bit loads, which need one as in
/// [`super`]: one pointer a space, with shared loads only.
fn word_pointers(b: &Body, st: &State) -> Result<[Option<Reg>; 2], &'static str> {
    let mut bptr: [Option<Reg>; 2] = [None, None];
    for (_, a) in shared_loads(b, st, Kind::Word) {
        let s = &mut bptr[usize::from(a.pm)];
        if s.is_some_and(|p| p != a.ptr) || !broadcast_only(b, st, a.ptr) {
            return Err("a shared 32-bit load without a broadcast pointer of its own");
        }
        *s = Some(a.ptr);
    }
    Ok(bptr)
}

// TRLC-LINKS: REQ-TC-1602
/// How the shared loads reach both elements. A 32-bit one needs a broadcast pointer
/// ([`word_pointers`]); a native 40-bit one takes a pointer that is still free in its space
/// when only shared loads go through it, else it is loaded once for each element; a long
/// word needs nothing (its transfer from PX fills both).
fn shared_loading(b: &Body, st: &State) -> Result<Shared, &'static str> {
    let mut bptr = word_pointers(b, st)?;
    for (_, a) in shared_loads(b, st, Kind::Wide) {
        let s = &mut bptr[usize::from(a.pm)];
        *s = s.or(broadcast_only(b, st, a.ptr).then_some(a.ptr));
    }
    let by_ptr = |(_, a): &(usize, Access)| bptr[usize::from(a.pm)] == Some(a.ptr);
    let twice = shared_loads(b, st, Kind::Wide).filter(|x| !by_ptr(x));
    let twice = twice.map(|(k, _)| k).collect();
    let (bptr, to_pm) = pm_broadcast(b, st, bptr);
    Ok(Shared { bptr, to_pm, twice })
}

// TRLC-LINKS: REQ-TC-1604
/// Where the access of operation `k` is in the paired pass: the operation it is laid out
/// with, and whether it follows that operation's own access (lane 1's move of a 40-bit
/// value; a 32-bit word of lane 1 moves with lane 0's).
fn place(b: &Body, st: &State, k: usize) -> (usize, bool) {
    match st.role.get(&k) {
        Some(Role::Lane1(p)) => (*p, b.mem[k].is_some_and(|a| a.kind != Kind::Word)),
        _ => (k, false),
    }
}

// TRLC-LINKS: REQ-TC-1604
/// Memory order: every two accesses whose order in the paired pass differs from the
/// source's are two loads or certainly touch different words ([`apart`]).
fn order_kept(b: &Body, st: &State) -> bool {
    let n = b.ops.len();
    let moved = |x: usize, y: usize| place(b, st, x) > place(b, st, y);
    (0..n).all(|x| {
        (x + 1..n).all(|y| match (b.mem[x], b.mem[y]) {
            (Some(a), Some(c)) if moved(x, y) => !(a.store || c.store) || apart(b.mf, &a, &c),
            _ => true,
        })
    })
}

// TRLC-LINKS: REQ-TC-1600
/// Whether the loop whose `DO` is at `d` lies inside a SIMD region already.
fn inside_region(mf: &MFunc, d: usize) -> bool {
    let last = mf.insts[..d].iter().rev().find_map(|m| match m {
        MI::SimdOn(..) => Some(true),
        MI::SimdOff(_) => Some(false),
        _ => None,
    });
    last.unwrap_or(false)
}

// TRLC-LINKS: REQ-TC-1600, REQ-TC-1604
/// The checks of a pairing `st` of the body `b` of the loop `span`: every operation has a
/// role, the shared loads reach both elements, the memory order is the source's, no value
/// of lane 1 but a carried one is read after the loop, and no SIMD region is around it.
/// Returns how the shared loads are made and the carried pairs, or the refusal.
fn checked(
    mf: &MFunc,
    (b, st): (&Body, &State),
    span: LoopSpan,
) -> Option<(Shared, Vec<(Reg, Reg)>)> {
    if let Err(why) = roles_complete(mf, b, st) {
        return refuse(mf, span.end, why);
    }
    let shared = match shared_loading(b, st) {
        Ok(s) => s,
        Err(why) => return refuse(mf, span.end, why),
    };
    if !order_kept(b, st) {
        return refuse(
            mf,
            span.end,
            "memory order: a lane 1 access moves past a store",
        );
    }
    let Some(carried) = carried_pairs(mf, (b, st), (span.d, span.e)) else {
        return refuse(mf, span.end, "a lane 1 value is used after the loop");
    };
    if inside_region(mf, span.d) {
        return refuse(mf, span.end, "already inside a SIMD region");
    }
    Some((shared, carried))
}

// TRLC-LINKS: REQ-TC-1600
/// A fresh 40-bit data register.
fn wide_reg(mf: &mut MFunc) -> Reg {
    let r = mf.vreg(Class::R);
    if let Reg::V(n) = r {
        mf.wide.insert(n);
    }
    r
}

// TRLC-LINKS: REQ-TC-1600
/// Adds the pointer step of `mi` to the running offsets `cum`.
fn stepped(cum: &mut BTreeMap<Reg, i64>, mi: &MI) {
    let (p, c) = match mi {
        MI::Ld(_, _, Addr::PostImm(p, c)) | MI::St(_, _, Addr::PostImm(p, c)) => {
            (*p, i64::from(*c))
        }
        MI::Ld(_, _, Addr::Post(p, m)) | MI::St(_, _, Addr::Post(p, m)) => {
            (*p, mconst(m).unwrap_or(0))
        }
        MI::Modify(p, q, c) if p == q => (*p, i64::from(*c)),
        _ => return,
    };
    *cum.entry(p).or_insert(0) += c;
}

/// The paired pass as it is laid out: the rewriting of [`super`], the shared native loads
/// made once for each element, the loop's instructions, the words every pointer has stepped
/// by so far, and the code.
struct Pass<'p, 'b, 'a> {
    lanes: Lanes<'b, 'a>,
    twice: &'p BTreeSet<usize>,
    span: LoopSpan,
    cum: BTreeMap<Reg, i64>,
    out: Vec<MI>,
}

impl Pass<'_, '_, '_> {
    // TRLC-LINKS: REQ-TC-1600
    fn push(&mut self, mi: MI) {
        stepped(&mut self.cum, &mi);
        self.out.push(mi);
    }

    // TRLC-LINKS: REQ-TC-1600
    /// The address of the access of operation `k` from its pointer as it is now.
    fn word(&self, k: usize) -> (bool, Addr) {
        let a = self.lanes.b.mem[k].expect("a memory access");
        let done = self.cum.get(&a.ptr).copied().unwrap_or(0);
        (a.pm, Addr::Off(a.ptr, (a.off - done) as i32))
    }

    // TRLC-LINKS: REQ-TC-1600
    /// A load of `r`: the native word, or the long word through PX (in SIMD mode the
    /// transfer fills both elements, PGR table 4-43).
    fn fetch(&mut self, kind: Kind, (r, pm, a): (Reg, bool, Addr)) {
        if kind == Kind::Long {
            self.push(MI::Ld(PX, pm, a));
            self.push(MI::Mov(None, r, PX));
        } else {
            self.push(MI::Ld(r, pm, a));
        }
    }

    // TRLC-LINKS: REQ-TC-1600
    /// A store of PEx's `r` (`PX = Rx` reads PEx only, PGR table 4-44).
    fn put(&mut self, kind: Kind, (r, pm, a): (Reg, bool, Addr)) {
        if kind == Kind::Long {
            self.push(MI::Mov(None, PX, r));
            self.push(MI::St(PX, pm, a));
        } else {
            self.push(MI::St(r, pm, a));
        }
    }

    // TRLC-LINKS: REQ-TC-1600, REQ-TC-1602
    /// The load `x = (pm, a)` for PEx, and for PEy the word of operation `pey` (lane 1's
    /// partner, or the same word again for a shared load without a broadcast pointer) into
    /// the PEx half of a temporary and exchanged into `x`.
    fn load(
        &mut self,
        mf: &mut MFunc,
        (kind, pey): (Kind, Option<usize>),
        (x, pm, a): (Reg, bool, Addr),
    ) {
        self.fetch(kind, (x, pm, a));
        let Some(p) = pey else { return };
        let t = wide_reg(mf);
        let (pm1, a1) = self.word(p);
        self.fetch(kind, (t, pm1, a1));
        self.push(MI::Swap(t, x));
    }

    // TRLC-LINKS: REQ-TC-1600
    /// Whether nothing reads `x` after operation `k`: it is defined in the body, not carried,
    /// not read after the loop and by no later operation.
    fn dead_after(&self, k: usize, x: Reg) -> bool {
        let b = self.lanes.b;
        let local = b.def.contains_key(&x) && !b.carried.contains(&x);
        let named = |m: &MI| {
            let (d, u) = m.defs_uses();
            d.contains(&x) || u.contains(&x)
        };
        local && !b.ops[k + 1..].iter().any(named) && !read_outside(b.mf, x, self.span)
    }

    // TRLC-LINKS: REQ-TC-1600
    /// A register whose PEx half holds PEy's value of `x` after the store `k`: `x` itself
    /// when both lanes store one value (`same`); `x` after `Rx <-> Sx` when nothing reads
    /// it later; else a copy exchanged in itself.
    fn pey_value(&mut self, mf: &mut MFunc, (k, x, same): (usize, Reg, bool)) -> Reg {
        if same {
            return x;
        }
        if self.dead_after(k, x) {
            self.push(MI::Swap(x, x));
            return x;
        }
        let t = wide_reg(mf);
        self.push(MI::Mov(None, t, x));
        self.push(MI::Swap(t, t));
        t
    }

    // TRLC-LINKS: REQ-TC-1600
    /// The store `(pm, a) = x` of operation `k` for PEx, then PEy's value to the word of
    /// lane 1's partner `p`.
    fn store(&mut self, mf: &mut MFunc, (kind, k, p): (Kind, usize, usize), m: MI) {
        let MI::St(x, pm, a) = m else { return };
        let b = self.lanes.b;
        let same = matches!((&b.ops[k], &b.ops[p]), (MI::St(v, ..), MI::St(w, ..)) if v == w);
        self.put(kind, (x, pm, a));
        let v = self.pey_value(mf, (k, x, same));
        let (pm1, a1) = self.word(p);
        self.put(kind, (v, pm1, a1));
    }

    // TRLC-LINKS: REQ-TC-1600, REQ-TC-1602
    /// The operation `m` (lane 0's, on the pair registers, or a shared one) of the body's
    /// operation `k`, and PEy's own move of a 40-bit value: the access of operation `pey`.
    fn moved(&mut self, mf: &mut MFunc, m: MI, (k, pey): (usize, Option<usize>)) {
        let kind = self.lanes.b.mem[k].map_or(Kind::Word, |a| a.kind);
        match (m, pey) {
            (m, _) if kind == Kind::Word => self.push(m),
            (MI::Ld(x, pm, a), _) => self.load(mf, (kind, pey), (x, pm, a)),
            (m, Some(p)) => self.store(mf, (kind, k, p), m),
            (m, None) => self.push(m),
        }
    }

    // TRLC-LINKS: REQ-TC-1600, REQ-TC-1602
    /// Operation `k` of the body in the paired pass: lane 1's only as its pointer step,
    /// lane 0's on the pair registers with PEy's move after it, a shared one as it is.
    fn op(&mut self, mf: &mut MFunc, k: usize) {
        let mi = &self.lanes.b.ops[k];
        match self.lanes.st.role.get(&k) {
            Some(Role::Lane1(_)) => {
                if let Some(step) = lane1_step(mi) {
                    self.push(step);
                }
            }
            Some(Role::Lane0(p)) => {
                let (m, _) = self.lanes.lane0(mf, mi, *p);
                self.moved(mf, m, (k, Some(*p)));
            }
            _ => {
                let (m, _) = self.lanes.shared(mf, mi);
                let again = self.twice.contains(&k).then_some(k);
                self.moved(mf, m, (k, again));
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-1600
/// Makes the registers of the invariant pairs `fresh` that hold 40-bit values 40-bit ones.
fn widen(mf: &mut MFunc, fresh: &BTreeMap<(Reg, Reg), Reg>) {
    for ((a, _), v) in fresh {
        if let (true, Reg::V(n)) = (mf.is_wide(*a), *v) {
            mf.wide.insert(n);
        }
    }
}

// TRLC-LINKS: REQ-TC-1600, REQ-TC-1602
/// Builds the code that replaces the loop `span`: the set-up and the body of
/// `super::emit_simd_loop`, the body laid out by [`Pass`].
fn emit_loop(mf: &mut MFunc, (plan, twice): (&Plan, &BTreeSet<usize>), span: LoopSpan) -> Vec<MI> {
    let (marks, mut new): (Vec<MI>, Vec<MI>) = plan
        .locs
        .iter()
        .cloned()
        .partition(|m| m.wcet_loop().is_some());
    let (fresh, mut copies) = build_invariants(mf, &plan.st, (&BTreeMap::new(), &mut new));
    widen(mf, &fresh);
    append_carried_copies(plan, &mut copies);
    let mask = setup_broadcasts(&plan.bptr, &mut new);
    new.push(MI::SimdOn(copies, mask));
    new.push(MI::Do(plan.cnt, span.end));
    let body_at = new.len();
    new.extend(marks);
    let lanes = Lanes {
        b: &plan.body,
        st: &plan.st,
        fresh,
        pool: BTreeMap::new(),
        pool_ptr: None,
        bptr: plan.bptr,
        to_pm: plan.to_pm,
    };
    let mut pass = Pass {
        lanes,
        twice,
        span,
        cum: BTreeMap::new(),
        out: new,
    };
    for k in 0..plan.body.ops.len() {
        pass.op(mf, k);
    }
    let mut new = pass.out;
    convert_post_imms(mf, &mut new, body_at);
    emit_epilogue(plan, (span.end, mask), &mut new);
    new
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Comp, Op2};

    /// A function with a pointer and `n` 40-bit data registers.
    fn func(n: usize) -> (MFunc, Reg, Vec<Reg>) {
        let mut mf = MFunc::default();
        let p = mf.vreg(Class::I1);
        let vals = (0..n).map(|_| wide_reg(&mut mf)).collect();
        (mf, p, vals)
    }

    fn span() -> LoopSpan {
        LoopSpan { d: 0, e: 0, end: 0 }
    }

    fn acc(ptr: Reg, off: i64, kind: Kind) -> Access {
        Access {
            ptr,
            off,
            store: true,
            pm: false,
            kind,
        }
    }

    // TRLC-LINKS: REQ-TC-1604
    /// Through one pointer the offsets and the widths decide (a long word is two words);
    /// two pointers of unknown objects are not known apart.
    #[test]
    fn accesses_apart_by_offset_and_width() {
        let (mut mf, p, _) = func(0);
        let q = mf.vreg(Class::I1);
        let long = acc(p, 0, Kind::Long);
        let next = apart(&mf, &long, &acc(p, 1, Kind::Long));
        let after = apart(&mf, &long, &acc(p, 2, Kind::Long));
        let before = apart(&mf, &acc(p, -1, Kind::Wide), &long);
        let other = apart(&mf, &long, &acc(q, 8, Kind::Long));
        assert_eq!([next, after, before, other], [false, true, true, false]);
    }

    // TRLC-LINKS: REQ-TC-1600
    /// A long word's access and its transfer are one operation on the data register; a half
    /// of PX, or PX to something else than a 40-bit register, is refused.
    #[test]
    fn moves_through_px_join_into_one_access() {
        let (mut mf, p, v) = func(2);
        let narrow = mf.vreg(Class::R);
        let at = |o| Addr::Off(p, o);
        let ops = vec![
            MI::Ld(PX, false, at(0)),
            MI::Mov(None, v[0], PX),
            MI::Mov(None, v[1], v[0]),
            MI::Mov(None, PX, v[1]),
            MI::St(PX, false, at(2)),
        ];
        let (joined, long) = canonical(&mf, ops).unwrap();
        assert_eq!(long, [true, false, true]);
        assert!(matches!(joined[0], MI::Ld(x, false, _) if x == v[0]));
        assert!(matches!(joined[2], MI::St(x, false, _) if x == v[1]));
        let half = vec![MI::Ld(Reg::Sys(Sys::Px1), false, at(0))];
        let to_narrow = vec![MI::Ld(PX, false, at(0)), MI::Mov(None, narrow, PX)];
        assert!(canonical(&mf, half).is_err());
        assert!(canonical(&mf, to_narrow).is_err());
    }

    // TRLC-LINKS: REQ-TC-1601
    /// A copy whose source can stand for it is gone and its readers read the source; a
    /// carried register's copy (read before it is set) stays.
    #[test]
    fn copies_are_forwarded_unless_carried() {
        let (mf, p, v) = func(4);
        let mul = |d, a| MI::Comp(None, Comp::Op2(Op2::FMul, d, a, a));
        let ops = vec![
            mul(v[2], v[3]),
            MI::Ld(v[0], false, Addr::Off(p, 0)),
            MI::Mov(None, v[1], v[0]),
            mul(v[2], v[1]),
            MI::Mov(None, v[3], v[2]),
        ];
        let long = vec![false; ops.len()];
        let (out, long) = forwarded(&mf, (ops, long), span());
        assert_eq!((out.len(), long.len()), (4, 4));
        assert!(matches!(&out[2], MI::Comp(None, Comp::Op2(_, _, a, _)) if *a == v[0]));
        assert!(matches!(out[3], MI::Mov(None, d, _) if d == v[3]));
    }

    // TRLC-LINKS: REQ-TC-1602
    /// The second load of a word is the first one's register when no store between them
    /// may write the word; a store to it between the two keeps both loads.
    #[test]
    fn a_word_loaded_twice_is_loaded_once() {
        let (mf, p, v) = func(3);
        let at = |o| Addr::Off(p, o);
        let mul = MI::Comp(None, Comp::Op2(Op2::FMul, v[2], v[1], v[1]));
        let loads = |store_at: i32| {
            let ops = vec![
                MI::Ld(v[0], false, at(0)),
                MI::St(v[0], false, at(store_at)),
                MI::Ld(v[1], false, at(0)),
                mul.clone(),
            ];
            let b = body(&mf, ops, &[false; 4]).unwrap();
            repeats(&b, span())
        };
        assert_eq!(loads(1), BTreeMap::from([(2, 0)]));
        assert!(loads(0).is_empty());
        let ops = vec![MI::Ld(v[0], false, at(0)), MI::Ld(v[1], false, at(0)), mul];
        let b = body(&mf, ops, &[false; 3]).unwrap();
        let (out, _) = merged(&b, &[false; 3], &repeats(&b, span()));
        assert_eq!(out.len(), 2);
        assert!(matches!(&out[1], MI::Comp(None, Comp::Op2(_, _, a, _)) if *a == v[0]));
    }
}

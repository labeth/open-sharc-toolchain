// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Code generation for SIMD iteration pairing: profitability check, pointer alias guards,
//! SIMD prologue/body/epilogue, odd-iteration scalar tail and guarded fallback loop.

use super::analyse::{analyse, fixup_setter, is_conditional, BodyAnalysis, Reduction};
use super::is_r;
use crate::mir::{Addr, Cc, Class, Comp, Fixup, Imm, MFunc, Op1, Op2, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-054
/// Whether `mf` has a SIMD division fix-up (a paired loop's build mode
/// super::set_unhoisted can change it).
pub(crate) fn has_lanes_fixup(mf: &MFunc) -> bool {
    mf.insts
        .iter()
        .any(|m| matches!(m, MI::Comp(_, Comp::Fixup(Fixup::DivLanes, ..))))
}

/// Location and header operands of an eligible hardware loop.
#[derive(Clone, Copy)]
pub(super) struct LoopSite {
    pub d: usize,
    pub e: usize,
    pub cnt: Reg,
    pub end: u32,
}

// TRLC-LINKS: REQ-TC-054
/// Transpose two frames at a time. The C restrict proof permits reading
/// the second frame early; the word offsets below prove the physical layout.
pub(super) fn deinterleave(mf: &mut MFunc, site: LoopSite) -> Option<()> {
    let LoopSite { d, e, cnt, end } = site;
    if !mf.streams.contains(&end) || !crate::target::five_stage() {
        return None;
    }
    let (body, locs) = crate::sched::body_ops_pub(mf, d, e)?;
    let [ref copies @ .., MI::Modify(src, s, width), MI::Modify(dst, t, 1)] = body[..] else {
        return None;
    };
    let [_, _, _, MI::St(_, false, Addr::Off(_, pitch)), ..] = *copies else {
        return None;
    };
    let n = crate::sched::const_reg(mf, cnt)?;
    if src != s
        || dst != t
        || src == dst
        || !(2..=30).contains(&width)
        || width % 2 != 0
        || copies.len() != 2 * width as usize
        || !(4..=31).contains(&pitch)
        || !(4..=pitch as u32).contains(&n)
        || n % 2 != 0
    {
        return None;
    }
    let mut temps = BTreeSet::new();
    for (k, pair) in copies.chunks_exact(2).enumerate() {
        let [MI::Ld(x, false, Addr::Off(p, i)), MI::St(y, false, Addr::Off(q, j))] = *pair else {
            return None;
        };
        if (p, q, i, j) != (src, dst, k as i32, k as i32 * pitch)
            || x != y
            || !x.is_virtual()
            || mf.class_of(x) != Some(Class::R)
            || mf.is_wide(x)
        {
            return None;
        }
        temps.insert(x);
    }
    if used_outside(mf, &temps, (d, e)) {
        return None;
    }
    let mut code = Vec::new();
    let rewind = 2 - (width - 1) * pitch;
    let last_store = if rewind >= -32 {
        Addr::PostImm(dst, rewind)
    } else {
        if crate::isel::FIXED_M.with(|c| c.get()) {
            return None;
        }
        let m = mf.vreg(Class::M1);
        code.push(MI::Li(m, Imm::Num(rewind as u32)));
        Addr::Post(dst, m)
    };
    let a = mf.vreg(Class::R);
    let b = mf.vreg(Class::R);
    code.extend([
        MI::SimdOn(Vec::new(), 0),
        MI::Do(Reg::LoopImm((n / 2) as u16), end),
    ]);
    code.extend(locs);
    // Exchange Rb with Sa (PGR 2-7, 9-22): [a0,b0], [a1,b1] become [a0,a1], [b0,b1].
    // The final tile advances the cursors by two frames and two samples.
    for k in (0..width).step_by(2) {
        let last = k + 2 == width;
        code.extend([
            MI::Ld(a, false, Addr::PostImm(src, width)),
            MI::Ld(
                b,
                false,
                Addr::PostImm(src, if last { 2 } else { 2 - width }),
            ),
            MI::Swap(b, a),
            MI::St(a, false, Addr::PostImm(dst, pitch)),
            MI::St(
                b,
                false,
                if last {
                    last_store.clone()
                } else {
                    Addr::PostImm(dst, pitch)
                },
            ),
        ]);
    }
    code.extend([MI::LoopEnd(end), MI::SimdOff(0)]);
    mf.insts.splice(d..=e, code);
    Some(())
}

#[derive(Clone, Copy)]
struct PairLabels {
    fb: u32,
    tail: u32,
    fe: u32,
    exit: u32,
}

/// The original loop of a paired one: its start and end labels, count, loop-bound markers,
/// body and reductions.
struct Orig<'a> {
    labels: (u32, u32),
    cnt: Reg,
    marks: &'a [MI],
    body: &'a [MI],
    reds: &'a [Reduction],
}

/// Measured on the sharc-bench kernels (docs/perf.md, "Iteration pairing by work"): the
/// 16-tap dot products (body 6, work 48) and 8-tap phases (work 24) ran slower paired; loops
/// of work 64 and more (32 iterations of 4 operations, the piano resonators at 72-88) ran
/// faster. 49 keeps the gains of both sides on every kernel but one (biquad cascade, a
/// 16-iteration loop of 4 operations, +35 cycles).
const MIN_PAIRED_WORK: u32 = 49;

// TRLC-LINKS: REQ-TC-054
/// The trip count of the loop starting at `d` when its count register is last set before it
/// by an immediate load (straight-line code; a performance hint only).
pub(super) fn const_trip(mf: &MFunc, d: usize, cnt: Reg) -> Option<u32> {
    let k = mf.insts[..d]
        .iter()
        .rposition(|m| m.defs_uses().0.contains(&cnt))?;
    match &mf.insts[k] {
        MI::Li(_, Imm::Num(n)) => Some(*n),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-054
/// Least work, in body operations of the iterations the pairing saves (half the trip
/// count times the body length), for which iteration pairing of a loop with a constant
/// trip count pays for its set-up: the pair count and its test, the M registers, MODE1 on
/// and off, the partial sums combined and the odd-count test around the paired loop.
/// `SHARC_CC_SIMD_MIN_WORK=n` overrides [`MIN_PAIRED_WORK`] (0: pair every eligible loop).
fn min_paired_work() -> u32 {
    std::env::var("SHARC_CC_SIMD_MIN_WORK")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(MIN_PAIRED_WORK)
}

/// The trip count [`pairing_pays`] assumes for a loop whose count is not a constant: one
/// audio block of the kernels measured (sharc-bench, docs/perf.md). A shorter body than
/// `2 * MIN_PAIRED_WORK / UNKNOWN_TRIP` operations then stays unpaired: `mem_zero` (a
/// store and its step, 29 to 32 words) ran 953 cycles unpaired against 961 paired on the
/// ADSP-2146x and 970 against 1,098 on SHARC+, where the odd-count branch alternates.
pub(super) const UNKNOWN_TRIP: u32 = 32;

// TRLC-LINKS: REQ-TC-054
/// Whether pairing the iterations of a loop (constant trip count `trip`, else
/// [`UNKNOWN_TRIP`]; `len` body operations) saves more than its set-up costs.
fn pairing_pays(trip: Option<u32>, len: usize) -> bool {
    let n = trip.unwrap_or(UNKNOWN_TRIP);
    u64::from(n / 2) * len as u64 >= u64::from(min_paired_work())
}

// TRLC-LINKS: REQ-TC-054
/// Some instruction outside `d..=e` uses one of `defs`.
pub(super) fn used_outside(mf: &MFunc, defs: &BTreeSet<Reg>, (d, e): (usize, usize)) -> bool {
    mf.insts
        .iter()
        .enumerate()
        .filter(|(k, _)| *k <= d || *k > e)
        .any(|(_, mi)| mi.defs_uses().1.iter().any(|r| defs.contains(r)))
}

// TRLC-LINKS: REQ-TC-054
pub(super) fn non_red_defs(mf: &MFunc, body: &[MI], reds: &[Reduction]) -> BTreeSet<Reg> {
    body.iter()
        .flat_map(|m| m.defs_uses().0)
        .filter(|r| is_r(mf, *r) && !reds.iter().any(|x| x.acc == *r))
        .collect()
}

// TRLC-LINKS: REQ-TC-054
fn addr_base(a: &Addr) -> Reg {
    match a {
        Addr::Off(p, _) | Addr::Post(p, _) | Addr::PostImm(p, _) | Addr::PreM(p, _) => *p,
        _ => Reg::M(5),
    }
}

// TRLC-LINKS: REQ-TC-054
fn step_mreg(down: bool, pm: bool) -> u8 {
    match (down, pm) {
        (false, false) => 4,
        (false, true) => 12,
        (true, false) => 2,
        (true, true) => 10,
    }
}

// TRLC-LINKS: REQ-TC-054
/// After the pointer's step (now +-2), one word less (upwards) or more.
fn off_delta(info: &BodyAnalysis, ptr: Reg, k: usize) -> i32 {
    if !info.steps.iter().any(|s| s.0 == ptr && s.1 < k) {
        return 0;
    }
    if info.is_down(&ptr) {
        1
    } else {
        -1
    }
}

// TRLC-LINKS: REQ-TC-054
fn rewrite_addr(a: &mut Addr, pm: bool, ctx: (&BodyAnalysis, usize)) {
    let (info, k) = ctx;
    match a {
        Addr::PostImm(p, _) | Addr::Post(p, _) => {
            *a = Addr::Post(*p, Reg::M(step_mreg(info.is_down(p), pm)));
        }
        Addr::Off(p, o) => *o += off_delta(info, *p, k),
        _ => unreachable!(),
    }
}

// TRLC-LINKS: REQ-TC-054
/// Downward streams through the complement register.
fn to_complement(m: MI, info: &BodyAnalysis) -> MI {
    match m {
        MI::Ld(r, pm, a) if info.is_down(&addr_base(&a)) => MI::LdC(r, pm, a),
        MI::St(r, pm, a) if info.is_down(&addr_base(&a)) => MI::StC(r, pm, a),
        m => m,
    }
}

// TRLC-LINKS: REQ-TC-054
fn rewrite_body_inst(mi: &MI, info: &BodyAnalysis, k: usize) -> MI {
    let mut m = mi.clone();
    match &mut m {
        MI::Ld(_, pm, a) | MI::St(_, pm, a) => rewrite_addr(a, *pm, (info, k)),
        MI::Modify(p, _, c) => *c = if info.is_down(p) { -2 } else { 2 },
        _ => {}
    }
    to_complement(m, info)
}

// TRLC-LINKS: REQ-TC-054
fn is_renameable_def(mf: &MFunc, r: Reg, reds: &[Reduction]) -> bool {
    is_r(mf, r) && !reds.iter().any(|x| x.acc == r)
}

// TRLC-LINKS: REQ-TC-054
/// The body with fresh virtual registers for its R-class definitions (they are local to an
/// iteration, except the reduction accumulators), so the copies do not share live ranges.
/// A conditional definition keeps the register of the value it may leave unchanged.
fn rename(mf: &mut MFunc, body: &[MI], reds: &[Reduction]) -> Vec<MI> {
    let mut map: BTreeMap<Reg, Reg> = BTreeMap::new();
    let mut out = Vec::new();
    for mi in body {
        let mut m = mi.clone();
        let defs = mi.defs_uses().0;
        let fresh = |r: Reg, mf: &MFunc| defs.contains(&r) && is_renameable_def(mf, r, reds);
        let cond = is_conditional(mi);
        m.map_regs(&mut |r, is_def| {
            if is_def && !cond && fresh(r, mf) {
                let n = mf.vreg_like(r);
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

struct Emitter<'a> {
    mf: &'a mut MFunc,
    out: Vec<MI>,
    /// The loop's exact trip count, when an immediate load sets it ([`exact_trip`]).
    trip: Option<u32>,
    /// Pool mode (crate::slp::set_pooled): the loop invariants re-loaded from a pool.
    pooled: bool,
    /// The division fix-up tests stay in place (super::set_unhoisted).
    unhoisted: bool,
    /// The pooled invariants (word offsets in the pool) and the pool's pointer.
    pool: (BTreeMap<Reg, i32>, Option<Reg>),
    /// The body operations emitted so far, and for each pooled invariant its last load:
    /// register and the operation count then ([`POOL_REUSE`]).
    loaded: (usize, BTreeMap<Reg, (Reg, usize)>),
}

/// A pooled invariant's load serves the uses in this many body operations after it (the
/// compare and the conditional move of a clamp read the same bound): one register live a
/// little longer against one load less.
const POOL_REUSE: usize = 2;

/// Parameters for emitting a software-pipelined DM+PM dual-move SIMD copy loop.
struct DualCopy<'a> {
    site: LoopSite,
    labels: PairLabels,
    src: Reg,
    dst: Reg,
    offset: Option<i32>,
    val: Reg,
    marks: &'a [MI],
    dst_dead: bool,
}

impl<'a> Emitter<'a> {
    // TRLC-LINKS: REQ-TC-054
    fn ptr_r(&mut self, ptrs: &mut BTreeMap<Reg, Reg>, ptr: Reg) -> Reg {
        if let Some(&r) = ptrs.get(&ptr) {
            return r;
        }
        let r = self.mf.vreg(Class::R);
        self.out.push(MI::Mov(None, r, ptr));
        ptrs.insert(ptr, r);
        r
    }

    // TRLC-LINKS: REQ-TC-054
    fn delta_r(&mut self, consts: &mut BTreeMap<i32, Reg>, delta: i32) -> Reg {
        if let Some(&r) = consts.get(&delta) {
            return r;
        }
        let r = self.mf.vreg(Class::R);
        self.out.push(MI::Li(r, Imm::Num(delta as u32)));
        consts.insert(delta, r);
        r
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-601
    fn separate_buffers(&self, src: Reg, dst: Reg) -> bool {
        crate::target::five_stage() && crate::ptr_roots::apart(self.mf, src, dst)
    }

    // TRLC-LINKS: REQ-TC-054
    /// Pointer distance checks: access a (earlier) of iteration i + 1 and b of iteration i
    /// meet iff pb + off_b == pa + off_a + s. Straight-line register copies before `site_d`
    /// are canonicalised so identical pointers drop impossible `delta != 0` checks and
    /// duplicate pairs/pointer moves/constants are shared.
    fn emit_alias_checks(&mut self, info: &BodyAnalysis, site_d: usize, fb: u32) {
        let copies = block_copies(self.mf, site_d);
        let (checks, always_fb) = collect_alias_checks(info, &copies);
        if always_fb {
            self.out.push(MI::Jump(None, fb, false));
            return;
        }
        let mut ptrs = BTreeMap::new();
        let mut consts = BTreeMap::new();
        for (ca, cb, delta) in checks {
            // As in SLP, accesses rooted at distinct global objects cannot meet.
            // Keep the distance test for unknown roots and offsets of one object.
            if self.separate_buffers(ca, cb) {
                continue;
            }
            let pa = self.ptr_r(&mut ptrs, ca);
            let pb = self.ptr_r(&mut ptrs, cb);
            let k = self.delta_r(&mut consts, delta);
            let diff = self.mf.vreg(Class::R);
            self.out
                .push(MI::Comp(None, Comp::Op2(Op2::Sub, diff, pb, pa)));
            self.out.push(MI::Comp(None, Comp::Comp(diff, k)));
            self.out.push(MI::Jump(Some(Cc::Eq), fb, false));
        }
    }

    // TRLC-LINKS: REQ-TC-054
    fn emit_down_setup(&mut self, down: &[Reg]) {
        if down.is_empty() {
            return;
        }
        // Downward pointers: step -2 in M2/M10 (callee-saved, the frame saves them), and
        // start one word lower (the PEy word of the first pair).
        self.out.push(MI::Li(Reg::M(2), Imm::Num(-2i32 as u32)));
        self.out.push(MI::Li(Reg::M(10), Imm::Num(-2i32 as u32)));
        for &p in down {
            self.out.push(MI::Modify(p, p, -1));
        }
    }

    // TRLC-LINKS: REQ-TC-147
    /// Pool mode: the invariants of the SIMD body go to a stack pool, each in two adjacent
    /// words (2j for PEx, 2j + 1 for PEy, the same value), and are re-loaded before each use
    /// by a SIMD access through a pointer that is not the frame pointer (PGR table 6-4), so
    /// they hold no register through the region. 40-bit values (`MFunc::wide`) stay in
    /// registers: a memory word holds 32 bits. Returns the invariants left in registers.
    fn make_pool(&mut self, invariants: &[Reg]) -> Vec<Reg> {
        if !self.pooled {
            return invariants.to_vec();
        }
        let wide = |r: &Reg| matches!(r, Reg::V(v) if self.mf.wide.contains(v));
        let (kept, pooled): (Vec<Reg>, Vec<Reg>) = invariants.iter().partition(|r| wide(r));
        if pooled.is_empty() {
            return kept;
        }
        let slot = self.mf.slot(2 * pooled.len() as u32);
        for (j, &r) in pooled.iter().enumerate() {
            let o = 2 * j as i32;
            self.out.push(MI::St(r, false, Addr::Slot(slot, o)));
            self.out.push(MI::St(r, false, Addr::Slot(slot, o + 1)));
            self.pool.0.insert(r, o);
        }
        let p = self.mf.vreg(Class::I1);
        self.out.push(MI::SlotAddr(p, slot, 0));
        self.pool.1 = Some(p);
        kept
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-147
    /// `mi` of the SIMD body, its pooled invariants loaded right before it.
    fn push_body(&mut self, mut mi: MI) {
        if let (Some(p), false) = (self.pool.1, self.pool.0.is_empty()) {
            self.pool_loads(p, &mut mi);
        }
        self.loaded.0 += 1;
        self.out.push(mi);
    }

    // TRLC-LINKS: REQ-TC-147
    /// The loads through pool pointer `p` of the pooled invariants `mi` reads, emitted before
    /// it, and `mi` on the loaded registers (a load of the last [`POOL_REUSE`] operations is
    /// reused).
    fn pool_loads(&mut self, p: Reg, mi: &mut MI) {
        let n = self.loaded.0;
        let mut loads: BTreeMap<Reg, Reg> = BTreeMap::new();
        let (pool, mf, recent) = (&self.pool.0, &mut *self.mf, &self.loaded.1);
        let reuse = |r: &Reg| {
            recent
                .get(r)
                .filter(|(_, at)| n - at <= POOL_REUSE)
                .map(|x| x.0)
        };
        mi.map_regs(&mut |r, def| {
            if def || !pool.contains_key(&r) {
                return r;
            }
            reuse(&r).unwrap_or_else(|| *loads.entry(r).or_insert_with(|| mf.vreg(Class::R)))
        });
        for (r, t) in loads {
            self.out
                .push(MI::Ld(t, false, Addr::Off(p, self.pool.0[&r])));
            self.loaded.1.insert(r, (t, n));
        }
    }

    // TRLC-LINKS: REQ-TC-054
    fn build_simd_copies(&mut self, info: &BodyAnalysis) -> Vec<(Reg, Reg)> {
        let kept = self.make_pool(&info.invariants);
        let mut copies: Vec<(Reg, Reg)> = kept.iter().map(|&r| (r, r)).collect();
        if !info.reds.is_empty() {
            // PEy partial sums start at zero.
            let z = self.mf.vreg(Class::R);
            self.out.push(MI::Li(z, Imm::Num(0)));
            copies.extend(info.reds.iter().map(|x| (x.acc, z)));
        }
        copies
    }

    // TRLC-LINKS: REQ-TC-054
    fn emit_simd_prologue(&mut self, entry: (Reg, u32), info: &BodyAnalysis) -> Reg {
        let (cnt, tail) = entry;
        let pairs = self.mf.vreg(Class::R);
        if let Some(n) = self.trip.filter(|n| {
            (2..=32).contains(n) && !info.reds.is_empty() && crate::target::five_stage()
        }) {
            self.out.push(MI::Li(pairs, Imm::Num(n / 2)));
        } else {
            self.out
                .push(MI::Comp(None, Comp::Op1(Op1::LshiftI(-1), pairs, cnt)));
        }
        // LSHIFT sets SZ (shifter result zero, PGR 11-2), avoiding a separate PASS; a known
        // count of at least one pair needs no test. Outside short reductions keep the count computed: as a
        // constant it made the pipeliner keep `rv_mix`'s paired loop unpipelined (one
        // stage, 270 cycles more on the ADSP-2146x).
        if self.trip.is_none_or(|n| n / 2 == 0) {
            self.out.push(MI::Jump(Some(Cc::Sz), tail, false));
        }
        self.out.push(MI::Li(Reg::M(4), Imm::Num(2)));
        self.out.push(MI::Li(Reg::M(12), Imm::Num(2)));
        self.emit_down_setup(&info.down);
        let copies = self.build_simd_copies(info);
        self.out.push(MI::SimdOn(copies, 0));
        pairs
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-056, REQ-TC-711
    fn emit_simd_body(&mut self, body: &[MI], info: &BodyAnalysis) {
        let tests = self.lanes_tests(body);
        let hoisted: BTreeMap<usize, LanesTest> = tests
            .values()
            .filter_map(|t| t.hoist.map(|h| (h.0, *t)))
            .collect();
        let maxes: BTreeSet<usize> = tests
            .values()
            .filter_map(|t| t.hoist.map(|h| h.1))
            .collect();
        let mut n_of_fixup = None;
        for k in 0..body.len() {
            if let Some(t) = hoisted.get(&k) {
                self.emit_hoisted((body, info), *t);
            }
            if !maxes.contains(&k) {
                self.emit_body_op((body, info, k), tests.get(&k), &mut n_of_fixup);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-711
    /// The cross-element tests of the body's division fix-ups, by the index of the operation
    /// that set their flags (analyse::fixup_setter).
    fn lanes_tests(&mut self, body: &[MI]) -> BTreeMap<usize, LanesTest> {
        let fixups = (0..body.len()).filter(|&k| matches!(body[k], MI::Comp(_, Comp::Fixup(..))));
        let setters: Vec<usize> = fixups.filter_map(|k| fixup_setter(body, k)).collect();
        let mut tests = BTreeMap::new();
        for j in setters {
            let MI::Comp(None, Comp::Op1(Op1::Inc, _, m)) = body[j] else {
                continue;
            };
            let hoist = if self.unhoisted {
                None
            } else {
                hoist_max(body, j, m)
            };
            let regs = [m, self.mf.vreg(Class::R), self.mf.vreg(Class::R)];
            tests.insert(j, LanesTest { regs, hoist });
        }
        tests
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-711
    /// The moved `MAX` of test `t` and the exchange of its `n` ([`hoist_max`]).
    fn emit_hoisted(&mut self, (body, info): (&[MI], &BodyAnalysis), t: LanesTest) {
        if let Some((_, i)) = t.hoist {
            self.push_body(rewrite_body_inst(&body[i], info, i));
            self.emit_lanes_exchange(t.regs);
        }
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-056, REQ-TC-711
    /// Operation `k` of the body: a fix-up's flag setter (`test`) becomes `MIN(n, c)` (after
    /// the exchange, unless it moved up), the fix-up its per-element form on that `n`.
    fn emit_body_op(
        &mut self,
        (body, info, k): (&[MI], &BodyAnalysis, usize),
        test: Option<&LanesTest>,
        n_of_fixup: &mut Option<Reg>,
    ) {
        if let Some(t) = test {
            if t.hoist.is_none() {
                self.emit_lanes_exchange(t.regs);
            }
            let [_, n, c] = t.regs;
            let w = self.mf.vreg(Class::R);
            self.push_body(MI::Comp(None, Comp::Op2(Op2::Min, w, n, c)));
            *n_of_fixup = Some(n);
            return;
        }
        if let MI::Comp(Some(Cc::Ge), Comp::Fixup(Fixup::Div, d, a)) = &body[k] {
            let n = n_of_fixup.take().expect("analysed fix-up setter");
            let mut args = a.clone();
            args.push(n);
            let fx = Comp::Fixup(Fixup::DivLanes, *d, args);
            self.push_body(MI::Comp(Some(Cc::Le), fx));
            return;
        }
        self.push_body(rewrite_body_inst(&body[k], info, k));
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-056, REQ-TC-711
    /// `n = NOT m` and the other processing element's `n` in `c`, by a copy and an exchange
    /// `Rc <-> Sc` (PGR 9-22); `MIN(n, c)` then tests LE iff either element's division has a
    /// special operand (analyse::fixup_setter).
    fn emit_lanes_exchange(&mut self, [m, n, c]: [Reg; 3]) {
        self.push_body(MI::Comp(None, Comp::Op1(Op1::Not, n, m)));
        self.push_body(MI::Mov(None, c, n));
        self.push_body(MI::Swap(c, c));
    }

    // TRLC-LINKS: REQ-TC-054
    fn emit_simd_epilogue(&mut self, info: &BodyAnalysis) {
        self.out.push(MI::SimdOff(0));
        for &p in &info.down {
            self.out.push(MI::Modify(p, p, 1));
        }
        // acc = PEx partial + PEy partial.
        for x in &info.reds {
            let t = self.mf.vreg_like(x.acc);
            self.out.push(MI::FromS(t, x.acc));
            let op = if x.float { Op2::FAdd } else { Op2::Add };
            self.out
                .push(MI::Comp(None, Comp::Op2(op, x.acc, x.acc, t)));
        }
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-601
    /// Before the odd-count iteration: whether it can run. With a known trip count it runs
    /// exactly when that count is odd (no test); otherwise the test of the count's low bit,
    /// skipping to `exit` when it is clear.
    fn odd_test(&mut self, cnt: Reg, exit: u32) -> bool {
        if let Some(n) = self.trip {
            return n & 1 == 1;
        }
        self.out.push(MI::Comp(None, Comp::Btst(cnt, 0)));
        self.out.push(MI::Jump(Some(Cc::Sz), exit, false));
        true
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-601
    /// Odd count: one more iteration in SISD.
    fn emit_odd_tail(&mut self, hdr: (Reg, PairLabels), src: (&[MI], &[Reduction])) {
        let (cnt, labels) = hdr;
        let (body, reds) = src;
        self.out.push(MI::Label(labels.tail));
        if !self.odd_test(cnt, labels.exit) {
            self.out.push(MI::Jump(None, labels.exit, false));
            return;
        }
        self.out.extend(rename(self.mf, body, reds));
        self.out.push(MI::Jump(None, labels.exit, false));
    }

    // TRLC-LINKS: REQ-TC-601
    /// Emits a software-pipelined DM+PM dual-move SIMD copy loop (`r = DM(src, M4),
    /// PM(dst_pm, M12) = r`) for a 2-instruction upward copy `dst[i] = src[i]`.
    /// Returns `Some(dst_pm)` when `dst` is dead outside the loop so the odd tail can
    /// store via `dst_pm` without copying `dst = dst_pm`.
    fn emit_dual_copy(&mut self, dc: &DualCopy<'_>) -> Option<Reg> {
        let (pairs, dst_pm) = if let Some(offset) = dc.offset {
            // The two streams share an induction variable. Their distance is
            // known, so split it across DAGs without a runtime alias test.
            let dst = self.mf.vreg(Class::I2);
            self.out.push(MI::Mov(None, dst, dc.src));
            self.out.push(MI::Modify(dst, dst, offset));
            let pairs = self.mf.vreg(Class::R);
            if self.trip.is_none_or(|n| n / 2 <= 1) {
                self.out.push(MI::Comp(
                    None,
                    Comp::Op1(Op1::LshiftI(-1), pairs, dc.site.cnt),
                ));
            }
            (pairs, dst)
        } else {
            self.emit_dual_copy_setup(dc.site.cnt, (dc.src, dc.dst), dc.labels.fb)
        };
        let pairs_m1 = self.mf.vreg(Class::R);
        match self.trip {
            // A known count of at least two pairs: no test of the pair count.
            Some(n) if n / 2 > 1 => self.out.push(MI::Li(pairs_m1, Imm::Num(n / 2 - 1))),
            _ => {
                self.out
                    .push(MI::Comp(None, Comp::Op1(Op1::Dec, pairs_m1, pairs)));
                self.out.push(MI::Jump(Some(Cc::Le), dc.labels.fb, false));
            }
        }
        self.out.push(MI::Li(Reg::M(4), Imm::Num(2)));
        self.out.push(MI::Li(Reg::M(12), Imm::Num(2)));
        self.out.push(MI::SimdOn(Vec::new(), 0));
        self.out
            .push(MI::Ld(dc.val, false, Addr::Post(dc.src, Reg::M(4))));
        self.out.push(MI::Do(pairs_m1, dc.site.end));
        self.out.extend(dc.marks.iter().cloned());
        self.out.push(MI::Multi(vec![
            MI::St(dc.val, true, Addr::Post(dst_pm, Reg::M(12))),
            MI::Ld(dc.val, false, Addr::Post(dc.src, Reg::M(4))),
        ]));
        self.out.push(MI::LoopEnd(dc.site.end));
        self.out
            .push(MI::St(dc.val, true, Addr::Post(dst_pm, Reg::M(12))));
        self.out.push(MI::SimdOff(0));
        self.mf.no_pipeline.insert(dc.site.end);
        if dc.dst_dead {
            Some(dst_pm)
        } else {
            self.out.push(MI::Mov(None, dc.dst, dst_pm));
            None
        }
    }

    // TRLC-LINKS: REQ-TC-601
    /// Alias guard and pair-count setup for 1-stage pipelined SIMD pair copy: rejects
    /// `dst - src` in `{1, 2, 3}` (`(uint32_t)(dst - src - 1) < 3`) and interleaves
    /// `pb = dst` / `dst_pm = pb` beside computes so packing folds both register moves.
    fn emit_dual_copy_setup(&mut self, cnt: Reg, (src, dst): (Reg, Reg), fb: u32) -> (Reg, Reg) {
        // The dual-move pipeline still needs its minimum trip count, even when
        // the two buffers are known to be separate (e.g. FIR input and history).
        let separate = self.separate_buffers(src, dst);
        let (pa, pb) = (self.mf.vreg(Class::R), self.mf.vreg(Class::R));
        let pairs = self.mf.vreg(Class::R);
        let diff = self.mf.vreg(Class::R);
        let adj = self.mf.vreg(Class::R);
        let three = self.mf.vreg(Class::R);
        let dst_pm = self.mf.vreg(Class::I2);
        if !separate {
            self.out.push(MI::Mov(None, pa, src));
        }
        if self.trip.is_none_or(|n| n / 2 <= 1) {
            self.out
                .push(MI::Comp(None, Comp::Op1(Op1::LshiftI(-1), pairs, cnt)));
        }
        if separate {
            self.out.push(MI::Mov(None, dst_pm, dst));
            return (pairs, dst_pm);
        }
        self.out.push(MI::Mov(None, pb, dst));
        self.out
            .push(MI::Comp(None, Comp::Op2(Op2::Sub, diff, pb, pa)));
        self.out
            .push(MI::Comp(None, Comp::Op1(Op1::Dec, adj, diff)));
        self.out.push(MI::Mov(None, dst_pm, pb));
        self.out.push(MI::Li(three, Imm::Num(3)));
        self.out.push(MI::Comp(None, Comp::CompU(adj, three)));
        self.out.push(MI::Jump(Some(Cc::Lt), fb, false));
        (pairs, dst_pm)
    }

    // TRLC-LINKS: REQ-TC-601
    /// Odd count for dual-copy when `dst` is dead outside the loop: writes the final word
    /// through `dst_pm` directly so `dst = dst_pm` is not needed.
    fn emit_dual_odd_tail(&mut self, hdr: (Reg, PairLabels), (src, dst_pm): (Reg, Reg)) {
        let (cnt, labels) = hdr;
        self.out.push(MI::Label(labels.tail));
        if !self.odd_test(cnt, labels.exit) {
            self.out.push(MI::Jump(None, labels.exit, false));
            return;
        }
        let r = self.mf.vreg(Class::R);
        self.out.push(MI::Ld(r, false, Addr::Post(src, Reg::M(6))));
        self.out
            .push(MI::St(r, true, Addr::Post(dst_pm, Reg::M(14))));
        self.out.push(MI::Jump(None, labels.exit, false));
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-160
    /// The original loop `o` at its label, for pointers that may meet: only when a pointer check
    /// in `self.out` jumps there. Only those checks enter it, so it is recorded as a disjoint
    /// versioning guard for timing analysis (crate::wcet, sharc-wcet guards.rs); the code is the
    /// same either way.
    fn emit_fallback(&mut self, o: &Orig) {
        let (fb, fe) = o.labels;
        if !self
            .out
            .iter()
            .any(|m| matches!(m, MI::Jump(_, l, _) if *l == fb))
        {
            return;
        }
        self.out.push(MI::Label(fb));
        self.mf.guards.push((fb, 2));
        self.out.push(MI::Do(o.cnt, fe));
        self.out.extend(o.marks.iter().cloned());
        self.out.extend(rename(self.mf, o.body, o.reds));
        self.out.push(MI::LoopEnd(fe));
    }
}

/// The cross-element test of a division fix-up in a SIMD body: `[m, n, c]` (`m = MAX(MANT a,
/// MANT b)`, `n = NOT m`, `c` the other element's `n`), and where `m`'s computation moves
/// ([`hoist_max`]).
#[derive(Clone, Copy)]
struct LanesTest {
    regs: [Reg; 3],
    hoist: Option<(usize, usize)>,
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-056
/// Where the computation of `m` (the operand of the fix-up's flag setter at `j`, a `MAX` read
/// only there) and the exchange of `n = NOT m` between the elements can move up to: right
/// after its operands are known, so they share instructions with the division's single
/// operations. `(position, index of the MAX)`, or `None` when it stays. `MAX` and `NOT` set the
/// ALU flags: every condition between the new place and the old one must test flags of an
/// operation after the new place, and none may test the flags of the old `MAX`.
fn hoist_max(body: &[MI], j: usize, m: Reg) -> Option<(usize, usize)> {
    let i = (0..j).rev().find(|&k| body[k].defs_uses().0.contains(&m))?;
    let MI::Comp(None, Comp::Op2(Op2::Max, _, a, b)) = body[i] else {
        return None;
    };
    let refs = body.iter().filter(|mi| {
        let (d, u) = mi.defs_uses();
        d.contains(&m) || u.contains(&m)
    });
    if refs.count() != 2 {
        return None;
    }
    let def_at = |r: Reg| (0..i).rev().find(|&k| body[k].defs_uses().0.contains(&r));
    let mut p = [def_at(a), def_at(b)]
        .into_iter()
        .flatten()
        .max()
        .map_or(0, |k| k + 1);
    while p < i && p > 0 && body[p - 1].is_rnd_window_op() {
        p += 1;
    }
    (p < i && flags_allow_move(body, (p, i, j))).then_some((p, i))
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-711
/// Whether ALU-flag setters moved from `i` to `p` change no condition: every flag read in
/// `p..i` follows an ALU flag write in that range, and none reads in `i + 1..j`.
fn flags_allow_move(body: &[MI], (p, i, j): (usize, usize, usize)) -> bool {
    let reads = |mi: &MI| crate::sched::flag_read(mi) == Some(crate::sched::FLAG_ALU);
    let writes = |mi: &MI| {
        !is_conditional(mi) && crate::sched::flags_written(mi).contains(&crate::sched::FLAG_ALU)
    };
    // A flag writer that also reads (a carry) reads the old flags.
    let end = body[p..i].iter().position(writes).map_or(i, |w| p + w + 1);
    !body[p..end].iter().any(reads) && !body[i + 1..j].iter().any(reads)
}

// TRLC-LINKS: REQ-TC-054
/// The trip count of the loop starting at `d` when the straight-line code reaching it (no
/// other entry in between) last sets its count register by an immediate load: exact, so
/// the paired loop needs no pair-count or odd-count test (call-site specialised copies).
pub(super) fn exact_trip(mf: &MFunc, d: usize, cnt: Reg) -> Option<u32> {
    let k = (0..d).rev().find(|&k| {
        mf.insts[k].defs_uses().0.contains(&cnt) || breaks_straight_line(&mf.insts, k)
    })?;
    match &mf.insts[k] {
        MI::Li(r, Imm::Num(n)) if *r == cnt => Some(*n),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-054
fn has_non_fallthrough_target(insts: &[MI], idx: usize, l: u32) -> bool {
    insts.iter().enumerate().any(|(k, m)| match *m {
        MI::Jump(None, t, false) if t == l && k + 1 == idx => false,
        MI::Jump(_, t, _) | MI::Do(_, t) | MI::LoopEnd(t) => t == l,
        _ => false,
    })
}

// TRLC-LINKS: REQ-TC-054
fn breaks_straight_line(insts: &[MI], idx: usize) -> bool {
    match insts[idx] {
        MI::Label(l) => has_non_fallthrough_target(insts, idx, l),
        MI::Jump(None, l, false) => !matches!(insts.get(idx + 1), Some(MI::Label(x)) if *x == l),
        MI::Jump(None, _, true)
        | MI::JumpInd(..)
        | MI::Call(_)
        | MI::CallInd(_)
        | MI::Ret
        | MI::Rti
        | MI::RestoreRet(_)
        | MI::Do(..)
        | MI::LoopEnd(_)
        | MI::Raw(_)
        | MI::Asm { .. } => true,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-054
fn step_copy(mi: &MI, copies: &mut BTreeMap<Reg, Reg>) {
    if let MI::Mov(None, dst, src) = *mi {
        let root = copies.get(&src).copied().unwrap_or(src);
        copies.retain(|_, v| *v != dst);
        if root != dst {
            copies.insert(dst, root);
        } else {
            copies.remove(&dst);
        }
        return;
    }
    for d in mi.defs_uses().0 {
        copies.remove(&d);
        copies.retain(|_, v| *v != d);
    }
}

// TRLC-LINKS: REQ-TC-054
/// Maps registers copied by straight-line unconditional moves reaching `end` (walking past
/// fallthrough-only labels and conditional exits) to their canonical source register at `end`.
pub(super) fn block_copies(mf: &MFunc, end: usize) -> BTreeMap<Reg, Reg> {
    let insts = &mf.insts;
    let mut start = end;
    while start > 0 && !breaks_straight_line(insts, start - 1) {
        start -= 1;
    }
    let mut copies: BTreeMap<Reg, Reg> = BTreeMap::new();
    for mi in &insts[start..end] {
        step_copy(mi, &mut copies);
    }
    copies
}

struct AliasAcc<'a> {
    s: i64,
    copies: &'a BTreeMap<Reg, Reg>,
    rep: BTreeMap<Reg, Reg>,
    seen: BTreeSet<(Reg, Reg, i32)>,
    out: Vec<(Reg, Reg, i32)>,
}

impl AliasAcc<'_> {
    // TRLC-LINKS: REQ-TC-054
    fn canon(&mut self, p: Reg) -> Reg {
        let root = self.copies.get(&p).copied().unwrap_or(p);
        *self.rep.entry(root).or_insert(p)
    }

    // TRLC-LINKS: REQ-TC-054
    fn record_pair(&mut self, ca: Reg, cb: Reg, delta: i32) -> bool {
        if ca == cb {
            return delta == 0;
        }
        if self.seen.insert((ca, cb, delta)) {
            self.out.push((ca, cb, delta));
        }
        false
    }

    // TRLC-LINKS: REQ-TC-054
    fn add_against(&mut self, a: super::analyse::Access, rest: &[super::analyse::Access]) -> bool {
        let ca = self.canon(a.ptr);
        for &b in rest {
            if !(a.store || b.store) || a.ptr == b.ptr {
                continue;
            }
            let cb = self.canon(b.ptr);
            let delta = (self.s + a.off - b.off) as i32;
            if self.record_pair(ca, cb, delta) {
                return true;
            }
        }
        false
    }
}

// TRLC-LINKS: REQ-TC-054
/// Deduplicated `(rep_a, rep_b, delta)` pointer alias checks; the bool is true when two
/// accesses sharing a copy origin unconditionally alias (`delta == 0`). Each equivalence
/// class is represented by its first loop-access pointer so pre-loop register live ranges
/// are never extended across earlier guards.
fn collect_alias_checks(
    info: &BodyAnalysis,
    copies: &BTreeMap<Reg, Reg>,
) -> (Vec<(Reg, Reg, i32)>, bool) {
    let mut acc = AliasAcc {
        s: info.step_dir(),
        copies,
        rep: BTreeMap::new(),
        seen: BTreeSet::new(),
        out: Vec::new(),
    };
    for (ai, &a) in info.accesses.iter().enumerate() {
        if acc.add_against(a, &info.accesses[ai + 1..]) {
            return (Vec::new(), true);
        }
    }
    (acc.out, false)
}

// TRLC-LINKS: REQ-TC-601
fn dual_copy_allowed(mf: &MFunc, info: &BodyAnalysis) -> bool {
    let enabled = !mf.opt_size && std::env::var_os("SHARC_CC_NO_DUAL_COPY").is_none();
    let plain = info.down.is_empty() && info.reds.is_empty() && info.invariants.is_empty();
    enabled && plain
}

// TRLC-LINKS: REQ-TC-601
fn post_step_one(a: &Addr) -> Option<Reg> {
    match a {
        Addr::PostImm(p, 1) | Addr::Post(p, Reg::M(6)) => Some(*p),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-601
/// Matches a pure 2-instruction upward DM copy loop `r = DM(src, 1); DM(dst, 1) = r`.
fn match_dm_copy(
    mf: &MFunc,
    body: &[MI],
    info: &BodyAnalysis,
) -> Option<(Reg, Reg, Reg, Option<i32>)> {
    if !dual_copy_allowed(mf, info) {
        return None;
    }
    if let [MI::Ld(r, false, Addr::Off(p, 0)), MI::St(v, false, Addr::Off(q, off)), MI::Modify(a, b, 1)] =
        body
    {
        // Preloading the next pair before storing the current one is unsafe
        // for forward dependences at distances one through three.
        return (r == v && is_r(mf, *r) && p == q && p == a && p == b && (*off < 0 || *off >= 4))
            .then_some((*p, *p, *r, Some(*off)));
    }
    let [MI::Ld(r1, false, a_src), MI::St(r2, false, a_dst)] = body else {
        return None;
    };
    if r1 != r2 || !is_r(mf, *r1) {
        return None;
    }
    let (src, dst) = (post_step_one(a_src)?, post_step_one(a_dst)?);
    (src != dst).then_some((src, dst, *r1, None))
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-601
/// Emits either the dual-move copy loop or the general paired SIMD loop plus odd tail.
fn emit_paired_body(
    em: &mut Emitter<'_>,
    site: LoopSite,
    (labels, info, body, marks): (PairLabels, &BodyAnalysis, &[MI], &[MI]),
) {
    let dual = match_dm_copy(em.mf, body, info);
    let dual_odd = dual.and_then(|(src, dst, val, offset)| {
        let dst_dead =
            offset.is_some() || !used_outside(em.mf, &BTreeSet::from([dst]), (site.d, site.e));
        let dc = DualCopy {
            site,
            labels,
            src,
            dst,
            offset,
            val,
            marks,
            dst_dead,
        };
        em.emit_dual_copy(&dc).map(|dst_pm| (src, dst_pm))
    });
    if dual.is_none() {
        em.emit_alias_checks(info, site.d, labels.fb);
        let pairs = em.emit_simd_prologue((site.cnt, labels.tail), info);
        em.out.push(MI::Do(pairs, site.end));
        em.out.extend(marks.iter().cloned());
        em.emit_simd_body(body, info);
        em.out.push(MI::LoopEnd(site.end));
        em.emit_simd_epilogue(info);
    }
    if let Some(ptrs) = dual_odd {
        em.emit_dual_odd_tail((site.cnt, labels), ptrs);
    } else {
        em.emit_odd_tail((site.cnt, labels), (body, &info.reds));
    }
}

// TRLC-LINKS: REQ-TC-054
/// SHARC FABS returns all ones for NaN and nonnegative magnitudes otherwise.
/// Signed integer MAX orders these as -1 below every numeric result. Seed
/// each lane from its first sample, then compare once with the original
/// seed: an all-NaN block, a NaN seed and zero ties all keep the seed.
fn pair_peak(mf: &mut MFunc, site: LoopSite, body: &[MI], locs: &[MI]) -> Option<u32> {
    let [MI::Ld(x, pm, Addr::PostImm(p, 1)), MI::Comp(None, Comp::Op1(Op1::FAbs, mag, src)), MI::Mov(None, tmp, acc), MI::Comp(None, Comp::FComp(a, b)), MI::Mov(Some(Cc::Lt), dst, val), MI::Mov(None, out, next)] =
        *body
    else {
        return None;
    };
    if (src, a, b, dst, val, out, next) != (x, acc, mag, tmp, mag, acc, tmp)
        || !p.is_virtual()
        || [x, mag, tmp, acc]
            .iter()
            .any(|&r| !r.is_virtual() || !is_r(mf, r) || mf.is_wide(r))
        || BTreeSet::from([x, mag, tmp, acc]).len() != 4
        || used_outside(mf, &BTreeSet::from([x, mag, tmp]), (site.d, site.e))
    {
        return None;
    }
    let n = exact_trip(mf, site.d, site.cnt)?;
    if n < 12 || n % 2 != 0 {
        return None;
    }
    let pairs = Reg::LoopImm(u16::try_from(n / 2 - 2).ok()?);
    let load = MI::Ld(x, pm, Addr::PostImm(p, 2));
    let reduce = MI::Comp(None, Comp::Op2(Op2::Max, tmp, tmp, mag));
    let first = MI::Comp(None, Comp::Op1(Op1::FAbs, tmp, x));
    let mut code = vec![
        MI::SimdOn(Vec::new(), 0),
        load.clone(),
        MI::Multi(vec![first, load.clone()]),
        MI::Do(pairs, site.end),
    ];
    code.extend_from_slice(locs);
    code.extend([
        MI::Multi(vec![body[1].clone(), load]),
        reduce.clone(),
        MI::LoopEnd(site.end),
        body[1].clone(),
        reduce,
        MI::SimdOff(0),
        MI::FromS(x, tmp),
        MI::Comp(None, Comp::Op2(Op2::Max, tmp, tmp, x)),
        MI::Comp(None, Comp::FComp(acc, tmp)),
        MI::Mov(Some(Cc::Lt), acc, tmp),
    ]);
    mf.insts.splice(site.d..=site.e, code);
    Some(site.end)
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-601
pub(super) fn transform(mf: &mut MFunc, site: LoopSite) -> Option<u32> {
    let Some(MI::Jump(None, exit, false)) = mf.insts.get(site.e + 1) else {
        return None;
    };
    let exit = *exit;
    let (mut body, locs) = crate::sched::body_ops_windows(mf, site.d, site.e)?;
    // A body that moves 40-bit values: paired by the kernel it gets (super::mixed).
    if super::mixed::is_wide_body(mf, &body) {
        return super::mixed::transform(mf, site, (exit, body, locs));
    }
    let hint = const_trip(mf, site.d, site.cnt);
    let pays = pairing_pays(hint, body.len());
    crate::sched::fold_post_modify_pub(mf, &mut body);
    let packs = crate::target::five_stage();
    if packs && pays {
        if let Some(end) = pair_peak(mf, site, &body, &locs) {
            return Some(end);
        }
    }
    // One stream of squares cannot use a multifunction multiply-add: the
    // multiplier inputs need different register groups. Pair its independent
    // products when reassociation is allowed (checked by analyse).
    let squares = packs
        && min_paired_work() == MIN_PAIRED_WORK
        && matches!(&body[..], [MI::Ld(r, _, _), MI::Comp(None, Comp::Op2(Op2::FMul, _, x, y)), MI::Comp(None, Comp::Op2(Op2::FAdd, ..))] if r == x && x == y)
        && exact_trip(mf, site.d, site.cnt).is_some_and(|n| n >= 16 && n % 2 == 0);
    if !pays && !squares && (hint.is_some() || body.len() != 3) {
        return None;
    }
    let info = analyse(mf, &body)?;
    if !pays && !squares && !matches!(match_dm_copy(mf, &body, &info), Some((_, _, _, Some(_)))) {
        return None;
    }
    // Values defined in the body must not be used after the loop (each lane holds a
    // different iteration's value); reductions are combined after it.
    if used_outside(mf, &non_red_defs(mf, &body, &info.reds), (site.d, site.e)) {
        return None;
    }
    let labels = PairLabels {
        fb: mf.new_label(),
        tail: mf.new_label(),
        fe: mf.new_label(),
        exit,
    };
    let (marks, locs): (Vec<MI>, Vec<MI>) = locs.into_iter().partition(|m| m.wcet_loop().is_some());
    let trip = exact_trip(mf, site.d, site.cnt);
    let mut em = Emitter {
        mf,
        out: locs,
        trip,
        pooled: crate::slp::pooled(site.end),
        unhoisted: super::unhoisted(site.end),
        pool: (BTreeMap::new(), None),
        loaded: (0, BTreeMap::new()),
    };
    emit_paired_body(&mut em, site, (labels, &info, &body, &marks));
    let orig = Orig {
        labels: (labels.fb, labels.fe),
        cnt: site.cnt,
        marks: &marks,
        body: &body,
        reds: &info.reds,
    };
    em.emit_fallback(&orig);
    let new = em.out;
    mf.insts.splice(site.d..=site.e, new);
    Some(labels.fe)
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-054
    /// A count set by an immediate load in the straight-line code before the loop is exact;
    /// one reaching the loop over a branch target, or set otherwise, is not.
    #[test]
    fn exact_trip_needs_straight_line_immediate() {
        let (cnt, x) = (Reg::R(2), Reg::R(3));
        let mut mf = MFunc {
            insts: vec![
                MI::Li(cnt, Imm::Num(32)),
                MI::Mov(None, x, cnt),
                MI::Do(cnt, 7),
            ],
            ..MFunc::default()
        };
        assert_eq!(exact_trip(&mf, 2, cnt), Some(32));
        mf.insts = vec![
            MI::Li(cnt, Imm::Num(32)),
            MI::Label(5),
            MI::Do(cnt, 7),
            MI::Jump(None, 5, false),
        ];
        assert_eq!(exact_trip(&mf, 2, cnt), None);
        mf.insts = vec![MI::Mov(None, cnt, x), MI::Do(cnt, 7)];
        assert_eq!(exact_trip(&mf, 1, cnt), None);
    }

    // TRLC-LINKS: REQ-TC-054
    /// An unknown count is taken as one 32-word block: a store and its step stay unpaired,
    /// four operations pair; a known count decides by itself.
    #[test]
    fn unknown_trip_pairs_by_body_length() {
        assert!(!pairing_pays(None, 2) && !pairing_pays(None, 3));
        assert!(pairing_pays(None, 4));
        assert!(pairing_pays(Some(64), 2) && !pairing_pays(Some(16), 4));
    }
}

// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! DDR2 streams of innermost loops (the open-row and read-optimisation rules of `ddr2.rs`).
//!
//! A loop qualifies when its body is instructions only (no calls) in internal code and every
//! external access in it goes through its own index register `I[i]`, post-modified by a constant
//! stride, with no other write of `I[i]` in the loop. Three forms:
//!
//! - **one stream** (every external access of the loop through one register by one stride,
//!   an unrolled stream too): a row hit per access; the loop pays one row opening per entry
//!   and per row boundary crossed. Two-word accesses (SIMD pairs, long words: N and N + 1) may
//!   form one when the stride is positive and no wrap can fall into the run: a row hit per
//!   word, the span one word longer; pairs at even offsets in their bank at every step (an even
//!   stride from an exactly known even address) read their second word in the first one's
//!   burst ([`Charge::Burst`]: one DDR2 clock; each refresh that can fall into a run splits
//!   one pair: a row-hit read more);
//! - **streams in different banks** (two or more, one stride, single-path body of unconditional
//!   accesses, page interleaving known): the index registers' distances at every entry of the
//!   loop are known exactly and lie between one and (banks - 1) pages modulo a bank cycle, so
//!   the streams step together without sharing a bank and each keeps its row open: a row hit per
//!   access, one row opening per stream per entry and per row crossed, and per refresh that can
//!   fall into a run the rows of the other streams;
//! - **back-to-back reads** (DDR2OPT on, `Ddr2::modify` known): every instruction of a simple
//!   cycle reads DDR2 once, unconditionally, through one index register stepping by DDR2MODIFY,
//!   with no stall of its own and its instruction-cache candidates persistent in the loop, from
//!   internal code. Each read but the first of a run follows the previous one directly: one
//!   DDR2 clock. Per entry the first iteration (its reads and instruction-cache misses), every
//!   row crossing and every refresh that can fall into the run are charged as full reads.
//!   Interrupts and external-port DMA words in between are charged by the callers
//!   (`Ddr2::b2b_break_clk`, `Ddr2::dma_word_cost`).
//!
//! Circular buffers (PGR 6-22, 6-23): a post-modify of `I[i]` with `L[i]` non-zero and CBUFEN
//! set wraps back by L, a jump the rules above do not see. Unless `L[i]` is known 0 or CBUFEN is
//! known clear, a stream needs `L[i]` a positive range `lo..=hi` with `|stride| <= lo` and
//! `I[i]` inside `[B[i], B[i] + lo)` at every entry (`L[i]` and `B[i]` not written in the loop);
//! it then pays per wrap that can fall into an entry's accesses two row openings (the access
//! after the jump and the boundary its segment may cross: rows are counted per straight
//! segment), and a back-to-back run two full reads (the jump is not predicted). Streams in
//! different banks get no credit when one of them may wrap (the wrap breaks their distances). A
//! lone stream whose entries all have CBUFEN set and a positive ring spanning at most as many
//! pages as there are banks keeps every page of it open between refreshes: at most one opening
//! per page plus `span - 1` reopenings per refresh that can fall into the run. Otherwise no
//! stream credit.

use crate::explore::{Func, Key};
use crate::mem::is_ext_code;
use crate::state::{Access, State, Tri};
use crate::val::{Base, Val};
use crate::wcet::{self, Graph};
use crate::Analyzer;
use sharc_isa::{Addr, Insn, Kind};
use std::collections::{BTreeMap, BTreeSet};

/// How a stream access is charged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Charge {
    /// An open row.
    Hit,
    /// A predicted back-to-back read.
    B2b,
    /// An open row, and a two-word read's second word in the first one's burst (the pair at an
    /// even offset in its bank, HWR table 4-23): one DDR2 clock.
    Burst,
}

/// Stream accesses per node, and per loop header the cost added per loop entry.
#[derive(Clone, Debug, Default)]
pub struct Streams {
    pub nodes: BTreeMap<usize, Charge>,
    pub extra: BTreeMap<usize, u64>,
}

/// One external access of a loop body.
#[derive(Clone, Copy, Debug)]
struct Ext {
    node: usize,
    acc: Access,
    /// Index register and stride.
    i: u8,
    d: i64,
    /// Two words: a SIMD pair or a long word (N and N + 1).
    double: bool,
}

/// Register values and circular-buffer enable of `I[i]` after one loop entry.
#[derive(Clone, Copy, Debug)]
struct EntryReg {
    l: Val,
    b: Val,
    i: Val,
    cbufen: Tri,
}

type Found = (Vec<(usize, Charge)>, u64);

/// One innermost loop of an invocation, with its iterations per entry.
struct Ctx<'a> {
    an: &'a Analyzer<'a>,
    f: &'a Func,
    insns: &'a [Option<Insn>],
    l: &'a wcet::Loop,
    b: u64,
}

// TRLC-LINKS: REQ-TC-110
/// The streams of every innermost loop of `f`.
pub fn find(an: &Analyzer, f: &Func, insns: &[Option<Insn>]) -> Streams {
    let mut out = Streams::default();
    let Ok(ls) = wcet::loops(&flow_graph(f)) else {
        return out;
    };
    let (nth, wild) = crate::timing::annot_loops(an, f, &ls);
    for (li, l) in ls.iter().enumerate() {
        if ls.iter().any(|o| o.parent == Some(li)) || !insn_only(f, l) {
            continue;
        }
        let hp = f.nodes[l.header].pc().unwrap_or(0);
        let w = wild.iter().find(|w| w.0 == hp).map(|w| w.1);
        let Some(b) = iterations(crate::timing::loop_bound(an, (f, l), &nth).0, w) else {
            continue;
        };
        let cx = Ctx { an, f, insns, l, b };
        if let Some((charges, extra)) = cx.classify() {
            out.nodes.extend(charges);
            *out.extra.entry(l.header).or_insert(0) += extra;
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-110
/// The control flow of `f` (no costs).
fn flow_graph(f: &Func) -> Graph {
    let succs = f
        .nodes
        .iter()
        .map(|nd| nd.succs.iter().map(|(&s, &c)| (s, c as u64)).collect())
        .collect();
    let entry = f
        .nodes
        .iter()
        .position(
            |nd| matches!(&nd.key, Key::Insn(pc, c) if *pc == f.entry && *c == Default::default()),
        )
        .unwrap_or(0);
    Graph {
        cost: vec![0; f.nodes.len()],
        succs,
        entry,
        exit: f.exit,
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-112
/// Iterations per entry: the derived bound capped by a `SYM#*` annotation, or that alone.
fn iterations(derived: Result<u64, String>, wild: Option<u64>) -> Option<u64> {
    match derived {
        Ok(b) => Some(wild.map_or(b, |w| b.min(w))),
        Err(_) => wild,
    }
}

// TRLC-LINKS: REQ-TC-110
fn insn_only(f: &Func, l: &wcet::Loop) -> bool {
    l.body
        .iter()
        .all(|&u| matches!(f.nodes[u].key, Key::Insn(..)))
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-117
/// Row openings of a stream of `words` accesses of stride `d` per entry: the first access and
/// one per row boundary crossed (2 units per 32-bit word step; `double`: each access reaches
/// one word further, so the span does).
fn opens(words: u64, d: i64, double: bool) -> u64 {
    let span = words.saturating_mul(d.unsigned_abs());
    let units = span.saturating_add(double as u64).saturating_mul(2);
    1 + units.div_ceil(crate::ddr2::Ddr2::ROW_UNITS)
}

// TRLC-LINKS: REQ-TC-110
/// The move behind external access `a` of `insn` (the move on the same bus), as a stream
/// access.
fn stream_access(insn: &Insn, st: &State, a: Access) -> Option<Ext> {
    let moves: Vec<_> = insn.mv.iter().flatten().collect();
    let same_bus: Vec<_> = moves.iter().filter(|m| m.pm == a.pm).collect();
    let [mv] = same_bus[..] else { return None };
    let (i, d) = match mv.addr {
        Addr::Post { i, m } => (i, st.m[m as usize].konst()?),
        Addr::PostImm { i, imm } => (i, imm as i64),
        _ => return None,
    };
    (d != 0).then_some(Ext {
        node: 0,
        acc: a,
        i,
        d,
        double: a.double,
    })
}

// TRLC-LINKS: REQ-TC-110
/// An exact offset from `base` (an absolute value when `base` is `None`).
fn exact(v: Val, base: Option<Base>) -> Option<i64> {
    match v {
        Val::Rel(b, a, c) if Some(b) == base && a == c => Some(a),
        Val::Int(a, c) if base.is_none() && a == c => Some(a),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-110
/// The range of `i - b` when both are absolute or relative to one base.
fn offset_range(i: Val, b: Val) -> Option<(i64, i64)> {
    let ((i0, i1), (b0, b1)) = match (i, b) {
        (Val::Int(i0, i1), Val::Int(b0, b1)) => ((i0, i1), (b0, b1)),
        (Val::Rel(x, i0, i1), Val::Rel(y, b0, b1)) if x == y => ((i0, i1), (b0, b1)),
        _ => return None,
    };
    Some((i0.checked_sub(b1)?, i1.checked_sub(b0)?))
}

// TRLC-LINKS: REQ-TC-110
/// Every pair of `at` (stream start addresses, words) lies between `page` and (`banks` - 1)
/// pages apart modulo a bank cycle: never in one bank.
fn banks_apart(at: &[i64], (page, banks): (u64, u64)) -> bool {
    let cycle = (page * banks) as i64;
    let ok = page as i64..=(page * (banks - 1)) as i64;
    at.iter().enumerate().all(|(k, a)| {
        at[k + 1..]
            .iter()
            .all(|c| ok.contains(&(c - a).rem_euclid(cycle)))
    })
}

// TRLC-LINKS: REQ-TC-110
/// A body instruction that keeps a back-to-back run going: no branch, loop, stack or
/// condition.
fn plain(insn: &Insn) -> bool {
    let kind = matches!(
        insn.kind,
        Kind::Plain | Kind::Nop | Kind::UregMove { .. } | Kind::LoadImm { .. }
    );
    kind && insn.cond == sharc_isa::Cond::TRUE
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-118
/// Verified ring bounds `(l_lo, l_hi, off_lo, off_hi)` for one entry when `L` is positive,
/// `|d| <= l_lo` and `I` is inside `[B, B + l_lo)` (PGR 6-23).
fn ring_bounds(e: EntryReg, d: i64) -> Option<(i64, i64, i64, i64)> {
    let Val::Int(l_lo, l_hi) = e.l else {
        return None;
    };
    if l_lo <= 0 || d.unsigned_abs() > l_lo as u64 {
        return None;
    }
    let (lo, hi) = offset_range(e.i, e.b)?;
    (lo >= 0 && hi < l_lo).then_some((l_lo, l_hi, lo, hi))
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-118
/// Wraps that can fall in `steps` post-modifies of stride `d` from one entry state `e` with
/// effective CBUFEN `cb` (PGR 6-23: `|d| <= L` and `I` in `[B, B + L)`).
fn entry_wraps(e: EntryReg, cb: Tri, (steps, d): (u64, i64)) -> Option<u64> {
    if cb == Tri::No || e.l.konst() == Some(0) {
        return Some(0);
    }
    let (l_lo, _, lo, hi) = ring_bounds(e, d)?;
    let o = if d > 0 { hi } else { l_lo - 1 - lo } as u64;
    let travel = steps.saturating_mul(d.unsigned_abs());
    Some(steps.min(o.saturating_add(travel) / l_lo as u64))
}

impl Ctx<'_> {
    // TRLC-LINKS: REQ-TC-110
    /// One stream, a back-to-back run or streams in different banks.
    fn classify(&self) -> Option<Found> {
        let exts = self.ext_accesses()?;
        if exts.is_empty() {
            return None;
        }
        // a wrapping back-to-back run can cost more than the same run as row hits
        let lone = [self.back_to_back(&exts), self.one_stream(&exts)];
        lone.into_iter()
            .flatten()
            .min_by_key(|f| self.total(f))
            .or_else(|| self.banked(&exts))
    }

    // TRLC-LINKS: REQ-TC-110
    /// Cycles of one entry with these charges: each pass's charged nodes and the extra.
    fn total(&self, (charges, extra): &Found) -> u64 {
        let charge: BTreeMap<usize, Charge> = charges.iter().copied().collect();
        let pass: u64 = self
            .l
            .body
            .iter()
            .map(|&u| {
                self.node_cost(u, charge.get(&u).copied())
                    .unwrap_or(u64::MAX / 4)
            })
            .fold(0, u64::saturating_add);
        self.b.saturating_mul(pass).saturating_add(*extra)
    }

    // TRLC-LINKS: REQ-TC-110
    /// Instruction, state and address of body node `u`.
    fn node(&self, u: usize) -> Option<(&Insn, &State, u32)> {
        let nd = &self.f.nodes[u];
        Some((self.insns[u].as_ref()?, nd.state.as_ref()?, nd.pc()?))
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// The external accesses of the body; `None` if code is external or an access is not a
    /// stream access.
    fn ext_accesses(&self) -> Option<Vec<Ext>> {
        let mut v = vec![];
        for &u in &self.l.body {
            let (insn, st, pc) = self.node(u)?;
            if is_ext_code(pc) {
                return None;
            }
            let acc = st.clone().exec(insn, pc, &self.an.facts);
            for a in acc.iter().filter(|a| self.an.regions.of(a.addr).ext) {
                v.push(Ext {
                    node: u,
                    ..stream_access(insn, st, *a)?
                });
            }
        }
        let regs: BTreeSet<u8> = v.iter().map(|e| e.i).collect();
        regs.iter().all(|&i| self.only_stepped(&v, i)).then_some(v)
    }

    // TRLC-LINKS: REQ-TC-110
    /// `I[i]` changes in the loop only by the post-modifies of its stream accesses.
    fn only_stepped(&self, exts: &[Ext], i: u8) -> bool {
        let mine: BTreeSet<usize> = exts.iter().filter(|e| e.i == i).map(|e| e.node).collect();
        self.l.body.iter().all(|&u| {
            let Some(vi) = &self.insns[u] else {
                return false;
            };
            // I[i], L[i] and B[i] not loaded: L and B stay as at the entry (the wrap rule)
            let w = crate::pipe::dag_loads(vi);
            let loads = (w[0] | w[2] | w[3]) >> i & 1 != 0;
            let steps = crate::pipe::postmods(vi) >> i & 1 != 0;
            !loads && (!steps || mine.contains(&u))
        })
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-117, REQ-TC-118
    /// One stream: every external access of the loop through one register by one stride (an
    /// unrolled stream too; the move found by its bus). Two-word accesses only step forward
    /// and never wrap (the addresses rise, each pair at most one word past its index).
    fn one_stream(&self, exts: &[Ext]) -> Option<Found> {
        let e0 = exts.first()?;
        if exts.iter().any(|e| e.i != e0.i || e.d != e0.d) {
            return None;
        }
        let double = exts.iter().any(|e| e.double);
        let words = self.b.saturating_mul(exts.len() as u64);
        let w = self.wraps(e0.i, words, e0.d)?;
        if double && (e0.d < 1 || w > 0) {
            return None;
        }
        let charge = self.pair_charge(e0, double);
        let charges: BTreeMap<usize, Charge> = exts.iter().map(|e| (e.node, charge)).collect();
        let extra = self.one_stream_extra(e0, (words, w, double), &charges);
        Some((charges.into_iter().collect(), extra))
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-117, REQ-TC-118
    /// Extra cycles per entry for `one_stream`: row openings (or multi-bank ring residency with
    /// refresh reopenings) plus burst-pair refresh breaks.
    fn one_stream_extra(
        &self,
        e0: &Ext,
        (words, w, double): (u64, u64, bool),
        charges: &BTreeMap<usize, Charge>,
    ) -> u64 {
        let max_rows = words.saturating_mul(1 + double as u64);
        let rows = opens(words, e0.d, double)
            .saturating_add(w.saturating_mul(2))
            .min(max_rows);
        let base = rows.saturating_mul(self.an.cfg.ddr2.row_open());
        let ring = (w > 0)
            .then(|| self.ring_extra(e0, (words, max_rows), charges))
            .flatten();
        let extra = ring.map_or(base, |r| base.min(r));
        extra.saturating_add(self.burst_breaks(charges, extra, words))
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// Extra cycles when a lone ring spans at most as many pages as banks: one opening per page
    /// plus `span - 1` bank reopenings per refresh that can fall into the run.
    fn ring_extra(
        &self,
        e0: &Ext,
        (words, max_rows): (u64, u64),
        charges: &BTreeMap<usize, Charge>,
    ) -> Option<u64> {
        let span = self.ring_pages(e0.i, e0.d)?.min(max_rows);
        let row = self.an.cfg.ddr2.row_open();
        let base = span.saturating_mul(row);
        let per_ref = span.saturating_sub(1).saturating_mul(row);
        let run = self
            .b
            .saturating_mul(self.pass_cycles(charges))
            .saturating_add(base);
        let reopen = self
            .refreshes_for(run, per_ref, words)
            .saturating_mul(per_ref);
        Some(
            base.saturating_add(reopen)
                .min(max_rows.saturating_mul(row)),
        )
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-117
    /// The charge of a stream's accesses: [`Charge::Burst`] when they are two-word reads at
    /// even offsets in their bank at every step (an even stride from an exactly known even
    /// address at every entry; banks start at even addresses), else a row hit.
    fn pair_charge(&self, e0: &Ext, double: bool) -> Charge {
        let even = |a: i64| a % 2 == 0;
        let aligned = || {
            self.at_entries(e0.i)
                .is_some_and(|v| v.iter().all(|e| self.exact_addr(e.i).is_some_and(even)))
        };
        if double && even(e0.d) && aligned() {
            Charge::Burst
        } else {
            Charge::Hit
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// The absolute address `v` holds, if known exactly (a number or a data section offset).
    fn exact_addr(&self, v: Val) -> Option<i64> {
        match v {
            Val::Int(a, b) if a == b => Some(a),
            Val::Rel(Base::Sec(k), a, b) if a == b => {
                Some(self.an.facts.secs.get(k as usize)?.0 + a)
            }
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// Refreshes that can fall into a loop entry taking `base_cycles` without refreshes, where
    /// each refresh adds `per_ref` cycles besides `Ddr2::refresh_cost` (at most `max_acc`).
    fn refreshes_for(&self, base_cycles: u64, per_ref: u64, max_acc: u64) -> u64 {
        let d = &self.an.cfg.ddr2;
        let cost = d.refresh_cost().saturating_add(per_ref);
        let mut r = base_cycles;
        for _ in 0..4 {
            let n = max_acc.min(d.refreshes_in(r));
            r = base_cycles.saturating_add(n.saturating_mul(cost));
        }
        max_acc.min(d.refreshes_in(r))
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-117, REQ-TC-118
    /// Per entry, what refreshes can add to burst reads: each refresh that can fall into the run
    /// splits at most one pair ([`crate::ddr2::Ddr2::burst_break`]).
    fn burst_breaks(&self, charges: &BTreeMap<usize, Charge>, base_extra: u64, words: u64) -> u64 {
        if !charges.values().any(|&c| c == Charge::Burst) {
            return 0;
        }
        let brk = self.an.cfg.ddr2.burst_break();
        let run = self
            .b
            .saturating_mul(self.pass_cycles(charges))
            .saturating_add(base_extra);
        self.refreshes_for(run, brk, words).saturating_mul(brk)
    }

    // TRLC-LINKS: REQ-TC-110
    /// Cycles of one pass of the body with these charges, generously (refresh counting): each
    /// node's cost and four more (an instruction-cache miss, a short-loop cycle).
    fn pass_cycles(&self, charge: &BTreeMap<usize, Charge>) -> u64 {
        self.l
            .body
            .iter()
            .map(|&u| self.node_cost(u, charge.get(&u).copied()).unwrap_or(0) + 4)
            .sum()
    }

    // TRLC-LINKS: REQ-TC-110
    fn node_cost(&self, u: usize, c: Option<Charge>) -> Option<u64> {
        let (insn, st, pc) = self.node(u)?;
        let next: Vec<Insn> = self.f.nodes[u]
            .succs
            .keys()
            .filter_map(|&s| self.insns[s])
            .collect();
        Some(crate::timing::insn_cost(self.an, (pc, insn, st), (&next, c)).0)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// No internal branches in the loop body: every body node has one successor in the body.
    fn single_path(&self) -> bool {
        self.l.body.iter().all(|&u| {
            self.f.nodes[u]
                .succs
                .keys()
                .filter(|s| self.l.body.contains(s))
                .count()
                == 1
        })
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// Index registers of a valid multi-bank loop shape: at least two distinct registers, one
    /// unconditional single-word access per register at stride `d`, in a single-path body.
    fn banked_regs(&self, exts: &[Ext], d: i64) -> Option<BTreeSet<u8>> {
        let regs: BTreeSet<u8> = exts.iter().map(|e| e.i).collect();
        if exts.len() < 2 || regs.len() != exts.len() || !self.single_path() {
            return None;
        }
        let plain_ext = |e: &Ext| e.d == d && !e.double && !e.acc.cond;
        exts.iter().all(plain_ext).then_some(regs)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// Streams in different banks (two or more, one unconditional access per register, one
    /// stride, stepping together through a single-path body).
    fn banked(&self, exts: &[Ext]) -> Option<Found> {
        let pages = self.an.cfg.ddr2.pages?;
        let d = exts.first()?.d;
        let regs = self.banked_regs(exts, d)?;
        let at = self.entry_values(&regs)?;
        for &i in &regs {
            (self.wraps(i, self.b, d)? == 0).then_some(())?;
        }
        if !banks_apart(&at, pages) {
            return None;
        }
        let charges: BTreeMap<usize, Charge> = exts.iter().map(|e| (e.node, Charge::Hit)).collect();
        let row = self.an.cfg.ddr2.row_open();
        let n = exts.len() as u64;
        let base = n
            .saturating_mul(opens(self.b, d, false))
            .saturating_mul(row);
        let per_ref = (n - 1).saturating_mul(row);
        let run = self
            .b
            .saturating_mul(self.pass_cycles(&charges))
            .saturating_add(base);
        let words = self.b.saturating_mul(n);
        let extra = base.saturating_add(self.refreshes_for(run, per_ref, words) * per_ref);
        Some((charges.into_iter().collect(), extra))
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// The state after entering instruction `e` executes (joining taken and skipped sides when
    /// `e` is a conditional non-branch instruction, as `explore.rs` does).
    fn state_after(&self, e: usize) -> Option<State> {
        let (insn, st, pc) = self.node(e)?;
        let uncond =
            insn.cond.is_true() || matches!(insn.kind, Kind::Branch { .. } | Kind::Return { .. });
        if uncond {
            let mut x = st.clone();
            x.exec(insn, pc, &self.an.facts);
            return Some(x);
        }
        let taken = st.refine(insn.cond, true).map(|mut x| {
            x.exec(insn, pc, &self.an.facts);
            x
        });
        let skipped = st.refine(insn.cond, false);
        match (taken, skipped) {
            (Some(a), Some(b)) => Some(a.join(&b, false)),
            (Some(x), None) | (None, Some(x)) => Some(x),
            (None, None) => None,
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// The registers' values after one entering instruction, as exact offsets from one base.
    fn values_after(&self, e: usize, regs: &BTreeSet<u8>) -> Option<Vec<i64>> {
        let x = self.state_after(e)?;
        let vals: Vec<Val> = regs.iter().map(|&r| x.i[r as usize]).collect();
        let base = match vals.first()? {
            Val::Rel(b, _, _) => Some(*b),
            _ => None,
        };
        vals.iter().map(|&v| exact(v, base)).collect()
    }

    // TRLC-LINKS: REQ-TC-110
    /// The registers' distances at every entry of the loop, the same on all: their values at
    /// one entry (`None` if an entry differs or is not exact).
    fn entry_values(&self, regs: &BTreeSet<u8>) -> Option<Vec<i64>> {
        let all: Vec<Vec<i64>> = self
            .l
            .entries
            .iter()
            .map(|&e| self.values_after(e, regs))
            .collect::<Option<_>>()?;
        let first = all.first()?.clone();
        let dist = |v: &[i64]| v.iter().map(|x| x - v[0]).collect::<Vec<_>>();
        all.iter().all(|v| dist(v) == dist(&first)).then_some(first)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// `L[i]`, `B[i]`, `I[i]` and `CBUFEN` after each entering instruction of the loop (`None`
    /// when the loop has no entries).
    fn at_entries(&self, i: u8) -> Option<Vec<EntryReg>> {
        if self.l.entries.is_empty() {
            return None;
        }
        let r = i as usize;
        self.l
            .entries
            .iter()
            .map(|&e| {
                let x = self.state_after(e)?;
                Some(EntryReg {
                    l: x.l[r],
                    b: x.b[r],
                    i: x.i[r],
                    cbufen: x.cbufen,
                })
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// Join of `MODE1.CBUFEN` across all nodes of the loop body.
    fn body_cbufen(&self) -> Option<Tri> {
        let mut cb: Option<Tri> = None;
        for &u in &self.l.body {
            let (_, st, _) = self.node(u)?;
            cb = Some(cb.map_or(st.cbufen, |c| c.join(st.cbufen)));
        }
        cb
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// The wraps of `I[i]` that can fall between `n` accesses stepping by `d` in one entry of
    /// the loop (PGR 6-23): 0 with `L[i]` known 0 or CBUFEN known clear; with `L[i]` a positive
    /// range `lo..=hi` (`|d| <= lo`) and `I[i] - B[i]` in `[0, lo)` at every entry, at most
    /// `(o + (n - 1) |d|) / lo` and at most one per step; `None` otherwise.
    fn wraps(&self, i: u8, n: u64, d: i64) -> Option<u64> {
        let steps = n.saturating_sub(1);
        let body_cb = self.body_cbufen()?;
        let mut most = 0;
        for e in self.at_entries(i)? {
            let w = entry_wraps(e, e.cbufen.join(body_cb), (steps, d))?;
            most = most.max(w);
        }
        Some(most)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// Pages spanned by one entry's ring when CBUFEN is definitely set, `L` is positive with
    /// `|d| <= L` and `I` is inside `[B, B + L)`.
    fn entry_ring_pages(&self, e: EntryReg, d: i64, page: u64) -> Option<u64> {
        if e.cbufen != Tri::Yes {
            return None;
        }
        let (_, l_hi, _, _) = ring_bounds(e, d)?;
        let start = self
            .exact_addr(e.b)
            .and_then(|a| u64::try_from(a).ok())
            .map_or(page - 1, |a| a % page);
        Some(start.saturating_add(l_hi as u64 - 1) / page + 1)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// Pages the ring of `I[i]` can span across all entries, when page interleaving is known,
    /// CBUFEN is definitely set at every entry and body node, every entry is a bounded ring,
    /// and it spans no more pages than there are banks.
    fn ring_pages(&self, i: u8, d: i64) -> Option<u64> {
        let (page, banks) = self.an.cfg.ddr2.pages?;
        if self.body_cbufen()? != Tri::Yes {
            return None;
        }
        let mut most = 0;
        for e in self.at_entries(i)? {
            most = most.max(self.entry_ring_pages(e, d, page)?);
        }
        (most > 0 && most <= banks).then_some(most)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    /// Back-to-back predicted reads.
    fn back_to_back(&self, exts: &[Ext]) -> Option<Found> {
        if !self.b2b_shape(exts) {
            return None;
        }
        let ddr2 = &self.an.cfg.ddr2;
        let charges: BTreeMap<usize, Charge> = exts.iter().map(|e| (e.node, Charge::B2b)).collect();
        let len = self.l.body.len() as u64;
        let full = ddr2.read() - ddr2.read_b2b();
        let words = self.b.saturating_mul(len);
        let w = self.wraps(exts[0].i, words, exts[0].d)?;
        let base = (len + opens(words, exts[0].d, false) + w.saturating_mul(2)) * full;
        let per_ref = ddr2.b2b_break_clk() * ddr2.ratio;
        let run = self
            .b
            .saturating_mul(self.pass_cycles(&charges))
            .saturating_add(base);
        let extra = base.saturating_add(self.refreshes_for(run, per_ref, words) * per_ref);
        Some((charges.into_iter().collect(), extra))
    }

    // TRLC-LINKS: REQ-TC-110
    /// DDR2OPT known on, one read per instruction, a simple cycle, no stall of its own (the
    /// next read issues right after this one's data), the cache candidates persistent.
    fn b2b_shape(&self, exts: &[Ext]) -> bool {
        let ddr2 = &self.an.cfg.ddr2;
        let usable = ddr2.opt && ddr2.modify != 0 && !self.an.cfg.always_miss;
        let no_stall = || {
            self.l
                .body
                .iter()
                .all(|&u| self.node_cost(u, Some(Charge::B2b)) == Some(1 + ddr2.read_b2b()))
        };
        let shape = usable && self.one_read_each(exts);
        let timing = no_stall() && self.cache_persistent();
        shape && self.simple_cycle() && timing
    }

    // TRLC-LINKS: REQ-TC-110
    /// One unconditional read per body instruction, all through one register by DDR2MODIFY.
    fn one_read_each(&self, exts: &[Ext]) -> bool {
        let Some(e0) = exts.first() else {
            return false;
        };
        let nodes: BTreeSet<usize> = exts.iter().map(|e| e.node).collect();
        let same = |e: &Ext| e.i == e0.i && e.acc.pm == e0.acc.pm;
        let read = |e: &Ext| !e.acc.write && !e.acc.cond && !e.double;
        let step = self.an.cfg.ddr2.modify as i64;
        nodes.len() == self.l.body.len()
            && exts.len() == nodes.len()
            && exts.iter().all(|e| same(e) && read(e) && e.d == step)
    }

    // TRLC-LINKS: REQ-TC-110
    /// The body is one cycle of plain instructions from internal code: each node has one
    /// successor in the body, through an edge of no cost.
    fn simple_cycle(&self) -> bool {
        self.l.body.iter().all(|&u| {
            let nd = &self.f.nodes[u];
            let inside: Vec<u32> = nd
                .succs
                .iter()
                .filter(|(s, _)| self.l.body.contains(s))
                .map(|(_, &c)| c)
                .collect();
            let internal = nd.pc().is_some_and(|p| !is_ext_code(p));
            let plain = self.insns[u].as_ref().is_some_and(plain);
            plain && internal && inside == [0]
        })
    }

    // TRLC-LINKS: REQ-TC-110
    /// The addresses the body's PM data accesses can bring into the instruction cache (PGR
    /// 4-80: instruction n + 2, along the flow); `None` if one is unknown.
    fn fills(&self) -> Option<BTreeSet<u32>> {
        let mut fills = BTreeSet::new();
        for &u in &self.l.body {
            let (insn, _, pc) = self.node(u)?;
            if !insn.mv.iter().flatten().any(|m| m.pm) {
                continue;
            }
            fills.insert(sharc_isa::icache::conflict_fetch(
                crate::machine().pm_conflict(),
                pc,
            ));
            for &s1 in self.f.nodes[u].succs.keys() {
                let two: Option<Vec<u32>> = self.f.nodes[s1]
                    .succs
                    .keys()
                    .map(|&s2| self.f.nodes[s2].pc())
                    .collect();
                fills.extend(two?);
            }
        }
        Some(fills)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-330
    /// The fills stay in the cache during the loop (sharc_isa::icache, at most two per set,
    /// PGR 4-81): each misses at most once per entry.
    fn cache_persistent(&self) -> bool {
        self.fills().is_some_and(|fills| {
            let fills: Vec<u32> = fills.into_iter().collect();
            sharc_isa::icache::all_persistent(crate::machine().pm_conflict(), &fills)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(l: Val, i: Val, cbufen: Tri) -> EntryReg {
        EntryReg {
            l,
            b: Val::Rel(Base::Obj(0), 0, 0),
            i,
            cbufen,
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    #[test]
    fn entry_wraps_linear_and_cbufen() {
        let b = Val::Rel(Base::Obj(0), 0, 0);
        // L == 0 or CBUFEN == No -> linear, 0 wraps
        assert_eq!(
            entry_wraps(entry(Val::int(0), b, Tri::Yes), Tri::Yes, (100, 1)),
            Some(0)
        );
        assert_eq!(
            entry_wraps(entry(Val::int(64), b, Tri::No), Tri::No, (100, 128)),
            Some(0)
        );
        // Unknown CBUFEN with L > 0 still bounds wraps for the wrapping case
        assert_eq!(
            entry_wraps(entry(Val::int(10), b, Tri::Maybe), Tri::Maybe, (25, 1)),
            Some(2)
        );
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    #[test]
    fn entry_wraps_rejects_oversized_stride() {
        let b = Val::Rel(Base::Obj(0), 0, 0);
        // |d| > L must be refused (PGR 6-23: index escapes ring)
        assert_eq!(
            entry_wraps(entry(Val::int(4), b, Tri::Yes), Tri::Yes, (10, 132)),
            None
        );
        assert_eq!(
            entry_wraps(entry(Val::int(4), b, Tri::Yes), Tri::Yes, (10, -5)),
            None
        );
        // |d| == L is valid and wraps every step
        assert_eq!(
            entry_wraps(entry(Val::int(128), b, Tri::Yes), Tri::Yes, (10, 128)),
            Some(10)
        );
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-118
    #[test]
    fn entry_wraps_intervals_and_negative_stride() {
        let b = Val::Rel(Base::Obj(0), 0, 0);
        let in_rng = Val::Rel(Base::Obj(0), 0, 31);
        let out_rng = Val::Rel(Base::Obj(0), 0, 32);
        // Negative stride from offset 0 wraps on the first step
        assert_eq!(
            entry_wraps(entry(Val::int(4), b, Tri::Yes), Tri::Yes, (1, -1)),
            Some(1)
        );
        // Positive interval L with offset inside [0, l_lo)
        assert_eq!(
            entry_wraps(entry(Val::range(32, 4096), b, Tri::Yes), Tri::Yes, (31, 1)),
            Some(0)
        );
        assert_eq!(
            entry_wraps(
                entry(Val::range(32, 4096), in_rng, Tri::Yes),
                Tri::Yes,
                (31, 1)
            ),
            Some(1)
        );
        // Offset possibly >= l_lo is refused
        assert_eq!(
            entry_wraps(
                entry(Val::range(32, 4096), out_rng, Tri::Yes),
                Tri::Yes,
                (31, 1)
            ),
            None
        );
    }
}

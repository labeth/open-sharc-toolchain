// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Timing model (phase B): the cycles of every node of an analysed invocation and the bound.
//!
//! Per instruction (PGR 4-109..4-120, 7-8, 7-20): one cycle, plus
//! - the stalls from the two previous instructions ([`crate::pipe::stalls`]); a stall only some
//!   incoming edges cause is charged on those edges ([`crate::edgepipe`]),
//! - MODE1/MODE2 writes and status stack pushes/pops: one cycle each (PGR A-2, 4-40),
//! - memory: IOP register accesses at the worst case of PGR table 7-2 (conditional or aborted,
//!   plus the hold-off cycle), external accesses at the DDR2 worst case ([`crate::ddr2`]),
//!   a DM and a PM access to one block one cycle (PGR 4-110, 7-20 rule 1), and a DM access to
//!   the block instructions are fetched from one cycle (PGR 4-83 "Block Conflicts", 7-20 rule
//!   1; configurable, see docs/open-questions.md), a two-word access too (one 64-bit transfer),
//! - a PM data access from internal code: one cycle unless instruction n+2 is in the
//!   instruction cache (PGR 4-80..4-82); external code: every fetch through the cache,
//! - DO UNTIL: one cycle for counter loops of 1, 2 or 4 instructions (PGR 4-119); short
//!   loops below their minimum iteration count up to 3 more (PGR 4-59, table 4-16),
//! - a branch conditional on NOT LCE followed by an instruction changing LCE: 2 (PGR 4-116).
//!
//! Edges carry the branch costs (PGR 4-20: 3 cycles, delayed 1), JUMP (LA) 1, arithmetic loop
//! exit 2 (PGR 4-58), a return to a loop's last instruction 1 (PGR 4-119).
//!
//! Instruction cache: an access is a hit only where the analysis proves it; the proof is a
//! persistence argument per loop: if at most two distinct instructions of one cache set (PGR
//! 4-81: 16 sets of 2 entries, LRU) can be loaded during a loop, none of them is evicted inside
//! the loop, so each misses at most once per entry of the loop. Everything else is a miss.
//! Interrupts (which may evict) are accounted outside, see `graph`.

use crate::explore::{decode_at, Callee, Func, HwLoop, Key};
use crate::mem::{code_block, is_ext_code};
use crate::state::State;
use crate::val::Val;
use crate::wcet::{self, Graph};
use crate::Analyzer;
use sharc_isa::insn::LoopCount;
use sharc_isa::machine::Extra;
use sharc_isa::{Insn, Kind, MoveReg, Ureg};
use std::collections::{BTreeMap, BTreeSet};

/// One loop in the report.
#[derive(Clone, Debug)]
pub struct LoopReport {
    pub header: u32,
    pub bound: Option<u64>,
    /// How the bound was found.
    pub how: String,
    pub total: u64,
}

/// Phase B result of one invocation.
#[derive(Clone, Debug, Default)]
pub struct FuncTiming {
    /// The bound; `None` when a loop is unbounded, a callee is, or no path returns.
    pub wcet: Option<u64>,
    /// The bound computed with every unbounded loop at one iteration (for reports).
    pub partial: u64,
    pub unbounded: Vec<String>,
    /// Instruction addresses the invocation (callees included) may load into the cache.
    pub fills: BTreeSet<u32>,
    pub flush: bool,
    /// Worst-case number of external data accesses and fetch misses (refresh accounting).
    pub ext_accesses: u64,
    pub loops: Vec<LoopReport>,
    /// `total ... in ROOT` loops met in this invocation or its callees: header -> (total,
    /// iteration cost); the root adds total * iteration once.
    pub flows: BTreeMap<u32, (u64, u64)>,
    /// Nodes whose instructions run, with cycles per execution (for annotated listings).
    pub node_cycles: Vec<(u32, u64)>,
}

// TRLC-LINKS: REQ-TC-110
/// Extra cycles `e` of the target's machine.
fn x(e: Extra) -> u64 {
    crate::machine().extra(e) as u64
}

// TRLC-LINKS: REQ-TC-110
fn is_mode(u: Ureg) -> bool {
    u == Ureg::MODE1 || u == Ureg::MODE2
}

// TRLC-LINKS: REQ-TC-110
/// MODE1/MODE2 writes (one cycle on the 2146x, PGR A-2 effect latency) and status stack pushes
/// and pops (PGR 4-40).
fn mode_cost(insn: &Insn) -> u64 {
    let k = match insn.kind {
        Kind::UregMove { dst, .. } | Kind::LoadImm { dst, .. } if is_mode(dst) => {
            x(Extra::ModeWrite)
        }
        Kind::Bit { sreg, .. } if is_mode(sreg) => x(Extra::ModeWrite),
        Kind::Stack(sops) => (sops.push_sts as u64 + sops.pop_sts as u64) * x(Extra::StatusStackOp),
        _ => 0,
    };
    let loads = insn
        .mv
        .iter()
        .flatten()
        .filter(|mv| !mv.write && matches!(mv.reg, MoveReg::Reg(u) if is_mode(u)))
        .count() as u64;
    k + loads * x(Extra::ModeWrite)
}

// TRLC-LINKS: REQ-TC-110
/// IOP accesses (PGR table 7-2: conditional read 10, aborted write 4; +1 held off /
/// interrupted; core-side IOP registers 3 and 2).
fn iop_cost(a: &crate::state::Access, r: &crate::mem::Region) -> u64 {
    let periph = match (r.iop_periph, a.write) {
        (false, _) => 0,
        (true, true) => x(Extra::IopPeriphWrite),
        (true, false) => x(Extra::IopPeriphRead),
    };
    let core = match (r.iop_core, a.write) {
        (false, _) => 0,
        (true, true) => x(Extra::IopCoreWrite),
        (true, false) => x(Extra::IopCoreRead),
    };
    periph.max(core)
}

/// Where the instruction is: its fetch blocks and its stream charge.
struct Fetch<'a> {
    blocks: &'a [u8],
    stream: Option<crate::streams::Charge>,
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-492
/// The stall cycles of one data access and its external words. A two-word access (SIMD pair,
/// long word) is one transfer on the 64-bit internal data bus (PGR 7-39, figure 7-16): one
/// fetch-block conflict at most; external memory reads both words.
fn access_cost(
    an: &Analyzer,
    (a, r): (&crate::state::Access, &crate::mem::Region),
    fetch: &Fetch,
) -> (u64, u64) {
    let n = if a.double { 2 } else { 1 };
    let mut worst = iop_cost(a, r);
    let mut ext = 0;
    if r.ext {
        worst = worst.max(an.cfg.ddr2.access_words(fetch.stream, a.write, n));
        ext = n;
    }
    let conflict = fetch.blocks.iter().any(|&b| r.may_block(b));
    if !a.pm && an.cfg.fetch_block_conflict && conflict {
        worst = worst.max(x(Extra::FetchBlockConflict));
    }
    (worst, ext)
}

// TRLC-LINKS: REQ-TC-110
/// DM and PM accesses to the same block (PGR 4-110).
fn same_block_cost(insn: &Insn, regions: &[crate::mem::Region]) -> u64 {
    if insn.mv[0].is_none() || insn.mv[1].is_none() || regions.len() != 2 {
        return 0;
    }
    let (a, b) = (regions[0], regions[1]);
    let differ = matches!((a.only_block(), b.only_block()), (Some(x), Some(y)) if x != y);
    let both_int = a.blocks & b.blocks != 0;
    if !differ && both_int {
        x(Extra::DmPmSameBlock)
    } else {
        0
    }
}

// TRLC-LINKS: REQ-TC-110
/// The loop count of a DO.
fn do_count(count: Option<LoopCount>, (st, pc): (&State, u32)) -> Val {
    match count {
        Some(LoopCount::Imm(n)) => Val::int(n as i64),
        Some(LoopCount::Ureg(u)) => st.ureg(u, pc),
        None => st.lcntr,
    }
}

// TRLC-LINKS: REQ-TC-110
/// DO UNTIL set-up and short loops (PGR 4-119, table 4-16).
fn do_cost(insn: &Insn, (st, pc): (&State, u32)) -> u64 {
    let Kind::Do { count, term, rel } = insn.kind else {
        return 0;
    };
    if count.is_none() && term != sharc_isa::Cond::LCE {
        return 0;
    }
    let len = rel as i64;
    let setup = if matches!(len, 1 | 2 | 4) {
        x(Extra::ShortCounterLoopSetup)
    } else {
        0
    };
    let n = do_count(count, (st, pc));
    let lo = n.interval().map(|x| x.0).unwrap_or(i64::MIN);
    // short counter loops below their minimum iteration count (table 4-16)
    setup + crate::machine().short_loop_extra(len, lo) as u64
}

// TRLC-LINKS: REQ-TC-110
/// An instruction that changes LCE.
fn changes_lce(i: &Insn) -> bool {
    match i.kind {
        Kind::Do { .. } => true,
        Kind::Stack(s) => s.push_loop || s.pop_loop,
        Kind::Branch { la: true, .. } => true,
        Kind::UregMove { dst, .. } | Kind::LoadImm { dst, .. } => dst == Ureg::CURLCNTR,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-110
/// NOT LCE branch followed by an LCE change (PGR 4-116 case 3).
fn not_lce_cost(insn: &Insn, next: &[Insn]) -> u64 {
    let not_lce = matches!(insn.kind, Kind::Branch { .. }) && insn.cond.0 == 15;
    if not_lce && next.iter().any(changes_lce) {
        x(Extra::NotLceBranchThenLceChange)
    } else {
        0
    }
}

// TRLC-LINKS: REQ-TC-110
/// Cycles of an instruction beyond the timing of its fetch (cache), and its external
/// accesses.
/// `stream`: the instruction's external access belongs to a stream (`streams.rs`): a row hit
/// or a predicted back-to-back read here; the row openings and the rest go to its loop.
pub fn insn_cost(
    an: &Analyzer,
    (pc, insn, st): (u32, &Insn, &State),
    (next, stream): (&[Insn], Option<crate::streams::Charge>),
) -> (u64, u64) {
    let mut s = st.clone();
    let acc = s.exec(insn, pc, &an.facts);
    let regions: Vec<_> = acc.iter().map(|a| an.regions.of(a.addr)).collect();
    let iop_w = acc
        .iter()
        .zip(&regions)
        .any(|(a, r)| a.write && r.iop_periph);
    let mut c = 1u64 + crate::pipe::stalls(insn, &st.pipe, iop_w) as u64;
    c += mode_cost(insn);
    // memory
    let blocks: Vec<u8> = (1..=3).filter_map(|d| code_block(pc + d)).collect();
    let fetch = Fetch {
        blocks: &blocks,
        stream,
    };
    let mut ext = 0u64;
    for (a, r) in acc.iter().zip(&regions) {
        let (w, e) = access_cost(an, (a, r), &fetch);
        c += w;
        ext += e;
    }
    c += same_block_cost(insn, &regions);
    c += do_cost(insn, (st, pc));
    c += not_lce_cost(insn, next);
    (c, ext)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Phase B of invocation `k`.
pub fn bound(an: &mut Analyzer, k: usize) {
    if an.funcs[k].timing.is_some() {
        return;
    }
    // callees first
    let callee_ids: Vec<usize> = an.funcs[k]
        .nodes
        .iter()
        .flat_map(|n| n.calls.iter().filter_map(|c| c.1))
        .collect();
    for c in callee_ids {
        bound(an, c);
    }
    let (mut t, pending) = compute(an, k);
    // loops without a bound: try abstract unrolling, then recompute
    let mut more = false;
    for (h, body, entries) in pending {
        if an.unrolled.contains_key(&(k, h)) {
            continue;
        }
        let b = an.unroll(
            &crate::explore::LoopRef {
                fk: k,
                h,
                body: &body,
                entries: &entries,
            },
            100_000,
        );
        an.unrolled.insert((k, h), b);
        // recompute either way: a failed unrolling lets `SYM#*` annotations apply
        more = true;
    }
    if more {
        t = compute(an, k).0;
    }
    an.funcs[k].timing = Some(t);
}

/// Loops still without a bound (header, body, entries): for abstract unrolling.
type Pending = Vec<(usize, BTreeSet<usize>, Vec<usize>)>;

/// Phase B of one invocation.
struct Phase<'a, 'b> {
    an: &'a Analyzer<'b>,
    f: &'a Func,
    fk: usize,
}

/// The node costs before the loops.
struct NodeCosts {
    cost: Vec<u64>,
    extc: Vec<u64>,
    /// Potential cache candidates per node: (address, miss cost).
    cand: Vec<Vec<(u32, u64)>>,
    flush_node: Vec<bool>,
}

/// Loop annotations and flow facts as header addresses.
struct HeaderFacts {
    nth: Vec<(u32, u64)>,
    wild: Vec<(u32, u64)>,
    totals: Vec<(u32, u64)>,
    rooted: Vec<(u32, u64)>,
}

impl HeaderFacts {
    // TRLC-LINKS: REQ-TC-110, REQ-TC-112
    /// The `SYM#*` bound of the loop at header address `hp`.
    fn wild_of(&self, hp: u32) -> Option<u64> {
        self.wild.iter().find(|w| w.0 == hp).map(|w| w.1)
    }
}

/// What the cache analysis knows per loop: its fills and whether it may flush.
struct Persist {
    fills: Vec<BTreeSet<u32>>,
    flush: Vec<bool>,
    disabled: bool,
}

impl Persist {
    // TRLC-LINKS: REQ-TC-110, REQ-TC-330
    /// Address `a` stays in the cache inside loop `li` (sharc_isa::icache: at most two
    /// candidates of its set; none of the loop's fills unknown).
    fn persistent(&self, li: usize, a: u32) -> bool {
        if self.disabled || self.flush[li] {
            return false;
        }
        let fills = &self.fills[li];
        if a == u32::MAX || fills.contains(&u32::MAX) {
            return false;
        }
        let fills: Vec<u32> = fills.iter().copied().collect();
        sharc_isa::icache::persistent(&fills, a)
    }

    // TRLC-LINKS: REQ-TC-110
    /// The outermost loop from `inner` outwards in which `a` is persistent.
    fn outermost(&self, inner: Option<usize>, ls: &[wcet::Loop], a: u32) -> Option<usize> {
        let mut best = None;
        let mut l = inner;
        while let Some(li) = l {
            if self.persistent(li, a) {
                best = Some(li);
            }
            l = ls[li].parent;
        }
        best
    }
}

// TRLC-LINKS: REQ-TC-110
/// The edge cost with a return to a loop's last instruction (PGR 4-119 case 3).
fn returns_to_loop_end(nd: &crate::explore::Node) -> bool {
    matches!(&nd.key, Key::Call(_, ret, ctx) if ctx.loops.last().is_some_and(|l| l.end == *ret))
}

// TRLC-LINKS: REQ-TC-110
/// The edges with their costs.
fn edge_costs(f: &Func) -> Vec<BTreeMap<usize, u64>> {
    f.nodes
        .iter()
        .map(|nd| {
            let extra = returns_to_loop_end(nd) as u64;
            nd.succs
                .iter()
                .map(|(&s, &c)| (s, c as u64 + extra))
                .collect()
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-110
/// The node of the entry in the empty sequencer context.
fn entry_node(f: &Func) -> usize {
    f.nodes
        .iter()
        .position(
            |nd| matches!(&nd.key, Key::Insn(pc, c) if *pc == f.entry && *c == Default::default()),
        )
        .unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-110
/// Innermost loop of every node.
fn innermost(ls: &[wcet::Loop], n: usize) -> Vec<Option<usize>> {
    let mut inner: Vec<Option<usize>> = vec![None; n];
    for (li, l) in ls.iter().enumerate().rev() {
        for &u in &l.body {
            inner[u] = Some(li);
        }
    }
    inner
}

// TRLC-LINKS: REQ-TC-110
/// Whether an instruction writes MODE2 (may change the cache mode).
fn writes_mode2(insn: &Insn) -> bool {
    let k = match insn.kind {
        Kind::UregMove { dst, .. } | Kind::LoadImm { dst, .. } => dst == Ureg::MODE2,
        Kind::Bit { sreg, .. } => sreg == Ureg::MODE2,
        _ => false,
    };
    k || insn
        .mv
        .iter()
        .flatten()
        .any(|m| !m.write && m.reg == MoveReg::Reg(Ureg::MODE2))
}

// TRLC-LINKS: REQ-TC-110
/// Whether an instruction may flush the instruction cache.
fn flushes(insn: &Insn) -> bool {
    let stack = matches!(insn.kind, Kind::Stack(s) if s.flush_cache);
    stack || writes_mode2(insn)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// A callee's timing taken into call node `i`: its unbounded loops, fills, flows, flush and
/// external accesses.
fn absorb_callee(ct: &FuncTiming, i: usize, (nc, t): (&mut NodeCosts, &mut FuncTiming)) {
    for u in &ct.unbounded {
        if !t.unbounded.contains(u) {
            t.unbounded.push(u.clone());
        }
    }
    t.fills.extend(ct.fills.iter().copied());
    for (&h, &(tt, it)) in &ct.flows {
        let e = t.flows.entry(h).or_insert((tt, 0));
        e.1 = e.1.max(it);
    }
    nc.flush_node[i] |= ct.flush;
    nc.extc[i] = nc.extc[i].max(ct.ext_accesses);
}

// TRLC-LINKS: REQ-TC-110
/// The cache misses not charged to a loop; the first misses per loop go to `first_miss`.
fn node_misses(
    (p, ls): (&Persist, &[wcet::Loop]),
    (inner, cand): (Option<usize>, &[(u32, u64)]),
    first_miss: &mut [BTreeMap<u32, u64>],
) -> u64 {
    let mut node_miss = 0u64;
    for &(a, mc) in cand {
        // outermost loop containing u in which `a` is persistent
        match p.outermost(inner, ls, a) {
            Some(li) => {
                let e = first_miss[li].entry(a).or_insert(0);
                *e = (*e).max(mc);
            }
            None => node_miss = node_miss.max(mc),
        }
    }
    node_miss
}

// TRLC-LINKS: REQ-TC-110
#[allow(clippy::type_complexity)]
fn compute(an: &Analyzer, fk: usize) -> (FuncTiming, Pending) {
    let p = Phase {
        an,
        f: &an.funcs[fk],
        fk,
    };
    let mut t = FuncTiming::default();
    let mut pending = vec![];
    for i in &p.f.issues {
        t.unbounded
            .push(format!("{}: {}", an.im.name(i.pc), i.what));
    }
    if !p.f.nodes.is_empty() {
        p.timing(&mut t, &mut pending);
    }
    (t, pending)
}

impl Phase<'_, '_> {
    // ENGMODEL-LINKS: TR-WCET-LOOP-UNBOUNDED, EVT-SM-WCET-LOOP-UNBOUNDED
    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    fn unbounded(&self, t: &mut FuncTiming, e: String) {
        t.unbounded
            .push(format!("{}: {e}", self.an.im.name(self.f.entry)));
    }

    // TRLC-LINKS: REQ-TC-110
    fn header_pc(&self, l: &wcet::Loop) -> u32 {
        self.f.nodes[l.header].pc().unwrap_or(0)
    }

    // ENGMODEL-LINKS: TR-WCET-BOUND, TR-WCET-NO-BOUND, TR-WCET-NO-RETURN, EVT-SM-WCET-PATHS-DONE, EVT-SM-WCET-NO-RETURN
    // TRLC-LINKS: REQ-TC-110, REQ-TC-111, REQ-TC-464
    fn timing(&self, t: &mut FuncTiming, pending: &mut Pending) {
        let insns: Vec<Option<Insn>> = self
            .f
            .nodes
            .iter()
            .map(|nd| nd.pc().and_then(|pc| decode_at(self.an, pc).ok()))
            .collect();
        let streams = crate::streams::find(self.an, self.f, &insns);
        let nc = self.node_costs((&insns, &streams), t);
        let mut g = Graph {
            cost: nc.cost.clone(),
            succs: edge_costs(self.f),
            entry: entry_node(self.f),
            exit: self.f.exit,
        };
        crate::edgepipe::split(self.an, (self.f, &insns), &mut g);
        let ls = match wcet::loops(&g) {
            Ok(l) => l,
            Err(e) => return self.unbounded(t, e),
        };
        let first_miss = self.cache(&ls, (&nc, &mut g), t);
        let facts = self.header_facts(&ls);
        let mut how: Vec<String> = vec![String::new(); ls.len()];
        let res = self.worst(
            (&g, &ls),
            (&facts, &first_miss, &streams),
            (pending, &mut how),
        );
        let (total, lcost, unb) = match res {
            Ok(x) => x,
            Err(e) => return self.unbounded(t, e),
        };
        self.report_loops((&ls, &lcost, &how), &facts.rooted, t);
        t.unbounded.extend(unb);
        // external accesses on the worst path (refresh accounting)
        let ne = self.ext_accesses((&g, &ls), nc.extc, &facts);
        t.ext_accesses = ne;
        let total = self.with_refresh(self.with_flows(total, t), ne);
        t.partial = total.unwrap_or(0);
        if total.is_none() && t.unbounded.is_empty() {
            self.unbounded(t, "no path returns".into());
        }
        t.wcet = if t.unbounded.is_empty() { total } else { None };
    }

    // TRLC-LINKS: REQ-TC-110
    fn node_costs(
        &self,
        (insns, streams): (&[Option<Insn>], &crate::streams::Streams),
        t: &mut FuncTiming,
    ) -> NodeCosts {
        let n = self.f.nodes.len();
        let mut nc = NodeCosts {
            cost: vec![0u64; n],
            extc: vec![0u64; n],
            cand: vec![vec![]; n],
            flush_node: vec![false; n],
        };
        for (i, nd) in self.f.nodes.iter().enumerate() {
            match &nd.key {
                Key::Insn(pc, _) => self.insn_node((i, *pc), (insns, streams), (&mut nc, t)),
                Key::Call(..) => self.call_node(i, (&mut nc, t)),
                Key::Exit => {}
            }
        }
        nc
    }

    // TRLC-LINKS: REQ-TC-110
    /// Instruction n+2 in sequence (PGR 4-80) and along the actual flow, the fetches a PM
    /// data access of node `i` may delay (`u32::MAX`: a call or return in between).
    fn pm_candidates(&self, i: usize, pc: u32) -> BTreeSet<u32> {
        let nodes = &self.f.nodes;
        let mut a: BTreeSet<u32> = BTreeSet::from([pc + 2]);
        for &s1 in nodes[i].succs.keys() {
            a.extend(nodes[s1].succs.keys().filter_map(|&s2| nodes[s2].pc()));
            if nodes[s1].pc().is_none() {
                a.insert(u32::MAX);
            }
        }
        a
    }

    // TRLC-LINKS: REQ-TC-110
    fn insn_node(
        &self,
        (i, pc): (usize, u32),
        (insns, streams): (&[Option<Insn>], &crate::streams::Streams),
        (nc, t): (&mut NodeCosts, &mut FuncTiming),
    ) {
        let nd = &self.f.nodes[i];
        let (Some(insn), Some(st)) = (&insns[i], &nd.state) else {
            return;
        };
        let next: Vec<Insn> = nd.succs.keys().filter_map(|&s| insns[s]).collect();
        let charge = streams.nodes.get(&i).copied();
        let (c, e) = insn_cost(self.an, (pc, insn, st), (&next, charge));
        nc.cost[i] = c;
        nc.extc[i] = e;
        if is_ext_code(pc) {
            nc.cand[i].push((pc, self.an.cfg.ddr2.fetch()));
            nc.extc[i] += 1;
        }
        if insn.mv.iter().flatten().any(|m| m.pm) {
            let a = self.pm_candidates(i, pc);
            nc.cand[i].extend(a.into_iter().map(|x| (x, 1)));
        }
        nc.flush_node[i] |= flushes(insn);
        t.node_cycles.push((pc, c));
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    /// The worst callee; an unbounded one makes the call unbounded.
    fn call_node(&self, i: usize, (nc, t): (&mut NodeCosts, &mut FuncTiming)) {
        let mut w: Option<u64> = Some(0);
        for (c, fk) in &self.f.nodes[i].calls {
            let Callee::Func(_) = c else { continue };
            let Some(ct) = fk.and_then(|fk| self.an.funcs[fk].timing.as_ref()) else {
                w = None;
                continue;
            };
            let ce = fk.map(|fk| self.an.funcs[fk].entry);
            if self.rooted_call(i, (ce, ct), (nc, t)) {
                continue;
            }
            absorb_callee(ct, i, (nc, t));
            nc.cost[i] = nc.cost[i].max(ct.partial);
            w = w.zip(ct.wcet).map(|(a, b)| a.max(b));
        }
        if let Some(w) = w {
            nc.cost[i] = w;
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-112
    /// `calls SYM = N in ROOT`: this call costs nothing here; the root adds N times the
    /// callee's worst bound (a flow fact, keyed by the callee's entry with bit 31 set so it
    /// cannot meet a loop header). False if no such fact applies.
    fn rooted_call(
        &self,
        i: usize,
        (ce, ct): (Option<u32>, &FuncTiming),
        (nc, t): (&mut NodeCosts, &mut FuncTiming),
    ) -> bool {
        let an = self.an;
        let fact = an
            .ent
            .calls_in
            .iter()
            .find(|x| Some(x.0) == ce && x.2 == an.root);
        let (Some(&(_, cn, _)), Some(cw)) = (fact, ct.wcet) else {
            return false;
        };
        absorb_callee(ct, i, (nc, t));
        let e = t.flows.entry(ce.unwrap_or(0) | 1 << 31).or_insert((cn, 0));
        e.1 = e.1.max(cw);
        true
    }

    // TRLC-LINKS: REQ-TC-110
    /// The instruction addresses each loop (callees included) may load, and whether it may
    /// flush the cache.
    fn loop_fills(&self, ls: &[wcet::Loop], nc: &NodeCosts) -> Persist {
        let mut fills: Vec<BTreeSet<u32>> = vec![BTreeSet::new(); ls.len()];
        let mut flush: Vec<bool> = vec![false; ls.len()];
        for (li, l) in ls.iter().enumerate() {
            for &u in &l.body {
                fills[li].extend(nc.cand[u].iter().map(|x| x.0));
                flush[li] |= nc.flush_node[u];
                fills[li].extend(self.callee_fills(u));
            }
        }
        Persist {
            fills,
            flush,
            disabled: self.an.cfg.always_miss,
        }
    }

    // TRLC-LINKS: REQ-TC-110
    fn callee_fills(&self, u: usize) -> Vec<u32> {
        self.f.nodes[u]
            .calls
            .iter()
            .filter_map(|(_, fk)| *fk)
            .filter_map(|fk| self.an.funcs[fk].timing.as_ref())
            .flat_map(|ct| ct.fills.iter().copied())
            .collect()
    }

    // TRLC-LINKS: REQ-TC-110
    /// Instruction cache: the misses charged to the nodes (in `g`), and the first misses
    /// per loop.
    fn cache(
        &self,
        ls: &[wcet::Loop],
        (nc, g): (&NodeCosts, &mut Graph),
        t: &mut FuncTiming,
    ) -> Vec<BTreeMap<u32, u64>> {
        let n = nc.cost.len();
        let inner = innermost(ls, n);
        let p = self.loop_fills(ls, nc);
        let mut first_miss: Vec<BTreeMap<u32, u64>> = vec![BTreeMap::new(); ls.len()];
        for (u, &inner_u) in inner.iter().enumerate() {
            g.cost[u] += node_misses((&p, ls), (inner_u, &nc.cand[u]), &mut first_miss);
            t.fills.extend(nc.cand[u].iter().map(|x| x.0));
            t.flush |= nc.flush_node[u];
        }
        first_miss
    }

    // TRLC-LINKS: REQ-TC-110
    fn header_facts(&self, ls: &[wcet::Loop]) -> HeaderFacts {
        let (nth, wild) = annot_loops(self.an, self.f, ls);
        let mut totals = total_loops(self.an, self.f, ls);
        let rooted = rooted_loops(self.an, self.f, ls);
        totals.extend(rooted.iter().map(|&(h, _)| (h, 0)));
        HeaderFacts {
            nth,
            wild,
            totals,
            rooted,
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111, REQ-TC-112
    /// A loop without a derived bound: abstract unrolling (a pending loop if not tried yet;
    /// a hardware counter loop's back edge is always feasible abstractly), else `SYM#*`.
    fn fallback_bound(
        &self,
        l: &wcet::Loop,
        (b, h): (Result<u64, String>, String),
        (facts, pending): (&HeaderFacts, &mut Pending),
    ) -> (Result<u64, String>, String) {
        match self.an.unrolled.get(&(self.fk, l.header)) {
            Some(Some(n)) => (Ok(*n), format!("abstract unrolling: {n} iterations")),
            None if !h.starts_with("HW") => {
                pending.push((l.header, l.body.clone(), l.entries.clone()));
                (b, h)
            }
            _ => match facts.wild_of(self.header_pc(l)) {
                Some(n) => (Ok(n), format!("annotation `#*` ({n})")),
                None => (b, h),
            },
        }
    }

    // TRLC-LINKS: REQ-TC-112
    /// `SYM#* = N` states that every loop of the function runs at most N times: a cap on
    /// derived bounds too.
    fn capped(
        &self,
        l: &wcet::Loop,
        (b, h): (Result<u64, String>, String),
        facts: &HeaderFacts,
    ) -> (Result<u64, String>, String) {
        let (Ok(n), Some(w)) = (&b, facts.wild_of(self.header_pc(l))) else {
            return (b, h);
        };
        if w < *n {
            return (Ok(w), format!("{h}, capped by `#*` ({w})"));
        }
        (b, h)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111, REQ-TC-112
    /// The bound of a loop and how it was found.
    fn bound_of(
        &self,
        l: &wcet::Loop,
        (facts, pending): (&HeaderFacts, &mut Pending),
    ) -> (Result<u64, String>, String) {
        let bh = loop_bound(self.an, (self.f, l), &facts.nth);
        let bh = if bh.0.is_err() {
            self.fallback_bound(l, bh, (facts, pending))
        } else {
            bh
        };
        self.capped(l, bh, facts)
    }

    // TRLC-LINKS: REQ-TC-110
    #[allow(clippy::type_complexity)]
    fn worst(
        &self,
        (g, ls): (&Graph, &[wcet::Loop]),
        (facts, first_miss, streams): (
            &HeaderFacts,
            &[BTreeMap<u32, u64>],
            &crate::streams::Streams,
        ),
        (pending, how): (&mut Pending, &mut [String]),
    ) -> Result<(Option<u64>, Vec<wcet::LoopCost>, Vec<String>), String> {
        wcet::worst_flow(
            g,
            ls,
            wcet::LoopFacts {
                bound: |li: usize, l: &wcet::Loop| {
                    let (b, h) = self.bound_of(l, (facts, &mut *pending));
                    how[li] = h;
                    b
                },
                extra: |li: usize| {
                    first_miss[li].values().sum::<u64>()
                        + streams.extra.get(&ls[li].header).copied().unwrap_or(0)
                },
                total: |li: usize| {
                    let hp = self.header_pc(&ls[li]);
                    facts.totals.iter().find(|t| t.0 == hp).map(|t| t.1)
                },
            },
        )
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    fn report_loops(
        &self,
        (ls, lcost, how): (&[wcet::Loop], &[wcet::LoopCost], &[String]),
        rooted: &[(u32, u64)],
        t: &mut FuncTiming,
    ) {
        for (li, l) in ls.iter().enumerate() {
            let hp = self.header_pc(l);
            if let Some(&(_, tt)) = rooted.iter().find(|r| r.0 == hp) {
                let e = t.flows.entry(hp).or_insert((tt, 0));
                e.1 = e.1.max(lcost[li].iteration);
            }
            t.loops.push(LoopReport {
                header: hp,
                bound: (!how[li].contains("UNBOUNDED")).then_some(lcost[li].bound),
                how: how[li].clone(),
                total: lcost[li].total,
            });
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111, REQ-TC-112
    /// Any bound of a loop (derived, unrolled or `SYM#*`).
    fn any_bound(&self, l: &wcet::Loop, facts: &HeaderFacts) -> Result<u64, String> {
        loop_bound(self.an, (self.f, l), &facts.nth)
            .0
            .or_else(|e| {
                let u = self.an.unrolled.get(&(self.fk, l.header));
                u.copied().flatten().ok_or(e)
            })
            .or_else(|e| facts.wild_of(self.header_pc(l)).ok_or(e))
    }

    // TRLC-LINKS: REQ-TC-110
    /// Worst-case number of external accesses on a path.
    fn ext_accesses(
        &self,
        (g, ls): (&Graph, &[wcet::Loop]),
        extc: Vec<u64>,
        facts: &HeaderFacts,
    ) -> u64 {
        let ge = Graph {
            cost: extc,
            succs: g
                .succs
                .iter()
                .map(|s| s.keys().map(|&k| (k, 0)).collect())
                .collect(),
            entry: g.entry,
            exit: self.f.exit,
        };
        wcet::worst(&ge, ls, (|_, l| self.any_bound(l, facts), |_| 0))
            .ok()
            .and_then(|x| x.0)
            .unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-112
    /// The root pays the `total ... in ROOT` flow facts once.
    fn with_flows(&self, total: Option<u64>, t: &FuncTiming) -> Option<u64> {
        if self.f.entry != self.an.root {
            return total;
        }
        total.map(|tt| {
            t.flows
                .values()
                .fold(tt, |acc, &(n, it)| acc.saturating_add(n.saturating_mul(it)))
        })
    }

    // TRLC-LINKS: REQ-TC-110
    /// DDR2 refreshes during the bound (fixed point of a few rounds).
    fn with_refresh(&self, total: Option<u64>, ne: u64) -> Option<u64> {
        let tt = total?;
        if ne == 0 {
            return Some(tt);
        }
        let d = &self.an.cfg.ddr2;
        let mut r = tt;
        for _ in 0..4 {
            r = tt + ne.min(d.refreshes_in(r)) * d.refresh_cost();
        }
        Some(r)
    }
}

// TRLC-LINKS: REQ-TC-110
/// A hardware counter loop: the header is the top of the innermost loop and every latch its
/// end.
fn is_hw_counter_loop((f, l): (&Func, &wcet::Loop), (hw, hpc): (&HwLoop, u32)) -> bool {
    let latch_ok = l.latches.iter().all(|&u| {
        matches!(&f.nodes[u].key, Key::Insn(p, c) if *p == hw.end && c.loops.last() == Some(hw))
    });
    hw.top == hpc && latch_ok && hw.counter
}

// TRLC-LINKS: REQ-TC-110
/// The LCNTR a loop entry (its DO) sets, if known.
fn entry_lcntr(an: &Analyzer, en: &crate::explore::Node, hw: &HwLoop) -> Option<Val> {
    let (Some(p), Some(st)) = (en.pc(), &en.state) else {
        return None;
    };
    if p != hw.do_pc {
        return None;
    }
    let insn = decode_at(an, p).ok()?;
    Some(match insn.kind {
        Kind::Do { count, .. } if count.is_some() => do_count(count, (st, p)),
        _ => st.lcntr,
    })
}

// TRLC-LINKS: REQ-TC-110
/// The loop count over all entries (false: an entry is not its DO).
fn entry_count(an: &Analyzer, (f, l): (&Func, &wcet::Loop), hw: &HwLoop) -> (bool, Option<Val>) {
    let mut cnt: Option<Val> = None;
    let mut ok = true;
    for &e in &l.entries {
        match entry_lcntr(an, &f.nodes[e], hw) {
            Some(v) => cnt = Some(cnt.map_or(v, |c| c.join(v))),
            None => ok = false,
        }
    }
    (ok, cnt)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111, REQ-TC-112
/// The bound of a hardware counter loop: LCNTR at its entries, else its annotation.
fn hw_bound(
    an: &Analyzer,
    (f, l, hw): (&Func, &wcet::Loop, &HwLoop),
    (annot, name): (Option<u64>, &str),
) -> (Result<u64, String>, String) {
    let (ok, cnt) = entry_count(an, (f, l), hw);
    if let (true, Some(Val::Int(lo, hi))) = (ok, cnt) {
        if lo >= 1 {
            return (Ok(hi as u64), format!("LCNTR in {lo}..={hi}"));
        }
    }
    if let Some(b) = annot {
        return (
            Ok(b),
            format!("annotation ({b}); LCNTR {cnt:?} not bounded away from 0"),
        );
    }
    (
        Err(format!(
            "{name}: DO loop count {cnt:?} unknown or may be 0 (2^32 iterations): annotate `loop {name} = N`"
        )),
        "HW UNBOUNDED".into(),
    )
}

// TRLC-LINKS: REQ-TC-112
/// The `loop` annotation of a loop (at its header, a latch or an entry).
fn loop_annotation(
    an: &Analyzer,
    (f, l): (&Func, &wcet::Loop),
    (hpc, nth): (u32, &[(u32, u64)]),
) -> Option<u64> {
    let pcs: Vec<u32> = std::iter::once(hpc)
        .chain(l.latches.iter().filter_map(|&u| f.nodes[u].pc()))
        .chain(l.entries.iter().filter_map(|&u| f.nodes[u].pc()))
        .collect();
    an.ent
        .loops
        .iter()
        .chain(nth)
        .find(|(a, _)| pcs.contains(a))
        .map(|x| x.1)
}

// ENGMODEL-LINKS: STATE-WCET-BOUNDING, TR-WCET-LOOP-BOUNDED, EVT-SM-WCET-LOOP-BOUNDED
// TRLC-LINKS: REQ-TC-110, REQ-TC-111, REQ-TC-112
/// Bound of a loop: header executions per entry, and how it was found.
pub(crate) fn loop_bound(
    an: &Analyzer,
    (f, l): (&Func, &wcet::Loop),
    nth: &[(u32, u64)],
) -> (Result<u64, String>, String) {
    let Key::Insn(hpc, hctx) = &f.nodes[l.header].key else {
        return (
            Err("loop header is not an instruction".into()),
            "UNBOUNDED".into(),
        );
    };
    let annot = loop_annotation(an, (f, l), (*hpc, nth));
    let name = an.im.name(*hpc);
    let hw = hctx.loops.last();
    if let Some(hw) = hw.filter(|hw| is_hw_counter_loop((f, l), (hw, *hpc))) {
        return hw_bound(an, (f, l, hw), (annot, &name));
    }
    if let Some(b) = annot {
        return (Ok(b), format!("annotation ({b})"));
    }
    if let Some((b, how)) = crate::induction::bound(an, f, l) {
        return (Ok(b), how);
    }
    (
        Err(format!(
            "{name}: loop without a derivable bound: annotate `loop {name} = N`"
        )),
        "UNBOUNDED".into(),
    )
}

// TRLC-LINKS: REQ-TC-112
/// `total SYM#K = N in ROOT` facts of loops in this invocation, when ROOT is the analysed
/// root (otherwise they do not apply): header address -> N.
fn rooted_loops(an: &Analyzer, f: &Func, ls: &[wcet::Loop]) -> Vec<(u32, u64)> {
    let mut v = vec![];
    for &(fa, k, n, r) in &an.ent.totals_in {
        if r != an.root {
            continue;
        }
        let (s0, s1) = an.im.func_range(fa);
        let mut hs: Vec<u32> = ls
            .iter()
            .filter_map(|l| f.nodes[l.header].pc())
            .filter(|p| (s0..s1).contains(p))
            .collect();
        hs.sort();
        hs.dedup();
        if let Some(&h) = hs.get(k - 1) {
            v.push((h, n));
        }
    }
    v
}

// TRLC-LINKS: REQ-TC-112
/// `total SYM#K = N` flow facts as header addresses.
fn total_loops(an: &Analyzer, f: &Func, ls: &[wcet::Loop]) -> Vec<(u32, u64)> {
    let mut v = vec![];
    for &(fa, k, n) in &an.ent.totals {
        let (s0, s1) = an.im.func_range(fa);
        let mut hs: Vec<u32> = ls
            .iter()
            .filter_map(|l| f.nodes[l.header].pc())
            .filter(|p| (s0..s1).contains(p))
            .collect();
        hs.sort();
        hs.dedup();
        if let Some(&h) = hs.get(k - 1) {
            v.push((h, n));
        }
    }
    v
}

// TRLC-LINKS: REQ-TC-112
/// `loop SYM#K` (K-th loop header of a function in this graph) and `SYM#*` (every loop of
/// it, the last resort and a cap) annotations as header addresses.
#[allow(clippy::type_complexity)]
pub(crate) fn annot_loops(
    an: &Analyzer,
    f: &Func,
    ls: &[wcet::Loop],
) -> (Vec<(u32, u64)>, Vec<(u32, u64)>) {
    // `loop SYM#K` annotations: the K-th loop header of that function in this graph
    let mut nth: Vec<(u32, u64)> = vec![];
    // `SYM#*`: the last resort, after every derivation failed
    let mut wild: Vec<(u32, u64)> = vec![];
    for &(fa, k, b) in &an.ent.loops_nth {
        let (s0, s1) = an.im.func_range(fa);
        let mut hs: Vec<u32> = ls
            .iter()
            .filter_map(|l| f.nodes[l.header].pc())
            .filter(|p| (s0..s1).contains(p))
            .collect();
        hs.sort();
        hs.dedup();
        if k == 0 {
            wild.extend(hs.iter().map(|&h| (h, b)));
        } else if let Some(&h) = hs.get(k - 1) {
            nth.push((h, b));
        }
    }
    (nth, wild)
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! What every attempt shares: the graph, edge lists, heights, multifunction roles and the
//! preferred register groups of values.

use crate::desc::{Desc, Opc, RegionKind};
use crate::ir::{self, Graph, Kind, Unit};
use crate::model::{Model, Role};
use sharc_isa::compute::{MfAlu, MfMul, MULALU_OPS};

/// Shared, attempt-independent data of one description on one target.
pub struct Ctx<'a> {
    pub d: &'a Desc,
    /// The description the kernel must compute: `d` itself, or the one `d` was made from by
    /// the engine's own rewrites (spills, [`crate::spill`]); validation runs this one.
    pub orig: &'a Desc,
    pub g: Graph,
    pub m: Model,
    /// Incoming and outgoing edge indices per op.
    pub ins: Vec<Vec<usize>>,
    pub outs: Vec<Vec<usize>>,
    /// Latency-weighted longest path to the end of the iteration.
    pub height: Vec<i32>,
    /// Multifunction operand roles of ops that may share an instruction with the other unit.
    pub roles: Vec<Option<Vec<Role>>>,
    /// Register group mask each value would like (from its uses' roles; 0: none).
    pub pref: Vec<u16>,
    /// Pinned registers.
    pub pinned: u16,
    /// Memory ops whose region the description puts on the PM bus.
    pub pm_ops: Vec<usize>,
    /// Each op's position pulled forward to just after its latest computed operand (an
    /// order that keeps values short-lived).
    pub pulled: Vec<f64>,
    /// Ancestors of each op over same-iteration edges (bit sets).
    pub anc: Vec<Vec<u64>>,
    /// [`Ctx::heights_ii`] of each II asked, kept (the description does not change).
    heights_at: std::sync::Mutex<Vec<(i32, Option<Vec<i32>>)>>,
}

/// Its name only: the state is large and holds references to shared data.
impl<'a> std::fmt::Debug for Ctx<'a> {
    // TRLC-LINKS: REQ-TC-781
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Ctx").finish_non_exhaustive()
    }
}

// TRLC-LINKS: REQ-TC-781
/// The multifunction ALU field of an opcode, if the multiplier/ALU table has it with a float
/// multiply (sharc_isa MULALU_OPS).
fn mf_alu(opc: Opc) -> Option<MfAlu> {
    const FIELDS: [(Opc, MfAlu); 6] = [
        (Opc::FAdd, MfAlu::FAdd),
        (Opc::FSub, MfAlu::FSub),
        (Opc::FMin, MfAlu::FMin),
        (Opc::FMax, MfAlu::FMax),
        (Opc::FAbs, MfAlu::FAbs),
        (Opc::FloatBy, MfAlu::FloatBy),
    ];
    let alu = FIELDS.iter().find(|f| f.0 == opc)?.1;
    MULALU_OPS
        .iter()
        .any(|e| e.1 == MfMul::FMul && e.2 == alu)
        .then_some(alu)
}

// TRLC-LINKS: REQ-TC-781
/// The operand roles of an op in a multifunction instruction, if it can be in one.
pub fn mf_roles(k: &Kind) -> Option<Vec<Role>> {
    let Kind::Compute(opc) = k else {
        return None;
    };
    match opc {
        Opc::FMul => Some(vec![Role::MulX, Role::MulY]),
        Opc::FAddSub => Some(vec![Role::AluX, Role::AluY]),
        Opc::FAbs => mf_alu(*opc).map(|_| vec![Role::AluX]),
        _ => mf_alu(*opc).map(|_| vec![Role::AluX, Role::AluY]),
    }
}

// TRLC-LINKS: REQ-TC-781
/// Whether the operands of an op may be exchanged.
pub fn commutes(k: &Kind) -> bool {
    matches!(
        k,
        Kind::Compute(
            Opc::FMul | Opc::FAdd | Opc::FMin | Opc::FMax | Opc::IMul | Opc::IMin | Opc::IMax
        )
    )
}

// TRLC-LINKS: REQ-TC-781
/// Memory ops of regions the description puts on the PM bus.
fn pm_ops(d: &Desc, g: &Graph) -> Vec<usize> {
    (0..g.ops.len())
        .filter(|&o| match g.ops[o].kind {
            Kind::Load { obj, .. } | Kind::Store { obj, .. } => {
                d.regions[d.objs[obj].region].bus == crate::desc::Bus::Pm
            }
            _ => false,
        })
        .collect()
}

impl<'a> Ctx<'a> {
    // TRLC-LINKS: REQ-TC-781
    pub fn new(d: &'a Desc, m: Model) -> Ctx<'a> {
        let g = ir::lower(d, &m);
        Ctx::with_graph(d, m, g)
    }

    // TRLC-LINKS: REQ-TC-843
    /// The context of description `d`, which the engine rewrote from `orig` (the kernel is
    /// validated against `orig`).
    pub fn rewritten(d: &'a Desc, orig: &'a Desc, m: Model) -> Ctx<'a> {
        let mut c = Ctx::new(d, m);
        c.orig = orig;
        c
    }

    // TRLC-LINKS: REQ-TC-781
    /// The context of description `d` with scheduling graph `g` (as lowered, or changed by
    /// a test).
    pub fn with_graph(d: &'a Desc, m: Model, g: Graph) -> Ctx<'a> {
        let n = g.ops.len();
        let mut ins = vec![Vec::new(); n];
        let mut outs = vec![Vec::new(); n];
        for (k, e) in g.edges.iter().enumerate() {
            ins[e.to].push(k);
            outs[e.from].push(k);
        }
        let roles = g.ops.iter().map(|o| mf_roles(&o.kind)).collect();
        let pinned = d.pins.iter().fold(0u16, |a, p| a | 1 << p.reg);
        let pm_ops = pm_ops(d, &g);
        let mut c = Ctx {
            d,
            orig: d,
            g,
            m,
            ins,
            outs,
            height: vec![0; n],
            roles,
            pref: Vec::new(),
            pinned,
            pm_ops,
            pulled: Vec::new(),
            anc: Vec::new(),
            heights_at: Default::default(),
        };
        c.anc = c.ancestors();
        c.pulled = c.pull_order();
        c.heights();
        c.pref = c.classes();
        c
    }

    // TRLC-LINKS: REQ-TC-781
    /// Heights over the iteration's own (distance 0) edges, which go forward in program order.
    fn heights(&mut self) {
        for k in (0..self.g.ops.len()).rev() {
            let h = self.outs[k]
                .iter()
                .map(|e| &self.g.edges[*e])
                .filter(|e| e.dist == 0)
                .map(|e| self.height[e.to] + e.lat)
                .max()
                .unwrap_or(0);
            self.height[k] = h;
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// [`Ctx::pulled`]: an op that depends on computed values goes just after the latest
    /// of them; an op that does not (it needs only loads, directly or through such ops)
    /// goes just before its first consumer, or keeps its place when it has none.
    fn pull_order(&self) -> Vec<f64> {
        let n = self.g.ops.len();
        let mut r: Vec<f64> = (0..n).map(|o| o as f64).collect();
        let free = self.pull_anchored(&mut r);
        for o in (0..n).rev().filter(|&o| free[o] && !self.is_load(o)) {
            let first = self.outs[o]
                .iter()
                .map(|&e| self.g.edges[e])
                .filter(|e| e.dist == 0 && e.to > o)
                .map(|e| r[e.to])
                .min_by(f64::total_cmp);
            if let Some(c) = first {
                r[o] = c - PULL_EPS * (1.0 + (n - o) as f64 / n as f64);
            }
        }
        r
    }

    // TRLC-LINKS: REQ-TC-781
    /// The first pass of [`Ctx::pull_order`]: each op with computed predecessors moves just
    /// after the latest of them in `r`; returns which ops are free (have none).
    fn pull_anchored(&self, r: &mut [f64]) -> Vec<bool> {
        let n = self.g.ops.len();
        let mut free = vec![false; n];
        for o in 0..n {
            let anchored: Vec<usize> = self
                .same_iter_preds(o)
                .filter(|&p| !self.is_load(p) && !free[p])
                .collect();
            free[o] = anchored.is_empty();
            if let Some(p) = anchored.iter().map(|&p| r[p]).max_by(f64::total_cmp) {
                r[o] = p + PULL_EPS * (1.0 + o as f64 / n as f64);
            }
        }
        free
    }

    // TRLC-LINKS: REQ-TC-781
    /// The predecessors of `o` over same-iteration edges (earlier in description order).
    fn same_iter_preds(&self, o: usize) -> impl Iterator<Item = usize> + '_ {
        self.ins[o]
            .iter()
            .map(|&e| self.g.edges[e])
            .filter(move |e| e.dist == 0 && e.from < o)
            .map(|e| e.from)
    }

    // TRLC-LINKS: REQ-TC-781
    fn is_load(&self, o: usize) -> bool {
        matches!(self.g.ops[o].kind, Kind::Load { via: false, .. })
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether the kernel has a guard call (a barrier: the next pass's loads may not move
    /// before it).
    pub fn has_guard(&self) -> bool {
        self.g.ops.iter().any(|o| o.kind == Kind::Guard)
    }

    // TRLC-LINKS: REQ-TC-781
    /// [`Ctx::anc`]: same-iteration edges run forward in description order.
    fn ancestors(&self) -> Vec<Vec<u64>> {
        let n = self.g.ops.len();
        let words = n.div_ceil(64);
        let mut a = vec![vec![0u64; words]; n];
        for o in 0..n {
            for p in self.same_iter_preds(o) {
                let from = a[p].clone();
                a[o].iter_mut().zip(from).for_each(|(x, y)| *x |= y);
                a[o][p / 64] |= 1 << (p % 64);
            }
        }
        a
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether `u` is an ancestor of `o` in the same iteration.
    pub fn precedes(&self, u: usize, o: usize) -> bool {
        self.anc[o][u / 64] >> (u % 64) & 1 != 0
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-1302
    /// Heights at initiation interval `ii`: every edge, loop-carried ones less `ii` per
    /// iteration of distance. `None` when a recurrence does not fit in `ii`. Computed once per
    /// II and kept.
    pub fn heights_ii(&self, ii: i32) -> Option<Vec<i32>> {
        let kept =
            |at: &[(i32, Option<Vec<i32>>)]| at.iter().find(|k| k.0 == ii).map(|k| k.1.clone());
        if let Some(h) = kept(&self.heights_at.lock().unwrap_or_else(|e| e.into_inner())) {
            return h;
        }
        let n = self.g.ops.len();
        let mut h = self.height.clone();
        let h = (0..=n).any(|_| !self.relax(&mut h, ii)).then_some(h);
        let mut at = self.heights_at.lock().unwrap_or_else(|e| e.into_inner());
        if kept(&at).is_none() {
            at.push((ii, h.clone()));
        }
        h
    }

    // TRLC-LINKS: REQ-TC-781
    /// One pass of [`Ctx::heights_ii`] over every edge; whether a height rose.
    fn relax(&self, h: &mut [i32], ii: i32) -> bool {
        let mut changed = false;
        for e in &self.g.edges {
            let want = h[e.to] + e.lat - ii * e.dist as i32;
            changed |= want > h[e.from];
            h[e.from] = h[e.from].max(want);
        }
        changed
    }

    // TRLC-LINKS: REQ-TC-781
    /// The recurrence lower bound of the initiation interval.
    pub fn rec_mii(&self) -> i32 {
        let hi = self.height.iter().copied().max().unwrap_or(0) + 2;
        (1..=hi)
            .find(|&ii| self.heights_ii(ii).is_some())
            .unwrap_or(hi)
    }

    // TRLC-LINKS: REQ-TC-781
    /// One multifunction group per value (its preferred registers): roles of fixed operand
    /// positions vote first, then each commutative op takes the orientation its operands'
    /// votes favour (two sweeps); a pinned value votes for its register's group.
    fn classes(&self) -> Vec<u16> {
        let mut votes = self.pin_votes();
        let ops: Vec<(usize, Vec<Role>)> = (0..self.g.ops.len())
            .filter_map(|o| self.roles[o].clone().map(|r| (o, r)))
            .collect();
        self.fixed_votes(&mut votes, &ops);
        let comm: Vec<(&[usize], (usize, usize))> = ops
            .iter()
            .filter(|(o, r)| commutes(&self.g.ops[*o].kind) && r.len() == 2)
            .map(|(o, r)| (&self.g.ops[*o].srcs[..], (r[0] as usize, r[1] as usize)))
            .collect();
        let mut orient = vec![None; comm.len()];
        for _ in 0..2 {
            for (k, (s, roles)) in comm.iter().enumerate() {
                orient[k] = Some(orient_vote(&mut votes, (s, *roles), orient[k]));
            }
        }
        votes.iter().map(|v| self.vote_group(v)).collect()
    }

    // TRLC-LINKS: REQ-TC-781
    /// [`Ctx::classes`]' votes of the operands of non-commutative ops `ops` for their roles.
    fn fixed_votes(&self, votes: &mut [[i32; 4]], ops: &[(usize, Vec<Role>)]) {
        let fixed = ops.iter().filter(|(o, _)| !commutes(&self.g.ops[*o].kind));
        for (o, roles) in fixed {
            for (v, r) in self.g.ops[*o].srcs.iter().zip(roles) {
                votes[*v][*r as usize] += 2;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// [`Ctx::classes`]' first votes: a pinned value for its register's group.
    fn pin_votes(&self) -> Vec<[i32; 4]> {
        let mut votes = vec![[0i32; 4]; self.d.vals.len()];
        for p in &self.d.pins {
            let role = crate::model::ROLES
                .iter()
                .position(|&x| self.m.group(x) >> p.reg & 1 != 0);
            if let Some(r) = role {
                votes[p.val][r] += 1000;
            }
        }
        votes
    }

    // TRLC-LINKS: REQ-TC-781
    /// The group a value's votes elect (the first role on a tie; none without a vote).
    fn vote_group(&self, v: &[i32; 4]) -> u16 {
        let best = (0..4).max_by_key(|&r| (v[r], 4 - r)).unwrap_or(0);
        if v[best] > 0 {
            self.m.group(crate::model::ROLES[best])
        } else {
            0
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// The unit of op `o`.
    pub fn unit(&self, o: usize) -> Unit {
        ir::unit(&self.g.ops[o].kind)
    }

    // TRLC-LINKS: REQ-TC-902
    /// Whether lane store `o` goes as one conditional store (`IF TF DM(imm, Ii) = R` for
    /// lane x, `IF NOT TF` for lane y: BTF is set in PEx only, so one PE stores; no compute
    /// beside it, whose condition it would share; a type-4 offset, no post-modify, whose
    /// conditional update stalls the next use of the register): with the setting
    /// ([`crate::model::Model::tf`]), on a place that does not move (a still index register
    /// reaches it), in a kernel that calls no routine but its own (a routine of the
    /// description sets BTF again at its return; another callee may change it).
    pub fn tf_lane(&self, o: usize) -> bool {
        let Kind::Store {
            lane: Some(_), obj, ..
        } = self.g.ops[o].kind
        else {
            return false;
        };
        let still = match self.d.regions[self.d.objs[obj].region].kind {
            RegionKind::Ring { .. } => false,
            RegionKind::Stream { step, circ } => step == 0 && !circ,
            _ => true,
        };
        self.m.tf && still && !self.d.calls_out()
    }
}

/// The step [`Ctx::pull_order`] moves an op by beside its anchor.
const PULL_EPS: f64 = 1e-3;

// TRLC-LINKS: REQ-TC-781
/// One commutative op's vote in [`Ctx::classes`]: withdraw its previous orientation `prev`,
/// take the one (role pair `(x, y)` to sources `s`, or swapped) its operands favour, vote
/// for it and return whether it is swapped.
fn orient_vote(
    votes: &mut [[i32; 4]],
    (s, (x, y)): (&[usize], (usize, usize)),
    prev: Option<bool>,
) -> bool {
    let pick = |sw: bool| if sw { (y, x) } else { (x, y) };
    if let Some(sw) = prev {
        let (a, b) = pick(sw);
        votes[s[0]][a] -= 2;
        votes[s[1]][b] -= 2;
    }
    let sw = votes[s[0]][y] + votes[s[1]][x] > votes[s[0]][x] + votes[s[1]][y];
    let (a, b) = pick(sw);
    votes[s[0]][a] += 2;
    votes[s[1]][b] += 2;
    sw
}

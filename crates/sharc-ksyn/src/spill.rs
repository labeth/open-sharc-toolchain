// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Spills (REQ-TC-843, docs/design/ksyn.md 5.2): a rewrite of the description that stores a
//! computed value to an engine-private scratch word right after it is made and loads it
//! again for its later uses, so its register is free in between.
//!
//! The rewrite is a description, so every later stage (scheduling, layout, addressing,
//! emission, timing) treats the store and the reload as ordinary accesses of a
//! [`RegionKind::Scratch`] region: the reload is a load, placed on demand before its use
//! and loaded again when its uses are far apart, and the memory dependences of the word
//! (store before the reload, the reload before the next iteration's store) come from
//! program order. The kernel is validated against the description before the rewrite
//! ([`crate::prep::Ctx::rewritten`]), the scratch words aside. Scratch words are not ordered
//! against a guard (no routine reads them), so a spill may be stored before an exit guard.

use crate::desc::{Bus, Desc, Obj, Region, RegionKind, Stmt};

/// One spill: value `val`, whose uses at the statements `direct` keep reading it; its other
/// uses (after its statement, guards aside) read the reload.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Spill {
    pub val: usize,
    pub direct: Vec<usize>,
    /// Made again after the exit guard instead ([`crate::remat`], REQ-TC-856; `direct`
    /// unused).
    pub remat: bool,
    /// A loaded value loaded again from its own object, nothing stored (REQ-TC-892): the
    /// uses read before a write of the object may read the second load.
    pub again: bool,
    /// A second load offered to the exact times that they did not take (REQ-TC-909): its
    /// value keeps its index, nothing is loaded and no use is renamed.
    pub skip: bool,
}

/// The name of the engine's scratch region (another name when the description has it).
const REGION: &str = "KSPILL";

// TRLC-LINKS: REQ-TC-843
/// The statement that makes value `v` (a compute, a broadcast or a gather), if a spill may
/// store it: pinned values and plain loads are not spilled (a load is loaded again).
pub fn def_stmt(d: &Desc, v: usize) -> Option<usize> {
    d.stmts.iter().position(|s| match s {
        Stmt::Op { dsts, .. } => dsts.contains(&v),
        Stmt::Gather { dst, .. } => *dst == v,
        Stmt::Load { dst, obj, .. } => *dst == v && !d.scratch(*obj),
        _ => false,
    })
}

// TRLC-LINKS: REQ-TC-843
/// The plan that spills every value a spill may store, each for all its later uses (the
/// most memory traffic; tests and producers' checks).
pub fn every(d: &Desc) -> Vec<Spill> {
    (0..d.vals.len())
        .filter(|&v| def_stmt(d, v).is_some())
        .map(|val| Spill {
            val,
            direct: Vec::new(),
            remat: false,
            again: false,
            skip: false,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-843
/// Whether statement `s` reads `v` where a reload may stand in: operands of computes, the
/// value of an unpatched store (not another spill's), a gather's index, a scatter's index
/// and value (a guard's flags and
/// kept values stay).
pub(crate) fn renamable(d: &Desc, s: &Stmt, v: usize) -> bool {
    let scratch = matches!(s, Stmt::Store { obj, .. } if d.scratch(*obj));
    match s {
        Stmt::Op { srcs, .. } => srcs.contains(&v),
        Stmt::Store {
            src,
            junk_y: false,
            keep_x: false,
            ..
        } => *src == v && !scratch,
        Stmt::Gather { idx, .. } => *idx == v,
        Stmt::Scatter { idx, src, .. } => *idx == v || *src == v,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-843, REQ-TC-856
/// Whether statement `s` reads `v` in any way.
pub(crate) fn reads(s: &Stmt, v: usize) -> bool {
    crate::check::stmt_uses(s).contains(&v)
}

// TRLC-LINKS: REQ-TC-843
/// Statement `s` with `v` read as `r`.
pub(crate) fn rename(s: &Stmt, v: usize, r: usize) -> Stmt {
    let sw = |x: usize| if x == v { r } else { x };
    let mut s = s.clone();
    match &mut s {
        Stmt::Op { srcs, .. } => srcs.iter_mut().for_each(|x| *x = sw(*x)),
        Stmt::Store { src, .. } => *src = sw(*src),
        Stmt::Gather { idx, .. } => *idx = sw(*idx),
        Stmt::Scatter { idx, src, .. } => (*idx, *src) = (sw(*idx), sw(*src)),
        _ => {}
    }
    s
}

/// A spill placed in the statement list: the value, its scratch object and reload value,
/// the statement after which it is stored, the first reading statement and those that read
/// the reload.
struct Placed {
    val: usize,
    obj: usize,
    reload: usize,
    def: usize,
    first: usize,
    reads: Vec<usize>,
}

// TRLC-LINKS: REQ-TC-843
/// The scratch region of `d` (added when it has none).
fn scratch_region(d: &mut Desc) -> usize {
    if let Some(r) = d.regions.iter().position(|r| r.kind == RegionKind::Scratch) {
        return r;
    }
    let mut name = REGION.to_string();
    let mut n = 0;
    while d.region(&name).is_some() {
        n += 1;
        name = format!("{REGION}{n}");
    }
    d.regions.push(Region {
        name,
        kind: RegionKind::Scratch,
        bus: Bus::Any,
    });
    d.regions.len() - 1
}

// TRLC-LINKS: REQ-TC-843, REQ-TC-919
/// Description `d` with the spills of `plan` (spills of values without a renamable later
/// use are left out). Values, objects and regions of `d` keep their indices; the new ones
/// follow them. A round of second loads ([`Spill::again`]) is [`crate::reload::apply`];
/// swing exit-guard sink (`remat && skip`) and partial-cut remat (`remat && again`) rounds
/// dispatch to [`crate::ims::swing::exit_fix`].
pub fn apply(d: &Desc, plan: &[Spill]) -> Desc {
    if plan.iter().any(crate::ims::swing::exit_fix::is_sink_spill) {
        return crate::ims::swing::exit_fix::apply_sink(d);
    }
    if plan
        .iter()
        .any(crate::ims::swing::exit_fix::is_partial_spill)
    {
        return crate::ims::swing::exit_fix::apply_partial(d, plan);
    }
    if plan.iter().any(|s| s.again) {
        return crate::reload::apply(d, plan);
    }
    let remat: Vec<usize> = plan.iter().filter(|s| s.remat).map(|s| s.val).collect();
    let mut out = d.clone();
    let placed: Vec<Placed> = plan
        .iter()
        .filter(|s| !s.remat)
        .filter_map(|s| place_spill_one(d, &mut out, s))
        .collect();
    out.stmts = stmts(d, &placed);
    if remat.is_empty() {
        return out;
    }
    crate::remat::apply(&out, &remat)
}

// TRLC-LINKS: REQ-TC-843
/// Allocate scratch object and reload value for one non-remat spill `s`, if it has a renamable use.
fn place_spill_one(d: &Desc, out: &mut Desc, s: &Spill) -> Option<Placed> {
    let def = def_stmt(d, s.val)?;
    let reads: Vec<usize> = (def + 1..d.stmts.len())
        .filter(|j| !s.direct.contains(j) && renamable(d, &d.stmts[*j], s.val))
        .collect();
    let &first = reads.first()?;
    let region = scratch_region(out);
    let k = out.objs.iter().filter(|o| o.region == region).count();
    out.objs.push(Obj {
        region,
        name: format!("s{k}"),
        at: None,
        x: None,
        y: None,
        int: false,
    });
    out.vals.push(format!("{}~r{k}", d.vals[s.val]));
    Some(Placed {
        val: s.val,
        obj: out.objs.len() - 1,
        reload: out.vals.len() - 1,
        def,
        first,
        reads,
    })
}

// TRLC-LINKS: REQ-TC-843
/// The statements of `d` with the stores and reloads of `placed`: a reload just before its
/// first reader, a store just after the value's statement.
fn stmts(d: &Desc, placed: &[Placed]) -> Vec<Stmt> {
    let mut out = Vec::new();
    for (j, s) in d.stmts.iter().enumerate() {
        for p in placed.iter().filter(|p| p.first == j) {
            out.push(Stmt::Load {
                dst: p.reload,
                obj: p.obj,
                bcast: false,
            });
        }
        let s = placed
            .iter()
            .filter(|p| p.reads.contains(&j))
            .fold(s.clone(), |s, p| rename(&s, p.val, p.reload));
        out.push(s);
        for p in placed.iter().filter(|p| p.def == j) {
            out.push(Stmt::Store {
                src: p.val,
                obj: p.obj,
                swap: false,
                junk_y: false,
                keep_x: false,
                lane: None,
            });
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-843
/// Description `d` with the spill rounds applied in order (each round's statement indices
/// are those of the description the rounds before it made).
pub fn apply_rounds(d: &Desc, rounds: &[Vec<Spill>]) -> Desc {
    rounds.iter().fold(d.clone(), |d, r| apply(&d, r))
}

// TRLC-LINKS: REQ-TC-843, REQ-TC-909, REQ-TC-919
/// The rounds as text: rounds separated by `/`, spills by `,`, a spill `VAL` or
/// `VAL:S.S..` (the statements that keep reading the value); a second load `lVAL..`, one
/// offered and not taken `oVAL..`; full remat `mVAL`; swing exit sink `sVAL`; swing
/// partial-cut remat / post-guard load split `pVAL[:STOP..]`.
pub fn text(rounds: &[Vec<Spill>]) -> String {
    let round = |r: &Vec<Spill>| r.iter().map(format_spill).collect::<Vec<_>>().join(",");
    rounds.iter().map(round).collect::<Vec<_>>().join("/")
}

// TRLC-LINKS: REQ-TC-843, REQ-TC-909, REQ-TC-919
/// Encode one [`Spill`] entry as cache text.
fn format_spill(s: &Spill) -> String {
    let prefix = spill_prefix(s);
    let base = format!("{prefix}{}", s.val);
    if s.direct.is_empty() || matches!(prefix, "s" | "m") {
        return base;
    }
    let d: Vec<String> = s.direct.iter().map(usize::to_string).collect();
    format!("{base}:{}", d.join("."))
}

// TRLC-LINKS: REQ-TC-843, REQ-TC-909, REQ-TC-919
/// Prefix tag of one [`Spill`] entry (`s`, `p`, `m`, `o`, `l`, or empty).
fn spill_prefix(s: &Spill) -> &'static str {
    match (s.remat, s.again, s.skip) {
        (true, false, true) => "s",
        (true, true, false) => "p",
        (true, _, _) => "m",
        (false, true, true) => "o",
        (false, true, false) => "l",
        (false, false, _) => "",
    }
}

// TRLC-LINKS: REQ-TC-843, REQ-TC-909, REQ-TC-919
/// The rounds of [`text`].
pub fn parse(t: &str) -> Option<Vec<Vec<Spill>>> {
    let spill = |s: &str| -> Option<Spill> {
        if let Some(v) = s.strip_prefix('m') {
            return Some(Spill {
                val: v.parse().ok()?,
                direct: Vec::new(),
                remat: true,
                again: false,
                skip: false,
            });
        }
        if let Some(v) = s.strip_prefix('s') {
            return Some(Spill {
                val: v.parse().ok()?,
                direct: Vec::new(),
                remat: true,
                again: false,
                skip: true,
            });
        }
        let (remat, again, skip, s) = if let Some(r) = s.strip_prefix('p') {
            (true, true, false, r)
        } else if let Some(r) = s.strip_prefix('o') {
            (false, true, true, r)
        } else if let Some(r) = s.strip_prefix('l') {
            (false, true, false, r)
        } else {
            (false, false, false, s)
        };
        let (v, d) = s.split_once(':').unwrap_or((s, ""));
        let direct = d
            .split('.')
            .filter(|x| !x.is_empty())
            .map(|x| x.parse().ok())
            .collect::<Option<Vec<usize>>>()?;
        Some(Spill {
            val: v.parse().ok()?,
            direct,
            remat,
            again,
            skip,
        })
    };
    t.split('/')
        .filter(|r| !r.is_empty())
        .map(|r| r.split(',').map(spill).collect())
        .collect()
}

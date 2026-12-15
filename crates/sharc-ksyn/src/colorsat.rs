// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! An exact register colouring (docs/design/ksyn.md 5.5, REQ-TC-897): when the greedy orders
//! of [`crate::color`] leave a unit without a register, the units' circular lives are
//! coloured as SAT (each unit one register of its mask, units whose rows meet never share
//! one), solved by sir-smt's in-process solver. Greedy colouring of circular arcs can miss
//! where a colouring exists; this does not, within its effort budget (SAT conflicts, so
//! the answer never depends on the machine's speed or load).

use sir_smt::sat::{Effort, Sat, Solver};

/// The effort of one colouring in SAT conflicts.
pub const EFFORT: u64 = 1_000_000;
/// Bounded effort for incremental UNSAT-core diagnosis under `KSYN_SWING` (REQ-TC-918).
pub const CORE_EFFORT: u64 = 4_000;

/// The lives of the units, indexed by unit.
#[derive(Clone, Copy, Debug)]
pub struct Lives<'a> {
    /// The rows of each unit's life, a bit per row modulo II.
    pub cells: &'a [Vec<u64>],
    /// The registers each unit may take, a bit per register.
    pub mask: &'a [u16],
}

/// Exact UNSAT core of a list-colouring failure (REQ-TC-918).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Core {
    /// Units whose live-interval conflicts formed the refutation.
    pub units: Vec<usize>,
    /// Subset of `units` whose role-group/mask narrowing participated in the refutation;
    /// empty when `pure_wrap` is `true` (even unrestricted registers cannot colour `units`).
    pub narrowed: Vec<usize>,
    /// Whether removing all mask narrowing still leaves `units` uncolourable (circular-arc wrap).
    pub pure_wrap: bool,
}

/// Result of exact colouring diagnosis with UNSAT-core extraction (REQ-TC-918).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Diag {
    Sat(Vec<(usize, u8)>),
    Unsat(Core),
    Unknown,
}

// TRLC-LINKS: REQ-TC-897, REQ-TC-898
/// A register for each of `units` within its `lives.mask`, no two units whose
/// `lives.cells` meet sharing one; `Ok(None)` when there is none or the effort is spent;
/// `Err` (the note) when the solve hit the wall-clock safety cap `cap_ms`, whose answer
/// the caller must not use.
pub fn assign(
    units: &[usize],
    lives: Lives<'_>,
    cap_ms: u64,
) -> Result<Option<Vec<(usize, u8)>>, String> {
    let Lives { cells, mask } = lives;
    let var = |k: usize, r: u8| (k * 16 + r as usize + 1) as i32;
    let regs = |u: usize| (0..16u8).filter(move |r| mask[u] >> r & 1 != 0);
    let mut s = Solver::new();
    for (k, &u) in units.iter().enumerate() {
        let one: Vec<i32> = regs(u).map(|r| var(k, r)).collect();
        s.add_clause(&one);
    }
    for (a, b) in meeting(units, cells) {
        let both = mask[units[a]] & mask[units[b]];
        for r in (0..16u8).filter(|r| both >> r & 1 != 0) {
            s.add_clause(&[-var(a, r), -var(b, r)]);
        }
    }
    let effort = Effort {
        conflicts: EFFORT,
        cap_ms,
    };
    let m = match s.solve(&[], effort) {
        Sat::Model(m) => m,
        Sat::Capped => {
            return Err(format!(
                "colouring: a SAT solve hit the wall-clock safety cap ({cap_ms} ms)"
            ))
        }
        Sat::Unsat | Sat::Unknown => return Ok(None),
    };
    let chosen = |k: usize| regs(units[k]).find(|&r| m.get(var(k, r) as usize) == Some(&true));
    Ok((0..units.len())
        .map(|k| Some((units[k], chosen(k)?)))
        .collect())
}

// TRLC-LINKS: REQ-TC-897
/// The pairs (indices into `units`) whose rows meet.
fn meeting(units: &[usize], cells: &[Vec<u64>]) -> Vec<(usize, usize)> {
    let meet = |a: usize, b: usize| {
        cells[units[a]]
            .iter()
            .zip(&cells[units[b]])
            .any(|(x, y)| x & y != 0)
    };
    let n = units.len();
    let pairs = (0..n).flat_map(|a| (a + 1..n).map(move |b| (a, b)));
    pairs.filter(|&(a, b)| meet(a, b)).collect()
}

// TRLC-LINKS: REQ-TC-918
/// Exact incremental colouring diagnosis with assumption-based UNSAT-core extraction:
/// returns `Diag::Sat` with an assignment, `Diag::Unsat(core)` separating pure circular-arc
/// wrap (`pure_wrap = true`) from role-group/Hall blockage (`narrowed`), or `Diag::Unknown`.
pub fn diagnose(
    units: &[usize],
    lives: Lives<'_>,
    (full, effort, cap_ms): (u16, u64, u64),
) -> Result<Diag, String> {
    let (mut s, acts, narrows) = build_diag_solver(units, lives, full);
    let mut both = acts.clone();
    both.extend(narrows.iter().map(|&(_, lit)| lit));
    let lim = Effort {
        conflicts: effort,
        cap_ms,
    };
    match s.solve(&both, lim) {
        Sat::Model(m) => Ok(extract_model(units, lives.mask, (full, &m))),
        Sat::Capped => Err(cap_err(cap_ms)),
        Sat::Unknown => Ok(Diag::Unknown),
        Sat::Unsat => extract_core(&mut s, (units, &acts, &narrows), lim),
    }
}

// TRLC-LINKS: REQ-TC-918
/// Build an incremental colouring solver with `act(k)` unit assumptions and `narrow(k)` mask
/// assumptions over the full unpinned register set `full`.
fn build_diag_solver(
    units: &[usize],
    lives: Lives<'_>,
    full: u16,
) -> (Solver, Vec<i32>, Vec<(usize, i32)>) {
    let n = units.len();
    let mut s = Solver::new();
    let mut acts = Vec::with_capacity(n);
    let mut narrows = Vec::new();
    for (k, &u) in units.iter().enumerate() {
        let act = (n * 16 + k + 1) as i32;
        let nar = (n * 17 + k + 1) as i32;
        acts.push(act);
        add_unit_clauses(&mut s, (k, act, nar), (full, lives.mask[u]));
        if full & !lives.mask[u] != 0 {
            narrows.push((k, nar));
        }
    }
    add_edge_clauses(&mut s, &meeting(units, lives.cells), full);
    (s, acts, narrows)
}

// TRLC-LINKS: REQ-TC-918
/// Add activation and mask-narrowing clauses for unit slot `k`.
fn add_unit_clauses(s: &mut Solver, (k, act, nar): (usize, i32, i32), (full, mask): (u16, u16)) {
    let mut one = Vec::with_capacity(17);
    one.push(-act);
    for r in reg_bits(full) {
        one.push(color_var(k, r));
    }
    s.add_clause(&one);
    for r in reg_bits(full & !mask) {
        s.add_clause(&[-nar, -color_var(k, r)]);
    }
}

// TRLC-LINKS: REQ-TC-918
/// Add mutual-exclusion clauses across `full` registers for every interfering unit pair.
fn add_edge_clauses(s: &mut Solver, pairs: &[(usize, usize)], full: u16) {
    for &(a, b) in pairs {
        for r in reg_bits(full) {
            s.add_clause(&[-color_var(a, r), -color_var(b, r)]);
        }
    }
}

// TRLC-LINKS: REQ-TC-918
/// Extract a register assignment from SAT model `m`, returning `Unknown` if incomplete.
fn extract_model(units: &[usize], mask: &[u16], (full, m): (u16, &[bool])) -> Diag {
    let chosen = |k: usize| {
        reg_bits(mask[units[k]] & full).find(|&r| m.get(color_var(k, r) as usize) == Some(&true))
    };
    match (0..units.len())
        .map(|k| Some((units[k], chosen(k)?)))
        .collect()
    {
        Some(regs) => Diag::Sat(regs),
        None => Diag::Unknown,
    }
}

// TRLC-LINKS: REQ-TC-918
/// Extract failing unit and narrowing assumptions, then run an incremental un-narrowed solve
/// on `acts` alone to distinguish pure circular-arc wrap from role-group/Hall blockage.
fn extract_core(
    s: &mut Solver,
    (units, acts, narrows): (&[usize], &[i32], &[(usize, i32)]),
    lim: Effort,
) -> Result<Diag, String> {
    let core_units = failed_units(s, units, acts);
    let core_narrowed: Vec<usize> = narrows
        .iter()
        .filter(|&&(_, lit)| s.failed(lit))
        .map(|&(k, _)| units[k])
        .collect();
    if core_narrowed.is_empty() {
        return Ok(Diag::Unsat(Core {
            units: core_units,
            narrowed: Vec::new(),
            pure_wrap: true,
        }));
    }
    match s.solve(acts, lim) {
        Sat::Unsat => Ok(Diag::Unsat(Core {
            units: failed_units(s, units, acts),
            narrowed: Vec::new(),
            pure_wrap: true,
        })),
        Sat::Capped => Err(cap_err(lim.cap_ms)),
        Sat::Model(_) | Sat::Unknown => Ok(Diag::Unsat(Core {
            units: core_units,
            narrowed: core_narrowed,
            pure_wrap: false,
        })),
    }
}

// TRLC-LINKS: REQ-TC-918
/// Units whose activation assumption `acts[k]` participated in the last UNSAT refutation.
fn failed_units(s: &Solver, units: &[usize], acts: &[i32]) -> Vec<usize> {
    units
        .iter()
        .zip(acts)
        .filter(|&(_, &lit)| s.failed(lit))
        .map(|(&u, _)| u)
        .collect()
}

// TRLC-LINKS: REQ-TC-918
/// DIMACS variable index for unit slot `k` taking register `r`.
fn color_var(k: usize, r: u8) -> i32 {
    (k * 16 + r as usize + 1) as i32
}

// TRLC-LINKS: REQ-TC-918
/// Iterator over register indices `0..16` set in bitmask `bits`.
fn reg_bits(bits: u16) -> impl Iterator<Item = u8> {
    (0..16u8).filter(move |&r| (bits >> r) & 1 != 0)
}

// TRLC-LINKS: REQ-TC-918
/// Consistent safety-cap error message matching [`assign`].
fn cap_err(cap_ms: u64) -> String {
    format!("colouring: a SAT solve hit the wall-clock safety cap ({cap_ms} ms)")
}

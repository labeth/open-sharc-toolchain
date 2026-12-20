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
    let solved = crate::phase::time(crate::phase::Phase::Sat, || s.solve(&[], effort));
    crate::phase::conflicts(s.spent());
    let m = match solved {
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

// TRLC-LINKS: REQ-TC-918, REQ-TC-1381
/// Exact incremental colouring diagnosis with assumption-based UNSAT-core extraction:
/// returns `Diag::Sat` with an assignment, `Diag::Unsat(core)` separating pure circular-arc
/// wrap (`pure_wrap = true`) from role-group/Hall blockage (`narrowed`), or `Diag::Unknown`.
/// The solver's answer is a function of its clauses and its conflict budget, so a thread keeps
/// each answer (not a stop by the wall-clock cap) and gives it again for the same input.
pub fn diagnose(
    units: &[usize],
    lives: Lives<'_>,
    (full, effort, cap_ms): (u16, u64, u64),
) -> Result<Diag, String> {
    let key = DiagKey::of(units, lives, (full, effort));
    if let Some(kept) = DIAGS.with(|d| d.borrow().get(&key).cloned()) {
        #[cfg(debug_assertions)]
        if let Ok(fresh) = diagnosed(units, lives, (full, effort, cap_ms)) {
            debug_assert_eq!(fresh, kept, "a kept colouring diagnosis differs");
        }
        return Ok(kept);
    }
    let got = diagnosed(units, lives, (full, effort, cap_ms))?;
    DIAGS.with(|d| {
        let mut d = d.borrow_mut();
        if d.len() >= DIAGS_KEPT {
            d.clear();
        }
        d.insert(key, got.clone());
    });
    Ok(got)
}

/// The diagnoses a thread keeps at most; past it, it starts again (only time is lost).
const DIAGS_KEPT: usize = 4096;

thread_local! {
    /// [`diagnose`]'s answers on this thread, by everything the diagnosis reads.
    static DIAGS: std::cell::RefCell<std::collections::BTreeMap<DiagKey, Diag>> =
        const { std::cell::RefCell::new(std::collections::BTreeMap::new()) };
}

/// Everything a [`diagnose`] reads but the safety cap: the units in order, each one's rows
/// and mask, the full register set and the effort.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct DiagKey {
    units: Vec<usize>,
    cells: Vec<u64>,
    mask: Vec<u16>,
    full: u16,
    effort: u64,
}

impl DiagKey {
    // TRLC-LINKS: REQ-TC-1381
    /// The key of a diagnosis of `units` with `lives`, `full` and `effort`; each unit's rows
    /// follow its count of words, so no two lists of rows give one key.
    fn of(units: &[usize], lives: Lives<'_>, (full, effort): (u16, u64)) -> DiagKey {
        let mut cells = Vec::new();
        for &u in units {
            cells.push(lives.cells[u].len() as u64);
            cells.extend_from_slice(&lives.cells[u]);
        }
        DiagKey {
            units: units.to_vec(),
            cells,
            mask: units.iter().map(|&u| lives.mask[u]).collect(),
            full,
            effort,
        }
    }
}

// TRLC-LINKS: REQ-TC-918
/// [`diagnose`] without the kept answers: a solve of its own.
fn diagnosed(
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
    let solved = crate::phase::time(crate::phase::Phase::Sat, || s.solve(&both, lim));
    crate::phase::conflicts(s.spent());
    match solved {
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

/// Standard SHARC 4-register MF groups and 8-register halves checked for Hall/pigeonhole overload.
const CHECK_MASKS: [u16; 6] = [0x000f, 0x00f0, 0x0f00, 0xf000, 0x00ff, 0xff00];

// TRLC-LINKS: REQ-TC-1013
/// Sound swing-mode exact register colouring: runs an O(II·N) pigeonhole/Hall pre-check per row
/// and adds exact register-equivalence-class clique symmetry breaking on the fullest modulo row
/// before solving the same SAT instance as [`assign`], preserving SAT/UNSAT outcomes identically.
pub fn assign_swing(
    units: &[usize],
    lives: Lives<'_>,
    (ii, cap_ms): (i32, u64),
) -> Result<Option<Vec<(usize, u8)>>, String> {
    if units.is_empty() {
        return Ok(Some(Vec::new()));
    }
    if pigeonhole_unsat(units, lives, ii) {
        return Ok(None);
    }
    let mut s = build_assign_solver(units, lives);
    if !add_clique_sym_break(&mut s, units, (lives, ii)) {
        return Ok(None);
    }
    let effort = Effort {
        conflicts: EFFORT,
        cap_ms,
    };
    let solved = crate::phase::time(crate::phase::Phase::Sat, || s.solve(&[], effort));
    crate::phase::conflicts(s.spent());
    let m = match solved {
        Sat::Model(m) => m,
        Sat::Capped => return Err(cap_err(cap_ms)),
        Sat::Unsat | Sat::Unknown => return Ok(None),
    };
    let chosen = |k: usize| {
        reg_bits(lives.mask[units[k]]).find(|&r| m.get(color_var(k, r) as usize) == Some(&true))
    };
    Ok((0..units.len())
        .map(|k| Some((units[k], chosen(k)?)))
        .collect())
}

// TRLC-LINKS: REQ-TC-1013
/// Build the plain list-colouring SAT clauses matching [`assign`].
fn build_assign_solver(units: &[usize], lives: Lives<'_>) -> Solver {
    let Lives { cells, mask } = lives;
    let mut s = Solver::new();
    for (k, &u) in units.iter().enumerate() {
        let one: Vec<i32> = reg_bits(mask[u]).map(|r| color_var(k, r)).collect();
        s.add_clause(&one);
    }
    for (a, b) in meeting(units, cells) {
        let both = mask[units[a]] & mask[units[b]];
        for r in reg_bits(both) {
            s.add_clause(&[-color_var(a, r), -color_var(b, r)]);
        }
    }
    s
}

// TRLC-LINKS: REQ-TC-1013
/// Whether bit `q` is set in liveness bitset `cell`.
fn cell_has(cell: &[u64], q: usize) -> bool {
    cell.get(q / 64).is_some_and(|w| (w >> (q % 64)) & 1 != 0)
}

// TRLC-LINKS: REQ-TC-1013
/// Sound per-row Hall (pigeonhole) check: the units live in one modulo row pairwise meet, so
/// they need distinct registers; when more of them are confined to a register set `m` than `m`
/// holds (the union of the row's masks, an MF group or file half, or one unit's mask), no
/// colouring exists (`true` => provably UNSAT; `false` says nothing).
fn pigeonhole_unsat(units: &[usize], lives: Lives<'_>, ii: i32) -> bool {
    if units.iter().any(|&u| lives.mask[u] == 0) {
        return true;
    }
    let mut row_masks = Vec::with_capacity(units.len().min(32));
    for q in 0..ii.max(0) as usize {
        row_masks.clear();
        row_masks.extend(
            units
                .iter()
                .filter(|&&u| cell_has(&lives.cells[u], q))
                .map(|&u| lives.mask[u]),
        );
        if row_masks_unsat(&row_masks) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-1013
/// Hall check of one row's masks against their union, the standard register groups, and each
/// distinct mask.
fn row_masks_unsat(row_masks: &[u16]) -> bool {
    let union = row_masks.iter().fold(0u16, |a, &m| a | m);
    if exceeds_subset_cap(row_masks, union) {
        return true;
    }
    if CHECK_MASKS
        .iter()
        .any(|&m| exceeds_subset_cap(row_masks, m))
    {
        return true;
    }
    row_masks
        .iter()
        .enumerate()
        .filter(|&(i, m)| !row_masks[..i].contains(m))
        .any(|(_, &m)| exceeds_subset_cap(row_masks, m))
}

// TRLC-LINKS: REQ-TC-1013
/// Whether strictly more active units are restricted to subsets of `m` than `m` has registers.
fn exceeds_subset_cap(row_masks: &[u16], m: u16) -> bool {
    let cap = m.count_ones() as usize;
    row_masks.iter().filter(|&&x| (x & !m) == 0).count() > cap
}

// TRLC-LINKS: REQ-TC-1013
/// Add exact equivalence-class clique symmetry-breaking unit clauses on the fullest modulo row
/// (`false` if a class clique exceeds its class size, proving UNSAT). Every class consists of
/// registers appearing identically in every unit's mask, so permuting registers within each
/// class is a global automorphism of the colouring instance.
fn add_clique_sym_break(s: &mut Solver, units: &[usize], (lives, ii): (Lives<'_>, i32)) -> bool {
    let Some(q_star) = fullest_row(units, lives, ii) else {
        return true;
    };
    let mut clique: Vec<usize> = (0..units.len())
        .filter(|&k| cell_has(&lives.cells[units[k]], q_star))
        .collect();
    if clique.len() < 2 {
        return true;
    }
    clique.sort_by_key(|&k| (lives.mask[units[k]].count_ones(), k));
    for cls in reg_equiv_classes(units, lives.mask) {
        if cls.len() >= 2 && !add_class_sym_break(s, (units, lives.mask), (&clique, &cls)) {
            return false;
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-1013
/// Modulo row `0..ii` maximizing `(total_live, narrowed_live)`.
fn fullest_row(units: &[usize], lives: Lives<'_>, ii: i32) -> Option<usize> {
    let full = units.iter().fold(0u16, |acc, &u| acc | lives.mask[u]);
    (0..ii.max(0) as usize).max_by_key(|&q| {
        let mut tot = 0usize;
        let mut nar = 0usize;
        for &u in units {
            if cell_has(&lives.cells[u], q) {
                tot += 1;
                nar += usize::from(lives.mask[u] != full);
            }
        }
        (tot, nar, std::cmp::Reverse(q))
    })
}

// TRLC-LINKS: REQ-TC-1013
/// Partition available registers `0..16` into equivalence classes having identical membership
/// across every unit's allowed mask in `units`.
fn reg_equiv_classes(units: &[usize], mask: &[u16]) -> Vec<Vec<u8>> {
    let mut sigs: Vec<(Vec<bool>, Vec<u8>)> = Vec::new();
    for r in 0..16u8 {
        let sig: Vec<bool> = units.iter().map(|&u| (mask[u] >> r) & 1 != 0).collect();
        if !sig.iter().any(|&b| b) {
            continue;
        }
        if let Some(entry) = sigs.iter_mut().find(|(s, _)| *s == sig) {
            entry.1.push(r);
        } else {
            sigs.push((sig, vec![r]));
        }
    }
    sigs.into_iter().map(|(_, cls)| cls).collect()
}

// TRLC-LINKS: REQ-TC-1013
/// Add exact symmetry-breaking clauses for one register equivalence class `cls` on `clique`:
/// fixes clique units whose mask equals `cls` onto `cls[0..t]`, and lex-orders remaining
/// clique units allowing `cls` across `cls[t..]`. Returns `false` on pigeonhole overflow.
fn add_class_sym_break(
    s: &mut Solver,
    (units, mask): (&[usize], &[u16]),
    (clique, cls): (&[usize], &[u8]),
) -> bool {
    let cmask = cls.iter().fold(0u16, |acc, &r| acc | (1 << r));
    let (exact, other) = split_clique_by_class(clique, (units, mask), cmask);
    if exact.len() > cls.len() {
        return false;
    }
    fix_exact_units(s, &exact, cls);
    let rem = &cls[exact.len()..];
    for (j, &k) in other.iter().enumerate() {
        for &r in rem.iter().skip(j + 1) {
            s.add_clause(&[-color_var(k, r)]);
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-1013
/// Split `clique` into units whose mask equals `cmask` and units whose mask merely meets it.
fn split_clique_by_class(
    clique: &[usize],
    (units, mask): (&[usize], &[u16]),
    cmask: u16,
) -> (Vec<usize>, Vec<usize>) {
    let mut exact = Vec::new();
    let mut other = Vec::new();
    for &k in clique {
        let m = mask[units[k]];
        if m == cmask {
            exact.push(k);
        } else if (m & cmask) != 0 {
            other.push(k);
        }
    }
    (exact, other)
}

// TRLC-LINKS: REQ-TC-1013
/// Fix each exact-mask clique unit onto its own register `cls[idx]`, excluding the rest of `cls`.
fn fix_exact_units(s: &mut Solver, exact: &[usize], cls: &[u8]) {
    for (idx, &k) in exact.iter().enumerate() {
        s.add_clause(&[color_var(k, cls[idx])]);
        for &r in cls.iter().filter(|&&r| r != cls[idx]) {
            s.add_clause(&[-color_var(k, r)]);
        }
    }
}

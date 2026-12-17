// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Whole-description checks: what the engine supports, refused with a reason otherwise
//! (docs/design/ksyn.md 3.5).

use crate::desc::{Desc, DescError, Obj, Opc, RegionKind, Stmt, Track};

type R = Result<(), DescError>;

// TRLC-LINKS: REQ-TC-780
fn fail(msg: String) -> R {
    Err(DescError { line: 0, msg })
}

// TRLC-LINKS: REQ-TC-780, REQ-TC-939
/// Check a parsed description.
pub fn check(d: &Desc) -> R {
    if d.name.is_empty() {
        return fail("no kernel name".into());
    }
    check_objs(d)?;
    check_pins(d)?;
    let mut guards = 0;
    for s in &d.stmts {
        guards += usize::from(matches!(s, Stmt::Guard { .. }));
        check_stmt(d, s)?;
    }
    if guards > 1 {
        return fail("at most one guard call per kernel".into());
    }
    check_sels(d)?;
    check_gathers(d, guards)?;
    check_residual(d)?;
    check_exit(d)?;
    check_track(d)?;
    check_leave(d)?;
    check_scratch(d)?;
    check_used(d, &d.stmts)?;
    check_used(d, &d.once)?;
    check_once(d)
}

// TRLC-LINKS: REQ-TC-788, REQ-TC-1014
/// Selects (loop statements only): the chosen operands differ, and the else operand is
/// neither pinned nor read after the select (the select writes its register; copy it first
/// otherwise). The compared operands may be one value: `fsel.ne x x c d` is the NaN test
/// (`COMP(Fx, Fx)` leaves AZ clear only for a NaN).
fn check_sels(d: &Desc) -> R {
    for (k, s) in d.stmts.iter().enumerate() {
        let Stmt::Op {
            opc: Opc::Sel { .. },
            srcs,
            ..
        } = s
        else {
            continue;
        };
        if !sel_ok(d, k, srcs) {
            return fail(format!(
                "select: distinct chosen operands, and else value {} read last by the select (copy it)",
                d.vals[srcs[3]]
            ));
        }
    }
    if d.once.iter().any(|s| {
        matches!(
            s,
            Stmt::Op {
                opc: Opc::Sel { .. },
                ..
            }
        )
    }) {
        return fail("once: no select".into());
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-819, REQ-TC-850
/// Gathers and scatters: single lane, no guard, loop statements only, from a stream region
/// that does not move (`step=0`, not circular) or a ring whose words `K .. K + N` lie in it
/// (the index counts from the ring's base).
fn check_gathers(d: &Desc, guards: usize) -> R {
    if d.once.iter().any(|s| indexed(s).is_some()) {
        return fail("once: no gather or scatter".into());
    }
    let spans: Vec<(usize, u32)> = d.stmts.iter().filter_map(indexed).collect();
    if spans.is_empty() {
        return Ok(());
    }
    let bad = spans.iter().any(|x| !indexed_place(d, *x));
    if d.lanes != 1 || guards > 0 || bad {
        return fail(
            "gather, scatter: lanes 1, no guard, a stream region of step=0 or a ring".into(),
        );
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-819, REQ-TC-850
/// Whether span (`obj`, `span`) lies in a still stream region or in a ring.
fn indexed_place(d: &Desc, (obj, span): (usize, u32)) -> bool {
    let o = &d.objs[obj];
    let end = u64::from(o.at.unwrap_or(0)) + u64::from(span);
    match d.regions[o.region].kind {
        RegionKind::Stream {
            step: 0,
            circ: false,
        } => true,
        RegionKind::Ring { len, .. } => end <= u64::from(len),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-819, REQ-TC-850
/// The (object, span) of a gather or scatter.
fn indexed(s: &Stmt) -> Option<(usize, u32)> {
    match *s {
        Stmt::Gather { obj, span, .. } | Stmt::Scatter { obj, span, .. } => Some((obj, span)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-820
/// An exit guard (docs/design/ksyn.md 3.6) comes before every store in program order (its
/// iteration stores nothing when it fires), and no store has a last-iteration patch
/// (`junky`, `keepx`: the re-entry has no peeled body).
fn check_exit(d: &Desc) -> R {
    let Some(g) = d
        .stmts
        .iter()
        .position(|s| matches!(s, Stmt::Guard { exit: true, .. }))
    else {
        return Ok(());
    };
    let store = |s: &Stmt| matches!(s, Stmt::Store { obj, .. } if !d.scratch(*obj));
    if d.stmts[..g].iter().any(store) {
        return fail("guard exit: before every store".into());
    }
    let patched = d.stmts.iter().any(|s| {
        matches!(
            s,
            Stmt::Store { junk_y: true, .. } | Stmt::Store { keep_x: true, .. }
        )
    });
    if patched {
        return fail("guard exit: no junky or keepx store".into());
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-939
/// Checks that `budget` object `obj` is an integer table object listed in `writes`.
fn check_budget_obj(d: &Desc, obj: usize, writes: Option<&[usize]>) -> R {
    let o = &d.objs[obj];
    if d.regions[o.region].kind != RegionKind::Table || !o.int {
        return fail(format!(
            "guard budget {}: must be an integer table object",
            d.obj_name(obj)
        ));
    }
    if writes.is_some_and(|ws| !ws.contains(&obj)) {
        return fail(format!(
            "guard budget {}: must be listed in writes",
            d.obj_name(obj)
        ));
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-1100
/// `leave OBJ`: on a tracked guard only (its fire restarts at a sample boundary, so the
/// kernel can leave there instead), and the object is a table word the routine writes
/// (listed in `writes` when `writes` is given).
fn check_leave(d: &Desc) -> R {
    let Some(obj) = d.leave() else {
        return Ok(());
    };
    if d.track() == Track::None {
        return fail("guard leave: a tracked guard only (budget or elapsed)".into());
    }
    let writes = d.stmts.iter().find_map(|s| match s {
        Stmt::Guard { writes, .. } => writes.clone(),
        _ => None,
    });
    let table = d.regions[d.objs[obj].region].kind == RegionKind::Table;
    if !table || writes.is_some_and(|ws| !ws.contains(&obj)) {
        return fail(format!(
            "guard leave {}: a table object the routine writes",
            d.obj_name(obj)
        ));
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-939
/// Checks that a tracked `guard call` at statement `g` follows every non-scratch store.
fn check_track_call_stores(d: &Desc, g: usize) -> R {
    let store = |s: &Stmt| match s {
        Stmt::Store { obj, .. } | Stmt::Scatter { obj, .. } => !d.scratch(*obj),
        _ => false,
    };
    if d.stmts[g + 1..].iter().any(store) {
        return fail("guard call budget/elapsed: after every store".into());
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-939
/// Elapsed / budget tracking on a guard: no inline routine, no last-iteration patches
/// (`junky`, `keepx`), a `budget` object is an integer table entry included in `writes`
/// (when `writes` is given), and a tracked `guard call` follows every non-scratch store
/// in program order (so leaving the loop on fire leaves the iteration's stores done).
fn check_track(d: &Desc) -> R {
    let Some((g, exit, writes, track)) = d.stmts.iter().enumerate().find_map(|(i, s)| match s {
        Stmt::Guard {
            exit,
            writes,
            track,
            ..
        } if *track != Track::None => Some((i, *exit, writes.as_deref(), *track)),
        _ => None,
    }) else {
        return Ok(());
    };
    if d.routine.is_some() {
        return fail("guard budget/elapsed: no inline routine".into());
    }
    let patched = d.stmts.iter().any(|s| {
        matches!(
            s,
            Stmt::Store { junk_y: true, .. } | Stmt::Store { keep_x: true, .. }
        )
    });
    if patched {
        return fail("guard budget/elapsed: no junky or keepx store".into());
    }
    if let Track::Budget(obj) = track {
        check_budget_obj(d, obj, writes)?;
    }
    if !exit {
        check_track_call_stores(d, g)?;
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-858
/// A residual guard call (docs/design/ksyn.md 3.7) is a call, not an exit, and follows every
/// access of the objects its routine reads or writes in program order; none of their stores
/// has a last-iteration patch and none of them is gathered or scattered.
fn check_residual(d: &Desc) -> R {
    if d.stmts.iter().any(|s| {
        matches!(
            s,
            Stmt::Guard {
                reads: Some(_),
                exit: true,
                ..
            }
        )
    }) {
        return fail("guard exit: no reads (a residual call is a guard call)".into());
    }
    let Some(r) = d.residual() else {
        return Ok(());
    };
    let obj = |s: &Stmt| match s {
        Stmt::Load { obj, .. } | Stmt::Store { obj, .. } => Some(*obj),
        Stmt::Gather { obj, .. } | Stmt::Scatter { obj, .. } => Some(*obj),
        _ => None,
    };
    if d.stmts[r.at + 1..]
        .iter()
        .filter_map(obj)
        .any(|o| r.touches(o))
    {
        return fail("guard call reads: after every access of the routine's objects".into());
    }
    let indexed = d.stmts.iter().any(
        |s| matches!(s, Stmt::Gather { obj, .. } | Stmt::Scatter { obj, .. } if r.touches(*obj)),
    );
    if indexed {
        return fail("guard call reads: no gather or scatter of the routine's objects".into());
    }
    let patched = d.stmts.iter().any(|s| {
        matches!(s, Stmt::Store { obj, junk_y, keep_x, .. } if (*junk_y || *keep_x) && r.touches(*obj))
    });
    if patched {
        return fail("guard call reads: no junky or keepx store of the routine's objects".into());
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-788
/// Whether the select `srcs` (statement `k`) meets [`check_sels`]'s rules.
fn sel_ok(d: &Desc, k: usize, srcs: &[usize]) -> bool {
    let e = srcs[3];
    let later = d.stmts[k + 1..].iter().any(|t| stmt_uses(t).contains(&e));
    let refused = [srcs[2] == srcs[3], later, d.is_pinned(e)];
    !refused.contains(&true)
}

// TRLC-LINKS: REQ-TC-780
/// Every value a statement defines is read by a statement of the same part (loop or once):
/// a dead load or op has no place in the schedule.
fn check_used(d: &Desc, stmts: &[Stmt]) -> R {
    let used: Vec<usize> = stmts.iter().flat_map(stmt_uses).collect();
    match stmts.iter().flat_map(stmt_defs).find(|v| !used.contains(v)) {
        Some(v) => fail(format!("{} is never used", d.vals[v])),
        None => Ok(()),
    }
}

// TRLC-LINKS: REQ-TC-780
/// The run-once statements: SISD (no broadcast, lane exchange or swap store), no guard,
/// and their values apart from the loop's (only pins are shared).
fn check_once(d: &Desc) -> R {
    let once_vals: Vec<usize> = d.once.iter().flat_map(stmt_defs).collect();
    for s in &d.once {
        let simd = matches!(
            s,
            Stmt::Load { bcast: true, .. }
                | Stmt::Store { swap: true, .. }
                | Stmt::Store { lane: Some(_), .. }
                | Stmt::Op { opc: Opc::Swap, .. }
                | Stmt::Guard { .. }
        );
        let foreign = stmt_uses(s)
            .iter()
            .any(|v| !once_vals.contains(v) && !d.is_pinned(*v));
        if simd || foreign {
            return fail("once: SISD loads, stores and ops on once values and pins only".into());
        }
        check_stmt(d, s)?;
    }
    let mixed = d
        .stmts
        .iter()
        .flat_map(stmt_uses)
        .any(|v| once_vals.contains(&v));
    if mixed {
        return fail("the loop uses a value of the once statements".into());
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-780
/// The values a statement defines.
fn stmt_defs(s: &Stmt) -> Vec<usize> {
    match s {
        Stmt::Load { dst, .. } | Stmt::Gather { dst, .. } => vec![*dst],
        Stmt::Op { dsts, .. } => dsts.clone(),
        _ => vec![],
    }
}

// TRLC-LINKS: REQ-TC-780
/// The values a statement reads.
/// The values statement `s` reads.
pub(crate) fn stmt_uses(s: &Stmt) -> Vec<usize> {
    match s {
        Stmt::Store { src, .. } | Stmt::Gather { idx: src, .. } => vec![*src],
        Stmt::Scatter { src, idx, .. } => vec![*idx, *src],
        Stmt::Op { srcs, .. } => srcs.clone(),
        Stmt::Guard { on, keep, .. } => std::iter::once(*on).chain(keep.iter().copied()).collect(),
        Stmt::Load { .. } => vec![],
    }
}

// TRLC-LINKS: REQ-TC-780
fn check_objs(d: &Desc) -> R {
    d.objs.iter().try_for_each(|o| check_obj(d, o))
}

// TRLC-LINKS: REQ-TC-780
fn check_obj(d: &Desc, o: &Obj) -> R {
    let r = &d.regions[o.region];
    let fixed = !matches!(
        r.kind,
        RegionKind::Table | RegionKind::Record | RegionKind::Scratch
    );
    if fixed && o.at.is_none() {
        return fail(format!("{}.{}: needs at=K", r.name, o.name));
    }
    let lanes_ok = o.x.is_some() && (d.lanes == 1 || o.y.is_some());
    if r.kind == RegionKind::Table && !lanes_ok {
        return fail(format!(
            "{}.{}: a table entry needs x= (and y=)",
            r.name, o.name
        ));
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-780
fn check_pins(d: &Desc) -> R {
    for (k, p) in d.pins.iter().enumerate() {
        if d.pins[..k].iter().any(|q| q.reg == p.reg) {
            return fail(format!("r{} pinned twice", p.reg));
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-780, REQ-TC-821
/// A lane store takes no other store flag (`swap`, `junky`, `keepx`).
fn check_lane(s: &Stmt) -> R {
    let mixed = matches!(
        s,
        Stmt::Store {
            lane: Some(_),
            swap: true,
            ..
        } | Stmt::Store {
            lane: Some(_),
            junk_y: true,
            ..
        } | Stmt::Store {
            lane: Some(_),
            keep_x: true,
            ..
        }
    );
    if mixed {
        return fail("a lane store: no swap, junky or keepx".into());
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-843
/// Scratch words (engine-private, docs/design/ksyn.md 5.2): loop statements only, a plain
/// store (no swap, patch or lane) before every load of the word in the iteration, no table
/// values, and no guard routine writes them.
fn check_scratch(d: &Desc) -> R {
    let mut stored: Vec<usize> = Vec::new();
    for s in &d.stmts {
        scratch_stmt(d, s, &mut stored)?;
    }
    let written = d.stmts.iter().any(|s| match s {
        Stmt::Guard {
            writes: Some(w), ..
        } => w.iter().any(|&o| d.scratch(o)),
        _ => false,
    });
    if written {
        return fail("a guard routine writes no scratch word".into());
    }
    scratch_loop_only(d)
}

// TRLC-LINKS: REQ-TC-843
/// No run-once statement accesses a scratch word and no scratch word has a value.
fn scratch_loop_only(d: &Desc) -> R {
    let once = d
        .once
        .iter()
        .any(|s| access_obj(s).is_some_and(|o| d.scratch(o)));
    let valued =
        (0..d.objs.len()).any(|o| d.scratch(o) && (d.objs[o].x.is_some() || d.objs[o].int));
    if once || valued {
        return fail("scratch words: loop statements only, no values".into());
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-843
/// Whether `s` is a store of both lanes as they are (no swap, patch or lane).
fn plain_store(s: &Stmt) -> bool {
    matches!(
        s,
        Stmt::Store {
            swap: false,
            junk_y: false,
            keep_x: false,
            lane: None,
            ..
        }
    )
}

// TRLC-LINKS: REQ-TC-843
/// The object a load, store or gather accesses.
fn access_obj(s: &Stmt) -> Option<usize> {
    match s {
        Stmt::Load { obj, .. }
        | Stmt::Store { obj, .. }
        | Stmt::Gather { obj, .. }
        | Stmt::Scatter { obj, .. } => Some(*obj),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-843
/// The scratch rules for loop statement `s`, the scratch words stored so far in `stored`.
fn scratch_stmt(d: &Desc, s: &Stmt, stored: &mut Vec<usize>) -> R {
    let Some(obj) = access_obj(s).filter(|&o| d.scratch(o)) else {
        return Ok(());
    };
    let ok = match s {
        Stmt::Store { .. } => {
            stored.push(obj);
            plain_store(s)
        }
        Stmt::Load { bcast, .. } => !bcast && stored.contains(&obj),
        _ => false,
    };
    if ok {
        return Ok(());
    }
    fail(format!(
        "{}: plain stores, then pair loads in the iteration",
        d.obj_name(obj)
    ))
}

// TRLC-LINKS: REQ-TC-780
fn check_stmt(d: &Desc, s: &Stmt) -> R {
    let simd_only = matches!(
        s,
        Stmt::Load { bcast: true, .. }
            | Stmt::Store { swap: true, .. }
            | Stmt::Store { lane: Some(_), .. }
            | Stmt::Op { opc: Opc::Swap, .. }
    );
    if simd_only && d.lanes != 2 {
        return fail("bcast, swap stores, lane stores and swap need lanes 2".into());
    }
    check_lane(s)?;
    match s {
        Stmt::Store { obj, .. } if d.regions[d.objs[*obj].region].kind == RegionKind::Table => {
            fail(format!(
                "store to table {}",
                d.regions[d.objs[*obj].region].name
            ))
        }
        Stmt::Guard { on, .. } if !sets_alu_flags(d, *on) => {
            fail(format!("guard on {}: not an ALU result", d.vals[*on]))
        }
        _ => Ok(()),
    }
}

// TRLC-LINKS: REQ-TC-780, REQ-TC-822
/// Whether value `v` is the result of an ALU op that sets the ALU flags from it: a float
/// add, subtract, min, max or abs, or a fixed-point add, subtract, and, min or max.
fn sets_alu_flags(d: &Desc, v: usize) -> bool {
    d.stmts.iter().any(|s| match s {
        Stmt::Op { opc, dsts, .. } => {
            dsts.len() == 1
                && dsts[0] == v
                && matches!(
                    opc,
                    Opc::FAdd
                        | Opc::FSub
                        | Opc::FMin
                        | Opc::FMax
                        | Opc::FAbs
                        | Opc::IAdd
                        | Opc::ISub
                        | Opc::IAnd
                        | Opc::IMin
                        | Opc::IMax
                )
        }
        _ => false,
    })
}

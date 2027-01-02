// ENGMODEL-OWNER-UNIT: FU-TC-CC-FINISH
//! Setup code around the first branches: entry constants that one branch alone needs, and
//! pointer copies that both arms of a split start with.

use super::{label_ref_counts, leaves, Flow};
use crate::mir::{MFunc, Reg, MI};

// TRLC-LINKS: REQ-TC-133
/// Move entry constants used only on a branch past an early return into
/// that branch. Its label must have no other incoming edge. Limit this to
/// the first branch so no load can be a delay slot or inside a DO loop.
pub(crate) fn sink_entry_constants(mf: &mut MFunc) {
    let ins = &mut mf.insts;
    let Some((mut branch, mut target)) = early_return(ins) else {
        return;
    };
    for k in (branch.saturating_sub(8)..branch).rev() {
        let MI::Li(r @ Reg::R(_), _) = ins[k] else {
            break;
        };
        let other_constants = ins[k + 1..branch]
            .iter()
            .all(|m| matches!(m, MI::Li(s, _) if *s != r));
        if !other_constants {
            break;
        }
        if overwrites_first(&ins[branch + 3..target], r) {
            let li = ins.remove(k);
            ins.insert(target, li);
            branch -= 1;
            target -= 1;
        }
    }
}

// TRLC-LINKS: REQ-TC-133
/// The first branch, if it is a delayed jump over an early return with only index constants
/// in its slots, and the index of its label, which nothing else names.
fn early_return(ins: &[MI]) -> Option<(usize, usize)> {
    let j = ins
        .iter()
        .position(|m| m.is_branch() || matches!(m, MI::Do(..) | MI::SimdOn(..)))?;
    let MI::Jump(Some(_), l, true) = ins[j] else {
        return None;
    };
    let t = ins.iter().position(|m| *m == MI::Label(l))?;
    if t <= j + 3 || leaves(&ins[..t]) != Some(None) {
        return None;
    }
    let index_slots = ins[j + 1..j + 3]
        .iter()
        .all(|m| matches!(m, MI::Li(Reg::I(_), _)));
    (index_slots && label_ref_counts(ins).get(&l) == Some(&1)).then_some((j, t))
}

// TRLC-LINKS: REQ-TC-133
/// Whether the straight-line start of `code` writes `r` before any read of it.
fn overwrites_first(code: &[MI], r: Reg) -> bool {
    code.iter()
        .take_while(|m| crate::dagdist::simple(m))
        .map(MI::defs_uses)
        .find(|(defs, uses)| defs.contains(&r) || uses.contains(&r))
        .is_some_and(|(_, uses)| !uses.contains(&r))
}

// TRLC-LINKS: REQ-TC-133
/// Both arms of a split transfer often set up the same two pointers and
/// stride. Move the first copy into the flag latency and the other two
/// into unconditional delay slots. Keep other entries to the target intact.
pub(crate) fn share_dag_setup(mf: &mut MFunc) {
    let flow = Flow::of(&mf.insts);
    for k in 0..mf.insts.len() {
        let Some(t) = split_arm(&mf.insts, &flow, k) else {
            continue;
        };
        let shared = match (flow.depth[k], flow.depth[t]) {
            (0, 0) => share_three(mf, k, t),
            (a, b) if a > 0 && a == b => share_cursor(mf, k, t),
            _ => false,
        };
        if shared {
            return;
        }
    }
}

// TRLC-LINKS: REQ-TC-133
/// The index of the arm the conditional jump at `k` goes to, if only that jump reaches it.
fn split_arm(ins: &[MI], flow: &Flow, k: usize) -> Option<usize> {
    let MI::Jump(Some(_), label, false) = &ins[k] else {
        return None;
    };
    let t = *flow.pos.get(label)?;
    let alone = t > k + 3 && matches!(ins[t - 3], MI::Jump(None, _, true));
    (alone && flow.refs.get(label) == Some(&1)).then_some(t)
}

// TRLC-LINKS: REQ-TC-133
/// Inside a hardware loop the two paths can share just
/// one cursor. A data-register copy on either arm is independent
/// of the index registers. Keep the jump out of delayed mode.
fn share_cursor(mf: &mut MFunc, k: usize, t: usize) -> bool {
    let ins = &mf.insts;
    let cursor = |i: usize| {
        let skip = matches!(ins.get(i), Some(MI::Mov(None, Reg::R(_), Reg::R(_))));
        let j = i + usize::from(skip);
        matches!(
            ins.get(j),
            Some(MI::Mov(None, Reg::I(0..=5 | 8..=15), Reg::I(_)))
        )
        .then_some(j)
    };
    let (Some(a), Some(b)) = (cursor(k + 1), cursor(t + 1)) else {
        return false;
    };
    let same = t > k + 5 && ins[a] == ins[b];
    if same {
        mf.insts.remove(b);
        mf.insts[k..=a].rotate_right(1);
    }
    same
}

// TRLC-LINKS: REQ-TC-133
/// Outside loops: run the three DAG copies both arms start with once, two of them in the
/// slots of the jump at `k`.
fn share_three(mf: &mut MFunc, k: usize, t: usize) -> bool {
    let ins = &mut mf.insts;
    if t + 4 >= ins.len() {
        return false;
    }
    let copies = &ins[k + 1..k + 4];
    let dag_setup = |m: &MI| {
        matches!(
            m,
            MI::Mov(None, Reg::I(0..=5 | 8..=15) | Reg::M(_), Reg::I(_) | Reg::R(_))
        )
    };
    if copies != &ins[t + 1..t + 4] || !copies.iter().all(dag_setup) {
        return false;
    }
    ins.drain(t + 1..t + 4);
    ins.swap(k, k + 1);
    if let MI::Jump(_, _, delayed) = &mut ins[k + 1] {
        *delayed = true;
    }
    true
}

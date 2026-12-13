// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Versioning guards for timing analysis (sharc-wcet README "Guards", research
//! compiler-ideas/wcet/DESIGN.md 3.2; section format in docs/object-format.md). A versioned
//! loop runs a fast copy when its entry tests hold and the original loop, the fallback,
//! otherwise. The versioning passes mark the blocks
//! that branch into the fallback (`Test`) and the fallback's landing block (`Fallback`) with
//! one guard id and kind. The backend records each fallback that only the guard's test blocks
//! enter ([`fallback_kind`]); every jump to its label, and a block falling into it, is then a
//! failed test, which the `.wcet.guards` section describes, so sharc-wcet can leave the
//! fallback out of the bound once the guard is discharged.
//!
//! The marks change no code. Copies of blocks keep them (a copied test block branches to the
//! copied fallback, which the backend tells apart by its label); a pass that drops or merges a
//! marked block only loses records (fewer pruned edges, never a wrong one).

use crate::ir::Function;

/// What a guard's tests check (`.wcet.guards` word 3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardKind {
    /// Ring placement: position below the length, length a power of two.
    Ring,
    /// Address ranges that must not overlap (alias tests).
    Disjoint,
    /// A loop bound or zero-trip test.
    Range,
    /// Loop unswitching.
    Unswitch,
}

/// The guard kinds with their names in the text format and their section codes.
const KINDS: [(GuardKind, &str, u32); 4] = [
    (GuardKind::Ring, "ring", 1),
    (GuardKind::Disjoint, "disjoint", 2),
    (GuardKind::Range, "range", 3),
    (GuardKind::Unswitch, "unswitch", 4),
];

impl GuardKind {
    // TRLC-LINKS: REQ-TC-160
    /// The `.wcet.guards` code of the kind (1 ring, 2 disjoint, 3 range, 4 unswitch).
    pub fn code(self) -> u32 {
        KINDS.iter().find(|k| k.0 == self).map_or(0, |k| k.2)
    }

    // TRLC-LINKS: REQ-TC-160
    /// The name in the text format.
    pub fn name(self) -> &'static str {
        KINDS.iter().find(|k| k.0 == self).map_or("", |k| k.1)
    }

    // TRLC-LINKS: REQ-TC-160
    /// The kind of a text-format name.
    pub fn from_name(s: &str) -> Option<GuardKind> {
        KINDS.iter().find(|k| k.1 == s).map(|k| k.0)
    }
}

/// The part a block plays in its guard.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardRole {
    /// Branches into the fallback when a test fails.
    Test,
    /// The fallback's landing block.
    Fallback,
}

/// A block's mark: guard id (per function), kind and role.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WcetGuard {
    pub id: u32,
    pub kind: GuardKind,
    pub role: GuardRole,
}

impl WcetGuard {
    // TRLC-LINKS: REQ-TC-160
    /// The text form after a block header: `guard ID KIND test|fallback`.
    pub fn text(&self) -> String {
        let role = match self.role {
            GuardRole::Test => "test",
            GuardRole::Fallback => "fallback",
        };
        format!("guard {} {} {}", self.id, self.kind.name(), role)
    }

    // TRLC-LINKS: REQ-TC-160
    /// The mark of the words after `guard` in the text form.
    pub fn parse(id: i64, kind: &str, role: &str) -> Option<WcetGuard> {
        let role = match role {
            "test" => GuardRole::Test,
            "fallback" => GuardRole::Fallback,
            _ => return None,
        };
        Some(WcetGuard {
            id: u32::try_from(id).ok()?,
            kind: GuardKind::from_name(kind)?,
            role,
        })
    }
}

// TRLC-LINKS: REQ-TC-160
/// Marks the blocks `tests` and `fallback` of `f` as a new guard of kind `kind`.
pub fn mark(f: &mut Function, (tests, fallback): (&[usize], usize), kind: GuardKind) {
    let id = f
        .blocks
        .iter()
        .filter_map(|b| b.wcet_guard.map(|g| g.id))
        .max()
        .unwrap_or(0)
        + 1;
    for t in tests {
        f.blocks[*t].wcet_guard = Some(WcetGuard {
            id,
            kind,
            role: GuardRole::Test,
        });
    }
    f.blocks[fallback].wcet_guard = Some(WcetGuard {
        id,
        kind,
        role: GuardRole::Fallback,
    });
}

// TRLC-LINKS: REQ-TC-160
/// The guard kind when block `b` is a guard's fallback that only its test blocks enter: it
/// is marked `Fallback`, is not the entry and every predecessor is a test block of the same
/// guard. Then every edge into `b` is taken only when a test fails.
pub fn fallback_kind(f: &Function, b: usize) -> Option<GuardKind> {
    let g = f.blocks[b]
        .wcet_guard
        .filter(|g| g.role == GuardRole::Fallback)?;
    let test = Some(WcetGuard {
        role: GuardRole::Test,
        ..g
    });
    let preds = &f.preds()[b];
    let only_tests = !preds.is_empty()
        && preds
            .iter()
            .all(|p| f.blocks[p.0 as usize].wcet_guard == test);
    (b != 0 && only_tests).then_some(g.kind)
}

// TRLC-LINKS: REQ-TC-426
/// Whether block `b` lies in the fallback of a guard of kind `kind`: a block that only the
/// guard's tests enter ([`fallback_kind`]) dominates it.
pub fn under_fallback(f: &Function, b: usize, kind: GuardKind) -> bool {
    let idom = crate::verify::idoms(f);
    let dominated = |x: usize| {
        crate::verify::dominates(
            &idom,
            crate::ir::Block(x as u32),
            crate::ir::Block(b as u32),
        )
    };
    (0..f.blocks.len()).any(|x| fallback_kind(f, x) == Some(kind) && dominated(x))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::text::parse_module;

    const SRC: &str = "func @f(i32) -> i32 {
bb0(%0: i32):
  %1: i32 = const 1
  br bb1()
bb1() guard 1 range test:
  %2: i1 = cmp.lt %0, %1
  cbr %2, bb2(), bb3()
bb2():
  ret %0
bb3() guard 1 range fallback:
  ret %1
}
";

    // TRLC-LINKS: REQ-TC-160
    #[test]
    fn text_round_trip_and_fallback() {
        let m = parse_module(SRC).unwrap();
        let f = &m.funcs[0];
        assert_eq!(f.to_string(), SRC);
        assert_eq!(fallback_kind(f, 3), Some(GuardKind::Range));
        assert_eq!(fallback_kind(f, 1), None);
        assert_eq!(fallback_kind(f, 2), None);
    }

    // TRLC-LINKS: REQ-TC-160
    #[test]
    fn mark_takes_a_new_id_and_other_guards_do_not_pair() {
        let mut m = parse_module(SRC).unwrap();
        let f = &mut m.funcs[0];
        mark(f, (&[1], 2), GuardKind::Disjoint);
        assert_eq!(f.blocks[1].wcet_guard.map(|g| g.id), Some(2));
        assert_eq!(fallback_kind(f, 2), Some(GuardKind::Disjoint));
        // bb3 still carries guard 1, whose test block bb1 now belongs to guard 2.
        assert_eq!(fallback_kind(f, 3), None);
    }

    // TRLC-LINKS: REQ-TC-160
    #[test]
    fn kinds_have_codes_and_names() {
        assert_eq!(GuardKind::Disjoint.code(), 2);
        assert_eq!(GuardKind::from_name("ring"), Some(GuardKind::Ring));
        assert_eq!(GuardKind::Unswitch.name(), "unswitch");
    }
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Values that change at edges only, computed there (docs/design/clocking.md section 4.19,
//! REQ-TC-933, REQ-TC-934).
//!
//! The hot path of a clocked loop runs between *edges* (before the loop and after every
//! exact iteration), where the carried words are computed. A hot value built only from
//! constants, values from before the loop, words the hot path does not store and carried
//! words has the same value on every iteration between two edges, so it can be a carried
//! word itself: computed once at the edge, read by the hot path as one table word instead
//! of its operations (`SIR_CLOCK_HOIST`, on by default whenever the pass is on: the
//! master switch `SIR_CLOCK=1 SIR_CLOCK_KERNEL=1` is off by default).
//!
//! The same switch turns a *frozen latch* into a carried word ([`super::freeze`]): a word
//! whose next value is `select(W, a, word)` with `W` a frozen integer and `a` a value that
//! changes at edges only. Between two edges `W` and `a` hold, so the select is idempotent:
//! the first hot iteration stores `select(W, a, x)` with `x` the word at the edge, and every
//! later one stores the same value again. The hot value is therefore the carried word
//! `select(W, a, x)` computed at the edge from the word as it is there. The store stays (the
//! word must hold the value after a hot iteration); the load, the select and its copy go.

use super::expr::{Id, Key, Node};
use super::plan::Planner;
use crate::ir::*;
use std::collections::BTreeMap;

thread_local! {
    /// Whether the plans made on this thread hoist values that change at edges only;
    /// unset: as the environment says.
    static HOIST: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-933
/// Whether values that change at edges only are computed there: what [`with_hoist`] set,
/// else the setting `SIR_CLOCK_HOIST`.
pub(super) fn hoisting() -> bool {
    let env = || super::settings::on("SIR_CLOCK_HOIST");
    HOIST.with(|c| c.get()).unwrap_or_else(env)
}

// TRLC-LINKS: REQ-TC-933
/// Runs `f` with the plans of this thread hoisting (`on`) or not, whatever the environment
/// says.
pub(crate) fn with_hoist<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let prev = HOIST.with(|c| c.replace(Some(on)));
    let r = f();
    HOIST.with(|c| c.set(prev));
    r
}

impl Planner<'_, '_> {
    // TRLC-LINKS: REQ-TC-933
    /// The stored words' values and the output values with every largest part that changes
    /// at edges only made a carried word ([`hoisting`]; else as they are).
    pub(super) fn hoist(&mut self, stores: &mut BTreeMap<Key, Id>, outs: &mut [(Id, Id)]) {
        if !hoisting() {
            return;
        }
        self.stored = Some(stores.keys().cloned().collect());
        let mut memo = BTreeMap::new();
        for v in stores.values_mut() {
            *v = self.hoisted(*v, &mut memo);
        }
        for (_, v) in outs.iter_mut() {
            *v = self.hoisted(*v, &mut memo);
        }
    }

    // TRLC-LINKS: REQ-TC-933
    /// Hot node `h` with its largest parts that change at edges only as carried words. A
    /// constant (or the conversion of one) stays: the description has it as a table word
    /// already. Only float and integer values are carried.
    fn hoisted(&mut self, h: Id, memo: &mut BTreeMap<Id, Id>) -> Id {
        if let Some(r) = memo.get(&h) {
            return *r;
        }
        let Node::Op(i, kids) = self.dag.node(h).clone() else {
            return h;
        };
        let r = match self.edge_part(h, &i, &kids) {
            Some(e) => self.word_of(e),
            None => {
                let at: Vec<Id> = kids.iter().map(|k| self.hoisted(*k, memo)).collect();
                match at == kids {
                    true => h,
                    false => self.dag.op(&i, at),
                }
            }
        };
        memo.insert(h, r);
        r
    }

    // TRLC-LINKS: REQ-TC-933
    /// The edge node of operation `h` (instruction `i` on `kids`) when it is a value of a
    /// carried type that changes at edges only and is not a constant.
    fn edge_part(&mut self, h: Id, i: &Inst, kids: &[Id]) -> Option<Id> {
        let carried = matches!(self.dag.ty(h), Type::F32 | Type::I32 | Type::U32);
        let constant = i.op == Opcode::Const
            || (i.op == Opcode::Conv && kids.iter().all(|k| self.dag.const_of(*k).is_some()));
        match carried && !constant {
            true => self.as_edge(h),
            false => None,
        }
    }
}

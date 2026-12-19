// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Design: docs/design/ksyn.md 5.12 (the packed-pair check kept per packed set, REQ-TC-1300).
//!
//! The packed-pair check of the placement (`orient::pair_ok_dynamic`) reads, of the table,
//! only its packed instructions (the rows with both a multiply and an ALU op); everything else
//! it reads is fixed for the `Rows` (the units, masks and kept-apart units, and the `optMF`
//! partition, whose change empties this memo). So its answer, and the effort it counts, are
//! those of the *packed set*: the table's packed pairs in row order. The memo keeps the answers
//! while the packed set stays the same, whatever else of the table changes (a load placed, an
//! op evicted from an unpacked row), and answers a new pair from the operand units of the
//! packed multiplies and ALU ops (a bit per unit) instead of a scan of the rows. A half's
//! two-colouring with one op added is kept per op as well: a multiply is checked with many
//! ALU ops. Each answer counts the effort the check itself counts.
//!
//! A half's check is kept beyond its packed set too (REQ-TC-1303): the table goes back and
//! forth between a few packed sets while the placement tries an op at its rows and evicts,
//! and the check of a half reads only the half's ops. When the half's commutative ops all
//! have one pair of role groups, its answer does not depend on the order of the ops (the
//! masks narrow by intersection, every op seeds a unit's colour the same way, and the
//! two-colouring is exact), so it is kept per *multiset* of the half's ops and added op, in
//! [`HalfStates`], which the clones of a `Rows` share (they share its fixed tables).

use std::cell::RefCell;
use std::rc::Rc;

use super::orient::{half_ops_consistent, is_comm_pair, pair_self_ok};
use crate::mrt::Mrt;
use crate::prep::Ctx;
use crate::rows::Rows;

/// The packed-pair checks of one packed set of a table, and that set.
#[derive(Clone, Debug)]
pub(crate) struct PairMemo {
    /// The generation of the table last read ([`Mrt::generation`]): while it is the same, so
    /// is the packed set.
    generation: u64,
    /// The packed `(multiply, ALU op)` pairs of the table, in row order.
    packed: Vec<(usize, usize)>,
    /// The operand units of the packed multiplies (`[0]`) and ALU ops (`[1]`), a bit each.
    units: [Vec<u64>; 2],
    /// Per pair: the answer and the effort the check counted.
    kept: std::collections::HashMap<(usize, usize), (bool, u64), PairHashing>,
    /// Per `(half, op)`: whether the half's packed ops with the op are role-consistent (a
    /// half whose ops [`HalfStates`] cannot keep).
    halves: std::collections::HashMap<(usize, usize), bool, PairHashing>,
    /// Per half: the packed set's ops of the half in `shared` (`(epoch, state)`), or `None`
    /// when `shared` cannot keep them; not looked up yet for this packed set: `None` outside.
    state: [Option<Option<(u32, u32)>>; 2],
    /// The halves' checks by multiset, shared by the clones of the `Rows`.
    shared: Rc<RefCell<HalfStates>>,
}

/// The checks of a half by the multiset of its ops (REQ-TC-1303): each multiset seen gets a
/// state, each `(state, added op)` checked its answer. Emptied, with a new epoch, when it
/// grows past its bounds (the answers are the same, only checked again).
#[derive(Debug, Default)]
pub(crate) struct HalfStates {
    epoch: u32,
    /// Each multiset of a half's ops, sorted, and its state.
    ids: std::collections::HashMap<Vec<usize>, u32, PairHashing>,
    /// Per `(state, added op)`: whether the half is role-consistent.
    answers: std::collections::HashMap<(u32, usize), bool, PairHashing>,
    /// A sorted multiset, kept between look-ups.
    scratch: Vec<usize>,
}

// TRLC-LINKS: REQ-TC-1303
/// Whether the commutative ops among `ops` all have one pair of role groups.
fn one_group_pair(cx: &Ctx, ops: &[usize]) -> bool {
    let groups = |o: &usize| {
        let roles = cx.roles[*o].as_ref().filter(|_| is_comm_pair(cx, *o))?;
        Some((cx.m.group(roles[0]), cx.m.group(roles[1])))
    };
    let mut all = ops.iter().filter_map(groups);
    let first = all.next();
    all.all(|g| Some(g) == first)
}

/// The most multisets and answers [`HalfStates`] keeps before it starts again.
const HALF_STATES: usize = 1 << 14;
const HALF_ANSWERS: usize = 1 << 20;

impl HalfStates {
    // TRLC-LINKS: REQ-TC-1303
    /// The state of the multiset of `ops` (a half's packed ops): `(epoch, state)`, or `None`
    /// when two of its commutative ops have different role groups (the order of the ops
    /// could then decide a unit's colour).
    fn find(&mut self, cx: &Ctx, ops: impl Iterator<Item = usize>) -> Option<(u32, u32)> {
        self.scratch.clear();
        self.scratch.extend(ops);
        if !one_group_pair(cx, &self.scratch) {
            return None;
        }
        self.scratch.sort_unstable();
        if let Some(&id) = self.ids.get(&self.scratch[..]) {
            return Some((self.epoch, id));
        }
        if self.ids.len() >= HALF_STATES || self.answers.len() >= HALF_ANSWERS {
            self.ids.clear();
            self.answers.clear();
            self.epoch = self.epoch.wrapping_add(1);
        }
        let id = self.ids.len() as u32;
        self.ids.insert(self.scratch.clone(), id);
        Some((self.epoch, id))
    }
}

impl Default for PairMemo {
    // TRLC-LINKS: REQ-TC-1277, REQ-TC-1300
    /// No checks kept, of no table read yet.
    fn default() -> Self {
        PairMemo {
            generation: u64::MAX,
            packed: Vec::new(),
            units: [Vec::new(), Vec::new()],
            kept: Default::default(),
            halves: Default::default(),
            state: [None, None],
            shared: Default::default(),
        }
    }
}

impl PairMemo {
    // TRLC-LINKS: REQ-TC-1300
    /// Follow the table `mrt`: when its packed set is not the one kept, keep the new one (and
    /// its operand units) and drop the answers of the old.
    fn follow(&mut self, mrt: &Mrt, r: &Rows) {
        if self.generation == mrt.generation() {
            return;
        }
        self.generation = mrt.generation();
        let rows = mrt.rows().iter();
        let now = rows.filter_map(|s| Some((s.mul?, s.alu?)));
        if now.clone().eq(self.packed.iter().copied()) {
            return;
        }
        self.packed.clear();
        self.packed.extend(now);
        self.kept.clear();
        self.halves.clear();
        self.state = [None, None];
        let words = r.val_units.len().div_ceil(64);
        for (half, set) in self.units.iter_mut().enumerate() {
            set.clear();
            set.resize(words, 0);
            let pick = |&(m, a): &(usize, usize)| if half == 0 { m } else { a };
            self.packed
                .iter()
                .map(pick)
                .for_each(|o| mark_units(r, o, set));
        }
    }

    // TRLC-LINKS: REQ-TC-1300
    /// Whether an operand unit of op `o` is one of the packed ops of `half`.
    fn shares(&self, r: &Rows, half: usize, o: usize) -> bool {
        let set = &self.units[half];
        r.cx.g.ops[o].srcs.iter().any(|&v| {
            let u = r.val_units[v];
            set.get(u / 64).is_some_and(|w| w & (1 << (u % 64)) != 0)
        })
    }

    // TRLC-LINKS: REQ-TC-1303
    /// The state of the packed set's ops of `half` in `shared`, looked up once per packed set.
    fn state_of(&mut self, r: &Rows, half: usize) -> Option<(u32, u32)> {
        if let Some(state) = self.state[half] {
            return state;
        }
        let pick = |&(m, a): &(usize, usize)| if half == 0 { m } else { a };
        let ops = self.packed.iter().map(pick);
        let state = self.shared.borrow_mut().find(r.cx, ops);
        self.state[half] = Some(state);
        state
    }

    // TRLC-LINKS: REQ-TC-1300, REQ-TC-1303
    /// `orient`'s check of `half` (`0`: Mul, `1`: Alu) with op `extra` added to the packed
    /// set's ops of the half, kept per multiset of the half's ops (or, when it cannot be, per
    /// packed set) and op; a kept answer counts the effort the check counts.
    fn half(&mut self, r: &Rows, half: usize, extra: usize) -> bool {
        let state = self.state_of(r, half);
        let kept = match state {
            Some((epoch, id)) => {
                let shared = self.shared.borrow();
                let live = shared.epoch == epoch;
                live.then(|| shared.answers.get(&(id, extra)).copied())
                    .flatten()
            }
            None => self.halves.get(&(half, extra)).copied(),
        };
        if let Some(ok) = kept {
            crate::effort::tick(self.packed.len() as u64 + 1);
            return ok;
        }
        let ok = HALF_OPS.with(|ops| {
            let mut ops = ops.take();
            ops.clear();
            let pick = |&(m, a): &(usize, usize)| if half == 0 { m } else { a };
            ops.extend(self.packed.iter().map(pick));
            ops.push(extra);
            let ok = half_ops_consistent(r, &ops);
            HALF_OPS.with(|o| o.replace(ops));
            ok
        });
        match state {
            Some((epoch, id)) => {
                let mut shared = self.shared.borrow_mut();
                if shared.epoch == epoch {
                    shared.answers.insert((id, extra), ok);
                } else {
                    self.state[half] = None;
                }
            }
            None => {
                self.halves.insert((half, extra), ok);
            }
        }
        ok
    }

    // TRLC-LINKS: REQ-TC-912, REQ-TC-1300
    /// `orient::pair_ok_dynamic` of multiply `m` and ALU op `a` from the packed set: the
    /// same answer, the same effort counted.
    fn check(&mut self, r: &Rows, (m, a): (usize, usize)) -> bool {
        if !pair_self_ok(r, (m, a)) {
            return false;
        }
        if self.shares(r, 1, m) || self.shares(r, 0, a) {
            return false;
        }
        if self.shares(r, 0, m) && !self.half(r, 0, m) {
            return false;
        }
        !self.shares(r, 1, a) || self.half(r, 1, a)
    }
}

// TRLC-LINKS: REQ-TC-1300
/// Set the bits of op `o`'s operand units in `set`.
fn mark_units(r: &Rows, o: usize, set: &mut [u64]) {
    for &v in &r.cx.g.ops[o].srcs {
        let u = r.val_units[v];
        set[u / 64] |= 1 << (u % 64);
    }
}

thread_local! {
    /// [`PairMemo::half`]'s list of a half's packed ops, kept between calls.
    static HALF_OPS: std::cell::Cell<Vec<usize>> = const { std::cell::Cell::new(Vec::new()) };
}

/// The hashing of [`PairMemo`]'s pairs: a multiply-rotate of the two numbers (no keys from
/// outside, so no need for a keyed hash).
type PairHashing = std::hash::BuildHasherDefault<PairHash>;

/// [`PairHashing`]'s hasher.
#[derive(Default)]
pub(crate) struct PairHash(u64);

impl std::hash::Hasher for PairHash {
    // TRLC-LINKS: REQ-TC-1277
    fn finish(&self) -> u64 {
        self.0
    }
    // TRLC-LINKS: REQ-TC-1277
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&b| self.write_u64(u64::from(b)));
    }
    // TRLC-LINKS: REQ-TC-1277
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
    // TRLC-LINKS: REQ-TC-1277
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
}

// TRLC-LINKS: REQ-TC-912, REQ-TC-1277, REQ-TC-1300
/// `orient::pair_ok_dynamic`, kept for the table's packed set: a pair checked again while
/// the packed instructions are the same gets the same answer and counts the same effort
/// (REQ-TC-1062), without the check.
pub(crate) fn pair_ok_kept(r: &Rows, (m, a): (usize, usize)) -> bool {
    let mut memo = r.pair_memo.borrow_mut();
    memo.follow(&r.mrt, r);
    let kept = match memo.kept.get(&(m, a)) {
        Some(&(ok, effort)) => {
            crate::effort::tick(effort);
            (ok, effort)
        }
        None => {
            let begin = crate::effort::now();
            let ok = memo.check(r, (m, a));
            let effort = crate::effort::now().wrapping_sub(begin);
            memo.kept.insert((m, a), (ok, effort));
            (ok, effort)
        }
    };
    drop(memo);
    #[cfg(any(test, debug_assertions))]
    assert_eq!(
        kept,
        crate::effort::untracked(|| {
            let begin = crate::effort::now();
            let ok = super::orient::pair_ok_dynamic(r, (m, a));
            (ok, crate::effort::now().wrapping_sub(begin))
        }),
        "the kept packed-pair check of ({m}, {a}) and the check itself"
    );
    kept.0
}

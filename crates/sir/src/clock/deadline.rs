// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Counter deadlines: replacing flip tests of counter compares with one integer deadline
//! test (docs/design/clocking.md section 4 item 1, REQ-TC-935).
//!
//! A guessed float compare qualifies when one side's hot node is `conv i32 -> f32` of a
//! stepping `i32` counter (`Prev(k) + 1`, its reset assumed false) and the other side
//! changes at edges only. Because `float(c + j)` is monotone in `j` and exact on
//! `[-2^24, 2^24]`, the number `J_i` in `[0, 2^24]` of hot iterations for which the
//! compare's truth provably matches its guess can be computed at each edge (before the
//! loop and after every exact iteration).
//!
//! All stepping counters advance in lockstep (+1 per hot iteration), so one integer test
//! covers every qualifying compare: `J* = min_i J_i`, carried word `K_k = (c_k + 1) + J*`,
//! and the hot path checks `D = K_k - next_k > 0`. In 32-bit wrapping arithmetic `c_k`
//! cancels, so `D = J* + 1 - j` stays positive for `1 <= j <= J*` and reaches 0 on
//! iteration `J* + 1`.
//!
//! Nothing here is trusted: [`obligation`] states for any `(c, P, g, on, j)` that
//! `0 <= J_i <= 2^24` and `1 <= j <= J_i && on ==> (float(c + j) CMP P) == g`; a compare
//! whose obligation is not discharged keeps its flip test. On by default whenever the pass
//! is on (`SIR_CLOCK_DEADLINE`; the master switch `SIR_CLOCK=1 SIR_CLOCK_KERNEL=1` is off
//! by default).

use super::expr::{Dag, Id, Key, Node};
use super::freeze::Atom;
use super::table::{self, Eqs, ModeDnf, Ob, Sink};
use crate::ir::*;
use std::collections::BTreeMap;

/// Maximum quiet horizon (exact `f32` integer range limit `2^24`).
pub(crate) const BIG: i64 = 1 << 24;
/// `+2^24` as IEEE-754 binary32 bits.
const BIG_F32: u32 = 0x4B80_0000;
/// `-2^24` as IEEE-754 binary32 bits.
const NEG_BIG_F32: u32 = 0xCB80_0000;

thread_local! {
    /// Whether the plans made on this thread replace qualifying counter flip tests with
    /// an integer deadline; unset: as the environment says.
    static DEADLINE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-935
/// Whether qualifying counter flip tests become an integer deadline: what
/// [`with_deadline`] set, else the setting `SIR_CLOCK_DEADLINE`.
pub(super) fn enabled() -> bool {
    let env = || super::settings::on("SIR_CLOCK_DEADLINE");
    DEADLINE.with(|c| c.get()).unwrap_or_else(env)
}

// TRLC-LINKS: REQ-TC-935
/// Runs `f` with the plans of this thread using counter deadlines (`on`) or not, whatever
/// the environment says.
pub(crate) fn with_deadline<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let prev = DEADLINE.with(|c| c.replace(Some(on)));
    let r = f();
    DEADLINE.with(|c| c.set(prev));
    r
}

/// How a qualifying counter compare tests `float(counter)` against an edge-only side.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CmpKind {
    /// True for `float(counter) cond P`, false for `P cond float(counter)`.
    pub counter_left: bool,
    /// Ordered float comparison condition (`Lt`, `Le`, `Gt`, or `Ge`).
    pub cond: Cond,
}

/// All eight ordered counter-compare shapes (four conditions, counter on either side).
pub const ALL_KINDS: [CmpKind; 8] = [
    CmpKind {
        counter_left: true,
        cond: Cond::Lt,
    },
    CmpKind {
        counter_left: true,
        cond: Cond::Le,
    },
    CmpKind {
        counter_left: true,
        cond: Cond::Gt,
    },
    CmpKind {
        counter_left: true,
        cond: Cond::Ge,
    },
    CmpKind {
        counter_left: false,
        cond: Cond::Lt,
    },
    CmpKind {
        counter_left: false,
        cond: Cond::Le,
    },
    CmpKind {
        counter_left: false,
        cond: Cond::Gt,
    },
    CmpKind {
        counter_left: false,
        cond: Cond::Ge,
    },
];

impl CmpKind {
    // TRLC-LINKS: REQ-TC-935
    /// Whether the compare's truth goes from false to true as the counter increases.
    fn rises(self) -> bool {
        matches!(
            (self.counter_left, self.cond),
            (true, Cond::Gt | Cond::Ge) | (false, Cond::Lt | Cond::Le)
        )
    }
}

// TRLC-LINKS: REQ-TC-935
/// Appends an `i32` constant to `s`.
fn i32_c<S: Sink>(s: &mut S, n: i64) -> S::V {
    s.push((Opcode::Const, Type::I32), Imm::Int(n), vec![])
}

// TRLC-LINKS: REQ-TC-935
/// Appends an `f32` constant with bit pattern `b` to `s`.
fn f32_c<S: Sink>(s: &mut S, b: u32) -> S::V {
    s.push((Opcode::Const, Type::F32), Imm::Int(i64::from(b)), vec![])
}

// TRLC-LINKS: REQ-TC-935
/// Appends a binary `i32` operation to `s`.
fn iop<S: Sink>(s: &mut S, op: Opcode, (a, b): (S::V, S::V)) -> S::V {
    s.push((op, Type::I32), Imm::None, vec![a, b])
}

// TRLC-LINKS: REQ-TC-935
/// Appends a compare with condition `c` to `s`.
fn cmp<S: Sink>(s: &mut S, c: Cond, (a, b): (S::V, S::V)) -> S::V {
    s.push((Opcode::Cmp, Type::I1), Imm::Cond(c), vec![a, b])
}

// TRLC-LINKS: REQ-TC-935
/// Appends an `i32` select to `s`.
fn sel<S: Sink>(s: &mut S, (cond, a, b): (S::V, S::V, S::V)) -> S::V {
    s.push((Opcode::Select, Type::I32), Imm::None, vec![cond, a, b])
}

// TRLC-LINKS: REQ-TC-935
/// Quiet iteration count when `P` lies in `[-2^24, 2^24]` and `c` lies in `[-2^24, 2^24]`:
/// for SHARC truncation `T = trunc(P)`, every such `P` satisfies `T - 1 < P < T + 1`, so
/// `v <= T - 1` guarantees `float(v) < P` and `c >= T` (hence `v >= T + 1`) guarantees
/// `float(v) > P`. Clamped to `[0, u]` where `u = min(2^24, 2^24 - c)` keeps `c + j` exact
/// in `f32`.
fn mid_steps<S: Sink>(s: &mut S, (c, p, stays, u): (S::V, S::V, S::V, S::V)) -> S::V {
    let zero = i32_c(s, 0);
    let one = i32_c(s, 1);
    let t = s.push((Opcode::Conv, Type::I32), Imm::None, vec![p]);
    let tm1 = iop(s, Opcode::Sub, (t, one));
    let past = cmp(s, Cond::Ge, (c, t));
    let j_hi = sel(s, (past, u, zero));
    let diff = iop(s, Opcode::Sub, (tm1, c));
    let pos = iop(s, Opcode::Max, (diff, zero));
    let j_lo = iop(s, Opcode::Min, (pos, u));
    sel(s, (stays, j_hi, j_lo))
}

// TRLC-LINKS: REQ-TC-935
/// The number `J` in `[0, 2^24]` of hot iterations from edge counter `c` whose compare
/// `float(c + j) CMP P` provably equals guess `g` while `on` holds. Returns `2^24` when
/// `!on`, and `0` when `P` is NaN, `c` is outside `[-2^24, 2^24]`, or the compare flips
/// on the first iteration.
pub(crate) fn steps<S: Sink>(
    s: &mut S,
    (c, p, g, on): (S::V, S::V, S::V, S::V),
    kind: CmpKind,
) -> S::V {
    let zero = i32_c(s, 0);
    let big = i32_c(s, BIG);
    let nbig = i32_c(s, -BIG);
    let fbig = f32_c(s, BIG_F32);
    let fnbig = f32_c(s, NEG_BIG_F32);
    let c_lo = cmp(s, Cond::Ge, (c, nbig));
    let c_hi = cmp(s, Cond::Le, (c, big));
    let c_ok = s.push((Opcode::And, Type::I1), Imm::None, vec![c_lo, c_hi]);
    let room = iop(s, Opcode::Sub, (big, c));
    let u = iop(s, Opcode::Min, (big, room));
    let p_hi = cmp(s, Cond::Gt, (p, fbig));
    let p_lo = cmp(s, Cond::Lt, (p, fnbig));
    let p_ge = cmp(s, Cond::Ge, (p, fnbig));
    let p_le = cmp(s, Cond::Le, (p, fbig));
    let p_mid = s.push((Opcode::And, Type::I1), Imm::None, vec![p_ge, p_le]);
    let stays = if kind.rises() {
        g
    } else {
        s.push((Opcode::Not, Type::I1), Imm::None, vec![g])
    };
    let j_mid = mid_steps(s, (c, p, stays, u));
    let j_over = sel(s, (stays, zero, u));
    let j_under = sel(s, (stays, u, zero));
    let j = sel(s, (p_mid, j_mid, zero));
    let j = sel(s, (p_hi, j_over, j));
    let j = sel(s, (p_lo, j_under, j));
    let j = sel(s, (c_ok, j, zero));
    sel(s, (on, j, big))
}

// TRLC-LINKS: REQ-TC-935
/// The proof obligation of counter deadline shape `kind`: for any `(c, P, g, on, j)`,
/// returns 1 when `J` leaves `[0, 2^24]` or when `1 <= j <= J`, `on` holds and
/// `(float(c + j) CMP P) != g`. Discharged when unsatisfiable.
pub fn obligation(kind: CmpKind) -> Function {
    let dag = Dag::default();
    let mut ob = Ob::new(&dag);
    let (c, p, g, on, j) = (
        ob.param(Type::I32),
        ob.param(Type::F32),
        ob.param(Type::I1),
        ob.param(Type::I1),
        ob.param(Type::I32),
    );
    let limit = steps(&mut ob, (c, p, g, on), kind);
    let zero = i32_c(&mut ob, 0);
    let one = i32_c(&mut ob, 1);
    let big = i32_c(&mut ob, BIG);
    let lo = cmp(&mut ob, Cond::Ge, (j, one));
    let hi = cmp(&mut ob, Cond::Le, (j, limit));
    let in_range = ob.push((Opcode::And, Type::I1), Imm::None, vec![lo, hi]);
    let v = iop(&mut ob, Opcode::Add, (c, j));
    let fv = ob.push((Opcode::Conv, Type::F32), Imm::None, vec![v]);
    let args = if kind.counter_left {
        vec![fv, p]
    } else {
        vec![p, fv]
    };
    let truth = ob.push((Opcode::Cmp, Type::I1), Imm::Cond(kind.cond), args);
    let differs = ob.push((Opcode::Xor, Type::I1), Imm::None, vec![truth, g]);
    let active = ob.push((Opcode::And, Type::I1), Imm::None, vec![in_range, on]);
    let viol = ob.push((Opcode::And, Type::I1), Imm::None, vec![active, differs]);
    let neg = cmp(&mut ob, Cond::Lt, (limit, zero));
    let over = cmp(&mut ob, Cond::Gt, (limit, big));
    let oob = ob.push((Opcode::Or, Type::I1), Imm::None, vec![neg, over]);
    let bad = ob.push((Opcode::Or, Type::I1), Imm::None, vec![viol, oob]);
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-935
/// Builds the edge node for `J_i` of a qualifying compare on `(c, p, g, on)` in `dag`.
pub(super) fn edge_steps(
    dag: &mut Dag,
    (c, p, g, on): (Id, Id, Id, &ModeDnf),
    kind: CmpKind,
) -> Id {
    let on = table::mode_cond(&mut Eqs(dag), on);
    steps(&mut Eqs(dag), (c, p, g, on), kind)
}

// TRLC-LINKS: REQ-TC-935
/// Stepping `i32` counters among `stores`: maps each counter's hot next node
/// (`Prev(k) + 1`) to its `Prev(k)` node.
pub(super) fn stepping_counters(dag: &Dag, stores: &BTreeMap<Key, Id>) -> BTreeMap<Id, Id> {
    let mut out = BTreeMap::new();
    for (k, &next) in stores {
        if dag.ty(next) != Type::I32 {
            continue;
        }
        let Some(args) = dag.args_of(next, Opcode::Add) else {
            continue;
        };
        let pick = |p: Id, c: Id| {
            let is_prev = matches!(dag.node(p), Node::Prev(x) if x == k);
            (dag.const_of(c) == Some(1) && dag.ty(p) == Type::I32 && is_prev).then_some(p)
        };
        if let Some(prev) = pick(args[0], args[1]).or_else(|| pick(args[1], args[0])) {
            out.insert(next, prev);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-935
/// Whether guessed compare `cmp` (with `atom`) qualifies for a counter deadline: one side
/// is `conv i32 -> f32` of a stepping counter in `counters`, the other changes at edges
/// only. Returns `(c_prev, p_edge, kind)`.
pub(super) fn qualify(
    dag: &Dag,
    (cmp, atom): (Id, &Atom),
    counters: &BTreeMap<Id, Id>,
) -> Option<(Id, Id, CmpKind)> {
    let (i, args) = dag.as_op(cmp)?;
    let Imm::Cond(cond) = i.imm else { return None };
    let swap = match (i.op, cond) {
        (Opcode::Cmp, Cond::Gt | Cond::Ge) => false,
        (Opcode::Cmp, Cond::Lt | Cond::Le) => true,
        _ => return None,
    };
    let (xe, ye) = if swap {
        (atom.q.1, atom.p.1)
    } else {
        (atom.p.1, atom.q.1)
    };
    let counter_prev = |side: Id| {
        let k = dag.args_of(side, Opcode::Conv)?;
        (dag.ty(side) == Type::F32 && dag.ty(k[0]) == Type::I32)
            .then(|| counters.get(&k[0]).copied())?
    };
    if let (Some(c), Some(p)) = (counter_prev(args[0]), ye) {
        return Some((
            c,
            p,
            CmpKind {
                counter_left: true,
                cond,
            },
        ));
    }
    if let (Some(c), Some(p)) = (counter_prev(args[1]), xe) {
        return Some((
            c,
            p,
            CmpKind {
                counter_left: false,
                cond,
            },
        ));
    }
    None
}

// TRLC-LINKS: REQ-TC-935
/// `SIR_CLOCK_TRACE=2`: the counter deadline obligation `ob` that was not proved, on
/// standard error.
pub(super) fn unproved(ob: &Function) {
    if std::env::var("SIR_CLOCK_TRACE").is_ok_and(|v| v == "2") {
        eprintln!("clock: counter deadline not proved:\n{ob}");
    }
}

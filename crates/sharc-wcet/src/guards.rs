// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Versioning guards (section `.wcet.guards`, README "Guards"): a loop the compiler versioned
//! runs a fast copy when its entry tests hold and the original loop (the fallback) otherwise.
//! When a guard is discharged the edges from its test blocks into its fallback are dropped
//! while the flow graph is built, so the fallback is not charged:
//!
//! - by an assumption, the annotation `guard SYM#K` / `guard SYM#*` (printed with the result);
//! - a `disjoint` guard automatically when the comparison that decides the branch into the
//!   fallback is between pointers into two distinct objects (annotated objects or data
//!   sections, which do not overlap; each pointer's range stays in its object, a README
//!   assumption): `p` against `q`, or the distance `p - q` against a number. The origins are
//!   tracked through the test blocks ([`Track`]): which object a value points into (a pointer
//!   plus or minus numbers), the distance of two pointers, or a number. A pointer into the
//!   analysed call's own frames (a local array: at or below the root's frame pointer at entry,
//!   words that were free stack at entry) is distinct from every annotated object and from
//!   every data section outside the stack: those objects existed at entry and lie outside the
//!   free stack ([`Facts::apart_from_frames`](crate::annot::Facts::apart_from_frames)).
//!
//! Tests decided by the value analysis need no guard: `State::refine` drops infeasible edges.

use crate::image::{Guard, GuardKind};
use crate::state::State;
use crate::val::{Base, Val};
use sharc_isa::compute::{AluOp, Compute};
use sharc_isa::insn::Op;
use sharc_isa::{Insn, Kind};

/// Where a data register's value comes from (a flat lattice).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Origin {
    /// A number (no pointer took part).
    Num,
    /// A pointer into object `b`, moved by numbers; `Ptr(Base::Stack)`: into the stack (a
    /// local object of the analysed call when its value at the comparison says so).
    Ptr(Base),
    /// The distance of a pointer into the first object from one into the second.
    Diff(Base, Base),
    Unknown,
}

impl Origin {
    // TRLC-LINKS: REQ-TC-114
    /// The origin of a value at the start of a test block: an object pointer or a number.
    pub fn of(v: Val) -> Origin {
        match v {
            Val::Int(..) => Origin::Num,
            Val::Rel(b @ (Base::Obj(_) | Base::Sec(_) | Base::Stack), ..) => Origin::Ptr(b),
            _ => Origin::Unknown,
        }
    }

    // TRLC-LINKS: REQ-TC-114
    fn join(self, o: Origin) -> Origin {
        if self == o {
            self
        } else {
            Origin::Unknown
        }
    }

    // TRLC-LINKS: REQ-TC-114
    fn add(self, o: Origin) -> Origin {
        match (self, o) {
            (Origin::Num, x) | (x, Origin::Num) => x,
            _ => Origin::Unknown,
        }
    }

    // TRLC-LINKS: REQ-TC-114
    /// Subtraction of origins whose stack pointers have been verified to lie in the frames.
    fn sub(self, o: Origin) -> Origin {
        match (self, o) {
            (x, Origin::Num) => x,
            (Origin::Ptr(a), Origin::Ptr(b)) => Origin::Diff(a, b),
            _ => Origin::Unknown,
        }
    }

    // TRLC-LINKS: REQ-TC-114
    /// Absolute value preserves numbers and pointer distances (`|p - q|`).
    fn abs(self) -> Origin {
        match self {
            Origin::Num | Origin::Diff(..) => self,
            _ => Origin::Unknown,
        }
    }
}

// TRLC-LINKS: REQ-TC-114
/// Whether bases `a` and `b` denote distinct objects (`Base::Stack` is distinct from `apart` ones).
fn bases_apart((a, b): (Base, Base), apart: &dyn Fn(Base) -> bool) -> bool {
    match (a, b) {
        (Base::Stack, x) | (x, Base::Stack) => x != Base::Stack && apart(x),
        _ => a != b,
    }
}

// TRLC-LINKS: REQ-TC-114
/// Whether comparing `x` with `y` compares two distinct objects' pointers (or their distance
/// with a number); a pointer into the analysed call's frames (`Ptr(Base::Stack)`, checked at
/// the comparison or subtraction) with one into an object `apart` from them.
pub fn distinct((x, y): (Origin, Origin), apart: &dyn Fn(Base) -> bool) -> bool {
    match (x, y) {
        (Origin::Ptr(a), Origin::Ptr(b)) => bases_apart((a, b), apart),
        (Origin::Diff(a, b), Origin::Num) | (Origin::Num, Origin::Diff(a, b)) => {
            bases_apart((a, b), apart)
        }
        _ => false,
    }
}

/// Origins inside a guard's test blocks: per data register, of the operands the ALU flags
/// describe, and of the flags at the last conditional branch on the way.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Track {
    r: [Origin; 16],
    flags: (Origin, Origin),
    decided: (Origin, Origin),
}

const UNKNOWN: (Origin, Origin) = (Origin::Unknown, Origin::Unknown);

impl Track {
    // TRLC-LINKS: REQ-TC-114
    /// At the start of a test block in state `s`.
    pub fn start(s: &State) -> Track {
        Track {
            r: s.r.map(Origin::of),
            flags: UNKNOWN,
            decided: UNKNOWN,
        }
    }

    // TRLC-LINKS: REQ-TC-114
    pub fn join(&self, o: &Track) -> Track {
        let pair = |a: (Origin, Origin), b: (Origin, Origin)| (a.0.join(b.0), a.1.join(b.1));
        Track {
            r: std::array::from_fn(|k| self.r[k].join(o.r[k])),
            flags: pair(self.flags, o.flags),
            decided: pair(self.decided, o.decided),
        }
    }

    // TRLC-LINKS: REQ-TC-114
    /// The comparison deciding a branch into the fallback at `insn`: its own flags for a
    /// conditional branch, else the last conditional branch's.
    pub fn deciding(&self, insn: &Insn) -> (Origin, Origin) {
        if conditional_branch(insn) {
            self.flags
        } else {
            self.decided
        }
    }

    // TRLC-LINKS: REQ-TC-114
    /// After `insn` (`before`/`after`: states before and after `insn`, for frame checks and loads).
    pub fn step(&self, insn: &Insn, (before, after): (&State, &State)) -> Track {
        let mut t = self.clone();
        if conditional_branch(insn) {
            t.decided = t.flags;
        }
        let computed = t.compute(insn, before);
        let loaded = crate::induction::r_writes(insn) & !computed;
        for k in (0..16).filter(|k| loaded >> k & 1 != 0) {
            t.r[k] = Origin::of(after.r[k]);
        }
        if !insn.cond.is_true() {
            // a conditional instruction may not execute: either origin
            for k in 0..16 {
                t.r[k] = t.r[k].join(self.r[k]);
            }
            t.flags = (t.flags.0.join(self.flags.0), t.flags.1.join(self.flags.1));
        }
        t
    }

    // TRLC-LINKS: REQ-TC-114
    /// The compute's effect (`before`: the state before `insn`); the registers it wrote (mask).
    fn compute(&mut self, insn: &Insn, before: &State) -> u16 {
        let c = match insn.op {
            Op::Compute(c) => c,
            Op::Short(s) => s.to_compute(),
            Op::None => return 0,
            Op::ShiftImm(_) => Compute::Invalid(0),
        };
        match c {
            Compute::Nop => 0,
            Compute::Alu { op, rn, rx, ry } => {
                let seen = Seen { before };
                self.alu(op, (rn, rx, ry), &seen)
            }
            _ => {
                // other computes: their results and flags are not tracked
                self.flags = UNKNOWN;
                let w = crate::induction::r_writes(insn);
                for k in (0..16).filter(|k| w >> k & 1 != 0) {
                    self.r[k] = Origin::Unknown;
                }
                w
            }
        }
    }

    // TRLC-LINKS: REQ-TC-114
    fn alu(&mut self, op: AluOp, (rn, rx, ry): (u8, u8, u8), seen: &Seen) -> u16 {
        let (x, y) = (self.r[rx as usize], self.r[ry as usize]);
        let v = match op {
            AluOp::Comp | AluOp::CompU => {
                self.flags = (seen.frame(x, rx), seen.frame(y, ry));
                return 0;
            }
            AluOp::Add => x.add(y),
            AluOp::Sub => seen.frame(x, rx).sub(seen.frame(y, ry)),
            AluOp::Abs => x.abs(),
            AluOp::Pass | AluOp::Inc | AluOp::Dec | AluOp::PassCi | AluOp::PassCiM1 => x,
            _ if (x, y) == (Origin::Num, Origin::Num) => Origin::Num,
            _ => Origin::Unknown,
        };
        self.flags = (v, Origin::Num);
        self.r[rn as usize] = v;
        1 << rn
    }
}

/// The registers' values where a compare or subtraction reads them: the state before the instruction.
struct Seen<'a> {
    before: &'a State,
}

impl Seen<'_> {
    // TRLC-LINKS: REQ-TC-114
    /// Origin `o` of operand register `r`: a stack pointer stays one only when its value is
    /// known to lie at or below the root's frame pointer at entry (offset <= 0 from
    /// [`Base::Stack`]: in the frames of the analysed call, not the caller's arguments).
    fn frame(&self, o: Origin, r: u8) -> Origin {
        if o != Origin::Ptr(Base::Stack) {
            return o;
        }
        let v = self.before.r[r as usize];
        let fresh = matches!(v, Val::Rel(Base::Stack, _, hi) if hi <= 0);
        if fresh {
            o
        } else {
            Origin::Unknown
        }
    }
}

// TRLC-LINKS: REQ-TC-114
fn conditional_branch(insn: &Insn) -> bool {
    matches!(insn.kind, Kind::Branch { .. }) && !insn.cond.is_true()
}

/// A guard of the image with how the annotations discharge it.
#[derive(Clone, Debug)]
pub struct Known {
    pub guard: Guard,
    /// Function (symbol address) the guard belongs to.
    pub func: u32,
    /// A `guard SYM#K` / `SYM#*` annotation assumes it.
    pub assumed: bool,
}

impl Known {
    // TRLC-LINKS: REQ-TC-114
    /// `pc` lies in one of the guard's test blocks.
    pub fn tests(&self, pc: u32) -> bool {
        self.guard.tests.iter().any(|&(a, b)| (a..b).contains(&pc))
    }

    // TRLC-LINKS: REQ-TC-114
    /// The fallback edge from a node in a test block is never taken: assumed, or a disjoint
    /// guard whose deciding comparison is between two distinct objects (`apart`: the objects
    /// apart from the analysed call's frames, see [`distinct`]).
    pub fn discharged(
        &self,
        decided: Option<(Origin, Origin)>,
        apart: &dyn Fn(Base) -> bool,
    ) -> Option<&'static str> {
        if self.assumed {
            return Some("assumed (annotation)");
        }
        let auto =
            self.guard.kind == GuardKind::Disjoint && decided.is_some_and(|d| distinct(d, apart));
        auto.then_some("distinct objects")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-114
    #[test]
    fn origins_of_arithmetic() {
        let (a, b) = (Base::Obj(0), Base::Obj(1));
        let (pa, pb) = (Origin::Ptr(a), Origin::Ptr(b));
        assert_eq!(pa.sub(pb), Origin::Diff(a, b));
        assert_eq!(pa.add(Origin::Num), pa);
        assert_eq!(pa.add(pb), Origin::Unknown);
        assert_eq!(Origin::of(Val::Top), Origin::Unknown);
    }

    /// Every object apart from the frames.
    const APART: &dyn Fn(Base) -> bool = &|_| true;

    // TRLC-LINKS: REQ-TC-114
    #[test]
    fn distinct_objects_compared() {
        let (pa, pb) = (Origin::Ptr(Base::Obj(0)), Origin::Ptr(Base::Sec(1)));
        assert!(distinct((pa, pb), APART));
        assert!(distinct((pa.sub(pb), Origin::Num), APART));
        assert!(!distinct((pa, pa), APART));
        assert!(!distinct((pa.sub(pa), Origin::Num), APART));
    }

    // TRLC-LINKS: REQ-TC-114
    #[test]
    fn unknown_origins_decide_nothing() {
        let pb = Origin::Ptr(Base::Obj(1));
        assert!(!distinct((Origin::Ptr(Base::Obj(0)), Origin::Num), APART));
        assert!(!distinct((Origin::Unknown, pb), APART));
    }

    // TRLC-LINKS: REQ-TC-114
    #[test]
    fn frames_apart_from_objects_outside_the_stack() {
        let stack = Origin::of(Val::Rel(Base::Stack, -40, -8));
        let (obj, sec) = (Origin::Ptr(Base::Obj(1)), Origin::Ptr(Base::Sec(2)));
        assert!(distinct((stack, obj), APART));
        assert!(distinct((sec, stack), APART));
        assert!(!distinct((stack, stack), APART));
        let only_objects: &dyn Fn(Base) -> bool = &|b| matches!(b, Base::Obj(_));
        assert!(!distinct((stack, sec), only_objects));
        assert!(distinct((stack.sub(obj), Origin::Num), only_objects));
        assert!(!distinct((stack.sub(sec), Origin::Num), only_objects));
    }

    // TRLC-LINKS: REQ-TC-114
    #[test]
    fn compared_stack_pointer_must_lie_in_the_frames() {
        let mut s = State::abi_entry();
        s.r[1] = Val::Rel(Base::Stack, -16, -16);
        s.r[2] = Val::Rel(Base::Stack, 1, 1);
        let seen = Seen { before: &s };
        let p = Origin::Ptr(Base::Stack);
        assert_eq!(seen.frame(p, 1), p);
        assert_eq!(seen.frame(p, 2), Origin::Unknown);
        assert_eq!(seen.frame(Origin::Num, 1), Origin::Num);
        let obj = Origin::Ptr(Base::Obj(0));
        let d = seen.frame(p, 1).sub(obj);
        assert_eq!(d, Origin::Diff(Base::Stack, Base::Obj(0)));
        assert_eq!(d.abs(), d);
        assert!(distinct((d, Origin::Num), APART));
        assert!(!distinct((d, Origin::Num), &|_| false));
    }
}

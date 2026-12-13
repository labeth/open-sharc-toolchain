// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Abstract values of 32-bit registers: intervals of the signed value, or an interval offset
//! from a symbolic base (the stack anchor, an annotated object, the return marker).
//!
//! Every operation over-approximates: an interval that could leave the signed 32-bit range
//! becomes [`Val::Top`], so a concrete run's value is always inside the abstract one.

/// Lowest and highest signed 32-bit values.
pub const MIN: i64 = i32::MIN as i64;
pub const MAX: i64 = i32::MAX as i64;

/// Symbolic base of a pointer value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Base {
    /// The analysed root function's frame pointer at entry (I6 = S, I7 = S - 2): every stack
    /// address is relative to it.
    Stack,
    /// Object `k` of the annotations (a pointer argument or a pointer read from memory).
    Obj(u16),
    /// The return-address marker the root function's return jump goes through.
    Ret,
    /// A saved MODE1 value whose PEYEN (bits 0..1) and CBUFEN (bits 2..3) states are packed
    /// (0 No, 1 Yes, 2 Maybe): restoring it restores SIMD and circular-buffer enable.
    Mode1(u8),
    /// Data section `k` of the image: an address taken from a data symbol (offset from the
    /// section start). Assumption: pointer arithmetic stays in that section's memory block.
    Sec(u16),
    /// The caller's value of register `n` (R 0-15, I 16-31, M 32-47) at a call at call depth `d`
    /// (callee summaries; the depth keeps nested calls' placeholders apart).
    EntryR(u8, u8),
    /// The caller's value of stack word `o` at a call.
    EntrySlot(u8, i64),
}

/// An abstract 32-bit value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Val {
    /// Any value.
    Top,
    /// A signed value in `lo..=hi` (both within [`MIN`]..=[`MAX`]).
    Int(i64, i64),
    /// `base + off` with `off` in `lo..=hi`; `lo = i64::MIN` / `hi = i64::MAX` for unbounded.
    Rel(Base, i64, i64),
}

impl Val {
    // TRLC-LINKS: REQ-TC-110
    pub fn int(v: i64) -> Val {
        Val::Int(v, v).norm()
    }
    // TRLC-LINKS: REQ-TC-110
    /// The value of a 32-bit pattern.
    pub fn bits(w: u32) -> Val {
        Val::int(w as i32 as i64)
    }
    // TRLC-LINKS: REQ-TC-110
    pub fn range(lo: i64, hi: i64) -> Val {
        Val::Int(lo, hi).norm()
    }
    // TRLC-LINKS: REQ-TC-110
    fn norm(self) -> Val {
        match self {
            Val::Int(lo, hi) if lo < MIN || hi > MAX || lo > hi => Val::Top,
            v => v,
        }
    }
    // TRLC-LINKS: REQ-TC-110
    /// The single value, if known.
    pub fn konst(self) -> Option<i64> {
        match self {
            Val::Int(a, b) if a == b => Some(a),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-110
    pub fn interval(self) -> Option<(i64, i64)> {
        match self {
            Val::Int(a, b) => Some((a, b)),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-110
    /// Least upper bound.
    pub fn join(self, o: Val) -> Val {
        match (self, o) {
            (a, b) if a == b => a,
            (Val::Int(a, b), Val::Int(c, d)) => Val::Int(a.min(c), b.max(d)),
            (Val::Rel(x, a, b), Val::Rel(y, c, d)) if x == y => Val::Rel(x, a.min(c), b.max(d)),
            _ => Val::Top,
        }
    }
    // ENGMODEL-LINKS: SM-TC-WCET-FIXPOINT, TR-WCETFP-WIDEN, EVT-SM-WCETFP-JOIN, DO-TC-ABSTRACT-STATE
    // TRLC-LINKS: REQ-TC-110, REQ-TC-230
    /// Widening: bounds that moved go to their extremes.
    pub fn widen(self, new: Val) -> Val {
        match (self, new) {
            (Val::Int(a, b), Val::Int(c, d)) => Val::Int(
                if c < a { down(c) } else { a },
                if d > b { up(d) } else { b },
            ),
            (Val::Rel(x, a, b), Val::Rel(y, c, d)) if x == y => Val::Rel(
                x,
                if c < a { i64::MIN } else { a },
                if d > b { i64::MAX } else { b },
            ),
            (a, b) => a.join(b),
        }
    }
    // TRLC-LINKS: REQ-TC-110
    pub fn plus(self, o: Val) -> Val {
        match (self, o) {
            (Val::Int(a, b), Val::Int(c, d)) => Val::Int(a + c, b + d).norm(),
            (Val::Rel(x, a, b), Val::Int(c, d)) | (Val::Int(c, d), Val::Rel(x, a, b)) => {
                Val::Rel(x, sat_add(a, c), sat_add(b, d))
            }
            // a pointer plus an unknown index: same object, unknown offset
            (Val::Rel(x, ..), Val::Top) | (Val::Top, Val::Rel(x, ..)) => {
                Val::Rel(x, i64::MIN, i64::MAX)
            }
            _ => Val::Top,
        }
    }
    // TRLC-LINKS: REQ-TC-110
    pub fn negate(self) -> Val {
        match self {
            Val::Int(a, b) => Val::Int(-b, -a).norm(),
            _ => Val::Top,
        }
    }
    // TRLC-LINKS: REQ-TC-110
    pub fn minus(self, o: Val) -> Val {
        match (self, o) {
            (Val::Rel(x, a, b), Val::Rel(y, c, d)) if x == y => {
                if open_ended(a, b) || open_ended(c, d) {
                    Val::Top
                } else {
                    Val::Int(a - d, b - c).norm()
                }
            }
            (v, Val::Int(c, d)) => v.plus(Val::Int(-d, -c)),
            _ => Val::Top,
        }
    }
    // TRLC-LINKS: REQ-TC-110
    /// Multiplication by a known factor (shifts, scaled indices).
    pub fn times(self, o: Val) -> Val {
        match (self, o) {
            (Val::Int(a, b), Val::Int(c, d)) => {
                let p = [a * c, a * d, b * c, b * d];
                let lo = *p.iter().min().unwrap_or(&0);
                let hi = *p.iter().max().unwrap_or(&0);
                Val::Int(lo, hi).norm()
            }
            _ => Val::Top,
        }
    }
    // TRLC-LINKS: REQ-TC-110
    /// Unsigned interval, when the value is known to be non-negative.
    pub fn unsigned(self) -> Option<(u64, u64)> {
        match self {
            Val::Int(a, b) if a >= 0 => Some((a as u64, b as u64)),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-110
    /// Intersect with a signed range (condition refinement). `None`: the range is empty, the
    /// path cannot be taken.
    pub fn meet(self, lo: i64, hi: i64) -> Option<Val> {
        match self {
            Val::Int(a, b) => {
                let (a, b) = (a.max(lo), b.min(hi));
                (a <= b).then_some(Val::Int(a, b))
            }
            Val::Top => Some(Val::Int(lo.max(MIN), hi.min(MAX)).norm()),
            v => Some(v),
        }
    }
}

/// Widening thresholds: a bound that moves jumps to the next one (sound: the fixpoint
/// iteration goes on to the next threshold if the values grow further), so loop counters and
/// offsets keep room for further arithmetic instead of overflowing to unknown.
const THRESHOLDS: [i64; 7] = [1 << 12, 1 << 16, 1 << 20, 1 << 24, 1 << 28, 1 << 30, MAX];

// TRLC-LINKS: REQ-TC-110
fn up(d: i64) -> i64 {
    THRESHOLDS.iter().copied().find(|&t| t >= d).unwrap_or(MAX)
}

// TRLC-LINKS: REQ-TC-110
fn down(c: i64) -> i64 {
    if c >= 0 {
        return 0;
    }
    THRESHOLDS
        .iter()
        .map(|&t| -t)
        .find(|&t| t <= c)
        .unwrap_or(MIN)
}

// TRLC-LINKS: REQ-TC-110
fn sat_add(a: i64, b: i64) -> i64 {
    if a == i64::MIN || a == i64::MAX {
        a
    } else {
        a.saturating_add(b)
    }
}

// TRLC-LINKS: REQ-TC-110
/// An offset range open at either end.
fn open_ended(a: i64, b: i64) -> bool {
    a == i64::MIN || b == i64::MAX
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-110
    #[test]
    fn arithmetic_is_safe() {
        assert_eq!(Val::int(3).plus(Val::int(4)), Val::int(7));
        assert_eq!(Val::int(MAX).plus(Val::int(1)), Val::Top);
        assert_eq!(
            Val::Rel(Base::Stack, -2, -2).plus(Val::int(-1)),
            Val::Rel(Base::Stack, -3, -3)
        );
        assert_eq!(
            Val::Rel(Base::Stack, 5, 9).minus(Val::Rel(Base::Stack, 1, 1)),
            Val::Int(4, 8)
        );
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-230
    #[test]
    fn widen_meet_times() {
        assert_eq!(Val::Int(0, 3).widen(Val::Int(0, 4)), Val::Int(0, 1 << 12));
        assert_eq!(Val::Int(1, 4).meet(3, 10), Some(Val::Int(3, 4)));
        assert_eq!(Val::Int(1, 2).meet(3, 10), None);
        assert_eq!(Val::Int(-2, 3).times(Val::int(4)), Val::Int(-8, 12));
    }
}

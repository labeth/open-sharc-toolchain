// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-FINISH
//! The volatile accesses of a function keep their number and order from the IR to the last
//! instruction; compilation fails if they do not.
//!
//! Instruction selection gives every memory move of a volatile access its number: the move
//! stands in an instruction with the part [`MI::Vol`]. No pass knows that part as something it
//! may move, drop, repeat or pair, so the instruction is a wall to all of them.
//!
//! [`check`] does not rely on that. It compares the pairs "b can be the next one after a" of the
//! IR with those of the machine code ([`sir::volorder`]), across jumps and hardware loops.
//!
//! [`check_stores`] looks at the plain stores too, in allocated code: where the IR has none
//! between two volatile accesses the machine code has none, but for the stores to the function's
//! own frame. A store that a pass adds to a word of the program could hit a volatile word.

use crate::mir::{Addr, MFunc, Reg, Sys, MI};
use sir::volorder::{pairs_of, Change, Event, Graph, Other, Pairs};
use sir::Function;
use std::collections::BTreeMap;

/// The volatile accesses of a function as its IR has them.
#[derive(Clone, Debug, Default)]
pub struct Order {
    pairs: Pairs,
}

// TRLC-LINKS: REQ-TC-1622
/// The number of the first memory move of each volatile access of `f`, by its place (block,
/// instruction). The other moves of an access of several words follow it.
pub(crate) fn numbers(f: &Function) -> BTreeMap<(usize, usize), u32> {
    let insts = |(b, d): (usize, &sir::BlockData)| {
        let vol = d.insts.iter().enumerate().filter(|(_, i)| i.flags.vol);
        vol.map(|(k, _)| (b, k)).collect::<Vec<_>>()
    };
    let places = f.blocks.iter().enumerate().flat_map(insts);
    places.zip((0..).step_by(PARTS as usize)).collect()
}

/// Numbers of one access: the most memory moves it can need, rounded up.
const PARTS: u32 = 4;

// TRLC-LINKS: REQ-TC-1622
/// The number in `mi`, if it is a move of a volatile access.
fn number_of(mi: &MI) -> Option<u32> {
    match mi {
        MI::Multi(parts) => parts.iter().find_map(number_of),
        MI::Vol(n) => Some(*n),
        _ => None,
    }
}

impl Order {
    // TRLC-LINKS: REQ-TC-1622
    /// The order in `f`, whose selected code is `mf`: that says into how many moves each access
    /// was split.
    pub(crate) fn of(f: &Function, mf: &MFunc) -> Order {
        if !mf.has_volatile {
            return Order::default();
        }
        let mut moves: BTreeMap<u32, u32> = BTreeMap::new();
        for n in mf.insts.iter().filter_map(number_of) {
            let most = moves.entry(n / PARTS).or_default();
            *most = (*most).max(n % PARTS + 1);
        }
        let pairs = pairs_of(f, |access, _| {
            let n = moves.get(&access).copied().unwrap_or(1);
            (0..n).map(|part| access * PARTS + part).collect()
        });
        Order { pairs }
    }
}

// TRLC-LINKS: REQ-TC-1622
/// How the bit instruction `op` changes its register.
fn change(op: &str) -> Change {
    match op {
        "SET" => Change::Set,
        "CLR" => Change::Clear,
        _ => Change::Toggle,
    }
}

// TRLC-LINKS: REQ-TC-1622
/// What `mi` is among the volatile accesses, if it is not one itself.
fn other(mi: &MI) -> Option<Other> {
    let system = |r: &Reg| match r {
        Reg::Sys(s) => s.index(),
        _ => None,
    };
    let other = match mi {
        MI::Bit(op, s, mask) => Other::Bits(change(op), s.index()?, *mask),
        MI::Mov(_, to, from) => match system(from) {
            Some(s) => Other::Read(s),
            None => Other::Write(system(to)?),
        },
        MI::Li(r, _) | MI::Ld(r, ..) => Other::Write(system(r)?),
        MI::Idle => Other::Idle,
        MI::Raw(_) | MI::Asm(_) => Other::Asm,
        _ => return None,
    };
    other.counted()
}

// TRLC-LINKS: REQ-TC-1622
/// Whether `mi` stores to memory other than the function's own frame and arguments.
fn plain_store(mi: &MI) -> bool {
    match mi {
        MI::Multi(parts) => parts.iter().any(plain_store),
        MI::St(_, _, a) | MI::StC(_, _, a) => match a {
            Addr::Slot(..) => false,
            Addr::Abs(..) => true,
            Addr::Off(i, _) | Addr::PostImm(i, _) | Addr::Post(i, _) | Addr::PreM(i, _) => {
                !matches!(i, Reg::I(6 | 7))
            }
        },
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-1622
/// What `mi` is in the check. An indirect jump by M14 through I12 is the return (docs/abi.md).
fn event(mi: &MI) -> Option<Event> {
    match mi {
        MI::Ret | MI::Rti | MI::RestoreRet(_) | MI::JumpInd(Reg::M(14), Reg::I(12), false) => {
            Some(Event::Return)
        }
        _ => number_of(mi)
            .map(Event::Access)
            .or_else(|| other(mi).map(Event::Other))
            .or_else(|| plain_store(mi).then_some(Event::Store)),
    }
}

/// The machine code under the check.
struct Code<'a> {
    insts: &'a [MI],
    labels: BTreeMap<u32, usize>,
    graph: Graph,
}

impl Code<'_> {
    // TRLC-LINKS: REQ-TC-1622
    /// The first instruction from `k` on that is not a marker.
    fn issued(&self, k: usize) -> Option<usize> {
        let marker = |m: &MI| {
            matches!(
                m,
                MI::Label(_) | MI::Loc(..) | MI::Use(_) | MI::Def(_) | MI::LoopEnd(_)
            )
        };
        (k..self.insts.len()).find(|j| !marker(&self.insts[*j]))
    }

    // TRLC-LINKS: REQ-TC-1622
    /// The two instructions in the delay slots of the jump at `k`, on the way to `to`: steps of
    /// their own, since they also run on the way past the jump.
    fn delayed(&mut self, k: usize, to: usize) -> usize {
        let first = self.issued(k + 1);
        let second = first.and_then(|f| self.issued(f + 1));
        let slots = [second, first].into_iter().flatten();
        slots.fold(to, |to, s| self.graph.add(event(&self.insts[s]), vec![to]))
    }

    // TRLC-LINKS: REQ-TC-1622
    /// The steps after instruction `k`.
    fn after(&mut self, k: usize) -> Vec<usize> {
        let next = (k + 1 < self.insts.len()).then_some(k + 1);
        let (to, delayed, falls) = match &self.insts[k] {
            MI::Jump(c, l, db) => (self.labels.get(l).copied(), *db, c.is_some()),
            MI::JumpInd(Reg::M(14), Reg::I(12), true) => (
                Some(self.graph.add(Some(Event::Return), Vec::new())),
                true,
                false,
            ),
            _ => (None, false, true),
        };
        let to = to.map(|t| if delayed { self.delayed(k, t) } else { t });
        to.into_iter().chain(next.filter(|_| falls)).collect()
    }

    // TRLC-LINKS: REQ-TC-1622
    /// The ways back of the hardware loops: from the last instruction, which either has the
    /// loop's label or stands before its [`MI::LoopEnd`], to the first.
    fn close_loops(&mut self) {
        for (k, mi) in self.insts.iter().enumerate() {
            let MI::Do(_, l) = mi else { continue };
            let open = self.insts.iter().position(|m| *m == MI::LoopEnd(*l));
            let end = open.or_else(|| self.issued(*self.labels.get(l)?));
            if let Some(e) = end {
                self.graph.link(e, [k + 1]);
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-1622
/// The pairs of the machine code `mf`.
fn machine_pairs(mf: &MFunc) -> Pairs {
    let labels = mf.insts.iter().enumerate().filter_map(|(k, m)| match m {
        MI::Label(l) => Some((*l, k)),
        _ => None,
    });
    let mut code = Code {
        insts: &mf.insts,
        labels: labels.collect(),
        graph: Graph::default(),
    };
    for mi in &mf.insts {
        code.graph.add(event(mi), Vec::new());
    }
    for k in 0..mf.insts.len() {
        let after = code.after(k);
        code.graph.link(k, after);
    }
    code.close_loops();
    code.graph.pairs()
}

// TRLC-LINKS: REQ-TC-1622
/// The name of the system register with the number `s`.
fn register(s: u32) -> String {
    Sys::from_index(s).map_or_else(|| s.to_string(), Sys::name)
}

// TRLC-LINKS: REQ-TC-1622
/// The text of `o` in an error message.
fn other_name(o: Other) -> String {
    match o {
        Other::Bits(how, s, mask) => format!("{how:?} {} 0x{mask:X}", register(s)),
        Other::Read(s) => format!("the read of {}", register(s)),
        Other::Write(s) => format!("the write of {}", register(s)),
        Other::Idle => "IDLE".into(),
        Other::Asm => "an assembly statement".into(),
    }
}

// TRLC-LINKS: REQ-TC-1622
/// The text of an event in an error message.
fn name(e: Event) -> String {
    match e {
        Event::Start => "the start".into(),
        Event::Access(n) => format!("volatile access {}", n / PARTS + 1),
        Event::Other(o) => other_name(o),
        Event::Store => "a store".into(),
        Event::Return => "the return".into(),
        Event::Wait => "a loop without one".into(),
    }
}

// TRLC-LINKS: REQ-TC-1622
/// Looks for a pair of `mf` that the IR does not have; `stores`: or has only without a store.
fn compare(mf: &MFunc, stores: bool) -> Result<(), String> {
    if !mf.has_volatile {
        return Ok(());
    }
    let known = |a, b, stored| mf.order.pairs.contains(&(a, (b, stored)));
    let mut pairs = machine_pairs(mf).into_iter();
    let strange = pairs.find(|(a, (b, stored))| !known(*a, *b, stores && *stored));
    let Some((a, (b, _))) = strange else {
        return Ok(());
    };
    let with = if known(a, b, false) {
        ", with a store between them that the program does not have"
    } else {
        ""
    };
    Err(format!(
        "{}: volatile accesses are not in the order of the program: after {} comes {}{with}",
        mf.name,
        name(a),
        name(b)
    ))
}

// TRLC-LINKS: REQ-TC-1622
/// Checks the volatile accesses of `mf` (module doc).
pub fn check(mf: &MFunc) -> Result<(), String> {
    compare(mf, false)
}

// TRLC-LINKS: REQ-TC-1622
/// Checks the volatile accesses and the plain stores of `mf`, whose registers are allocated and
/// whose frame is not laid out yet.
pub fn check_stores(mf: &MFunc) -> Result<(), String> {
    compare(mf, true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::Cc;

    const A: Reg = Reg::I(4);

    /// `store.vol`, then a loop with a `load.vol` that ends on its value, then a plain store and
    /// a volatile one.
    const SRC: &str = "func @f(ptr.dm, i32) export {
bb0(%0: ptr.dm, %1: i32):
  store.vol %0, %1
  br bb1()
bb1():
  %2: i32 = load.vol %0
  %3: i32 = const 0
  %4: i1 = cmp.eq %2, %3
  cbr %4, bb1(), bb2()
bb2():
  %5: ptr.dm = ptradd %0, %1
  store %5, %1
  store.vol %0, %1
  ret
}
";

    /// Access `n` of [`SRC`]; the second is the load.
    fn access(n: u32) -> MI {
        let a = Addr::Off(A, 0);
        let m = if n == 1 {
            MI::Ld(Reg::R(4), false, a)
        } else {
            MI::St(Reg::R(4), false, a)
        };
        MI::Multi(vec![m, MI::Vol(n * PARTS)])
    }

    fn plain() -> MI {
        MI::St(Reg::R(4), false, Addr::Off(Reg::I(5), 0))
    }

    /// The code of [`SRC`] as it should be.
    fn code() -> Vec<MI> {
        vec![
            access(0),
            MI::Label(1),
            access(1),
            MI::Jump(Some(Cc::Eq), 1, false),
            plain(),
            access(2),
            MI::Ret,
        ]
    }

    /// [`check`] and [`check_stores`] of `insts` as the code of [`SRC`].
    fn checks(insts: Vec<MI>) -> (bool, bool) {
        let m = sir::text::parse_module(SRC).unwrap();
        let mut mf = MFunc {
            has_volatile: true,
            insts: code(),
            ..Default::default()
        };
        mf.order = Order::of(&m.funcs[0], &mf);
        mf.insts = insts;
        (check(&mf).is_ok(), check_stores(&mf).is_ok())
    }

    // TRLC-LINKS: REQ-TC-1622
    #[test]
    fn the_bits_that_the_compiler_changes_for_itself_are_known() {
        use crate::frame::FAST_ISR_MODE1;
        use crate::mir::{PEYEN, RND32};
        assert_eq!(
            sir::volorder::OWN_MODE1,
            PEYEN | RND32 | 1 << 13 | FAST_ISR_MODE1
        );
    }

    // TRLC-LINKS: REQ-TC-1622
    #[test]
    fn the_code_of_the_program_passes() {
        assert_eq!(checks(code()), (true, true));
    }

    // TRLC-LINKS: REQ-TC-1622
    /// Every pair of instructions swapped that changes the order of two accesses, across the
    /// loop's label and jump too.
    #[test]
    fn swapped_accesses_fail() {
        for (a, b) in [(0, 2), (2, 5), (0, 5), (1, 2), (0, 1), (2, 3)] {
            let mut insts = code();
            insts.swap(a, b);
            assert_eq!(checks(insts), (false, false), "{a} and {b}");
        }
    }

    // TRLC-LINKS: REQ-TC-1622
    #[test]
    fn a_missing_or_repeated_access_fails() {
        for k in [0, 2, 5] {
            let mut insts = code();
            let again = insts[k].clone();
            insts.insert(k, again);
            // The load may follow itself: the loop goes round.
            assert_eq!(checks(insts).0, k == 2, "access {k} twice");
            let mut insts = code();
            insts.remove(k);
            assert_eq!(checks(insts), (false, false), "no access {k}");
        }
    }

    // TRLC-LINKS: REQ-TC-1622
    /// A store that the program does not have between two of its accesses: only for the program's
    /// memory, not for the frame.
    #[test]
    fn an_added_store_fails() {
        let mut insts = code();
        insts.insert(3, plain());
        assert_eq!(checks(insts), (true, false));
        let mut insts = code();
        insts.insert(3, MI::St(Reg::R(4), false, Addr::Slot(0, 0)));
        assert_eq!(checks(insts), (true, true));
    }

    // TRLC-LINKS: REQ-TC-1622
    /// The instructions behind a delayed jump run before its target: an access there is in order
    /// on the way that is taken and on the way past the jump.
    #[test]
    fn an_access_in_a_delay_slot_counts_on_both_ways() {
        let slots = |first: MI, second: MI| {
            let mut insts = code();
            insts[3] = MI::Jump(Some(Cc::Eq), 1, true);
            insts.insert(4, first);
            insts.insert(5, second);
            checks(insts).0
        };
        assert!(slots(MI::Nop, MI::Nop));
        assert!(!slots(access(2), MI::Nop));
        assert!(!slots(MI::Nop, access(0)));
        let back = |db, slot| {
            let mut insts = code();
            insts[6] = MI::JumpInd(Reg::M(14), Reg::I(12), db);
            insts.extend([MI::Nop, slot]);
            checks(insts).0
        };
        assert!(back(true, MI::Nop));
        assert!(!back(true, access(1)));
        assert!(back(false, access(1)));
    }

    // TRLC-LINKS: REQ-TC-1622
    /// The way back of a hardware loop, in both forms: with [`MI::LoopEnd`] and with the label
    /// before the last instruction.
    #[test]
    fn a_hardware_loop_goes_back_to_its_first_instruction() {
        let count = MI::Do(Reg::R(1), 9);
        for body in [
            vec![count.clone(), access(1), MI::LoopEnd(9)],
            vec![count.clone(), MI::Label(9), access(1)],
        ] {
            let mut insts = vec![access(0)];
            insts.extend(body.clone());
            insts.extend([access(2), MI::Ret]);
            assert!(checks(insts.clone()).0);
            // The first access in the loop comes round again.
            insts.swap(0, 1);
            assert!(!checks(insts).0, "{body:?}");
        }
    }
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! The order of the volatile accesses of a function, as pairs "b can be the next one after a".
//!
//! The pairs are taken along all paths, with the start and the return of the function as ends.
//! System registers that the program changes, `idle` and assembly statements stand among the
//! accesses. A loop without an access counts as something that can come next too, so that an access
//! taken out of its loop is seen. A pair that was not there before a pass is an access that is
//! missing, repeated or in another place. A path that a pass has proved impossible may be gone, so
//! there may be fewer pairs than before (docs/translation-validation.md).
//!
//! [`guarded`] compares the pairs before and after the passes on the IR. `sharc-cc` compares those
//! of the IR with those of the machine code. Between them stand only the module passes, inlining
//! and call specialisation, which copy whole bodies.

use crate::{BlockData, Function, Imm, Inst, Opcode, Term};
use std::collections::{BTreeMap, BTreeSet};

/// What the check sees of a path through a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Event {
    Start,
    /// A memory move of a volatile access, by its number.
    Access(u32),
    /// Something else whose place among the volatile accesses the source fixes. It has no number,
    /// so two of a kind are taken for one another.
    Other(Other),
    /// A plain store to memory: noted in passing, the path goes on to the next event.
    Store,
    Return,
    /// A loop without an access in it: the next event may never come.
    Wait,
}

/// What stands among the volatile accesses besides them. System registers have their numbers of
/// `__builtin_sysreg_*`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Other {
    /// The program changes these bits of a system register.
    Bits(Change, u32, u32),
    Read(u32),
    Write(u32),
    Idle,
    /// An assembly statement.
    Asm,
}

/// How a bit instruction changes a system register.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Change {
    Set,
    Clear,
    Toggle,
}

/// MODE1, whose bits the compiler changes for itself too.
const MODE1: u32 = 0;

/// Those bits: SIMD (21), rounding (16), saturation (13) and those of a fast interrupt handler
/// (2, 4 to 7, 10).
pub const OWN_MODE1: u32 = 1 << 21 | 1 << 16 | 1 << 13 | 1 << 10 | 0xf << 4 | 1 << 2;

/// The registers that the compiler never uses for itself but for [`OWN_MODE1`]: MODE1, MODE2,
/// IMASK, IRPTL, LIRPTL, MMASK, FLAGS and IMASKP.
const CONTROL: [u32; 8] = [MODE1, 1, 2, 3, 4, 5, 14, 15];

impl Other {
    // TRLC-LINKS: REQ-TC-1622
    /// This event, unless the compiler makes such ones for itself.
    pub fn counted(self) -> Option<Other> {
        let counts = match self {
            Other::Bits(_, MODE1, mask) => mask & !OWN_MODE1 != 0,
            Other::Bits(_, s, _) | Other::Read(s) | Other::Write(s) => CONTROL.contains(&s),
            Other::Idle | Other::Asm => true,
        };
        counts.then_some(self)
    }

    // TRLC-LINKS: REQ-TC-1622
    /// The intrinsic `i`, whose first constant arguments are `args`.
    fn of_intrinsic(i: &Inst, args: [Option<u32>; 2]) -> Option<Other> {
        let Imm::Name(name) = &i.imm else { return None };
        let other = match name.strip_prefix("sysreg.") {
            Some(how) => Other::of_register(how, args[0]?, args[1])?,
            None if name == "idle" => Other::Idle,
            None if name.starts_with("asm:") || name.starts_with("asmop:") => Other::Asm,
            None => return None,
        };
        other.counted()
    }

    // TRLC-LINKS: REQ-TC-1622
    /// `sysreg.{how}` on register `s`.
    fn of_register(how: &str, s: u32, mask: Option<u32>) -> Option<Other> {
        let change = match how {
            "read" => return Some(Other::Read(s)),
            "write" => return Some(Other::Write(s)),
            "set" => Change::Set,
            "clr" => Change::Clear,
            "tgl" => Change::Toggle,
            _ => return None,
        };
        Some(Other::Bits(change, s, mask?))
    }
}

/// How far the walk of [`Graph::following`] is with a step: `Open` while it is on the present path.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Seen {
    No,
    Open,
    Done,
}

/// What the walk of [`Graph::following`] does next with a step, reached with or without a store.
enum Visit {
    Enter(usize, bool),
    Leave(usize, bool),
}

/// An event that comes next, and whether a plain store comes before it.
pub type Next = (Event, bool);

/// Every pair of an event and what can come next.
pub type Pairs = BTreeSet<(Event, Next)>;

/// The steps of a function: what each step is, and the steps that may follow it. Step 0 is the
/// first.
#[derive(Debug, Default)]
pub struct Graph {
    event: Vec<Option<Event>>,
    next: Vec<Vec<usize>>,
}

impl Graph {
    // TRLC-LINKS: REQ-TC-1622
    pub fn add(&mut self, event: Option<Event>, next: Vec<usize>) -> usize {
        self.event.push(event);
        self.next.push(next);
        self.event.len() - 1
    }

    // TRLC-LINKS: REQ-TC-1622
    /// The steps `to` may follow `step` too.
    pub fn link(&mut self, step: usize, to: impl IntoIterator<Item = usize>) {
        self.next[step].extend(to);
    }

    // TRLC-LINKS: REQ-TC-1622
    /// What can come next on the paths from the steps `from`, and whether with a plain store on
    /// the way.
    fn following(&self, from: &[usize]) -> BTreeSet<Next> {
        let mut out = BTreeSet::new();
        let mut seen: BTreeMap<(usize, bool), Seen> = BTreeMap::new();
        let mut work: Vec<_> = from.iter().map(|k| Visit::Enter(*k, false)).collect();
        while let Some(visit) = work.pop() {
            let (k, stored) = match visit {
                Visit::Enter(k, stored) => (k, stored),
                Visit::Leave(k, stored) => {
                    seen.insert((k, stored), Seen::Done);
                    continue;
                }
            };
            match seen.get(&(k, stored)).unwrap_or(&Seen::No) {
                Seen::No => {}
                Seen::Open => {
                    out.insert((Event::Wait, stored));
                    continue;
                }
                Seen::Done => continue,
            }
            seen.insert((k, stored), Seen::Open);
            work.push(Visit::Leave(k, stored));
            let stored = match self.event[k] {
                None => stored,
                Some(Event::Store) => true,
                Some(e) => {
                    out.insert((e, stored));
                    continue;
                }
            };
            work.extend(self.next[k].iter().map(|n| Visit::Enter(*n, stored)));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-1622
    /// Every pair of an access, or the start, and what can come next.
    pub fn pairs(&self) -> Pairs {
        let after = |e: Event, from: &[usize]| {
            let next = self.following(from).into_iter();
            next.map(move |n| (e, n)).collect::<Vec<_>>()
        };
        let accesses = self.event.iter().zip(&self.next).filter_map(|(e, n)| {
            let access = e.filter(|e| matches!(e, Event::Access(_) | Event::Other(_)))?;
            Some(after(access, n))
        });
        let start = after(Event::Start, &[0]);
        std::iter::once(start).chain(accesses).flatten().collect()
    }
}

// TRLC-LINKS: REQ-TC-1622
/// Whether `f` accesses volatile memory.
pub fn has_volatile(f: &Function) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| i.flags.vol)
}

// TRLC-LINKS: REQ-TC-1622
/// The pairs of `f`. `accesses` gives the numbers of the moves of a volatile access, from the
/// instruction and how many volatile ones stand before it. A pair with a store on the way is there
/// without it too: a pass may drop a plain store.
pub fn pairs_of(f: &Function, accesses: impl Fn(u32, &Inst) -> Vec<u32>) -> Pairs {
    let constants = f.blocks.iter().flat_map(|b| &b.insts);
    let constant: BTreeMap<_, _> = constants
        .filter_map(|i| match (i.op, &i.imm) {
            (Opcode::Const, Imm::Int(n)) => Some((i.result?, *n as u32)),
            _ => None,
        })
        .collect();
    let argument = |i: &Inst, k: usize| constant.get(i.args.get(k)?).copied();
    let mut before = 0;
    let mut events = |i: &Inst| -> Vec<Event> {
        match i.op {
            _ if i.flags.vol => {
                before += 1;
                let numbers = accesses(before - 1, i).into_iter();
                numbers.map(Event::Access).collect()
            }
            Opcode::Store => vec![Event::Store],
            Opcode::Intrin => {
                let other = Other::of_intrinsic(i, [argument(i, 0), argument(i, 1)]);
                other.map(Event::Other).into_iter().collect()
            }
            _ => Vec::new(),
        }
    };
    let mut graph = Graph::default();
    // One step for the start of each block, then the rest of the blocks.
    for _ in &f.blocks {
        graph.add(None, Vec::new());
    }
    for (b, block) in f.blocks.iter().enumerate() {
        let mut last = b;
        let inside = block.insts.iter().flat_map(&mut events);
        for e in inside.collect::<Vec<_>>().into_iter().chain(end_of(block)) {
            let k = graph.add(Some(e), Vec::new());
            graph.link(last, [k]);
            last = k;
        }
        let to = block.term.targets().into_iter();
        graph.link(last, to.map(|t| t.block.0 as usize));
    }
    let mut pairs = graph.pairs();
    let bare: Vec<_> = pairs.iter().map(|(a, (b, _))| (*a, (*b, false))).collect();
    pairs.extend(bare);
    pairs
}

// TRLC-LINKS: REQ-TC-1622
/// The events of the end of a block. Where control never gets to, the code stops: IDLE, again and
/// again.
fn end_of(block: &BlockData) -> Vec<Event> {
    match block.term {
        Term::Ret(_) | Term::Open => vec![Event::Return],
        Term::Unreachable => vec![Event::Other(Other::Idle); 2],
        _ => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-1622
/// The numbers that [`guarded`] gave the volatile accesses of `f`; one that a pass made anew has
/// a number of no access.
fn marked(f: &Function) -> Pairs {
    pairs_of(f, |_, i| match i.imm {
        Imm::Int(n) => vec![n as u32],
        _ => vec![u32::MAX],
    })
}

// TRLC-LINKS: REQ-TC-1622
/// Runs `passes` on `f` and compares its volatile accesses before and after. If they are not in
/// the order of the program any more, `f` gets the reason as [`crate::FuncAttrs::broken`], and
/// `sharc-cc` ends with it as an error.
pub fn guarded(f: &mut Function, passes: impl FnOnce(&mut Function)) {
    if !has_volatile(f) {
        return passes(f);
    }
    let volatile = f.blocks.iter_mut().flat_map(|b| &mut b.insts);
    for (n, i) in (0..).zip(volatile.filter(|i| i.flags.vol)) {
        i.imm = Imm::Int(n);
    }
    let before = marked(f);
    passes(f);
    let wrong = marked(f)
        .into_iter()
        .find(|(a, (b, _))| !before.contains(&(*a, (*b, false))));
    if let Some((a, (b, _))) = wrong {
        f.attrs.broken = Some(format!(
            "volatile accesses are not in the order of the program after the passes on the IR: \
             after {a:?} comes {b:?}"
        ));
    }
    for i in f.blocks.iter_mut().flat_map(|b| &mut b.insts) {
        if i.flags.vol {
            i.imm = Imm::None;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A volatile store, a loop with a volatile load, a plain store, a volatile store.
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

    type Pass<'a> = &'a dyn Fn(&mut Function);

    /// Whether [`guarded`] finds nothing wrong with `pass` on [`SRC`].
    fn keeps(pass: impl FnOnce(&mut Function)) -> bool {
        let mut m = crate::text::parse_module(SRC).unwrap();
        guarded(&mut m.funcs[0], pass);
        let volatile = m.funcs[0].blocks.iter().flat_map(|b| &b.insts);
        assert!(volatile.filter(|i| i.flags.vol).all(|i| i.imm == Imm::None));
        m.funcs[0].attrs.broken.is_none()
    }

    // TRLC-LINKS: REQ-TC-1622
    #[test]
    fn a_pass_may_leave_the_accesses_or_drop_a_plain_store() {
        assert!(keeps(|_| ()));
        assert!(keeps(|f| drop(f.blocks[2].insts.remove(1))));
    }

    // TRLC-LINKS: REQ-TC-1622
    #[test]
    fn a_pass_that_changes_the_accesses_is_found() {
        let again = |f: &mut Function| {
            let store = f.blocks[2].insts[2].clone();
            f.blocks[2].insts.push(store);
        };
        let moved = |f: &mut Function, from: usize, to: usize| {
            let access = f.blocks[from].insts.remove(0);
            f.blocks[to].insts.push(access);
        };
        let passes: [(&str, Pass); 6] = [
            ("removed", &|f| drop(f.blocks[0].insts.remove(0))),
            ("removed in a loop", &|f| drop(f.blocks[1].insts.remove(0))),
            ("repeated", &again),
            ("taken out of its loop", &|f| moved(f, 1, 0)),
            ("put into the loop", &|f| moved(f, 0, 1)),
            ("made anew", &|f| f.blocks[2].insts[2].imm = Imm::None),
        ];
        for (what, pass) in passes {
            assert!(!keeps(pass), "{what}");
        }
    }

    // TRLC-LINKS: REQ-TC-1622
    /// Interrupts off and on around an access are events, the compiler's own changes of MODE1
    /// are not.
    #[test]
    fn a_system_register_is_an_event() {
        let set = Other::Bits(Change::Set, 2, 1);
        assert_eq!(set.counted(), Some(set));
        let clear = Other::Bits(Change::Clear, MODE1, 1 << 12);
        assert_eq!(clear.counted(), Some(clear));
        assert_eq!(Other::Bits(Change::Set, MODE1, 1 << 21).counted(), None);
        assert_eq!(Other::Read(8).counted(), None);
    }
}

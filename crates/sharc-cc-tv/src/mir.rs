// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Validation of the backend's layout steps on machine IR (`peep::pack`,
//! `bundle::finalize`, `peep::fill_delay_slots`, `peep::finish_loops`), with the `mirsim`
//! control semantics and its parallel semantics of multifunction instructions.
//!
//! These steps move instructions into delay slots, insert NOPs and place hardware-loop end
//! labels; they never change what a data instruction computes, but they may move one past
//! another independent instruction. So the check abstracts every data instruction into
//! uninterpreted functions keyed by its exact assembly text: each resource it writes gets
//! `f(text, resource)(inputs)` of the values of everything it reads (`MI::defs_uses`, plus
//! the implicit resources below, and every written resource, since a write may be partial
//! or conditional). `NOP` is the identity. Two independent instructions give the same
//! values in either order; dependent ones do not.
//!
//! Resources: every register (a data register stands for its PEx/PEy pair), MR registers,
//! the B/L registers of an index register a DAG operation updates (circular buffers), the
//! ALU/multiplier status (`ASTAT`/`STKY`: written and read by every computation, read by
//! conditional instructions), the mode registers (`MODE1`, `MODE2` and the other system
//! registers: read by every computation and memory access, for rounding, saturation, SIMD
//! and circular buffering), and memory (read by loads, read and written by stores). Calls,
//! inline and verbatim assembly, `RFRAME`, `BIT` operations, SIMD region changes and status
//! pushes are barriers: they read and write everything. Branch conditions are uninterpreted
//! predicates of the status value (`EQ` and `NE` are each other's negation, and so on); a
//! DO trip count is an uninterpreted value of the count register's value.
//!
//! The proof explores the product of both programs: each step runs both sides until the
//! program counter leaves the straight line (a taken branch arrives, a loop goes back) or the
//! function returns, under one shared
//! choice of condition values and trip counts (1..=k, or "more than k", which later counts
//! down from k, so every trip count is covered). A side that reaches the start of a loop or the
//! end of its round later than the other finds the same answer there ([`Trips`]). Whenever the
//! two abstract states are equal they are renamed to one canonical state, so the explored state
//! space stays finite for correct steps. Any choice of the places where a step ends gives a
//! right answer, but the states are only equal when both sides stop at the same places. Where
//! that fails (code moved out of line, so that one side jumps where the other goes straight on),
//! a second run ends the steps at the labels that both programs have ([`meeting_places`]). At
//! the returns both states must be equal (every register, memory, status
//! and mode). A run where they differ is a counterexample: the choices on the way are its
//! inputs, and the differing values show the instructions involved. The result covers all
//! inputs and trip counts.
//!
//! Control semantics follow `mirsim::Sim::run`: delayed branches execute two more
//! instructions; a DO pushes (first body instruction, end, count) and the loop closes when
//! the instruction at the end address executes with no branch taken or pending; a branch
//! out of a body does not pop the loop stack (6 deep, PGR 4-46). Before `finish_loops`, the
//! `LoopEnd(l)` pseudo marks the end: reaching it (falling through, or branching to a label
//! just before it) closes the loop. The ABI return `JUMP (M14, I12) (DB)` ends a run after
//! its delay slots; `JUMP (M13, Ix) (DB)` is an indirect call (a barrier). A return address
//! a call pushes (`DM(I7, M7) = PC`) counts as the same value on both sides: returning
//! after the call sequence is the control fact being checked, not the code address.

use sharc_cc::mir::{Addr, Cc, Comp, MFunc, Op1, Op2, Reg, Sys, MI};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

/// Jump target standing for the function return.
const RET: usize = usize::MAX;
/// Hardware loop stack depth (PGR 4-46).
const LOOP_STACK: usize = 6;

/// Outcome of one check.
#[derive(Debug, Clone)]
pub enum MirVerdict {
    Proven,
    Counterexample(String),
    /// A difference on a path whose loop decisions the two sides took apart: it may be one that
    /// no run takes, or a fault.
    Unconfirmed(String),
    /// Not decided: a limit reached. No difference was found.
    Unknown(String),
}

impl MirVerdict {
    // TRLC-LINKS: REQ-TC-100
    /// Whether this is an answer: right, or wrong.
    fn decided(&self) -> bool {
        matches!(self, MirVerdict::Proven | MirVerdict::Counterexample(_))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
enum Res {
    Reg(Reg),
    /// PEy secondary data register `S0..S15` (separated from PEx `Reg::R(n)`).
    SReg(u8),
    /// ALU status (AZ, AN, AC, AV, ..., the bits EQ/LT/LE/AC/AV test).
    Flags,
    /// PEy ALU status (`ASTATy`/`STKYy`).
    SFlags,
    /// Shifter status (SZ).
    ShiftFlags,
    /// PEy shifter status (`ASTATy` SZ).
    SShiftFlags,
    Mode,
    Mem,
}

// TRLC-LINKS: REQ-TC-662
fn is_pey_res(r: &Res) -> bool {
    matches!(r, Res::SReg(_) | Res::SFlags | Res::SShiftFlags)
}

// TRLC-LINKS: REQ-TC-662
fn pey_res(r: Res) -> Res {
    match r {
        Res::Reg(Reg::R(n)) => Res::SReg(n),
        Res::Flags => Res::SFlags,
        Res::ShiftFlags => Res::SShiftFlags,
        other => other,
    }
}

type Tid = u32;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Node {
    /// A resource's value in the canonical start state.
    Base(Res),
    /// A resource's value after a barrier (`Epoch` term).
    Pre(Res, Tid),
    /// The value an instruction (by text) writes to a resource, of its inputs.
    App(u32, Res, Vec<Tid>),
    /// The machine state after a barrier instruction.
    /// The machine state after a barrier: its text, the written resources before it, and
    /// the previous barrier.
    Epoch(u32, Vec<(Res, Tid)>, Option<Tid>),
    /// Memory after a store (by text) at an address (base value and offset, if known) of
    /// the stored inputs, on top of the previous memory.
    Store(u32, Option<Desc>, Vec<Tid>, Tid),
    /// A symbol's address.
    Sym(u32),
    /// A canonical register value known to address within global symbol `u32` (finite across
    /// loop iterations in [`canonical`]).
    InSym(u32, Res),
    /// An address plus a constant: `Ib = MODIFY(Ia, c)` with no circular buffer on either
    /// (L = 0), so the address arithmetic is linear.
    Shift(Tid, i64),
    /// An access base inside the scopes (text id of their list) of exclusive home words
    /// (sharc_cc::spillhome::Exclusive).
    Scoped(u32, Tid),
    /// An exclusive home word: base value, offset, scope (`u32::MAX`: the whole function) and
    /// whether no other access reads it either.
    Excl(Tid, i64, u32, bool),
}

/// A memory access's address: base value, offset, and how many words it touches (two in
/// SIMD mode or for a complement access, PGR 6-27).
type Desc = (Tid, i64, i64);

/// The offset of a [`Desc`] whose base is known but not its offset (`DM(Mx, Ix)`).
const UNKNOWN: i64 = i64::MIN;

#[derive(Default)]
struct Terms {
    nodes: Vec<Node>,
    map: HashMap<Node, Tid>,
    texts: Vec<String>,
    text_id: HashMap<String, u32>,
    /// Both functions keep their stack frame private ([`frame_private`]).
    private: bool,
    /// How many words above the stack pointer at the function's entry the frame pointer I6
    /// lies ([`entry_frame`]): stack-pointer words up to there are the own frame.
    entry_frame: i64,
    /// [`frame_derived`] of the values asked so far.
    derived: std::cell::RefCell<HashMap<Tid, bool>>,
    /// [`visible`] results by memory and address.
    seen: HashMap<(Tid, Option<Desc>), Tid>,
}

impl Terms {
    // TRLC-LINKS: REQ-TC-100
    fn mk(&mut self, n: Node) -> Tid {
        if let Some(t) = self.map.get(&n) {
            return *t;
        }
        let t = self.nodes.len() as Tid;
        self.nodes.push(n.clone());
        self.map.insert(n, t);
        t
    }
    // TRLC-LINKS: REQ-TC-100
    fn text(&mut self, s: &str) -> u32 {
        if let Some(x) = self.text_id.get(s) {
            return *x;
        }
        let x = self.texts.len() as u32;
        self.texts.push(s.to_string());
        self.text_id.insert(s.to_string(), x);
        x
    }
    // TRLC-LINKS: REQ-TC-100
    fn show(&self, t: Tid, depth: u32) -> String {
        if depth > 3 {
            return "..".into();
        }
        match &self.nodes[t as usize] {
            Node::Base(r) => format!("{:?}0", r),
            Node::Pre(r, e) => format!("{:?} {}", r, self.show(*e, depth + 1)),
            Node::App(x, r, a) => self.show_app((*x, *r, a), depth),
            Node::Shift(x, c) => format!("{} + {}", self.show(*x, depth + 1), c),
            n => self.show_named(n),
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// A value shown by the text of what made it: a barrier, a store, a symbol.
    fn show_named(&self, n: &Node) -> String {
        match n {
            Node::Epoch(x, ..) => format!("after `{}`", self.texts[*x as usize]),
            Node::Store(x, _, _, _) => format!("memory after `{}`", self.texts[*x as usize]),
            Node::Sym(x) => self.texts[*x as usize].clone(),
            Node::InSym(x, r) => format!("{}@{:?}", self.texts[*x as usize], r),
            _ => String::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// An application: `[text]resource(arguments)`.
    fn show_app(&self, (x, r, a): (u32, Res, &[Tid]), depth: u32) -> String {
        let args: Vec<String> = a.iter().map(|y| self.show(*y, depth + 1)).collect();
        format!("[{}]{:?}({})", self.texts[x as usize], r, args.join(", "))
    }
}

/// The abstract machine state of one side: written resources, and the last barrier.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
struct Data {
    regs: BTreeMap<Res, Tid>,
    epoch: Option<Tid>,
    simd: Simd,
    /// Index registers whose L register may be non-zero (circular buffers): written in the
    /// function (other than with 0), or unknown after assembly; also I0 and I8 once
    /// bit-reversed addressing may be on ([`may_bit_reverse`]). Empty at entry and kept
    /// across calls (docs/abi.md: every L register is 0 at calls and function boundaries).
    circ: u16,
}

/// Whether SIMD mode (MODE1 PEYEN) is on: off at function entry and at calls (docs/abi.md).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
enum Simd {
    #[default]
    Off,
    On,
    Unknown,
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-332
/// The SIMD mode after `mi` (`now`: before it): region switches and `BIT` operations on
/// PEYEN set it; assembly, status pops and MODE1 writes make it unknown.
fn simd_after(mi: &MI, now: Simd) -> Simd {
    use sharc_cc::mir::PEYEN;
    match mi {
        MI::SimdOn(..) => Simd::On,
        MI::SimdOff(_) => Simd::Off,
        MI::Bit(op, Sys::Mode1, m) if m & PEYEN != 0 => bit_simd(op),
        MI::Raw(_) | MI::Asm(_) | MI::PopSts | MI::Rti | MI::Mov(_, Reg::Sys(Sys::Mode1), _) => {
            Simd::Unknown
        }
        _ => now,
    }
}

// TRLC-LINKS: REQ-TC-332
/// The SIMD mode after a `BIT op MODE1 PEYEN`.
fn bit_simd(op: &str) -> Simd {
    match op {
        "SET" => Simd::On,
        "CLR" => Simd::Off,
        _ => Simd::Unknown,
    }
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-334, REQ-TC-388, REQ-TC-463
/// `mi` reads the registers `w` only as the base of an address (an immediate offset, or a
/// post-modify step of a frame stream, crate::fstream), and does not store one of them
/// (writing one, from anything else, only replaces what it held).
fn only_addresses(mi: &MI, w: &BTreeSet<Reg>) -> bool {
    let (_, u) = mi.defs_uses();
    if !u.iter().any(|r| w.contains(r)) {
        return true;
    }
    let base = |a: &Addr| match a {
        Addr::Off(b, _) | Addr::PostImm(b, _) | Addr::Post(b, _) => w.contains(b),
        _ => false,
    };
    match mi {
        MI::Ld(_, _, a) | MI::LdC(_, _, a) => base(a),
        MI::St(x, _, a) | MI::StC(x, _, a) => base(a) && !w.contains(x),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-334
/// `mi` may turn on bit-reversed addressing of I0 or I8 (MODE1 BR0, BR8; off at function
/// entry, docs/abi.md): a `BIT SET`/`TGL` of those bits, a MODE1 write or a status pop. A
/// post-modify through such a register is not linear.
fn may_bit_reverse(mi: &MI) -> bool {
    const BR: u32 = 0b11; // MODE1 BR8 (bit 0), BR0 (bit 1)
    let one = |m: &MI| match m {
        MI::Bit(op, Sys::Mode1, bits) => bits & BR != 0 && *op != "CLR",
        MI::PopSts | MI::Rti => true,
        m => m.defs_uses().0.contains(&Reg::Sys(Sys::Mode1)),
    };
    match mi {
        MI::Multi(v) => v.iter().any(one),
        m => one(m),
    }
}

// TRLC-LINKS: REQ-TC-334
/// The index registers whose L register may be non-zero after `mi` (`now`: before it):
/// writes of L registers (but `Ln = 0`) add theirs, assembly all.
fn circ_after(mi: &MI, now: u16) -> u16 {
    if matches!(mi, MI::Raw(_) | MI::Asm(_)) {
        return u16::MAX;
    }
    if may_bit_reverse(mi) {
        return now | 1 << 0 | 1 << 8;
    }
    let zero = |m: &MI| matches!(m, MI::Li(_, sharc_cc::mir::Imm::Num(0)));
    let ps: &[MI] = match mi {
        MI::Multi(v) => v,
        m => std::slice::from_ref(m),
    };
    let writes = ps.iter().flat_map(|p| {
        p.defs_uses()
            .0
            .into_iter()
            .filter_map(|r| match r {
                Reg::Sys(Sys::L(n)) => Some((n, zero(p))),
                _ => None,
            })
            .collect::<Vec<_>>()
    });
    writes.fold(now, |c, (n, z)| if z { c & !(1 << n) } else { c | 1 << n })
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-332, REQ-TC-388
/// Whether the stack frame of `f` is private: no assembly, and no instruction copies the
/// frame or stack pointer (I6, I7) or an address derived from them anywhere else (a
/// register, memory), so no other pointer reaches the frame's words. Frame windows
/// (`Iw = MODIFY(I6/I7 or a window, c)`: linear, so they stay frame addresses through
/// [`canonical`]) only address memory; a window register may be given any other value (it
/// replaces the frame address). The straight-line prologue runs once from the entry state,
/// where only I6 and I7 hold frame addresses: there a window register's value from the
/// caller may be saved ([`prologue_private`]).
fn frame_private(f: &MFunc) -> bool {
    let all: Vec<MI> = f.insts.iter().flat_map(parts).collect();
    let windows: BTreeSet<Reg> = all
        .iter()
        .filter_map(|m| match m {
            MI::Modify(d, s, _) if framey(s) && !framey(d) => Some(*d),
            _ => None,
        })
        .collect();
    let k = all.iter().position(ends_prologue).unwrap_or(all.len());
    let rest_ok = all[k..].iter().all(|m| keeps_frame(m, &windows));
    rest_ok && prologue_private(&all[..k], &windows)
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-388
/// The frame or stack pointer.
fn framey(r: &Reg) -> bool {
    matches!(r, Reg::I(6 | 7))
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-388
/// The parts of an instruction (those of a multifunction instruction).
fn parts(m: &MI) -> Vec<MI> {
    match m {
        MI::Multi(v) => v.clone(),
        m => vec![m.clone()],
    }
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-388
/// The first instruction after the straight-line prologue: a label, branch, loop, call or
/// return.
fn ends_prologue(m: &MI) -> bool {
    matches!(
        m,
        MI::Label(_)
            | MI::Jump(..)
            | MI::JumpInd(..)
            | MI::Do(..)
            | MI::LoopEnd(_)
            | MI::Call(_)
            | MI::CallInd(_)
            | MI::Ret
            | MI::Rti
    )
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-388
/// `m` keeps frame addresses in I6, I7 and the window registers `w`, and uses those only as
/// address bases: a window is made or stepped by MODIFY of a frame address, the frame
/// pointers are copied only into each other, and none of them is stored.
fn keeps_frame(m: &MI, w: &BTreeSet<Reg>) -> bool {
    let holds = |r: &Reg| framey(r) || w.contains(r);
    match m {
        MI::Raw(_) | MI::Asm(_) | MI::SlotAddr(..) => false,
        MI::Modify(d, s, _) if holds(s) => holds(d),
        MI::Mov(_, d, s) | MI::ModifyM(d, s, _) if holds(s) => framey(s) && framey(d),
        MI::St(s, ..) | MI::StC(s, ..) if holds(s) => false,
        m => only_addresses(m, w),
    }
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-388
/// The straight-line prologue `code` keeps the frame private, tracking which window
/// registers hold a frame address so far (none at the entry): before a register gets one,
/// its caller's value may be copied (saved).
fn prologue_private(code: &[MI], w: &BTreeSet<Reg>) -> bool {
    let mut now: BTreeSet<Reg> = BTreeSet::new();
    for m in code {
        let made = match m {
            MI::Modify(d, s, _) if w.contains(d) && (framey(s) || now.contains(s)) => Some(*d),
            _ => None,
        };
        let mut holding = now.clone();
        holding.extend(made);
        if !keeps_frame(m, &holding) {
            return false;
        }
        let (d, _) = m.defs_uses();
        for r in d.iter().filter(|r| w.contains(r)) {
            now.remove(r);
        }
        now.extend(made);
    }
    true
}

impl Data {
    // TRLC-LINKS: REQ-TC-100
    fn get(&self, t: &mut Terms, r: Res) -> Tid {
        if let Some(v) = self.regs.get(&r) {
            return *v;
        }
        match self.epoch {
            None => t.mk(Node::Base(r)),
            Some(e) => t.mk(Node::Pre(r, e)),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct Ctl {
    pc: usize,
    /// The instruction at `pc` ran as a data step; its bookkeeping is still to do.
    post: bool,
    pending: Option<(usize, u32)>,
    /// (first body index, end index, remaining trips (0 = more than k), count value)
    loops: Vec<(usize, usize, u32, Tid)>,
    done: bool,
}

/// Decisions within one product step, keyed by the values they depend on (branch conditions
/// carry over to later steps: [`Kept`]).
#[derive(Clone, Default, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
struct Dec {
    cond: BTreeMap<(&'static str, Tid), bool>,
    count: BTreeMap<Tid, u32>,
    more: BTreeMap<LoopKey, bool>,
}

enum Adv {
    Step(Ctl, Data),
    NeedCond(&'static str, Tid),
    NeedCount(Tid),
    NeedMore(LoopKey),
    Fail(String),
}

/// The hardware loops on one level of the loop stack that read one count value.
type LoopKey = (Tid, usize);

/// What a side did at a hardware loop.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum LoopEvent {
    /// It started the loop with this trip count (0 = more than k).
    Start(u32),
    /// At the end of a round with more than k trips left: whether more than k still are.
    More(bool),
}

/// The loop events of one [`LoopKey`] that one side has met and the other not yet.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
struct Lead {
    /// The side that is ahead (0 the original, 1 the transformed function).
    side: usize,
    events: VecDeque<LoopEvent>,
    /// The sides met different events: nothing links their loops any more.
    lost: bool,
}

/// The trip decisions one side has used before the other. Each side starts the loops of a
/// key and ends their rounds in some order; while the two orders agree, equal positions are
/// the same round of a loop with the same count, so the side behind must find the answers of
/// the side ahead. (A layout that moves a loop's exit makes one side reach the end of a
/// round a control step later.)
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
struct Trips(BTreeMap<LoopKey, Lead>);

impl Trips {
    // TRLC-LINKS: REQ-TC-100
    /// The next event of `key` for `side`, if the other side has met it already.
    fn known(&self, side: usize, key: LoopKey) -> Option<LoopEvent> {
        let lead = self.0.get(&key).filter(|l| l.side != side)?;
        lead.events.front().copied()
    }

    // TRLC-LINKS: REQ-TC-100
    /// `side` meets `event`: the side behind takes it off the list, the side ahead adds to it.
    fn meet(&mut self, side: usize, (key, event): (LoopKey, LoopEvent)) {
        let lead = self.0.entry(key).or_default();
        if lead.lost {
            return;
        }
        if lead.events.is_empty() || lead.side == side {
            lead.side = side;
            lead.events.push_back(event);
            return;
        }
        if lead.events.pop_front() != Some(event) {
            lead.events.clear();
            lead.lost = true;
        } else if lead.events.is_empty() {
            self.0.remove(&key);
        }
    }

    // TRLC-LINKS: REQ-TC-100
    fn lost(&self) -> bool {
        self.0.values().any(|l| l.lost)
    }

    // TRLC-LINKS: REQ-TC-100
    /// Whether one side has started a loop that the other has not: its count value must keep
    /// its name until the other side reads it.
    fn started_apart(&self) -> bool {
        let start = |e: &LoopEvent| matches!(e, LoopEvent::Start(_));
        self.0.values().any(|l| l.events.iter().any(start))
    }
}

/// All 18 PEy resource bits (`S0..S15`, `SFlags`, `SShiftFlags`).
const PEY_ALL: u32 = (1 << 18) - 1;

struct Prog {
    name: String,
    interrupt: bool,
    insts: Vec<MI>,
    labels: HashMap<u32, usize>,
    loop_ends: HashMap<u32, usize>,
    /// The exclusive home words at each instruction (sharc_cc::spillhome::ExclusiveIndex).
    excl: Vec<ExclAt>,
    /// Conservative bitmask of PEy resources (`S0..S15`, `SFlags`, `SShiftFlags`) live on
    /// entry to each instruction.
    pey_live: Vec<u32>,
    /// The instructions before which a step ends, however the run gets there, beside every way
    /// back; `None`: wherever a jump arrives.
    meet: Option<HashSet<usize>>,
}

impl Prog {
    // TRLC-LINKS: REQ-TC-100
    /// Whether a step ends when the run goes on at `next` after the instruction at `pc`.
    fn step_ends(&self, pc: usize, next: usize) -> bool {
        match &self.meet {
            Some(places) => next <= pc || places.contains(&next),
            None => next != pc + 1,
        }
    }

    // TRLC-LINKS: REQ-TC-662
    fn pey_live_at(&self, pc: usize) -> u32 {
        self.pey_live.get(pc).copied().unwrap_or(PEY_ALL)
    }
}

/// Exclusive home words at an instruction: (base, offset) with (`loads`, scope).
type ExclAt = BTreeMap<(Reg, i32), (bool, Option<u32>)>;

// TRLC-LINKS: REQ-TC-100
/// `mi` without the mark of a volatile access: for this check it is an access like any other.
/// So this check does not see two volatile accesses to different words change places. That is
/// the subject of `sharc_cc::volorder::check`, which every compilation runs after the last pass
/// and whose tests swap two such accesses.
fn unmarked(mi: &MI) -> MI {
    let MI::Multi(parts) = mi else {
        return mi.clone();
    };
    let kept = parts.iter().filter(|p| !matches!(p, MI::Vol(_)));
    match kept.cloned().collect::<Vec<_>>() {
        one if one.len() == 1 => one[0].clone(),
        more => MI::Multi(more),
    }
}

// TRLC-LINKS: REQ-TC-100
fn prog(f: &MFunc) -> Prog {
    let mut insts = Vec::new();
    let mut labels = HashMap::new();
    let mut loop_ends = HashMap::new();
    for mi in &f.insts {
        match mi {
            MI::Label(l) => {
                labels.insert(*l, insts.len());
            }
            MI::Use(_) | MI::Def(_) | MI::Loc(..) => {}
            MI::LoopEnd(l) => {
                loop_ends.insert(*l, insts.len());
                insts.push(mi.clone());
            }
            m => insts.push(unmarked(m)),
        }
    }
    linkage_first(&mut insts);
    let interrupt = f.interrupt || f.fast_interrupt;
    let pey_live = compute_pey_live(&insts, &labels, interrupt);
    Prog {
        name: f.name.clone(),
        interrupt,
        insts,
        labels,
        loop_ends,
        excl: excl_of(f),
        pey_live,
        meet: None,
    }
}

// TRLC-LINKS: REQ-TC-100
/// Sets the places of both programs ([`Prog::meet`]) at the labels that both have. A label
/// before a plain jump is none: the other program may jump straight to where that one leads.
fn meeting_places(pb: &mut Prog, pa: &mut Prog) {
    let own = |p: &Prog| -> BTreeSet<u32> {
        let hop = |at: &usize| matches!(p.insts.get(*at), Some(MI::Jump(None, _, false)));
        let labels = p.labels.iter().filter(|(_, at)| !hop(at));
        labels.map(|(l, _)| *l).collect()
    };
    let both = &own(pb) & &own(pa);
    for p in [pb, pa] {
        p.meet = Some(both.iter().map(|l| p.labels[l]).collect());
    }
}

// TRLC-LINKS: REQ-TC-662
/// Conservative backward liveness of PEy resources (`S0..S15`, `SFlags`, `SShiftFlags`)
/// over `insts`: returns `PEY_ALL` inside SIMD regions, unknown modes, or interrupt handlers.
fn compute_pey_live(insts: &[MI], labels: &HashMap<u32, usize>, interrupt: bool) -> Vec<u32> {
    let n = insts.len();
    if interrupt || n == 0 {
        return vec![PEY_ALL; n];
    }
    let effects = pey_effects(insts);
    let succs = pey_succs(insts, labels);
    let mut live_in = vec![0u32; n];
    while pey_live_round(&succs, &effects, &mut live_in) {}
    live_in
}

// TRLC-LINKS: REQ-TC-662
fn pey_live_round(
    succs: &[Vec<Option<usize>>],
    effects: &[(u32, u32)],
    live_in: &mut [u32],
) -> bool {
    let mut changed = false;
    for i in (0..succs.len()).rev() {
        let out = succs[i]
            .iter()
            .fold(0u32, |acc, &s| acc | s.map_or(PEY_ALL, |j| live_in[j]));
        let (gen, kill) = effects[i];
        let inp = gen | (out & !kill);
        if inp != live_in[i] {
            live_in[i] = inp;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-662
fn pey_effects(insts: &[MI]) -> Vec<(u32, u32)> {
    let mut simd = Simd::Off;
    insts
        .iter()
        .map(|mi| {
            let eff = pey_inst_effect(mi, simd);
            simd = pey_simd_step(mi, simd);
            eff
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-662
fn pey_simd_step(mi: &MI, cur: Simd) -> Simd {
    match mi {
        MI::SimdOn(_, extra) if mode_only(mi) && *extra & !0x3F_FFFF == 0 => Simd::On,
        MI::SimdOff(_) if mode_only(mi) => Simd::Off,
        _ => simd_after(mi, cur),
    }
}

// TRLC-LINKS: REQ-TC-662
fn pey_inst_effect(mi: &MI, simd: Simd) -> (u32, u32) {
    match simd {
        Simd::Unknown => (PEY_ALL, 0),
        Simd::Off => pey_multi_or_one(mi, pey_scalar_effect),
        Simd::On => pey_multi_or_one(mi, pey_simd_atom),
    }
}

// TRLC-LINKS: REQ-TC-662
fn pey_multi_or_one(mi: &MI, f: fn(&MI) -> (u32, u32)) -> (u32, u32) {
    match mi {
        MI::Multi(parts) => {
            let (g, k) = parts.iter().fold((0u32, 0u32), |(g, k), p| {
                let (pg, pk) = f(p);
                (g | pg, k | pk)
            });
            (g, k & !g)
        }
        _ => f(mi),
    }
}

// TRLC-LINKS: REQ-TC-662
fn pey_simd_atom(mi: &MI) -> (u32, u32) {
    if matches!(mi, MI::Call(_) | MI::Rframe | MI::RestoreRet(_) | MI::Ret) {
        return (0, PEY_ALL);
    }
    if let Some(eff) = pey_simd_data(mi) {
        return eff;
    }
    if is_barrier(mi) && !mode_only_no_peyen(mi) {
        return (PEY_ALL, 0);
    }
    (0, 0)
}

// TRLC-LINKS: REQ-TC-662
fn pey_simd_data(mi: &MI) -> Option<(u32, u32)> {
    match mi {
        MI::SimdOff(_) if mode_only(mi) => Some((0, 0)),
        MI::Ld(Reg::R(d), ..) | MI::LdC(Reg::R(d), ..) if *d < 16 => Some((0, 1u32 << d)),
        MI::St(Reg::R(s), ..) | MI::StC(Reg::R(s), ..) | MI::Swap(_, Reg::R(s)) if *s < 16 => {
            Some((1u32 << s, 0))
        }
        MI::Mov(cc, Reg::R(d), Reg::R(s)) if *d < 16 && *s < 16 => {
            Some(pey_simd_mov(cc.is_some(), *d, *s))
        }
        MI::Comp(cc, c) => Some(pey_simd_comp(mi, cc.is_some(), c)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-662
fn pey_simd_mov(cond: bool, d: u8, s: u8) -> (u32, u32) {
    if cond {
        (1u32 << s | 1u32 << d | (3 << 16), 0)
    } else {
        (1u32 << s, 1u32 << d)
    }
}

// TRLC-LINKS: REQ-TC-662
fn pey_simd_comp(mi: &MI, cond: bool, c: &Comp) -> (u32, u32) {
    if matches!(c, Comp::Dp(..) | Comp::Fixup(..)) {
        (PEY_ALL, 0)
    } else {
        pey_comp_effect(mi, cond)
    }
}

// TRLC-LINKS: REQ-TC-662
fn pey_comp_effect(mi: &MI, cond: bool) -> (u32, u32) {
    let (defs, uses) = mi.defs_uses();
    let dm = r_bitmask(&defs);
    let um = r_bitmask(&uses);
    // Keep PEy flag bits conservative for ALU/shifter status dependencies.
    let flags = 3u32 << 16;
    if cond {
        (um | dm | flags, 0)
    } else {
        (um | flags, dm & !um)
    }
}

// TRLC-LINKS: REQ-TC-662
fn r_bitmask(regs: &[Reg]) -> u32 {
    regs.iter().fold(0u32, |acc, &r| match r {
        Reg::R(n) if n < 16 => acc | (1u32 << n),
        _ => acc,
    })
}

// TRLC-LINKS: REQ-TC-662
fn pey_scalar_effect(mi: &MI) -> (u32, u32) {
    if matches!(mi, MI::Call(_) | MI::Rframe | MI::RestoreRet(_) | MI::Ret) {
        return (0, PEY_ALL);
    }
    if let Some(eff) = pey_direct_rw(mi) {
        return eff;
    }
    if is_barrier(mi) && !mode_only_no_peyen(mi) {
        return (PEY_ALL, 0);
    }
    (0, 0)
}

// TRLC-LINKS: REQ-TC-662
fn pey_direct_rw(mi: &MI) -> Option<(u32, u32)> {
    match mi {
        MI::FromS(_, Reg::R(s)) | MI::Swap(_, Reg::R(s)) | MI::StC(Reg::R(s), ..) if *s < 16 => {
            Some((1u32 << s, 0))
        }
        MI::LdC(Reg::R(d), ..) if *d < 16 => Some((0, 1u32 << d)),
        MI::SimdOn(pairs, _) if mode_only(mi) => Some((0, simd_on_kill_mask(pairs))),
        MI::SimdOff(_) if mode_only(mi) => Some((0, 0)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-662
fn simd_on_kill_mask(pairs: &[(Reg, Reg)]) -> u32 {
    pairs.iter().fold(0u32, |acc, &(d, _)| match d {
        Reg::R(n) if n < 16 => acc | (1u32 << n),
        _ => acc,
    })
}

// TRLC-LINKS: REQ-TC-662
fn mode_only_no_peyen(mi: &MI) -> bool {
    use sharc_cc::mir::PEYEN;
    match mi {
        MI::Bit(_, Sys::Mode1, m) => mode_only(mi) && (*m & PEYEN == 0),
        _ => false,
    }
}

/// Static CFG lookup tables for [`compute_pey_live`].
struct PeyCfg<'a> {
    labels: &'a HashMap<u32, usize>,
    delayed: HashMap<usize, usize>,
    loops: HashMap<u32, Vec<usize>>,
}

// TRLC-LINKS: REQ-TC-662
fn pey_succs(insts: &[MI], labels: &HashMap<u32, usize>) -> Vec<Vec<Option<usize>>> {
    let cfg = PeyCfg {
        labels,
        delayed: pey_delayed(insts),
        loops: pey_loops(insts),
    };
    (0..insts.len())
        .map(|i| pey_succs_at(insts, i, &cfg))
        .collect()
}

// TRLC-LINKS: REQ-TC-662
fn pey_delayed(insts: &[MI]) -> HashMap<usize, usize> {
    let mut out = HashMap::new();
    for (i, mi) in insts.iter().enumerate() {
        if matches!(mi, MI::Jump(_, _, true) | MI::JumpInd(_, _, true)) && i + 2 < insts.len() {
            out.insert(i + 2, i);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-662
fn pey_loops(insts: &[MI]) -> HashMap<u32, Vec<usize>> {
    let mut out: HashMap<u32, Vec<usize>> = HashMap::new();
    for (i, mi) in insts.iter().enumerate() {
        if let MI::Do(_, end) = mi {
            out.entry(*end).or_default().push(i + 1);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-662
fn pey_succs_at(insts: &[MI], i: usize, cfg: &PeyCfg<'_>) -> Vec<Option<usize>> {
    if let Some(&j) = cfg.delayed.get(&i) {
        return pey_jump_targets(&insts[j], (i + 1, insts.len()), cfg.labels);
    }
    let next = (i + 1 < insts.len()).then_some(i + 1);
    match &insts[i] {
        MI::Jump(_, _, false) => pey_jump_targets(&insts[i], (i + 1, insts.len()), cfg.labels),
        MI::Ret | MI::RestoreRet(_) | MI::JumpInd(Reg::M(14), Reg::I(12), false) => Vec::new(),
        MI::JumpInd(_, _, false) | MI::Rti => vec![None],
        MI::LoopEnd(end) => pey_loop_end_succs(next, insts.len(), cfg.loops.get(end)),
        _ => vec![next],
    }
}

// TRLC-LINKS: REQ-TC-662
fn pey_loop_end_succs(
    next: Option<usize>,
    len: usize,
    headers: Option<&Vec<usize>>,
) -> Vec<Option<usize>> {
    let mut v = vec![next];
    if let Some(hs) = headers {
        v.extend(hs.iter().map(|&h| (h < len).then_some(h)));
    }
    v
}

// TRLC-LINKS: REQ-TC-662
fn pey_jump_targets(
    mi: &MI,
    (fall, len): (usize, usize),
    labels: &HashMap<u32, usize>,
) -> Vec<Option<usize>> {
    if matches!(mi, MI::JumpInd(Reg::M(14), Reg::I(12), _)) {
        return Vec::new();
    }
    let MI::Jump(cc, lbl, _) = mi else {
        return vec![None];
    };
    let mut v = vec![labels.get(lbl).copied()];
    if cc.is_some() {
        v.push((fall < len).then_some(fall));
    }
    v
}

// TRLC-LINKS: REQ-TC-662
fn pey_bit(r: &Res) -> Option<u32> {
    match *r {
        Res::SReg(n) if n < 16 => Some(1u32 << n),
        Res::SFlags => Some(1u32 << 16),
        Res::SShiftFlags => Some(1u32 << 17),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-662
fn can_prune_side(c: &Ctl, d: &Data) -> bool {
    !c.done && c.pending.is_none() && d.simd == Simd::Off
}

// TRLC-LINKS: REQ-TC-662
fn prune_dead_pey(d: &mut Data, live: u32) {
    d.regs
        .retain(|r, _| pey_bit(r).is_none_or(|b| live & b != 0));
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-387
/// A direct call `CJUMP f (DB); DM(I7, M7) = R2; DM(I7, M7) = PC` (the frame pass's linkage
/// pushes in its delay slots) as the pushes at the words they write, `DM(0, I7) = R2;
/// DM(-1, I7) = PC`, then the call: the pushes happen before the callee runs, and the
/// callee's `RFRAME` gives I7 (and I6) back their values at the call (docs/abi.md), so the
/// post-modify of I7 has no effect after the call. Any other shape is left as it is.
fn linkage_first(insts: &mut [MI]) {
    let push =
        |m: &MI, r: Reg| matches!(m, MI::St(x, false, Addr::Post(Reg::I(7), Reg::M(7))) if *x == r);
    for k in 0..insts.len().saturating_sub(2) {
        let shape = matches!(insts[k], MI::Call(_))
            && push(&insts[k + 1], Reg::R(2))
            && push(&insts[k + 2], Reg::Sys(Sys::Pc));
        if shape {
            let call = insts[k].clone();
            insts[k] = MI::St(Reg::R(2), false, Addr::Off(Reg::I(7), 0));
            insts[k + 1] = MI::St(Reg::Sys(Sys::Pc), false, Addr::Off(Reg::I(7), -1));
            insts[k + 2] = call;
        }
    }
}

// TRLC-LINKS: REQ-TC-517
/// The exclusive home words at each instruction [`prog`] keeps.
fn excl_of(f: &MFunc) -> Vec<ExclAt> {
    let homes = sharc_cc::spillhome::ExclusiveIndex::of(f);
    let kept = |mi: &MI| !matches!(mi, MI::Label(_) | MI::Use(_) | MI::Def(_) | MI::Loc(..));
    let at = f.insts.iter().enumerate().filter(|(_, m)| kept(m));
    at.map(|(i, _)| homes.scoped_at(i)).collect()
}

// TRLC-LINKS: REQ-TC-517
/// The name of an exclusive word's scope in a [`Node::Scoped`] list (`g`: the function).
fn scope_name(s: Option<u32>) -> String {
    s.map_or_else(|| "g".to_string(), |l| l.to_string())
}

// TRLC-LINKS: REQ-TC-517
/// The [`Desc`] `desc` of an access (state `d`) at a point with exclusive words `ex`: the
/// word itself as [`Node::Excl`], any other access with its base in [`Node::Scoped`].
fn scoped(t: &mut Terms, d: &Data, (desc, ex): (Option<Desc>, &ExclAt)) -> Option<Desc> {
    let (x, o, w) = desc?;
    if ex.is_empty() {
        return desc;
    }
    // The word by value: its base register's value and offset (an index window's access
    // to it too).
    let word = ex
        .iter()
        .find(|((b, k), _)| i64::from(*k) == o && d.get(t, res(*b)) == x)
        .map(|(_, v)| v);
    if let (Some((loads, sc)), 1) = (word, w) {
        let tag = sc.unwrap_or(u32::MAX);
        return Some((t.mk(Node::Excl(x, o, tag, *loads)), 0, 1));
    }
    let mut names: Vec<String> = ex.values().map(|(_, sc)| scope_name(*sc)).collect();
    names.dedup();
    let list = t.text(&names.join(","));
    Some((t.mk(Node::Scoped(list, x)), o, w))
}

// TRLC-LINKS: REQ-TC-517
/// `x` with its scope list taken off, an exclusive word as its base and offset.
fn unscoped(t: &Terms, (x, o, w): Desc) -> Desc {
    match t.nodes[x as usize] {
        Node::Scoped(_, b) => (b, o, w),
        Node::Excl(b, k, ..) => (b, k, w),
        _ => (x, o, w),
    }
}

// TRLC-LINKS: REQ-TC-517
/// Accesses `a` (a store) and `b` (a store if `b_store`) when one of them is an exclusive
/// home word: different words, or the other access lies in the word's scope and cannot touch
/// it (a store never does; a load only where no other access reads the word). `None`: no
/// exclusive word involved.
fn excl_distinct(t: &Terms, (a, b): (Desc, Desc), b_store: bool) -> Option<bool> {
    let ex = |d: Desc| match t.nodes[d.0 as usize] {
        Node::Excl(base, k, tag, loads) => Some((base, k, tag, loads)),
        _ => None,
    };
    match (ex(a), ex(b)) {
        (None, None) => None,
        (Some(x), Some(y)) => Some((x.0, x.1) != (y.0, y.1)),
        (Some(x), None) => Some(excl_vs(t, x, (b, b_store))),
        (None, Some(y)) => Some(excl_vs(t, y, (a, true))),
    }
}

// TRLC-LINKS: REQ-TC-517
/// The exclusive word `(base, k, tag, loads)` and another access `(y, p, v)` (a store if
/// `store`) touch different words.
fn excl_vs(
    t: &Terms,
    (base, k, tag, loads): (Tid, i64, u32, bool),
    (d, store): (Desc, bool),
) -> bool {
    let (yi, p, v) = unscoped(t, d);
    if yi == base {
        return words_apart((k, 1), (p, v));
    }
    in_scope(t, d, tag) && (store || loads)
}

// TRLC-LINKS: REQ-TC-517
/// Access `d` lies in scope `tag` of an exclusive word (`u32::MAX`: the whole function).
fn in_scope(t: &Terms, d: Desc, tag: u32) -> bool {
    let name = scope_name((tag != u32::MAX).then_some(tag));
    let listed = match t.nodes[d.0 as usize] {
        Node::Scoped(list, _) => t.texts[list as usize].split(',').any(|n| n == name),
        _ => false,
    };
    listed || tag == u32::MAX
}

// TRLC-LINKS: REQ-TC-100
/// A condition as the status bit it tests and whether it is the bit's true sense.
fn norm(c: Cc) -> (&'static str, bool) {
    let name = match c {
        Cc::Eq | Cc::Ne => "EQ",
        Cc::Lt | Cc::Ge => "LT",
        Cc::Le | Cc::Gt => "LE",
        Cc::Ac | Cc::NotAc => "AC",
        Cc::Av | Cc::NotAv => "AV",
        Cc::Sz | Cc::NotSz => "SZ",
    };
    let pos = !matches!(
        c,
        Cc::Ne | Cc::Ge | Cc::Gt | Cc::NotAc | Cc::NotAv | Cc::NotSz
    );
    (name, pos)
}

// TRLC-LINKS: REQ-TC-100
fn res(r: Reg) -> Res {
    match r {
        Reg::Sys(Sys::Astatx | Sys::Astaty | Sys::Stkyx | Sys::Stkyy) => Res::Flags,
        Reg::Sys(Sys::Px | Sys::Px1 | Sys::Px2 | Sys::Lcntr | Sys::L(_) | Sys::B(_) | Sys::Pc) => {
            Res::Reg(r)
        }
        Reg::Sys(_) => Res::Mode,
        r => Res::Reg(r),
    }
}

// TRLC-LINKS: REQ-TC-100
/// Whether a register is a status register (ASTAT, STKY of either element).
fn is_status(r: &Reg) -> bool {
    matches!(
        r,
        Reg::Sys(Sys::Astatx | Sys::Astaty | Sys::Stkyx | Sys::Stkyy)
    )
}

// TRLC-LINKS: REQ-TC-100
/// Instructions modelled by their register and memory effects; every other instruction
/// (calls, assembly, `RFRAME`, `BIT`, SIMD switches, status pushes, run-time helper
/// sequences, and kinds added later) is a barrier that reads and writes everything.
fn is_barrier(mi: &MI) -> bool {
    match mi {
        // Moves of the status registers read or write all status bits: barriers.
        MI::Mov(_, a, b) if is_status(a) || is_status(b) => true,
        MI::Comp(..)
        | MI::Mov(..)
        | MI::Li(..)
        | MI::Ld(..)
        | MI::St(..)
        | MI::LdC(..)
        | MI::StC(..)
        | MI::Swap(..)
        | MI::Modify(..)
        | MI::ModifyM(..) => false,
        MI::Multi(v) => v.iter().any(is_barrier),
        _ => true,
    }
}

/// The implicit effects of an instruction's parts: what it computes, which status it sets
/// and reads, its memory accesses, and the index registers its DAG updates.
#[derive(Default)]
struct Fx {
    comp: bool,
    alu: bool,
    shift: bool,
    carry: bool,
    mem_r: bool,
    mem_w: bool,
    cond: bool,
    dag: Vec<u8>,
}

impl Fx {
    // TRLC-LINKS: REQ-TC-100
    fn walk(&mut self, m: &MI) {
        match m {
            MI::Comp(c, k) => {
                self.comp = true;
                self.cond |= c.is_some();
                self.status(k);
            }
            MI::Mov(c, ..) => self.cond |= c.is_some(),
            MI::Ld(_, _, a) | MI::LdC(_, _, a) => {
                self.mem_r = true;
                self.dag_of(a);
            }
            MI::St(_, _, a) | MI::StC(_, _, a) => {
                self.mem_w = true;
                self.dag_of(a);
            }
            MI::Modify(d, s, _) | MI::ModifyM(d, s, _) => self.dag_of_modify(*d, *s),
            _ => {}
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// `Ib = MODIFY(Ia, ..)` wraps on Ia's B and L (PGR 6-12); Ib's are kept as inputs too.
    fn dag_of_modify(&mut self, d: Reg, s: Reg) {
        let regs = [d, s].into_iter().filter_map(|r| match r {
            Reg::I(n) => Some(n),
            _ => None,
        });
        self.dag.extend(regs);
    }

    // TRLC-LINKS: REQ-TC-100
    fn dag_of(&mut self, a: &Addr) {
        if let Addr::Post(Reg::I(n), _) | Addr::PostImm(Reg::I(n), _) = a {
            self.dag.push(*n);
        }
    }

    // TRLC-LINKS: REQ-TC-100, REQ-TC-056, REQ-TC-170
    /// Which status a computation sets (mirsim `comp`): multiplier operations none,
    /// shifter operations SZ, the others the ALU flags.
    fn status(&mut self, k: &Comp) {
        match k {
            Comp::Op2(Op2::Mul(..) | Op2::FMul, ..)
            | Comp::MrMul(..)
            | Comp::MrMac(..)
            | Comp::MrSat(..)
            | Comp::MrRnd(..)
            | Comp::MrSatTo(..)
            | Comp::MrClear(..)
            | Comp::MrRead(..)
            | Comp::MrWrite(..)
            | Comp::Dp(sharc_cc::dp::DpKind::Mul, _) => {}
            Comp::Op2(Op2::Lshift | Op2::Ashift | Op2::Rot, ..)
            | Comp::Btst(..)
            | Comp::Op1(
                Op1::LshiftI(_)
                | Op1::AshiftI(_)
                | Op1::RotI(_)
                | Op1::Fext(..)
                | Op1::Fdep(..)
                | Op1::BsetI(_)
                | Op1::BclrI(_)
                | Op1::Leftz,
                ..,
            ) => self.shift = true,
            Comp::Op2(Op2::AddCi | Op2::SubCi, ..) => {
                self.alu = true;
                self.carry = true;
            }
            // The stub's instructions (mir::fixup_stub) set the ALU flags and maybe more.
            Comp::Fixup(..) => {
                self.alu = true;
                self.shift = true;
            }
            _ => self.alu = true,
        }
    }

    // TRLC-LINKS: REQ-TC-100
    fn add_defs(&self, defs: &mut Vec<Res>) {
        if self.alu {
            defs.push(Res::Flags);
        }
        if self.shift {
            defs.push(Res::ShiftFlags);
        }
    }

    // TRLC-LINKS: REQ-TC-100
    fn add_uses(&self, uses: &mut Vec<Res>) {
        if self.cond || self.carry {
            // Conditional execution and carry-in read the status (an operation that writes
            // a status also reads it below: it may keep some of its bits).
            uses.push(Res::Flags);
            uses.push(Res::ShiftFlags);
        }
        self.add_mem_uses(uses);
    }

    // TRLC-LINKS: REQ-TC-100
    /// Computations and memory accesses read the modes; memory accesses read memory.
    fn add_mem_uses(&self, uses: &mut Vec<Res>) {
        let mem = self.mem_r || self.mem_w;
        if self.comp || mem || !self.dag.is_empty() {
            uses.push(Res::Mode);
        }
        if mem {
            uses.push(Res::Mem);
        }
    }

    // TRLC-LINKS: REQ-TC-100
    fn add_mem_and_dag(&self, (defs, uses): (&mut Vec<Res>, &mut Vec<Res>)) {
        if self.mem_w {
            defs.push(Res::Mem);
        }
        for n in &self.dag {
            uses.push(Res::Reg(Reg::Sys(Sys::B(*n))));
            uses.push(Res::Reg(Reg::Sys(Sys::L(*n))));
        }
    }
}

/// A data instruction as the check applies it: its text with the registers named in order
/// of appearance (so renamed registers give the same function), what it writes (the
/// resource, and its name in that text) and what it reads, in a fixed order for its shape.
struct Shape {
    text: String,
    defs: Vec<(Res, Res)>,
    uses: Vec<Res>,
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-337
/// The [`Shape`] of `mi` (function `fname`). Inputs: the registers it reads (first
/// occurrence order of `MI::defs_uses`), then the implicit ones (status, modes, memory,
/// the B and L registers of the index registers its DAG updates), then the old values of
/// what it writes unless it certainly overwrites them whole ([`full_write`]): status bits
/// partly kept, conditional writes, partial register writes. Two instructions of one shape
/// whose registers differ only in their names compute the same values from the same
/// inputs (the instruction set treats the registers of a file alike; DAG1 and DAG2
/// index and modify registers keep their half).
fn shape(mi: &MI, fname: &str) -> Shape {
    let (d, u) = mi.defs_uses();
    let mut names = Names::default();
    let mut c = mi.clone();
    c.map_regs(&mut |r, def| {
        if def {
            names.canon_def(r)
        } else {
            names.canon(r)
        }
    });
    let mut fx = Fx::default();
    fx.walk(mi);
    let mut uses: Vec<Res> = Vec::new();
    u.iter().for_each(|r| push_new(&mut uses, res(*r)));
    let mut implicit = Vec::new();
    fx.add_uses(&mut implicit);
    let mut defs: Vec<Res> = Vec::new();
    d.iter().for_each(|r| push_new(&mut defs, res(*r)));
    let explicit = defs.len();
    fx.add_defs(&mut defs);
    fx.add_mem_and_dag((&mut defs, &mut implicit));
    implicit.into_iter().for_each(|r| push_new(&mut uses, r));
    let full = full_write(mi);
    // Status resources keep some prior bits on write, so each status output receives its own
    // prior value in `def_inputs` rather than feeding prior status into explicit data outputs
    // of unconditional, non-carry instructions.
    let kept_old = defs
        .iter()
        .enumerate()
        .filter(|&(k, r)| keep_old_def(full, explicit, (k, r)));
    kept_old.for_each(|(_, r)| push_new(&mut uses, *r));
    let keyed = defs
        .iter()
        .enumerate()
        .map(|(k, r)| {
            let key = match (k < explicit, d.get(k)) {
                (true, Some(reg)) if res(*reg) == *r => res(names.canon_def(*reg)),
                _ => *r,
            };
            (*r, key)
        })
        .collect();
    Shape {
        text: c.asm(fname),
        defs: keyed,
        uses,
    }
}

/// Register names in order of appearance, per file (data, DAG1/DAG2 index, DAG1/DAG2
/// modify); other registers keep their names.
#[derive(Default)]
struct Names {
    map: BTreeMap<Reg, Reg>,
    defs: BTreeMap<Reg, Reg>,
    next: [u8; 5],
    next_def: [u8; 5],
}

/// A register file of [`Names`]: its index, first number, and register constructor.
type File = (usize, u8, fn(u8) -> Reg);

// TRLC-LINKS: REQ-TC-337
/// The renamed file of `r`, if it is renamed at all.
fn file_of(r: Reg) -> Option<File> {
    Some(match r {
        Reg::R(_) => (0, 0, Reg::R),
        Reg::I(n) if n < 8 => (1, 0, Reg::I),
        Reg::I(_) => (2, 8, Reg::I),
        Reg::M(n) if n < 8 => (3, 0, Reg::M),
        Reg::M(_) => (4, 8, Reg::M),
        _ => return None,
    })
}

impl Names {
    // TRLC-LINKS: REQ-TC-337
    /// The name of read register `r` in the instruction's text: numbered upwards in order of
    /// appearance per file.
    fn canon(&mut self, r: Reg) -> Reg {
        if let Some(c) = self.map.get(&r) {
            return *c;
        }
        let Some((file, base, mk)) = file_of(r) else {
            return r;
        };
        let c = mk(base + self.next[file]);
        self.next[file] += 1;
        self.map.insert(r, c);
        c
    }

    // TRLC-LINKS: REQ-TC-337
    /// The name of written register `r`: numbered downwards from the file's last register,
    /// apart from the read names, so whether a result overwrites an operand does not change
    /// the text (the old value of a register an instruction may keep is an input of its own,
    /// [`shape`]).
    fn canon_def(&mut self, r: Reg) -> Reg {
        if let Some(c) = self.defs.get(&r) {
            return *c;
        }
        let Some((file, base, mk)) = file_of(r) else {
            return r;
        };
        let c = mk(base + 7 + u8::from(file == 0) * 8 - self.next_def[file]);
        self.next_def[file] += 1;
        self.defs.insert(r, c);
        c
    }
}

// TRLC-LINKS: REQ-TC-337
/// Appends `r` to `v` unless it is there.
fn push_new(v: &mut Vec<Res>, r: Res) {
    if !v.contains(&r) {
        v.push(r);
    }
}

// TRLC-LINKS: REQ-TC-337
/// `mi` writes its explicit register results whole: an unconditional computation (not a
/// 64-bit or run-time stub one), load, transfer, immediate load or MODIFY.
fn full_write(mi: &MI) -> bool {
    match mi {
        MI::Comp(None, c) => !matches!(c, Comp::Dp(..) | Comp::Fixup(..)),
        MI::Ld(..) | MI::Mov(None, ..) | MI::Li(..) | MI::Modify(..) | MI::ModifyM(..) => true,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-337
/// Whether written resource `r` (at index `k` of `defs`) needs its prior value in `Shape::uses`.
fn keep_old_def(full: bool, explicit: usize, (k, r): (usize, &Res)) -> bool {
    if matches!(r, Res::Flags | Res::ShiftFlags) {
        return false;
    }
    !(full && k < explicit && overwritable(r))
}

// TRLC-LINKS: REQ-TC-337
/// A register a whole write replaces entirely (data, index, modify, multiplier result).
fn overwritable(r: &Res) -> bool {
    matches!(r, Res::Reg(Reg::R(_) | Reg::I(_) | Reg::M(_) | Reg::Mr(_)))
}

// TRLC-LINKS: REQ-TC-100
/// The address of the only memory access of `mi`: `Some(None)` when it is not known as
/// base plus offset, `None` when `mi` does not access memory or accesses it twice.
fn mem_desc(t: &mut Terms, d: &Data, mi: &MI) -> Option<Option<Desc>> {
    let mut found: Vec<Addr> = Vec::new();
    let mut walk = |m: &MI| {
        if let MI::Ld(_, _, a) | MI::St(_, _, a) | MI::LdC(_, _, a) | MI::StC(_, _, a) = m {
            found.push(a.clone());
        }
    };
    match mi {
        MI::Multi(v) => v.iter().for_each(&mut walk),
        m => walk(m),
    }
    if found.len() != 1 {
        return if found.is_empty() { None } else { Some(None) };
    }
    let complement = matches!(mi, MI::LdC(..) | MI::StC(..));
    let w = if d.simd == Simd::Off && !complement {
        1
    } else {
        2
    };
    Some(addr_desc(t, d, (&found[0], w)))
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-334
/// The [`Desc`] of address `a` touching `w` words: a base value plus an offset, a linear
/// index ([`Node::Shift`]) as its base plus the shift; `DM(Mx, Ix)` with Ix's base and an
/// unknown offset.
fn addr_desc(t: &mut Terms, d: &Data, (a, w): (&Addr, i64)) -> Option<Desc> {
    let based = |t: &mut Terms, i: Reg, o: i64| {
        let v = d.get(t, res(i));
        match t.nodes[v as usize] {
            Node::Shift(b, c) => (b, o + c, w),
            _ => (v, o, w),
        }
    };
    match a {
        Addr::Off(i, o) => Some(based(t, *i, *o as i64)),
        Addr::Post(i, _) | Addr::PostImm(i, _) => Some(based(t, *i, 0)),
        Addr::PreM(i, _) => Some((d.get(t, res(*i)), UNKNOWN, w)),
        Addr::Abs(sym, o) => {
            let x = t.text(sym);
            Some((t.mk(Node::Sym(x)), *o as i64, w))
        }
        Addr::Slot(..) => None,
    }
}

// TRLC-LINKS: REQ-TC-100
/// The global symbol `x` addresses (directly, via [`Node::InSym`], or via constant shifts).
fn sym_of(t: &Terms, x: Tid) -> Option<u32> {
    match &t.nodes[x as usize] {
        Node::Sym(s) | Node::InSym(s, _) => Some(*s),
        Node::Shift(b, _) => sym_of(t, *b),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-100
/// The kind of a base value: 1 a global symbol, 2 the stack frame (I6/I7), 0 other.
fn base_kind(t: &Terms, x: Tid) -> u8 {
    match &t.nodes[x as usize] {
        Node::Sym(_) | Node::InSym(..) => 1,
        Node::Base(Res::Reg(Reg::I(6 | 7))) | Node::Pre(Res::Reg(Reg::I(6 | 7)), _) => 2,
        _ if derived_memo(t, x) => 2,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-332
/// [`frame_derived`], remembered per value.
fn derived_memo(t: &Terms, x: Tid) -> bool {
    if let Some(v) = t.derived.borrow().get(&x) {
        return *v;
    }
    let v = frame_derived(t, x, 0);
    t.derived.borrow_mut().insert(x, v);
    v
}

// TRLC-LINKS: REQ-TC-332
/// `x` is computed from the frame or stack pointer by address arithmetic (a constant shift,
/// or an index register result computed without reading memory: MODIFY, post-modify
/// updates, transfers): such a value addresses the stack, never another object. A value
/// loaded from memory is not followed (in a function that keeps its frame private no frame
/// address is ever stored). Deeper than 64 steps counts as derived (conservative).
fn frame_derived(t: &Terms, x: Tid, depth: u32) -> bool {
    if depth > 64 {
        return true;
    }
    let is_mem = |v: &Tid| {
        matches!(
            t.nodes[*v as usize],
            Node::Store(..) | Node::Base(Res::Mem) | Node::Pre(Res::Mem, _)
        )
    };
    match &t.nodes[x as usize] {
        Node::Base(Res::Reg(Reg::I(6 | 7))) | Node::Pre(Res::Reg(Reg::I(6 | 7)), _) => true,
        Node::Shift(b, _) => frame_derived(t, *b, depth + 1),
        Node::App(_, Res::Reg(Reg::I(_)), ins) if !ins.iter().any(is_mem) => {
            ins.iter().any(|v| frame_derived(t, *v, depth + 1))
        }
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-100
/// The frame linkage words DM(-1, I6) (return address) and DM(0, I6) (caller's frame
/// pointer) hold no C object: no access through another base reaches them (docs/abi.md).
fn is_link(t: &Terms, x: Tid, o: i64) -> bool {
    let i6 = matches!(
        &t.nodes[x as usize],
        Node::Base(Res::Reg(Reg::I(6))) | Node::Pre(Res::Reg(Reg::I(6)), _)
    );
    (o == -1 || o == 0) && i6
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-332
/// Two accesses with known addresses certainly touch different words.
fn distinct_known(t: &Terms, (a, b): (Desc, Desc), b_store: bool) -> bool {
    if let Some(r) = excl_distinct(t, (a, b), b_store) {
        return r;
    }
    let ((x, o, w), (y, p, v)) = (unscoped(t, a), unscoped(t, b));
    if x == y {
        return words_apart((o, w), (p, v));
    }
    distinct_bases(t, (x, o), (y, p))
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-332
/// Bases `x` and `y` (`x != y`) certainly address disjoint objects.
fn distinct_bases(t: &Terms, (x, o): (Tid, i64), (y, p): (Tid, i64)) -> bool {
    let (kx, ky) = (base_kind(t, x), base_kind(t, y));
    let diff_sym = matches!((sym_of(t, x), sym_of(t, y)), (Some(sx), Some(sy)) if sx != sy);
    if regions_apart((kx, ky), diff_sym) || ro_pool_apart(t, x, y) {
        return true;
    }
    let private = private_apart(t, (x, o), ky) || private_apart(t, (y, p), kx);
    let link = known_link(t, (x, o)) || known_link(t, (y, p));
    private || link
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-332
/// A compiler-private constant pool or stream table symbol (`.cpool`, `.cs<n><p|d>`)
/// never aliases any other base.
fn is_cstream_sym(s: &str) -> bool {
    let Some((_, tail)) = s.rsplit_once(".cs") else {
        return false;
    };
    let Some(digits) = tail.strip_suffix('p').or_else(|| tail.strip_suffix('d')) else {
        return false;
    };
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-332
fn ro_pool_sym(t: &Terms, id: Tid) -> bool {
    matches!(
        t.nodes[id as usize],
        Node::Sym(s) if t.texts[s as usize].ends_with(".cpool") || is_cstream_sym(&t.texts[s as usize])
    )
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-332
fn ro_pool_apart(t: &Terms, x: Tid, y: Tid) -> bool {
    ro_pool_sym(t, x) || ro_pool_sym(t, y)
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-332
/// The `w` words at offset `o` and the `v` words at `p` from one base do not overlap
/// (neither offset unknown).
fn words_apart((o, w): (i64, i64), (p, v): (i64, i64)) -> bool {
    let known = o != UNKNOWN && p != UNKNOWN;
    known && (o + w <= p || p + v <= o)
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-332
/// Bases of kinds `kx` and `ky` ([`base_kind`]) never meet when one is the stack and the
/// other a symbol (the stack region holds no globals), or both address different symbols.
fn regions_apart((kx, ky): (u8, u8), diff_sym: bool) -> bool {
    let both = kx != 0 && ky != 0;
    both && (kx != ky || diff_sym)
}

// TRLC-LINKS: REQ-TC-332
/// The word at offset `o` from `b` is in the own frame of a function that keeps its frame
/// private, and the other access goes through a base of kind `other` 0 (not the stack, not
/// a symbol): no such pointer reaches the frame. An unknown offset from the frame pointer may
/// leave the own frame; the other side's offset does not matter.
fn private_apart(t: &Terms, (b, o): (Tid, i64), other: u8) -> bool {
    let candidate = t.private && other == 0;
    candidate && o != UNKNOWN && own_frame(t, b, o)
}

// TRLC-LINKS: REQ-TC-100
/// [`is_link`] for a known offset.
fn known_link(t: &Terms, (x, o): (Tid, i64)) -> bool {
    o != UNKNOWN && is_link(t, x, o)
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-548
/// A word of the function's own frame: at or below the frame pointer I6, or at most
/// [`Terms::entry_frame`] words above the stack pointer the function was entered with (the
/// frame, the outgoing arguments, free stack). An access through I7 is addressed from that
/// entry value (`Base(I7)`: [`unshifted`]; [`canonical`] and [`keep_frame_pointers`] keep
/// it); a word further up may be the caller's frame (a long stream walking past I6), and a
/// stack pointer of unknown relation to the entry value (`Pre(I7, _)`) owns nothing.
fn own_frame(t: &Terms, x: Tid, o: i64) -> bool {
    match &t.nodes[x as usize] {
        Node::Base(Res::Reg(Reg::I(6))) | Node::Pre(Res::Reg(Reg::I(6)), _) => o <= 0,
        Node::Base(Res::Reg(Reg::I(7))) => o <= t.entry_frame,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-548
/// The offset of `x` from the stack pointer the function was entered with, if `x` is that
/// value plus a constant.
fn sp_entry(t: &Terms, x: Tid) -> Option<i64> {
    match &t.nodes[x as usize] {
        Node::Base(Res::Reg(Reg::I(7))) => Some(0),
        Node::Shift(b, c) => sp_entry(t, *b).map(|o| o + c),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-548
/// How many words above the stack pointer at the entry of `f` the frame pointer I6 lies. A
/// function entered by the call sequence starts with I6 two words above it (docs/abi.md:
/// `CJUMP f (DB)` sets I6 = I7, its delay slots push the caller's I6 and the return
/// address); an interrupt handler sets I6 in its prologue (sharc-cc frame.rs: pushes,
/// `I6 = I7 + c`), read from the straight-line code at the entry, and owns no word above
/// its entry stack pointer until it does.
fn entry_frame(f: &MFunc) -> i64 {
    let called = !(f.interrupt || f.fast_interrupt);
    let mut at = (called.then_some(2), 0);
    for (k, mi) in f.insts.iter().enumerate() {
        let ends = matches!(mi, MI::Label(_)) && k > 0;
        if ends || mi.is_branch() {
            break;
        }
        at = prologue_step(mi, at);
    }
    at.0.unwrap_or(0).max(0)
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-548
/// `(I6, I7)` relative to the entry stack pointer after the prologue instruction `mi`
/// (`(i6, sp)` before it; I6 None while not known).
fn prologue_step(mi: &MI, (i6, sp): (Option<i64>, i64)) -> (Option<i64>, i64) {
    let push = |a: &Addr| {
        matches!(
            a,
            Addr::Post(Reg::I(7), Reg::M(7)) | Addr::PostImm(Reg::I(7), -1)
        )
    };
    match mi {
        MI::Modify(Reg::I(6), Reg::I(7), c) => (Some(sp + i64::from(*c)), sp),
        MI::Mov(None, Reg::I(6), Reg::I(7)) => (Some(sp), sp),
        MI::Modify(Reg::I(7), Reg::I(7), c) => (i6, sp + i64::from(*c)),
        MI::St(_, false, a) if push(a) => (i6, sp - 1),
        _ => (i6, sp),
    }
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-332
/// Two accesses certainly touch different words: same base value with the words they touch
/// apart (two in SIMD mode or for a complement access), or the addresses of two different
/// global symbols, or one at a global symbol and one in the stack frame (I6/I7-relative:
/// the stack region of the memory map holds no globals, docs/abi.md), or one in the own
/// frame of a function that keeps it private and one through any other base, or one at a
/// frame linkage word and one through any other base.
fn distinct(t: &Terms, (a, b): (Option<Desc>, Option<Desc>), b_store: bool) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => distinct_known(t, (x, y), b_store),
        (Some(x), None) | (None, Some(x)) => {
            let (x, o, _) = unscoped(t, x);
            known_link(t, (x, o))
        }
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-332
/// The memory a read at `desc` sees: the chain of `m`'s stores without those to certainly
/// different words, anywhere in the chain (so moving a read past a store to another word
/// gives the same value, also below a store the read may see).
fn visible(t: &mut Terms, m: Tid, desc: Option<Desc>) -> Tid {
    if let Some(v) = t.seen.get(&(m, desc)) {
        return *v;
    }
    let (kept, bottom) = seen_stores(t, m, desc);
    let out = kept
        .into_iter()
        .rev()
        .fold(bottom, |below, k| restack(t, k, below));
    t.seen.insert((m, desc), out);
    out
}

// TRLC-LINKS: REQ-TC-100
/// The stores of chain `m` a read at `desc` may see (top first), and the chain's bottom.
fn seen_stores(t: &Terms, m: Tid, desc: Option<Desc>) -> (Vec<Tid>, Tid) {
    let mut kept: Vec<Tid> = Vec::new();
    let mut cur = m;
    while let Node::Store(_, sd, _, prev) = &t.nodes[cur as usize] {
        if !distinct(t, (*sd, desc), false) {
            kept.push(cur);
        }
        cur = *prev;
    }
    (kept, cur)
}

// TRLC-LINKS: REQ-TC-100
/// Store `k` on top of the memory `below`.
fn restack(t: &mut Terms, k: Tid, below: Tid) -> Tid {
    match t.nodes[k as usize].clone() {
        Node::Store(x, sd, v, _) => t.mk(Node::Store(x, sd, v, below)),
        _ => below,
    }
}

/// A store: its text, its address (if known) and the stored values.
type StoreOf = (u32, Option<Desc>, Vec<Tid>);

// TRLC-LINKS: REQ-TC-100
/// Puts a store on top of `m`. Stores to different words may trade places, so one memory has
/// many chains; this keeps the one normal form of them (lexicographic, least address lowest).
/// Of the stores on top that all trade places with the new one, it goes below the lowest that
/// has a greater address, also when smaller ones lie between them.
fn store(t: &mut Terms, (text, desc, inputs): StoreOf, m: Tid) -> Tid {
    let (mut above, mut passed, mut below, mut cur) = (Vec::new(), 0, m, m);
    while let Node::Store(_, sd, _, prev) = t.nodes[cur as usize] {
        if !distinct(t, (sd, desc), true) {
            break;
        }
        above.push(cur);
        cur = prev;
        if sd > desc {
            (passed, below) = (above.len(), cur);
        }
    }
    let new = t.mk(Node::Store(text, desc, inputs, below));
    let moved = above[..passed].iter().rev();
    moved.fold(new, |below, k| restack(t, *k, below))
}

// TRLC-LINKS: REQ-TC-100
/// The ABI's constant modify registers (docs/abi.md: M5 = M13 = 0, M6 = M14 = 1,
/// M7 = M15 = -1, never written outside crt0).
fn const_m(r: &Reg) -> Option<i32> {
    match r {
        Reg::M(5 | 13) => Some(0),
        Reg::M(6 | 14) => Some(1),
        Reg::M(7 | 15) => Some(-1),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-100
/// An address with a constant modify register replaced by its value.
fn canon_addr(x: &Addr) -> Addr {
    match x {
        Addr::Post(i, m) => match const_m(m) {
            Some(k) => Addr::PostImm(*i, k),
            None => x.clone(),
        },
        Addr::PreM(i, m) => match const_m(m) {
            Some(k) => Addr::Off(*i, k),
            None => x.clone(),
        },
        _ => x.clone(),
    }
}

// TRLC-LINKS: REQ-TC-100
/// A memory access with its address in canonical form.
fn canon_mem(mi: &MI) -> MI {
    match mi {
        MI::Ld(r, pm, x) => MI::Ld(*r, *pm, canon_addr(x)),
        MI::St(r, pm, x) => MI::St(*r, *pm, canon_addr(x)),
        MI::LdC(r, pm, x) => MI::LdC(*r, *pm, canon_addr(x)),
        MI::StC(r, pm, x) => MI::StC(*r, *pm, canon_addr(x)),
        m => m.clone(),
    }
}

// TRLC-LINKS: REQ-TC-100
/// An instruction with the constant modify registers replaced by their values, so that
/// `DM(I4, 1)` and `DM(I4, M6)` (which `pack` may choose for a multifunction form) are the
/// same step.
fn canon(mi: &MI) -> MI {
    match mi {
        MI::Ld(..) | MI::St(..) | MI::LdC(..) | MI::StC(..) => canon_mem(mi),
        MI::ModifyM(d, s, m) => match const_m(m) {
            Some(k) => MI::Modify(*d, *s, k),
            None => mi.clone(),
        },
        MI::Multi(v) => MI::Multi(v.iter().map(canon).collect()),
        // Commutative operations: their operands are put in a fixed order by value
        // ([`commute`]; pack may swap them to fit the multifunction register groups).
        m => m.clone(),
    }
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-337
/// The two operand values of a commutative operation in a fixed order (they are the first
/// two inputs of its [`Shape`], which names both operands alike: `Fa = Fb + Fc` either way).
fn commute(mi: &MI, inputs: &mut [Tid]) {
    let MI::Comp(_, Comp::Op2(op, _, x, y)) = mi else {
        return;
    };
    let pair = commutative(*op) && x != y && inputs.len() >= 2;
    if pair && inputs[1] < inputs[0] {
        inputs.swap(0, 1);
    }
}

// TRLC-LINKS: REQ-TC-100
fn commutative(op: Op2) -> bool {
    match op {
        Op2::Add
        | Op2::And
        | Op2::Or
        | Op2::Xor
        | Op2::Min
        | Op2::Max
        | Op2::FAdd
        | Op2::FMin
        | Op2::FMax
        | Op2::FMul => true,
        Op2::Mul(f, _) => f.x_signed == f.y_signed,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-337
/// `mi` writes its status resource `r` whole (no prior condition flag bits kept): every
/// unconditional non-Dp/non-Fixup ALU op overwrites all ALU condition flags (`AZ, AN, AC,
/// AV`, PGR A-17..A-18 and `mirsim`), and every unconditional non-Fixup shifter op
/// overwrites `SZ` (PGR Table A-1).
fn overwrites_status(mi: &MI, r: Res) -> bool {
    match (mi, r) {
        (MI::Comp(None, c), Res::Flags) => !matches!(c, Comp::Dp(..) | Comp::Fixup(..)),
        (MI::Comp(None, c), Res::ShiftFlags) => !matches!(c, Comp::Fixup(..)),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-332
/// `r = sym + off`: represents the address as [`Node::Sym`] (shifted by `off` when non-zero)
/// so loads/stores through `r` share the global-symbol identity of [`Addr::Abs`].
fn sym_load(t: &mut Terms, mi: &MI) -> Option<(Res, Tid)> {
    let MI::Li(r, sharc_cc::mir::Imm::Sym(sym, off)) = mi else {
        return None;
    };
    let s = t.text(sym);
    let base = t.mk(Node::Sym(s));
    let v = if *off == 0 {
        base
    } else {
        t.mk(Node::Shift(base, i64::from(*off)))
    };
    Some((res(*r), v))
}

// TRLC-LINKS: REQ-TC-100
/// The inputs for one defined resource `r`: a partial status write still receives its own
/// prior status, without tainting explicit data register outputs of unconditional
/// instructions that do not read flags.
fn def_inputs(
    mi: &MI,
    (r, sh_uses, inputs): (Res, &[Res], &[Tid]),
    (flags0, shift0): (Tid, Tid),
) -> Vec<Tid> {
    let mut out = inputs.to_vec();
    if !sh_uses.contains(&r) && !overwrites_status(mi, r) {
        if r == Res::Flags {
            out.push(flags0);
        } else if r == Res::ShiftFlags {
            out.push(shift0);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-662
fn drops_pey_at_barrier(mi: &MI, interrupt: bool) -> bool {
    matches!(mi, MI::Call(_)) || (!interrupt && matches!(mi, MI::Rframe | MI::RestoreRet(_)))
}

// TRLC-LINKS: REQ-TC-662
fn pey_load_dst(mi: &MI, simd: Simd) -> Option<u8> {
    match mi {
        MI::Ld(Reg::R(dst), ..) if simd == Simd::On => Some(*dst),
        MI::LdC(Reg::R(dst), ..) => Some(*dst),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-662
/// The stored values of a store: its inputs except memory itself, plus the PEy shadow
/// register in SIMD mode or for a complement store (`StC`).
fn stored_vals(
    mi: &MI,
    (d0, t): (&Data, &mut Terms),
    (uses, inputs): (&[Res], &[Tid]),
) -> Vec<Tid> {
    let mut vals: Vec<Tid> = uses
        .iter()
        .zip(inputs)
        .filter(|(u, _)| **u != Res::Mem)
        .map(|(_, v)| *v)
        .collect();
    if d0.simd == Simd::On || matches!(mi, MI::StC(..)) {
        if let MI::St(Reg::R(s), ..) | MI::StC(Reg::R(s), ..) = mi {
            vals.push(d0.get(t, Res::SReg(*s)));
        }
    }
    vals
}

// TRLC-LINKS: REQ-TC-100
/// The parts of a multifunction instruction in the order in which they reach memory: the DM
/// access is complete before the PM access (PGR 7-20).
fn dm_first(parts: &[MI]) -> impl Iterator<Item = &MI> {
    let on = |pm: bool| parts.iter().filter(move |m| m.on_pm() == pm);
    on(false).chain(on(true))
}

// TRLC-LINKS: REQ-TC-334
/// `Ia = MODIFY(Ib, c)` or `Ia = Ib` when neither index register can be circular
/// (`Data::circ`): `Ia` gets `Ib`'s value plus `c` ([`Node::Shift`]), so accesses through
/// `Ia` are known relative to `Ib`'s base.
fn linear_modify(t: &mut Terms, d: &Data, mi: &MI) -> Option<(Res, Tid)> {
    let (a, b, c) = match mi {
        MI::Modify(Reg::I(a), Reg::I(b), c) => (*a, *b, *c),
        MI::Mov(None, Reg::I(a), Reg::I(b)) => (*a, *b, 0),
        _ => return None,
    };
    if d.circ & (1 << a | 1 << b) != 0 {
        return None;
    }
    let v = d.get(t, Res::Reg(Reg::I(b)));
    let (x, c0) = match t.nodes[v as usize] {
        Node::Shift(x, c0) => (x, c0),
        _ => (v, 0),
    };
    let off = c0 + i64::from(c);
    let out = if off == 0 {
        x
    } else {
        t.mk(Node::Shift(x, off))
    };
    Some((Res::Reg(Reg::I(a)), out))
}

// TRLC-LINKS: REQ-TC-334, REQ-TC-463, REQ-TC-662
/// A load or store `DM(o, Ix)` whose index register holds a linear address `b + c`
/// ([`Node::Shift`]) or symbol address ([`Node::Sym`]) as `DM(o + c, Ix)` with `Ix` holding
/// `b` (the state view returned): the same word, so it reads and writes what the access
/// through the base does. A post-modify access `DM(Ix, k)` through such a register (L = 0)
/// likewise reads `DM(c, Ix)` and leaves `Ix` at `b + c + k` (the update returned;
/// crate::fstream's frame streams and crate::cstream's constant streams).
fn unshifted(t: &mut Terms, d: &Data, mi: &MI) -> (MI, Option<Data>, Option<(Res, Tid)>) {
    let none = (mi.clone(), None, None);
    let Some((i, o, step)) = linear_access(t, d, mi) else {
        return none;
    };
    let v = d.get(t, res(i));
    let (b, c) = match t.nodes[v as usize] {
        Node::Shift(b, c) => (b, c),
        Node::Sym(_) | Node::InSym(..) if step.is_some() => (v, 0),
        _ => return none,
    };
    let (Ok(c32), (dst, _)) = (i32::try_from(c), mi.defs_uses()) else {
        return none;
    };
    if mi_dest(mi) == Some(i) || step.is_none() && dst.contains(&i) {
        return none;
    }
    let m = with_addr(mi, Addr::Off(i, o + c32));
    let mut view = d.clone();
    view.regs.insert(res(i), b);
    let update = step.map(|k| {
        let off = c + i64::from(k);
        let nv = if off == 0 {
            b
        } else {
            t.mk(Node::Shift(b, off))
        };
        (res(i), nv)
    });
    (m, Some(view), update)
}

// TRLC-LINKS: REQ-TC-334, REQ-TC-463, REQ-TC-467
/// The index register, offset and post-modify step (None: no update) of a load or store
/// addressed `DM(o, Ix)` (complement accesses `LdC`/`StC` too) or, not a complement access,
/// with Ix linear ([`Data::circ`]: L = 0 and no bit-reversed addressing), `DM(Ix, k)` or
/// `DM(Ix, My)` with My holding a loaded constant ([`loaded_constant`]).
fn linear_access(t: &mut Terms, d: &Data, mi: &MI) -> Option<(Reg, i32, Option<i32>)> {
    let cond = matches!(mi, MI::LdC(..) | MI::StC(..));
    let (MI::Ld(_, _, a) | MI::St(_, _, a) | MI::LdC(_, _, a) | MI::StC(_, _, a)) = mi else {
        return None;
    };
    let linear = |n: &u8| !cond && d.circ & (1 << n) == 0;
    match a {
        Addr::Off(i, o) => Some((*i, *o, None)),
        Addr::PostImm(i @ Reg::I(n), k) if linear(n) => Some((*i, 0, Some(*k))),
        Addr::Post(i @ Reg::I(n), m @ Reg::M(_)) if linear(n) => {
            let v = d.get(t, res(*m));
            Some((*i, 0, Some(loaded_constant(t, v)?)))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-467
/// The value of term `v` when an immediate load `Mx = c` made it (an application without
/// inputs of a text `Mn = c`; sharc-cc fstream's step-back register of a long stream).
fn loaded_constant(t: &Terms, v: Tid) -> Option<i32> {
    let Node::App(text, _, inputs) = &t.nodes[v as usize] else {
        return None;
    };
    let (lhs, rhs) = t.texts[*text as usize].split_once(" = ")?;
    let m = lhs.strip_prefix('M')?;
    if m.is_empty() || !m.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let n = match rhs.strip_prefix("0x") {
        Some(h) => u32::from_str_radix(h, 16).ok()?,
        None => rhs.parse::<i32>().ok()? as u32,
    };
    inputs.is_empty().then_some(n as i32)
}

// TRLC-LINKS: REQ-TC-463
/// The register a load writes.
fn mi_dest(mi: &MI) -> Option<Reg> {
    match mi {
        MI::Ld(r, ..) | MI::LdC(r, ..) => Some(*r),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-334, REQ-TC-463
/// The load or store `mi` with address `a`.
fn with_addr(mi: &MI, a: Addr) -> MI {
    match mi {
        MI::Ld(r, pm, _) => MI::Ld(*r, *pm, a),
        MI::St(r, pm, _) => MI::St(*r, *pm, a),
        MI::LdC(r, pm, _) => MI::LdC(*r, *pm, a),
        MI::StC(r, pm, _) => MI::StC(*r, *pm, a),
        m => m.clone(),
    }
}

// TRLC-LINKS: REQ-TC-334, REQ-TC-388
/// A SIMD region switch, a `BIT` operation on MODE1 that changes only the SIMD, broadcast
/// and rounding bits, a read-back `Rd = Ss` of a PEy register, or `RFRAME` (`I7 = I6`,
/// `I6 = DM(0, I6)`, PGR 4-120): the non-frame DAG registers keep their values across it
/// (only data registers, status, modes, or I6/I7 are touched, PGR A-5).
fn mode_only(mi: &MI) -> bool {
    use sharc_cc::mir::{BDCST1, BDCST9, PEYEN};
    let bits = PEYEN | BDCST1 | BDCST9 | 1 << 16;
    match mi {
        MI::SimdOn(_, m) | MI::SimdOff(m) => m & !bits == 0,
        MI::Bit(_, Sys::Mode1, m) => m & !bits == 0,
        MI::FromS(..) | MI::Rframe => true,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-334, REQ-TC-387
/// The DAG registers (index, modify, base, length) whose values survive barrier `mi`, taken
/// out of `d` so the barrier's state does not depend on them: all of them but the frame and
/// stack pointers across a mode switch ([`mode_only`]), the callee-saved index and modify
/// registers and the frame and stack pointers across a direct call (docs/abi.md: no DAG
/// register carries an argument, callees preserve the callee-saved ones, and the callee's
/// `RFRAME` restores I6 and I7; the linkage pushes come first, [`linkage_first`]). Other
/// barriers keep everything.
fn kept_dag(t: &mut Terms, mi: &MI, d: &mut Data) -> Vec<(Res, Tid)> {
    let mode = mode_only(mi);
    let call = matches!(mi, MI::Call(_));
    if !mode && !call {
        return Vec::new();
    }
    let frame = [Reg::I(6), Reg::I(7)].into_iter().filter(|_| call);
    let dag = (0..16u8).filter(|n| *n != 6 && *n != 7).flat_map(|n| {
        [
            Reg::I(n),
            Reg::M(n),
            Reg::Sys(Sys::B(n)),
            Reg::Sys(Sys::L(n)),
        ]
    });
    let mut kept: Vec<(Res, Tid)> = frame.map(|r| take(t, d, r)).collect();
    for r in dag {
        let v = take(t, d, r);
        if mode || survives_call(r) {
            kept.push(v);
        }
    }
    kept
}

// TRLC-LINKS: REQ-TC-548
/// The frame and stack pointers' values before barrier `mi` that hold after it: all but a
/// direct call's ([`kept_dag`] keeps those) when `mi` does not write them (assembly may).
/// The values stay inputs of the barrier too.
fn keep_frame_pointers(t: &mut Terms, mi: &MI, d: &Data) -> Vec<(Res, Tid)> {
    let unknown = matches!(mi, MI::Raw(_) | MI::Asm(_) | MI::Call(_));
    let (defs, _) = mi.defs_uses();
    [Reg::I(6), Reg::I(7)]
        .into_iter()
        .filter(|r| !unknown && !defs.contains(r))
        .map(|r| (Res::Reg(r), d.get(t, Res::Reg(r))))
        .collect()
}

// TRLC-LINKS: REQ-TC-334, REQ-TC-387
/// Register `r`'s value, taken out of `d`.
fn take(t: &mut Terms, d: &mut Data, r: Reg) -> (Res, Tid) {
    let v = d.get(t, Res::Reg(r));
    d.regs.remove(&Res::Reg(r));
    (Res::Reg(r), v)
}

// TRLC-LINKS: REQ-TC-334
/// A callee-saved index or modify register (docs/abi.md).
fn survives_call(r: Reg) -> bool {
    matches!(r, Reg::I(_) | Reg::M(_)) && !sharc_cc::regalloc::caller_saved(r)
}

// TRLC-LINKS: REQ-TC-100
/// A barrier: the state becomes a new epoch of the written resources and the previous one.
fn barrier(t: &mut Terms, text: u32, d: &mut Data) {
    let inputs: Vec<(Res, Tid)> = d.regs.iter().map(|(r, v)| (*r, *v)).collect();
    let e = t.mk(Node::Epoch(text, inputs, d.epoch));
    d.regs.clear();
    d.epoch = Some(e);
}

/// How the control bookkeeping after an instruction continues.
enum Flow {
    /// On along the straight line.
    Straight,
    /// The step ends here (a branch or loop arrived, or the function returned).
    Leave,
    /// The run needs a decision, or failed.
    Out(Adv),
}

/// What executing one instruction did.
enum Exec {
    /// A data instruction: applied; its bookkeeping follows.
    Data,
    /// A control instruction: the jump it makes (target, delayed), if any.
    Jump(Option<(usize, bool)>),
    /// The function returned.
    Done,
    Out(Adv),
}

/// Whether the hardware loop on top ends at `pc` and runs again: the loop's start, or
/// `None` when it does not close here (or closed for good).
enum Close {
    Not,
    Back(usize),
    NeedMore(LoopKey),
}

// TRLC-LINKS: REQ-TC-100
/// The target of a delayed branch landing after this instruction.
fn land_pending(c: &mut Ctl) -> Option<usize> {
    let (tgt, rem) = c.pending?;
    if rem == 1 {
        c.pending = None;
        return Some(tgt);
    }
    c.pending = Some((tgt, rem - 1));
    None
}

// TRLC-LINKS: REQ-TC-100
/// The target a jump goes to now (a delayed jump starts its two delay slots instead).
fn jump_to(c: &mut Ctl, jump: Option<(usize, bool)>) -> Option<usize> {
    let (tgt, db) = jump?;
    if db {
        c.pending = Some((tgt, 2));
        return None;
    }
    Some(tgt)
}

// TRLC-LINKS: REQ-TC-100
/// The branch target this instruction completes: a delayed branch landing (a return ends
/// at once), or a jump without delay slots, which overrides it.
fn transfer(c: &mut Ctl, jump: Option<(usize, bool)>) -> Option<usize> {
    let landed = land_pending(c);
    if landed == Some(RET) {
        return landed;
    }
    jump_to(c, jump).or(landed)
}

/// How many control steps [`Run::circles`] follows.
const CIRCLE_STEPS: usize = 64;

/// One side of the product: its program and the shared terms.
struct Run<'a> {
    p: &'a Prog,
    t: &'a mut Terms,
    k: u32,
    /// The branch decisions this run looked up.
    used: Vec<(&'static str, Tid)>,
    /// Which side this is (0 the original, 1 the transformed function).
    side: usize,
    trips: Trips,
    /// The instruction being applied (for its exclusive home words).
    pc: usize,
}

impl<'a> Run<'a> {
    // TRLC-LINKS: REQ-TC-100, REQ-TC-517
    /// A run of program `p` on the shared terms `t` (trip counts up to `k`), as `side` with
    /// the trip decisions used so far.
    fn new((p, t): (&'a Prog, &'a mut Terms), k: u32, (side, trips): (usize, Trips)) -> Run<'a> {
        Run {
            p,
            t,
            k,
            used: Vec::new(),
            side,
            trips,
            pc: 0,
        }
    }

    // TRLC-LINKS: REQ-TC-100, REQ-TC-662
    /// Applies a data instruction to the abstract state.
    fn apply(&mut self, mi: &MI, d: &mut Data) {
        let mi = &canon(mi);
        let text = self.t.text(&mi.asm(&self.p.name));
        d.circ = circ_after(mi, d.circ);
        if self.apply_simd_ctrl(mi, d) {
            return;
        }
        if is_barrier(mi) || d.simd == Simd::Unknown {
            self.apply_barrier(mi, text, d);
            return;
        }
        match mi {
            MI::Multi(parts) => self.apply_multi(parts, d),
            _ => self.apply_one(mi, d),
        }
    }

    // TRLC-LINKS: REQ-TC-100, REQ-TC-662
    fn apply_barrier(&mut self, mi: &MI, text: u32, d: &mut Data) {
        if drops_pey_at_barrier(mi, self.p.interrupt) {
            // ABI: S0..S15 and PEy status are scratch across direct calls and normal
            // function returns (docs/abi.md).
            d.regs.retain(|r, _| !is_pey_res(r));
        } else if d.simd == Simd::Off && mode_only_no_peyen(mi) {
            prune_dead_pey(d, self.p.pey_live_at(self.pc));
        }
        let pointers = keep_frame_pointers(self.t, mi, d);
        let kept = kept_dag(self.t, mi, d);
        barrier(self.t, text, d);
        d.regs.extend(pointers);
        d.regs.extend(kept);
        d.simd = simd_after(mi, d.simd);
    }

    // TRLC-LINKS: REQ-TC-662
    /// Applies `FromS`, `SimdOn`, and `SimdOff` directly without a full register barrier
    /// so dead PEx/PEy registers do not create false counterexamples across SIMD regions.
    fn apply_simd_ctrl(&mut self, mi: &MI, d: &mut Data) -> bool {
        match mi {
            MI::FromS(Reg::R(dst), Reg::R(src)) if d.simd == Simd::Off => {
                let v = d.get(self.t, Res::SReg(*src));
                d.regs.insert(Res::Reg(Reg::R(*dst)), v);
                true
            }
            MI::SimdOn(pairs, extra) if d.simd == Simd::Off && mode_only(mi) => {
                self.apply_simd_on(pairs, *extra, d)
            }
            MI::SimdOff(extra) if d.simd == Simd::On && mode_only(mi) => {
                self.step_mode(&format!("SIMD_OFF:{:X}", extra), Simd::Off, d);
                true
            }
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-662
    fn apply_simd_on(&mut self, pairs: &[(Reg, Reg)], extra: u32, d: &mut Data) -> bool {
        let mut r_pairs = Vec::with_capacity(pairs.len());
        for &(a, b) in pairs {
            let (Reg::R(dst), Reg::R(src)) = (a, b) else {
                return false;
            };
            r_pairs.push((dst, src));
        }
        for (dst, src) in r_pairs {
            let v = d.get(self.t, Res::Reg(Reg::R(src)));
            d.regs.insert(Res::SReg(dst), v);
        }
        self.step_mode(&format!("SIMD_ON:{:X}", extra), Simd::On, d);
        true
    }

    // TRLC-LINKS: REQ-TC-662
    fn step_mode(&mut self, label: &str, simd: Simd, d: &mut Data) {
        let tag = self.t.text(label);
        let old_m = d.get(self.t, Res::Mode);
        let mv = self.t.mk(Node::App(tag, Res::Mode, vec![old_m]));
        d.regs.insert(Res::Mode, mv);
        d.simd = simd;
    }

    // TRLC-LINKS: REQ-TC-100
    /// The values a part reads: registers from `d`, memory as visible at its address.
    fn inputs(&mut self, uses: &[Res], (d, mem, desc): (&Data, Tid, Option<Desc>)) -> Vec<Tid> {
        uses.iter()
            .map(|r| {
                if *r == Res::Mem {
                    visible(self.t, mem, desc)
                } else {
                    d.get(self.t, *r)
                }
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-662
    /// Appends PEy (`S0..S15`, `ASTATy`) outputs of a SIMD or complement part `mi`.
    fn pey_writes(
        &mut self,
        (mi, sh, text, inputs): (&MI, &Shape, u32, &[Tid]),
        (d0, mem0, desc): (&Data, Tid, Option<Desc>),
        writes: &mut Vec<(Res, Tid)>,
    ) {
        if let Some(dst) = pey_load_dst(mi, d0.simd) {
            let v = self.t.mk(Node::App(text, Res::SReg(0), inputs.to_vec()));
            writes.push((Res::SReg(dst), v));
            return;
        }
        if d0.simd == Simd::On && matches!(mi, MI::Comp(..) | MI::Mov(_, Reg::R(_), Reg::R(_))) {
            self.pey_compute_writes((mi, sh, text), (d0, mem0, desc), writes);
        }
    }

    // TRLC-LINKS: REQ-TC-662
    fn pey_compute_writes(
        &mut self,
        (mi, sh, text): (&MI, &Shape, u32),
        (d0, mem0, desc): (&Data, Tid, Option<Desc>),
        writes: &mut Vec<(Res, Tid)>,
    ) {
        let y_uses: Vec<Res> = sh.uses.iter().copied().map(pey_res).collect();
        let mut y_inputs = self.inputs(&y_uses, (d0, mem0, desc));
        commute(mi, &mut y_inputs);
        for &(r, key) in &sh.defs {
            let yr = pey_res(r);
            if yr != r {
                let v = self.t.mk(Node::App(text, pey_res(key), y_inputs.clone()));
                writes.push((yr, v));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-100, REQ-TC-463, REQ-TC-662
    fn apply_one(&mut self, mi: &MI, d: &mut Data) {
        if let Some((r, v)) = linear_modify(self.t, d, mi).or_else(|| sym_load(self.t, mi)) {
            d.regs.insert(r, v);
            return;
        }
        let d0 = d.clone();
        let mem0 = d0.get(self.t, Res::Mem);
        let mut mem = mem0;
        let mut writes: Vec<(Res, Tid)> = Vec::new();
        self.apply_part(mi, (&d0, mem0), (&mut mem, &mut writes));
        for (r, v) in writes {
            d.regs.insert(r, v);
        }
        if mem != mem0 {
            d.regs.insert(Res::Mem, mem);
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// A multifunction instruction (mirsim `exec_parallel`): every part reads the state
    /// before the instruction, register writes land together, and the DM access is complete
    /// before the PM access.
    fn apply_multi(&mut self, parts: &[MI], d: &mut Data) {
        let d0 = d.clone();
        let mem0 = d0.get(self.t, Res::Mem);
        let mut mem = mem0;
        let mut writes: Vec<(Res, Tid)> = Vec::new();
        for part in dm_first(parts) {
            if let Some((r, v)) =
                linear_modify(self.t, &d0, part).or_else(|| sym_load(self.t, part))
            {
                writes.push((r, v));
            } else {
                let seen = mem;
                self.apply_part(part, (&d0, seen), (&mut mem, &mut writes));
            }
        }
        for (r, v) in writes {
            d.regs.insert(r, v);
        }
        if mem != mem0 {
            d.regs.insert(Res::Mem, mem);
        }
    }

    // TRLC-LINKS: REQ-TC-100, REQ-TC-463, REQ-TC-662
    fn apply_part(
        &mut self,
        part: &MI,
        (d0, mem0): (&Data, Tid),
        (mem, writes): (&mut Tid, &mut Vec<(Res, Tid)>),
    ) {
        if let Some((r, v)) = sym_load(self.t, part) {
            writes.push((r, v));
            return;
        }
        if let MI::Swap(Reg::R(x), Reg::R(y)) = part {
            let rx = d0.get(self.t, Res::Reg(Reg::R(*x)));
            let sy = d0.get(self.t, Res::SReg(*y));
            writes.push((Res::Reg(Reg::R(*x)), sy));
            writes.push((Res::SReg(*y), rx));
            return;
        }
        let (part, view, update) = unshifted(self.t, d0, part);
        writes.extend(update);
        let (part, d0) = (&part, view.as_ref().unwrap_or(d0));
        let sh = shape(part, &self.p.name);
        let text = self.t.text(&sh.text);
        let desc = mem_desc(self.t, d0, part).flatten();
        let desc = scoped(self.t, d0, (desc, &self.p.excl[self.pc]));
        let status0 = (d0.get(self.t, Res::Flags), d0.get(self.t, Res::ShiftFlags));
        let mut inputs = self.inputs(&sh.uses, (d0, mem0, desc));
        commute(part, &mut inputs);
        for &(r, key) in &sh.defs {
            if r == Res::Mem {
                let vals = stored_vals(part, (d0, self.t), (&sh.uses, &inputs));
                *mem = store(self.t, (text, desc, vals), *mem);
            } else {
                let args = def_inputs(part, (r, &sh.uses, &inputs), status0);
                writes.push((r, self.t.mk(Node::App(text, key, args))));
            }
        }
        self.pey_writes((part, &sh, text, &inputs), (d0, mem0, desc), writes);
    }

    // TRLC-LINKS: REQ-TC-100
    /// Runs one side to its next control action (or return), under decisions `dec`.
    fn advance(&mut self, (c, d): (&Ctl, &Data), dec: &Dec) -> Adv {
        if c.done {
            return Adv::Step(c.clone(), d.clone());
        }
        let mut c = c.clone();
        let mut d = d.clone();
        let mut post = std::mem::take(&mut c.post);
        for _ in 0..10_000 {
            match self.step((&mut c, &mut d), (&mut post, dec)) {
                Flow::Straight => {}
                Flow::Leave => return Adv::Step(c, d),
                Flow::Out(a) => return a,
            }
        }
        Adv::Fail("no control action within 10000 instructions".into())
    }

    // TRLC-LINKS: REQ-TC-100
    /// Whether the run from this state comes back to a state it was in without a decision
    /// that is still open: then nothing can end it.
    fn circles(&mut self, (c, d): SideRef, dec: &Dec) -> bool {
        let mut at = (c.clone(), d.clone());
        let mut seen = HashSet::new();
        while seen.len() < CIRCLE_STEPS && seen.insert(at.clone()) {
            match self.advance((&at.0, &at.1), dec) {
                Adv::Step(c, d) if !c.done => at = (c, d),
                _ => return false,
            }
        }
        seen.len() < CIRCLE_STEPS
    }

    // TRLC-LINKS: REQ-TC-100
    /// The instruction at the program counter (unless it already ran as a data step), then
    /// its control bookkeeping.
    fn step(&mut self, (c, d): (&mut Ctl, &mut Data), (post, dec): (&mut bool, &Dec)) -> Flow {
        let pc = c.pc;
        let jump = if *post {
            None
        } else {
            match self.exec((c, d), dec) {
                Exec::Data => {
                    *post = true;
                    return Flow::Straight;
                }
                Exec::Jump(j) => j,
                Exec::Done => return Flow::Leave,
                Exec::Out(a) => return Flow::Out(a),
            }
        };
        *post = false;
        self.after_inst(pc, jump, (c, dec))
    }

    // TRLC-LINKS: REQ-TC-100
    /// The loop on top closes at `pc` when its end instruction executes with no branch taken
    /// or pending: once more (back to its start) or for good (popped).
    fn close_loop(&mut self, c: &mut Ctl, (pc, no_jump): (usize, bool), dec: &Dec) -> Close {
        let Some(&(start, end, n, cv)) = c.loops.last() else {
            return Close::Not;
        };
        let ends = pc == end && no_jump && c.pending.is_none();
        let left = match n {
            _ if !ends => return Close::Not,
            0 => match self.one_more((cv, c.loops.len()), dec) {
                Ok(left) => left,
                Err(key) => return Close::NeedMore(key),
            },
            1 => {
                c.loops.pop();
                return Close::Not;
            }
            n => n - 1,
        };
        c.loops.last_mut().unwrap().2 = left;
        Close::Back(start)
    }

    // TRLC-LINKS: REQ-TC-100
    /// The count of loop `key` after a round whose number is not known: 0 when it runs one more
    /// such round, as the other side did or as decided (or the decision needed).
    fn one_more(&mut self, key: LoopKey, dec: &Dec) -> Result<u32, LoopKey> {
        let more = match self.trips.known(self.side, key) {
            Some(LoopEvent::More(m)) => m,
            _ => *dec.more.get(&key).ok_or(key)?,
        };
        self.trips.meet(self.side, (key, LoopEvent::More(more)));
        Ok(if more { 0 } else { self.k })
    }

    // TRLC-LINKS: REQ-TC-100
    /// Loop ends, pending delayed branches and the jump of the instruction at `pc`. A
    /// step ends where the program counter leaves the straight line (taken branch arrival,
    /// loop back) or at a meeting place; then both sides are at comparable points.
    fn after_inst(
        &mut self,
        pc: usize,
        jump: Option<(usize, bool)>,
        (c, dec): (&mut Ctl, &Dec),
    ) -> Flow {
        let mut next = pc + 1;
        match self.close_loop(c, (pc, jump.is_none()), dec) {
            Close::Back(start) => next = start,
            Close::NeedMore(key) => return Flow::Out(Adv::NeedMore(key)),
            Close::Not => {}
        }
        match transfer(c, jump) {
            Some(RET) => {
                c.done = true;
                return Flow::Leave;
            }
            Some(tgt) => next = tgt,
            None => {}
        }
        c.pc = next;
        if self.p.step_ends(pc, next) {
            Flow::Leave
        } else {
            Flow::Straight
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// Executes the instruction at the program counter.
    fn exec(&mut self, (c, d): (&mut Ctl, &mut Data), dec: &Dec) -> Exec {
        let p = self.p;
        let Some(mi) = p.insts.get(c.pc) else {
            return Exec::Out(Adv::Fail(format!("pc {} runs out of the function", c.pc)));
        };
        match mi {
            MI::Nop | MI::LoopEnd(_) => Exec::Jump(None),
            MI::Jump(cc, l, db) => self.exec_jump((*cc, *l, *db), d, dec),
            MI::Do(cr, l) => self.exec_do((*cr, *l), (c, d), dec),
            MI::Ret | MI::Rti => {
                c.done = true;
                Exec::Done
            }
            MI::JumpInd(..) => self.exec_ind(mi, d),
            m => self.exec_data(m, (c, d)),
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// The status bit a condition tests, as decided (or the decision needed).
    fn cond_value(&mut self, cc: Cc, d: &Data, dec: &Dec) -> Result<bool, (&'static str, Tid)> {
        let (n, pos) = norm(cc);
        let fr = if n == "SZ" {
            Res::ShiftFlags
        } else {
            Res::Flags
        };
        let f = d.get(self.t, fr);
        match dec.cond.get(&(n, f)) {
            Some(v) => {
                self.used.push((n, f));
                Ok(*v == pos)
            }
            None => Err((n, f)),
        }
    }

    // TRLC-LINKS: REQ-TC-100
    fn exec_jump(&mut self, (cc, l, db): (Option<Cc>, u32, bool), d: &Data, dec: &Dec) -> Exec {
        let taken = match cc.map(|cc| self.cond_value(cc, d, dec)) {
            None => true,
            Some(Ok(v)) => v,
            Some(Err((n, f))) => return Exec::Out(Adv::NeedCond(n, f)),
        };
        if !taken {
            return Exec::Jump(None);
        }
        match self.p.labels.get(&l) {
            Some(x) => Exec::Jump(Some((*x, db))),
            None => Exec::Out(Adv::Fail(format!("label {} not found", l))),
        }
    }

    // TRLC-LINKS: REQ-TC-100
    fn exec_do(&mut self, (cr, l): (Reg, u32), (c, d): (&mut Ctl, &Data), dec: &Dec) -> Exec {
        let p = self.p;
        let Some(end) = p.loop_ends.get(&l).or_else(|| p.labels.get(&l)) else {
            return Exec::Out(Adv::Fail(format!("DO end label {} not found", l)));
        };
        let v = d.get(self.t, res(cr));
        let key = (v, c.loops.len() + 1);
        let n = match self.trips.known(self.side, key) {
            Some(LoopEvent::Start(n)) => n,
            _ => match dec.count.get(&v) {
                Some(n) => *n,
                None => return Exec::Out(Adv::NeedCount(v)),
            },
        };
        self.trips.meet(self.side, (key, LoopEvent::Start(n)));
        if c.loops.len() >= LOOP_STACK {
            return Exec::Out(Adv::Fail("hardware loop stack overflow".into()));
        }
        c.loops.push((c.pc + 1, *end, n, v));
        Exec::Jump(None)
    }

    // TRLC-LINKS: REQ-TC-100
    fn exec_ind(&mut self, mi: &MI, d: &mut Data) -> Exec {
        match mi {
            MI::JumpInd(Reg::M(14), Reg::I(12), db) => Exec::Jump(Some((RET, *db))),
            MI::JumpInd(Reg::M(13), _, _) => {
                self.apply(mi, d);
                Exec::Data
            }
            _ => Exec::Out(Adv::Fail("indirect jump".into())),
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// A data instruction. The shared -Os epilogue `JUMP __sharc_restore_r<n>` (no delay
    /// slots) restores registers, unlinks the frame and returns: a barrier, then the return
    /// (recognised by its text, so the check needs no MI variant).
    fn exec_data(&mut self, m: &MI, (c, d): (&mut Ctl, &mut Data)) -> Exec {
        let restore = m.asm(&self.p.name).starts_with("JUMP __sharc_restore_r");
        self.pc = c.pc;
        self.apply(m, d);
        if restore {
            c.done = true;
            return Exec::Done;
        }
        Exec::Data
    }
}

// TRLC-LINKS: REQ-TC-100
/// The node's head and children, for values whose structure can be compared.
fn kids(n: &Node) -> Option<(String, Vec<Tid>)> {
    match n {
        Node::App(a, r, v) => Some((format!("a{}{:?}", a, r), v.clone())),
        Node::Store(a, d, v, m) => {
            let mut k = v.clone();
            k.push(*m);
            Some((format!("s{}{:?}", a, d), k))
        }
        Node::Pre(r, e) => Some((format!("p{:?}", r), vec![*e])),
        Node::Shift(x, c) => Some((format!("+{}", c), vec![*x])),
        Node::Epoch(a, v, p) => {
            let mut k: Vec<Tid> = v.iter().map(|x| x.1).collect();
            k.extend(p.iter());
            Some((
                format!("e{}{:?}", a, v.iter().map(|x| x.0).collect::<Vec<_>>()),
                k,
            ))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-100
/// The innermost pair of differing sub-values of two values that have the same structure
/// above it (for counterexample messages).
fn first_diff(t: &Terms, x: Tid, y: Tid) -> (Tid, Tid) {
    if x == y {
        return (x, y);
    }
    match (kids(&t.nodes[x as usize]), kids(&t.nodes[y as usize])) {
        (Some((hx, kx)), Some((hy, ky))) if hx == hy && kx.len() == ky.len() => kx
            .iter()
            .zip(&ky)
            .find(|(a, b)| a != b)
            .map_or((x, y), |(a, b)| first_diff(t, *a, *b)),
        _ => (x, y),
    }
}

// TRLC-LINKS: REQ-TC-100
/// The first written resource whose value differs between two states.
fn differ_regs(t: &mut Terms, a: &Data, b: &Data) -> Option<(Res, Tid, Tid)> {
    let mut rs: Vec<Res> = a.regs.keys().chain(b.regs.keys()).copied().collect();
    rs.sort();
    rs.dedup();
    for r in &rs {
        let (x, y) = (a.get(t, *r), b.get(t, *r));
        if x != y {
            return Some((*r, x, y));
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-100
/// The first difference in the states two barriers of the same instruction saw.
fn differ_epochs(t: &mut Terms, (ea, eb): (Option<Tid>, Option<Tid>)) -> Option<(Res, Tid, Tid)> {
    let (Some(x), Some(y)) = (ea, eb) else {
        return None;
    };
    let (Node::Epoch(tx, ix, px), Node::Epoch(ty, iy, py)) =
        (t.nodes[x as usize].clone(), t.nodes[y as usize].clone())
    else {
        return None;
    };
    if tx != ty {
        return None;
    }
    let sa = Data {
        regs: ix.into_iter().collect(),
        epoch: px,
        simd: Simd::default(),
        circ: 0,
    };
    let sb = Data {
        regs: iy.into_iter().collect(),
        epoch: py,
        simd: Simd::default(),
        circ: 0,
    };
    differ(t, &sa, &sb)
}

// TRLC-LINKS: REQ-TC-388, REQ-TC-662
/// A function's observable state at return: for a normal function (`!interrupt`), caller-saved
/// index/modify registers and PEy scratch registers (`S0..S15`, `ASTATy`) carry no return value
/// and need not be preserved (docs/abi.md).
fn return_state(d: &Data, interrupt: bool) -> Data {
    let mut out = d.clone();
    if !interrupt {
        out.regs.retain(|r, _| {
            !is_pey_res(r)
                && !matches!(
                    r,
                    Res::Reg(reg @ (Reg::I(_) | Reg::M(_))) if sharc_cc::regalloc::caller_saved(*reg)
                )
        });
    }
    out
}

// TRLC-LINKS: REQ-TC-100
/// The first resource whose value differs between two states; through barriers, the first
/// difference in the state each barrier saw.
fn differ(t: &mut Terms, a: &Data, b: &Data) -> Option<(Res, Tid, Tid)> {
    if let Some(r) = differ_regs(t, a, b) {
        return Some(r);
    }
    if a.epoch == b.epoch {
        return None;
    }
    if let Some(r) = differ_epochs(t, (a.epoch, b.epoch)) {
        return Some(r);
    }
    let (x, y) = (a.get(t, Res::Mem), b.get(t, Res::Mem));
    Some((Res::Mem, x, y))
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-334, REQ-TC-467
/// The canonical start state that equal states are renamed to: every value fresh, except
/// that the mode facts (SIMD, circular buffers) are kept, a register holding another
/// register's value plus a constant ([`Node::Shift`], an index window) keeps that relation
/// to the other register's fresh value, and a modify register keeps an immediate it holds.
fn canonical(t: &mut Terms, d: &Data) -> Data {
    let mut out = Data {
        simd: d.simd,
        circ: d.circ,
        ..Data::default()
    };
    for (r, v) in &d.regs {
        // A modify register holding an immediate keeps it (a closed term, the same in every
        // state; the step back of a long frame stream).
        if matches!(r, Res::Reg(Reg::M(_))) && loaded_constant(t, *v).is_some() {
            out.regs.insert(*r, *v);
            continue;
        }
        // An index register holding a symbol address (plus constant offset) is a closed term.
        if matches!(r, Res::Reg(Reg::I(_))) && sym_closed(t, *v) {
            out.regs.insert(*r, *v);
            continue;
        }
        // The stack pointer's entry value is one value for the whole run: index registers
        // addressed from it keep their offset, and a stack pointer of another value keeps
        // that, so `Base(I7)` always means the entry value ([`own_frame`]).
        if let Some(v) = sp_kept(t, (*r, *v)).or_else(|| sym_kept(t, (*r, *v))) {
            out.regs.insert(*r, v);
            continue;
        }
        let Node::Shift(x, c) = t.nodes[*v as usize] else {
            continue;
        };
        let Some(base) = holder_of(t, d, x) else {
            continue;
        };
        let fresh = t.mk(Node::Base(base));
        out.regs.insert(*r, t.mk(Node::Shift(fresh, c)));
    }
    out
}

// TRLC-LINKS: REQ-TC-332
/// The canonical value kept for an index register addressing within a global symbol: keeps
/// the symbol identity without an unbounded loop-carried offset.
fn sym_kept(t: &mut Terms, (r, v): (Res, Tid)) -> Option<Tid> {
    matches!(r, Res::Reg(Reg::I(_)))
        .then(|| sym_of(t, v))
        .flatten()
        .map(|s| t.mk(Node::InSym(s, r)))
}

// TRLC-LINKS: REQ-TC-662
/// Whether `v` is a read-only pool/stream symbol address (optionally shifted by a constant),
/// or an unshifted symbol address: a closed term that never grows across loop iterations.
fn sym_closed(t: &Terms, v: Tid) -> bool {
    match t.nodes[v as usize] {
        Node::Sym(_) => true,
        Node::Shift(b, _) => ro_pool_sym(t, b),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-548
/// The value index register `r` keeps in the canonical start state when it holds `v`: the
/// entry stack pointer plus a constant ([`sp_entry`]), or for I7 any value.
fn sp_kept(t: &Terms, (r, v): (Res, Tid)) -> Option<Tid> {
    let Res::Reg(Reg::I(n)) = r else {
        return None;
    };
    (sp_entry(t, v).is_some() || n == 7).then_some(v)
}

// TRLC-LINKS: REQ-TC-334
/// The resource of `d` that holds value `x` now: a written one, or an unwritten one whose
/// value `x` is (its entry or post-barrier value).
fn holder_of(t: &Terms, d: &Data, x: Tid) -> Option<Res> {
    if let Some((q, _)) = d.regs.iter().find(|(_, w)| **w == x) {
        return Some(*q);
    }
    let q = match (&t.nodes[x as usize], d.epoch) {
        (Node::Base(q), None) => *q,
        (Node::Pre(q, e), Some(de)) if *e == de => *q,
        _ => return None,
    };
    (!d.regs.contains_key(&q)).then_some(q)
}

// TRLC-LINKS: REQ-TC-100
/// Whether value `x` is a loaded constant: no register needs to hold it, since a later
/// instruction can load the same value again.
fn is_constant(t: &Terms, x: Tid) -> bool {
    matches!(&t.nodes[x as usize], Node::App(_, _, args) if args.is_empty())
}

// TRLC-LINKS: REQ-TC-100
/// Whether flag term `f` can still be read or recomputed from live resources in `d`.
fn flag_live_in(t: &Terms, d: &Data, f: Tid) -> bool {
    if holder_of(t, d, f).is_some() {
        return true;
    }
    let available = |&a: &Tid| is_constant(t, a) || holder_of(t, d, a).is_some();
    match &t.nodes[f as usize] {
        Node::App(_, _, args) => !args.is_empty() && args.iter().all(available),
        _ => false,
    }
}

/// One side's control and data state.
type SideRef<'s> = (&'s Ctl, &'s Data);

/// A pair of states to explore: both sides' control and data, and the trail to them.
type Item = (Ctl, Data, Ctl, Data, Kept, Vec<String>);

/// Decisions carried to later steps (until both states are equal again): branch conditions
/// with which sides tested them (bit 0 the original, bit 1 the transformed function; dropped
/// once both did), DO trip counts by count value, and the trip decisions that one side has
/// still to meet.
#[derive(Clone, Default, PartialEq, Eq, Hash, Debug)]
struct Kept {
    cond: BTreeMap<(&'static str, Tid), (bool, u8)>,
    count: BTreeMap<Tid, u32>,
    trips: Trips,
    /// A "more than k" trip decision was taken after the sides lost each other
    /// ([`Lead::lost`]): a difference found then is only UNCONFIRMED.
    drift: bool,
}

impl Kept {
    // TRLC-LINKS: REQ-TC-100
    /// What is decided on the path to this state.
    fn decided(&self) -> Dec {
        Dec {
            cond: self.cond.iter().map(|(k, (v, _))| (*k, *v)).collect(),
            count: self.count.clone(),
            ..Dec::default()
        }
    }
}

// TRLC-LINKS: REQ-TC-100
/// The sides that tested branch decision `key` so far (bit 0 the original, bit 1 the
/// transformed function), with this step's lookups `used`. Keeps the lead on whichever side
/// tested `key` more times (including within a single step) until the other side catches up.
fn tested_by(old: &Kept, key: &(&'static str, Tid), used: [&[(&'static str, Tid)]; 2]) -> u8 {
    let before = old.cond.get(key).map_or(0, |(_, s)| *s);
    let nb = used[0].iter().filter(|k| *k == key).count();
    let na = used[1].iter().filter(|k| *k == key).count();
    match nb.cmp(&na) {
        std::cmp::Ordering::Greater => {
            if before == 2 {
                3
            } else {
                1
            }
        }
        std::cmp::Ordering::Less => {
            if before == 1 {
                3
            } else {
                2
            }
        }
        std::cmp::Ordering::Equal if nb == 0 => before,
        std::cmp::Ordering::Equal => {
            if before != 0 {
                before
            } else {
                3
            }
        }
    }
}

/// The product of both programs, explored breadth first.
struct Product<'a> {
    pb: &'a Prog,
    pa: &'a Prog,
    t: Terms,
    k: u32,
    interrupt: bool,
    seen: HashSet<(Ctl, Ctl, Data, Data, Kept)>,
    work: VecDeque<Item>,
}

impl Product<'_> {
    // TRLC-LINKS: REQ-TC-100
    fn run(&mut self) -> MirVerdict {
        let mut steps = 0usize;
        while let Some(item) = self.work.pop_front() {
            if let Some(v) = self.visit(item, &mut steps) {
                return v;
            }
        }
        MirVerdict::Proven
    }

    // TRLC-LINKS: REQ-TC-662
    fn prune_pair_pey(&self, (cb, db): (&Ctl, &mut Data), (ca, da): (&Ctl, &mut Data)) {
        if can_prune_side(cb, db) && can_prune_side(ca, da) {
            let live = self.pb.pey_live_at(cb.pc) | self.pa.pey_live_at(ca.pc);
            prune_dead_pey(db, live);
            prune_dead_pey(da, live);
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// Equal states are renamed to the canonical start state (whose values no decision may name
    /// any more), once every kept branch decision has been tested by both sides and both have
    /// started the same loops.
    fn renamed(&mut self, (db, da): (Data, Data), kept: Kept) -> (Data, Data, Kept) {
        let all_synced = kept.cond.values().all(|(_, s)| *s == 3) && !kept.trips.started_apart();
        if db != da || !all_synced {
            return (db, da, kept);
        }
        let fresh = canonical(&mut self.t, &db);
        let kept = Kept {
            trips: kept.trips,
            ..Kept::default()
        };
        (fresh.clone(), fresh, kept)
    }

    // TRLC-LINKS: REQ-TC-100
    /// One product state: compared at the returns, else stepped under every decision.
    fn visit(
        &mut self,
        (cb, mut db, ca, mut da, kept, trail): Item,
        steps: &mut usize,
    ) -> Option<MirVerdict> {
        self.prune_pair_pey((&cb, &mut db), (&ca, &mut da));
        let (db, da, kept) = self.renamed((db, da), kept);
        // Terms are hash-consed, so states are compared by their term numbers.
        if !self
            .seen
            .insert((cb.clone(), ca.clone(), db.clone(), da.clone(), kept.clone()))
        {
            // A side that runs in a circle comes back to a state like this one.
            return self.never_returns(((&cb, &db), (&ca, &da)), &kept, &trail);
        }
        *steps += 1;
        if let Some(v) = self.over_budget(*steps) {
            return Some(v);
        }
        if cb.done && ca.done {
            return self.at_return((&db, &da), (kept.drift, &trail));
        }
        self.step_all(((&cb, &db), (&ca, &da)), &kept, (&trail, *steps))
    }

    // TRLC-LINKS: REQ-TC-100
    /// One side has returned and the other runs in a circle on this path: the states at the
    /// return, which are all that is compared otherwise, never come to be compared.
    fn never_returns(
        &mut self,
        ((cb, db), (ca, da)): (SideRef, SideRef),
        kept: &Kept,
        trail: &[String],
    ) -> Option<MirVerdict> {
        let (p, side, (n, name)) = match (cb.done, ca.done) {
            (true, false) => (self.pa, (ca, da), (1, "after")),
            (false, true) => (self.pb, (cb, db), (0, "before")),
            _ => return None,
        };
        let mut run = Run::new((p, &mut self.t), self.k, (n, kept.trips.clone()));
        if !run.circles(side, &kept.decided()) {
            return None;
        }
        let text = format!(
            "{}: only one side returns, {} runs in a circle at {}",
            show(trail),
            name,
            side.0.pc
        );
        Some(if kept.drift {
            MirVerdict::Unconfirmed(text)
        } else {
            MirVerdict::Counterexample(text)
        })
    }

    // TRLC-LINKS: REQ-TC-100
    /// Steps both sides under every decision they need.
    fn step_all(
        &mut self,
        sides: (SideRef, SideRef),
        kept: &Kept,
        (trail, steps): (&[String], usize),
    ) -> Option<MirVerdict> {
        let mut decs: Vec<Dec> = vec![kept.decided()];
        let mut expanded = 0usize;
        while let Some(dec) = decs.pop() {
            expanded += 1;
            if let Some(v) = self.over_budget(steps + expanded) {
                return Some(v);
            }
            if let Some(v) = self.expand(sides, (&dec, kept), (&mut decs, trail)) {
                return Some(v);
            }
        }
        None
    }

    // TRLC-LINKS: REQ-TC-100
    /// Budgets: the check gives up (UNKNOWN) instead of growing.
    fn over_budget(&self, steps: usize) -> Option<MirVerdict> {
        if steps > 20_000 {
            return Some(MirVerdict::Unknown("more than 20000 product states".into()));
        }
        if self.t.nodes.len() > 2_000_000 {
            return Some(MirVerdict::Unknown(
                "more than 2000000 abstract values".into(),
            ));
        }
        None
    }

    // TRLC-LINKS: REQ-TC-100, REQ-TC-388
    /// Both sides returned: their ABI-observable states must be equal (normal functions need
    /// not preserve caller-saved DAG registers, docs/abi.md).
    fn at_return(
        &mut self,
        (db, da): (&Data, &Data),
        (drift, trail): (bool, &[String]),
    ) -> Option<MirVerdict> {
        let rb = return_state(db, self.interrupt);
        let ra = return_state(da, self.interrupt);
        let (r, x, y) = differ(&mut self.t, &rb, &ra)?;
        if drift {
            return Some(MirVerdict::Unconfirmed(format!(
                "{}: {:?} differs at the return after the sides lost each other's loops",
                show(trail),
                r
            )));
        }
        let (dx, dy) = first_diff(&self.t, x, y);
        let t = &self.t;
        let text = format!(
            "{}: at the return {:?} differs: before {}, after {}; first difference: {} vs {}",
            show(trail),
            r,
            t.show(x, 0),
            t.show(y, 0),
            t.show(dx, 0),
            t.show(dy, 0)
        );
        Some(MirVerdict::Counterexample(text))
    }

    // TRLC-LINKS: REQ-TC-100
    /// The decisions of `dec` to keep for the next steps (`used`: the branch conditions each
    /// side looked up in this step): a status value or trip count one side used may be
    /// computed and used by the other side only in a later step.
    fn kept(
        &self,
        data: (&Data, &Data),
        (dec, old): (&Dec, &Kept),
        (used, trips): ([&[(&'static str, Tid)]; 2], Trips),
    ) -> Kept {
        let cond: BTreeMap<(&'static str, Tid), (bool, u8)> = dec
            .cond
            .iter()
            .filter_map(|(key, v)| {
                let sides = tested_by(old, key, used);
                let keep = sides != 3
                    || flag_live_in(&self.t, data.0, key.1)
                    || flag_live_in(&self.t, data.1, key.1);
                keep.then_some((*key, (*v, sides)))
            })
            .collect();
        Kept {
            cond,
            count: dec.count.clone(),
            drift: old.drift || (trips.lost() && !dec.more.is_empty()),
            trips,
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// Steps both sides under decision `dec` (pushing the alternatives a side needs).
    fn expand(
        &mut self,
        ((cb, db), (ca, da)): (SideRef, SideRef),
        (dec, old): (&Dec, &Kept),
        (decs, trail): (&mut Vec<Dec>, &[String]),
    ) -> Option<MirVerdict> {
        let k = self.k;
        let mut run_b = Run::new((self.pb, &mut self.t), k, (0, old.trips.clone()));
        let rb = run_b.advance((cb, db), dec);
        let (used_b, trips) = (run_b.used, run_b.trips);
        let (nb, ndb) = match split(rb, (dec, k), decs)? {
            Ok(x) => x,
            Err(e) => return Some(MirVerdict::Unknown(format!("before: {}", e))),
        };
        let mut run_a = Run::new((self.pa, &mut self.t), k, (1, trips));
        let ra = run_a.advance((ca, da), dec);
        let (used_a, trips) = (run_a.used, run_a.trips);
        let (na, nda) = match split(ra, (dec, k), decs)? {
            Ok(x) => x,
            Err(e) => {
                return Some(MirVerdict::Counterexample(format!(
                    "{}{}: after the step the function fails: {}",
                    show(trail),
                    dec_text(dec),
                    e
                )))
            }
        };
        let mut tr = trail.to_vec();
        tr.push(format!("{}b@{} a@{}", dec_text(dec), nb.pc, na.pc));
        let kept = self.kept((&ndb, &nda), (dec, old), ([&used_b, &used_a], trips));
        self.work.push_back((nb, ndb, na, nda, kept, tr));
        None
    }
}

// TRLC-LINKS: REQ-TC-100
/// Checks that `after` behaves as `before`: the same final machine state for every branch
/// outcome and DO trip count. `k` is the number of exact trip counts distinguished before
/// "more than k".
pub fn check(before: &MFunc, after: &MFunc, k: u32) -> MirVerdict {
    let (mut pb, mut pa) = (prog(before), prog(after));
    let at_jumps = explore((before, &pb), (after, &pa), k);
    if at_jumps.decided() {
        return at_jumps;
    }
    meeting_places(&mut pb, &mut pa);
    let at_labels = explore((before, &pb), (after, &pa), k);
    match at_labels {
        MirVerdict::Unknown(_) => at_jumps,
        _ => at_labels,
    }
}

// TRLC-LINKS: REQ-TC-100
/// Explores the product of the two programs from their entry.
fn explore((before, pb): (&MFunc, &Prog), (after, pa): (&MFunc, &Prog), k: u32) -> MirVerdict {
    let start = Ctl {
        pc: 0,
        post: false,
        pending: None,
        loops: Vec::new(),
        done: false,
    };
    let mut x = Product {
        pb,
        pa,
        t: Terms {
            private: frame_private(before) && frame_private(after),
            entry_frame: entry_frame(before).min(entry_frame(after)),
            ..Terms::default()
        },
        k,
        interrupt: before.interrupt || before.fast_interrupt,
        seen: HashSet::new(),
        work: VecDeque::new(),
    };
    // An interrupt handler may be entered with circular buffers live; any other function has
    // every L register 0 at entry (docs/abi.md).
    let entry = Data {
        circ: if before.interrupt || before.fast_interrupt {
            u16::MAX
        } else {
            0
        },
        ..Data::default()
    };
    x.work.push_back((
        start.clone(),
        entry.clone(),
        start,
        entry,
        Kept::default(),
        Vec::new(),
    ));
    x.run()
}

// TRLC-LINKS: REQ-TC-100
/// The decisions that settle a needed one: each value of it, on top of `d`.
fn alternatives(need: Adv, (d, k): (&Dec, u32)) -> Vec<Dec> {
    let mut out = Vec::new();
    match need {
        Adv::NeedCond(n, f) => out.extend([false, true].map(|v| {
            let mut d2 = d.clone();
            d2.cond.insert((n, f), v);
            d2
        })),
        Adv::NeedCount(r) => out.extend((0..=k).map(|v| {
            let mut d2 = d.clone();
            d2.count.insert(r, v);
            d2
        })),
        Adv::NeedMore(r) => out.extend([false, true].map(|v| {
            let mut d2 = d.clone();
            d2.more.insert(r, v);
            d2
        })),
        Adv::Step(..) | Adv::Fail(_) => {}
    }
    out
}

// TRLC-LINKS: REQ-TC-100
/// Splits on a needed decision (pushing the alternatives) or returns the step.
fn split(r: Adv, (d, k): (&Dec, u32), decs: &mut Vec<Dec>) -> Option<Result<(Ctl, Data), String>> {
    match r {
        Adv::Step(c, x) => Some(Ok((c, x))),
        Adv::Fail(e) => Some(Err(e)),
        need => {
            decs.extend(alternatives(need, (d, k)));
            None
        }
    }
}

// TRLC-LINKS: REQ-TC-100
fn dec_text(d: &Dec) -> String {
    let mut v: Vec<String> = Vec::new();
    for ((c, _), b) in &d.cond {
        v.push(format!("{}={}", c, b));
    }
    for n in d.count.values() {
        v.push(if *n == 0 {
            "trip count > k".to_string()
        } else {
            format!("trip count {}", n)
        });
    }
    for m in d.more.values() {
        v.push(format!("loop continues: {}", m));
    }
    if v.is_empty() {
        String::new()
    } else {
        format!("[{}] ", v.join(", "))
    }
}

// TRLC-LINKS: REQ-TC-100
fn show(trail: &[String]) -> String {
    let tail: Vec<&String> = trail.iter().rev().take(12).collect();
    format!(
        "after {} control steps (last: {})",
        trail.len(),
        tail.iter()
            .rev()
            .map(|x| x.as_str())
            .collect::<Vec<_>>()
            .join("; ")
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use sharc_cc::mir::Imm;

    /// The prologue sharc-cc frame.rs makes for `below` words under the linkage words.
    fn prologue(below: i32) -> MFunc {
        MFunc {
            insts: vec![
                MI::St(Reg::R(2), false, Addr::Post(Reg::I(7), Reg::M(7))),
                MI::Modify(Reg::I(6), Reg::I(7), 1),
                MI::Modify(Reg::I(7), Reg::I(7), -1),
                MI::Modify(Reg::I(7), Reg::I(7), -below),
                MI::Ret,
            ],
            ..Default::default()
        }
    }

    /// Terms with the entry frame of `f` and the entry stack pointer's value.
    fn entry_terms(f: &MFunc) -> (Terms, Tid) {
        let mut t = Terms {
            entry_frame: entry_frame(f),
            ..Terms::default()
        };
        let i7 = t.mk(Node::Base(Res::Reg(Reg::I(7))));
        (t, i7)
    }

    // TRLC-LINKS: REQ-TC-332, REQ-TC-548
    /// Seeded: a stack-pointer access past the frame pointer (a long I7-based stream walking
    /// into the caller's frame) is not the own frame; one up to I6 is. The prologue pushes one
    /// word and sets I6 = I7 + 1: I6 is the entry stack pointer.
    #[test]
    fn stack_pointer_words_past_the_frame_pointer_are_not_own() {
        let f = prologue(10);
        assert_eq!(entry_frame(&f), 0);
        let (t, i7) = entry_terms(&f);
        assert!(own_frame(&t, i7, 0) && own_frame(&t, i7, -15));
        assert!(!own_frame(&t, i7, 1), "above I6: the caller's frame");
    }

    // TRLC-LINKS: REQ-TC-548
    /// A called function's frame pointer lies two words above its entry stack pointer (the
    /// call pushed the caller's I6 and the return address), however far the prologue moves
    /// I7; an interrupt handler that does not set I6 owns nothing above its entry stack
    /// pointer; a stack pointer of unknown relation to the entry value owns nothing.
    #[test]
    fn called_functions_start_with_i6_two_words_above_i7() {
        let f = MFunc {
            insts: vec![MI::Modify(Reg::I(7), Reg::I(7), -10), MI::Ret],
            ..Default::default()
        };
        assert_eq!(entry_frame(&f), 2);
        let (mut t, i7) = entry_terms(&f);
        assert!(own_frame(&t, i7, 2) && !own_frame(&t, i7, 3));
        let e = t.mk(Node::Epoch(0, Vec::new(), None));
        let pre = t.mk(Node::Pre(Res::Reg(Reg::I(7)), e));
        assert!(!own_frame(&t, pre, -5));
        let handler = MFunc {
            interrupt: true,
            ..f
        };
        assert_eq!(entry_frame(&handler), 0);
    }

    // TRLC-LINKS: REQ-TC-548
    /// The canonical start state keeps index registers addressed from the entry stack
    /// pointer, so the entry value keeps one meaning; other index registers are renamed.
    #[test]
    fn canonical_keeps_the_entry_stack_pointer() {
        let mut t = Terms::default();
        let i7 = t.mk(Node::Base(Res::Reg(Reg::I(7))));
        let sp = t.mk(Node::Shift(i7, -58));
        let other = t.mk(Node::App(0, Res::Reg(Reg::I(3)), Vec::new()));
        let mut d = Data::default();
        d.regs.insert(Res::Reg(Reg::I(7)), sp);
        d.regs.insert(Res::Reg(Reg::I(3)), other);
        let c = canonical(&mut t, &d);
        assert_eq!(c.regs.get(&Res::Reg(Reg::I(7))), Some(&sp));
        assert_eq!(c.regs.get(&Res::Reg(Reg::I(3))), None);
    }

    // TRLC-LINKS: REQ-TC-334
    /// Setting MODE1 BR0/BR8 (or writing MODE1) makes I0 and I8 non-linear; clearing does not.
    #[test]
    fn bit_reversal_makes_i0_and_i8_non_linear() {
        let set = MI::Bit("SET", Sys::Mode1, 0b10);
        assert_eq!(circ_after(&set, 0), 1 | 1 << 8);
        assert_eq!(circ_after(&MI::Bit("CLR", Sys::Mode1, 0b11), 0), 0);
        let write = MI::Mov(None, Reg::Sys(Sys::Mode1), Reg::R(0));
        assert_ne!(circ_after(&write, 0), 0);
        assert_eq!(circ_after(&MI::Li(Reg::R(0), Imm::Num(1)), 0), 0);
    }

    /// Helper: wrap `body` in a plain function ending with `Ret`.
    fn plain(body: Vec<MI>) -> MFunc {
        let mut insts = body;
        insts.push(MI::Ret);
        MFunc {
            name: "_t".into(),
            insts,
            ..Default::default()
        }
    }

    // TRLC-LINKS: REQ-TC-100, REQ-TC-337
    /// Independent unconditional ALU ops whose flags are overwritten by a later ALU op may be
    /// reordered (data outputs do not depend on prior flags), while reordering across a flag
    /// reader (`IF cc` or `AddCi`) is rejected.
    #[test]
    fn unconditional_alu_data_output_ignores_prior_flags() {
        let a = MI::Comp(None, Comp::Op2(Op2::FAdd, Reg::R(0), Reg::R(1), Reg::R(2)));
        let b = MI::Comp(None, Comp::Op2(Op2::FAdd, Reg::R(3), Reg::R(4), Reg::R(5)));
        let c = MI::Comp(None, Comp::Comp(Reg::R(0), Reg::R(3)));
        let f1 = plain(vec![a.clone(), b.clone(), c.clone()]);
        let f2 = plain(vec![b.clone(), a.clone(), c]);
        assert!(matches!(check(&f1, &f2, 4), MirVerdict::Proven));

        let cond = MI::Comp(
            Some(Cc::Eq),
            Comp::Op2(Op2::Add, Reg::R(6), Reg::R(7), Reg::R(8)),
        );
        let c1 = plain(vec![a.clone(), cond.clone(), b.clone()]);
        let c2 = plain(vec![a.clone(), b.clone(), cond]);
        assert!(matches!(check(&c1, &c2, 4), MirVerdict::Counterexample(_)));

        let ci = MI::Comp(None, Comp::Op2(Op2::AddCi, Reg::R(6), Reg::R(7), Reg::R(8)));
        let k1 = plain(vec![a.clone(), ci.clone(), b.clone()]);
        let k2 = plain(vec![a, b, ci]);
        assert!(matches!(check(&k1, &k2, 4), MirVerdict::Counterexample(_)));
    }

    // TRLC-LINKS: REQ-TC-100, REQ-TC-337
    /// Independent unconditional shifter ops whose `SZ` is overwritten by a later shifter op
    /// may be reordered; reordering across `IF SZ` is rejected.
    #[test]
    fn shifter_ops_overwrite_shift_flags_without_tainting_data() {
        let s1 = MI::Comp(
            None,
            Comp::Op1(Op1::Fext(23, 8, false), Reg::R(0), Reg::R(1)),
        );
        let s2 = MI::Comp(
            None,
            Comp::Op1(Op1::Fext(23, 8, false), Reg::R(2), Reg::R(3)),
        );
        let s3 = MI::Comp(None, Comp::Op1(Op1::LshiftI(-7), Reg::R(4), Reg::R(0)));
        let f1 = plain(vec![s1.clone(), s2.clone(), s3.clone()]);
        let f2 = plain(vec![s2.clone(), s1.clone(), s3]);
        assert!(matches!(check(&f1, &f2, 4), MirVerdict::Proven));

        let rd = MI::Mov(Some(Cc::Sz), Reg::R(5), Reg::R(6));
        let c1 = plain(vec![s1.clone(), rd.clone(), s2.clone()]);
        let c2 = plain(vec![s1, s2, rd]);
        assert!(matches!(check(&c1, &c2, 4), MirVerdict::Counterexample(_)));
    }

    /// All orders of the numbers below `n`.
    fn orders(n: usize) -> Vec<Vec<usize>> {
        let Some(last) = n.checked_sub(1) else {
            return vec![Vec::new()];
        };
        let put = |o: &Vec<usize>, at: usize| [&o[..at], &[last], &o[at..]].concat();
        let shorter = orders(last);
        let longer = shorter
            .iter()
            .flat_map(|o| (0..n).map(move |at| put(o, at)));
        longer.collect()
    }

    // TRLC-LINKS: REQ-TC-100
    /// Every order of seven stores: two orders give one memory exactly when each two stores that
    /// may meet keep their order. One pointer walks through `_a` and may meet its words only,
    /// another one may meet all but the word beside its own.
    #[test]
    fn stores_have_one_normal_form() {
        let mut t = Terms::default();
        let [a, b, c] = ["_a", "_b", "_c"].map(|name| t.text(name));
        let nodes = [
            Node::Sym(a),
            Node::Sym(b),
            Node::InSym(a, Res::Reg(Reg::I(13))),
            Node::Sym(c),
            Node::Base(Res::Reg(Reg::I(4))),
        ];
        let [a, b, in_a, c, p] = nodes.map(|n| t.mk(n));
        let to: [Desc; 7] = [
            (a, 0, 1),
            (a, 1, 1),
            (b, 0, 1),
            (in_a, 0, 1),
            (c, 0, 1),
            (p, 0, 1),
            (p, 1, 1),
        ];
        let start = t.mk(Node::Base(Res::Mem));
        let meet = |t: &Terms, x: usize, y: usize| !distinct(t, (Some(to[x]), Some(to[y])), true);
        let mut memory_of = BTreeMap::new();
        for order in orders(to.len()) {
            let memory = order.iter().fold(start, |m, &k| {
                let text = t.text(&format!("store {k}"));
                store(&mut t, (text, Some(to[k]), Vec::new()), m)
            });
            let pairs = (0..order.len()).flat_map(|j| (0..j).map(move |i| (i, j)));
            let kept: BTreeSet<_> = pairs
                .map(|(i, j)| (order[i], order[j]))
                .filter(|&(x, y)| meet(&t, x, y))
                .collect();
            let first = *memory_of.entry(kept).or_insert(memory);
            assert_eq!(memory, first, "{order:?}");
        }
        let memories: BTreeSet<_> = memory_of.values().collect();
        assert_eq!(memories.len(), memory_of.len(), "two memories in one");
        assert!((100..5040).contains(&memories.len()), "{}", memories.len());
    }

    // TRLC-LINKS: REQ-TC-100, REQ-TC-332
    /// A global-symbol pointer walked through a hardware loop stays disjoint from stores to a
    /// different global symbol, and still aliases stores to the same symbol.
    #[test]
    fn symbol_pointer_in_loop_stays_disjoint_from_other_global() {
        let mk = |sym: &str, swap: bool| {
            let st_ptr = MI::St(Reg::R(0), false, Addr::PostImm(Reg::I(4), 1));
            let st_abs = MI::St(Reg::R(1), false, Addr::Abs(sym.into(), 0));
            let mut body = vec![
                MI::Li(Reg::I(4), Imm::Sym("_a".into(), 0)),
                MI::Do(Reg::R(2), 1),
                MI::St(Reg::R(0), false, Addr::PostImm(Reg::I(4), 1)),
                MI::LoopEnd(1),
            ];
            if swap {
                body.extend([st_abs, st_ptr]);
            } else {
                body.extend([st_ptr, st_abs]);
            }
            plain(body)
        };
        assert!(matches!(
            check(&mk("_b", false), &mk("_b", true), 4),
            MirVerdict::Proven
        ));
        assert!(matches!(
            check(&mk("_a", false), &mk("_a", true), 4),
            MirVerdict::Counterexample(_)
        ));
    }

    // TRLC-LINKS: REQ-TC-662
    /// MIR translation validation rejects reordering 2-word overlapping SIMD memory accesses.
    #[test]
    fn simd_tv_rejects_two_word_overlap() {
        let r = Reg::R;
        let ld = |rn: u8, off: i32| MI::Ld(r(rn), false, Addr::Off(Reg::I(4), off));
        let st = |rn: u8, off: i32| MI::St(r(rn), false, Addr::Off(Reg::I(4), off));
        let mk = |insts: Vec<MI>| MFunc {
            name: "_f".into(),
            insts,
            ..Default::default()
        };
        let before = mk(vec![
            MI::SimdOn(vec![], 0),
            st(5, 0),
            ld(6, 1),
            MI::SimdOff(0),
            MI::Ret,
        ]);
        let after = mk(vec![
            MI::SimdOn(vec![], 0),
            ld(6, 1),
            st(5, 0),
            MI::SimdOff(0),
            MI::Ret,
        ]);
        assert!(
            matches!(check(&before, &after, 4), MirVerdict::Counterexample(_)),
            "TV must reject 2-word overlapping SIMD reorder"
        );
    }

    // TRLC-LINKS: REQ-TC-662
    /// MIR translation validation rejects clobbering `S10` inside SIMD when read by `FromS`
    /// after `SimdOff`, and proves the same rename when both `R10` and `S10` are dead.
    #[test]
    fn simd_tv_tracks_pey_live_out_across_simd_off() {
        use sharc_cc::mir::{Comp, Op2};
        let r = Reg::R;
        let ld = |rn: u8, off: i32| MI::Ld(r(rn), false, Addr::Off(Reg::I(4), off));
        let fadd = |d: u8, a: u8, b: u8| MI::Comp(None, Comp::Op2(Op2::FAdd, r(d), r(a), r(b)));
        let build = |renamed: bool, read_s10: bool| {
            let mut insts = vec![MI::SimdOn(vec![(r(10), r(1))], 0)];
            if renamed {
                insts.push(MI::Multi(vec![fadd(8, 1, 2), ld(10, 0)]));
                insts.push(fadd(9, 10, 1));
            } else {
                insts.push(fadd(8, 1, 2));
                insts.push(ld(8, 0));
                insts.push(fadd(9, 8, 1));
            }
            insts.push(MI::SimdOff(0));
            if read_s10 {
                insts.push(MI::FromS(r(0), r(10)));
            }
            insts.extend([
                MI::Li(r(10), Imm::Num(0)),
                MI::Li(r(8), Imm::Num(0)),
                MI::Ret,
            ]);
            MFunc {
                name: "_f".into(),
                insts,
                ..Default::default()
            }
        };
        assert!(
            matches!(
                check(&build(false, true), &build(true, true), 4),
                MirVerdict::Counterexample(_)
            ),
            "TV must reject SIMD clobber of S10 live at FromS"
        );
        assert!(
            matches!(
                check(&build(false, false), &build(true, false), 4),
                MirVerdict::Proven
            ),
            "TV should prove SIMD rename when R10 and S10 are both dead at exit"
        );
    }
}

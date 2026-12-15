// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Control flow of the symbolic run (docs/design/ksyn.md 3.6, 6): the PC and loop stacks,
//! counter loops, branches and calls. A branch on concrete flags (counts) goes where its
//! condition says; a conditional branch on a computed value is a guard branch: observed, and
//! taken as the run's course says. A call into the code pushes its return; a call out of it
//! is the guard's routine: observed with the memory, then its given effect is written, and
//! the run goes on after it. `JUMP (LA)`, `POP LOOP` and `POP PCSTK` pop the stacks;
//! `CURLCNTR` reads the innermost loop's passes left. Every executed instruction is recorded
//! as a [`Step`] (the exact evaluator's path).

use sharc_isa::insn::StackOps;
use sharc_isa::{Cond, Insn, Kind, Target};

use crate::sym::V;
use crate::symx::Mx;
use crate::timing::Step;

type R<T> = Result<T, String>;

/// Where the run goes after an instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Go {
    /// The next instruction (or the loop's top at its last one).
    Seq,
    /// A taken branch to instruction `to` of the code (out of it when past its end): a call
    /// (`call`), with loop abort (`la`), delayed (`db`).
    Branch {
        to: usize,
        call: bool,
        la: bool,
        db: bool,
    },
}

/// A running counter loop: its DO, top and last instruction, passes and passes left.
#[derive(Clone, Copy, Debug)]
struct Loop {
    at: usize,
    top: usize,
    end: usize,
    passes: u32,
    left: u32,
}

/// The control state.
#[derive(Clone, Debug, Default)]
pub(crate) struct Flow {
    pub(crate) pc: usize,
    /// Delay slots left after the return branch.
    pub(crate) tail: Option<u32>,
    loops: Vec<Loop>,
    /// The PC stack: a loop's entry (`None`) or a call's return.
    pcs: Vec<Option<usize>>,
}

impl Flow {
    // TRLC-LINKS: REQ-TC-820
    /// `CURLCNTR`: the innermost loop's passes left (all ones outside a loop).
    pub(crate) fn curlcntr(&self) -> u32 {
        self.loops.last().map_or(u32::MAX, |l| l.left)
    }

    // TRLC-LINKS: REQ-TC-820
    /// At the return: no loop and no PC stack entry of the run left.
    pub(crate) fn balanced(&self) -> R<()> {
        if self.loops.is_empty() && self.pcs.is_empty() {
            Ok(())
        } else {
            Err("returns with a loop or PC stack entry left".into())
        }
    }

    // TRLC-LINKS: REQ-TC-820
    /// A type 20 stack instruction (pops only).
    pub(crate) fn stack(&mut self, s: StackOps) -> R<()> {
        let pops = StackOps {
            pop_loop: s.pop_loop,
            pop_pc: s.pop_pc,
            ..StackOps::default()
        };
        if s != pops {
            return Err("a stack instruction other than POP LOOP / POP PCSTK".into());
        }
        if s.pop_loop {
            self.loops.pop().ok_or("POP LOOP with no loop")?;
        }
        if s.pop_pc {
            self.pcs.pop().ok_or("POP PCSTK with an empty PC stack")?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784
    /// A DO at `pc` starting a loop of `passes` passes.
    fn start(&mut self, pc: usize, rel: i32, passes: u32) {
        let end = pc.wrapping_add_signed(rel as isize);
        let l = Loop {
            at: pc,
            top: pc + 1,
            end,
            passes,
            left: passes,
        };
        self.loops.push(l);
        self.pcs.push(None);
    }

    // TRLC-LINKS: REQ-TC-784
    /// To the next instruction: the loop's top after its last instruction while passes are
    /// left; the DO and passes of a loop that terminates here.
    fn advance(&mut self) -> Option<(usize, u32)> {
        let pc = self.pc;
        self.pc += 1;
        let l = self.loops.last_mut().filter(|l| l.end == pc)?;
        if l.left > 1 {
            l.left -= 1;
            self.pc = l.top;
            return None;
        }
        let done = *l;
        self.loops.pop();
        self.pcs.pop();
        Some((done.at, done.passes))
    }

    // TRLC-LINKS: REQ-TC-784
    /// In the last three instructions of the innermost running loop.
    fn tail3(&self) -> bool {
        self.in_tail(3)
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-859
    /// In the last `n` instructions of the innermost running loop.
    fn in_tail(&self, n: usize) -> bool {
        let pc = self.pc;
        self.loops
            .last()
            .is_some_and(|l| (pc..pc + n).contains(&l.end))
    }
}

impl Mx {
    // TRLC-LINKS: REQ-TC-784, REQ-TC-820
    /// Run the instruction at the PC (`len` instructions of code) and move the PC.
    pub(crate) fn exec(&mut self, w: &mut crate::symx::World, insn: &Insn, len: usize) -> R<()> {
        let pc = self.ctl.flow.pc;
        self.ctl.flow.tail = crate::timing::return_tail(self.ctl.flow.tail, insn);
        let tail3 = self.ctl.flow.tail3();
        if let Kind::Do { rel, .. } = insn.kind {
            self.ctl.flow.start(pc, rel, self.lcntr);
        }
        let go = self.step(w, insn)?;
        let taken = go != Go::Seq;
        let exit = match go {
            Go::Seq => self.ctl.flow.advance(),
            Go::Branch { to, call, .. } if call && to >= len => {
                self.tail_call_ok()?;
                self.routine(w);
                self.ctl.flow.advance()
            }
            Go::Branch { to, .. } if to >= len => return Err("a jump out of the code".into()),
            Go::Branch { to, call, la, db } => {
                if call {
                    // A local call (an exit guard's fire code) is no more allowed there.
                    self.tail_call_ok()?;
                }
                self.enter(to, (call, la, db))?;
                None
            }
        };
        self.ctl.trace.push(Step {
            idx: pc,
            taken,
            exit,
            tail3,
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-820
    /// A branch: not taken, the return (an indirect jump: its delay slots, then the end), or
    /// a taken branch to its target.
    pub(crate) fn branch(&mut self, insn: &Insn) -> R<Go> {
        let Kind::Branch {
            call,
            la,
            db,
            target,
            ..
        } = insn.kind
        else {
            return Ok(Go::Seq);
        };
        if insn.op != sharc_isa::Op::None || insn.mv.iter().flatten().next().is_some() {
            return Err("a branch with a compute or a data move".into());
        }
        if !self.decide(insn.cond)? {
            return Ok(Go::Seq);
        }
        let pc = self.ctl.flow.pc;
        let to = match target {
            Target::Indirect { .. } if !call => return Ok(Go::Seq),
            Target::Indirect { .. } => return Err("an indirect call".into()),
            Target::Rel(r) => pc.wrapping_add_signed(r as isize),
            Target::Abs(a) => a.wrapping_sub(self.ctl.base) as usize,
        };
        Ok(Go::Branch { to, call, la, db })
    }

    // TRLC-LINKS: REQ-TC-820
    /// A taken branch to instruction `to` of the code: a call pushes its return, a loop
    /// abort pops the loop.
    fn enter(&mut self, to: usize, (call, la, db): (bool, bool, bool)) -> R<()> {
        if db {
            return Err("a delayed branch into the code".into());
        }
        let f = &mut self.ctl.flow;
        if call {
            f.pcs.push(Some(f.pc + 1));
        }
        if la {
            f.loops.pop().ok_or("JUMP (LA) with no loop")?;
            f.pcs.pop();
        }
        f.pc = to;
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-820
    /// Whether a branch's condition holds: always, on concrete flags as computed, else (a
    /// guard branch, observed) as the course says.
    fn decide(&mut self, c: Cond) -> R<bool> {
        if c.is_true() {
            return Ok(true);
        }
        let f = self.flags[0].ok_or("a conditional branch without flags")?;
        if let V::C(x) = f {
            return holds(c, x);
        }
        self.calls.push(self.obs());
        Ok(self
            .ctl
            .fire
            .get(self.calls.len() - 1)
            .copied()
            .unwrap_or(false))
    }

    // TRLC-LINKS: REQ-TC-859, REQ-TC-978
    /// A call (out of the code, or to the kernel's own fire code) is not among the last
    /// `ctl.call_tail` instructions of a loop.
    fn tail_call_ok(&self) -> R<()> {
        let n = self.ctl.call_tail;
        if n > 0 && self.ctl.flow.in_tail(n) {
            return Err(format!(
                "a routine call among the last {n} instructions of a loop (its RTS would need (LR))"
            ));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-820
    /// The guard's routine runs: observed (registers and memory), then its effect; with
    /// `ctl.keeps` it leaves every data register (both PEs) and index register outside
    /// that set unknown.
    fn routine(&mut self, w: &mut crate::symx::World) {
        let k = self.ctl.entered.len();
        self.ctl.entered.push((self.obs(), self.mem.clone()));
        for (a, v) in self.ctl.effects.get(k).cloned().unwrap_or_default() {
            self.mem.words.insert(a, v);
        }
        if let Some(keeps) = self.ctl.keeps {
            self.forget(w, (k, keeps));
        }
        self.btf = match self.ctl.btf_back {
            true => [Some(true), Some(false)],
            false => [None; 2],
        };
    }

    // TRLC-LINKS: REQ-TC-820, REQ-TC-885
    /// After call `k`: every data register (both PEs) and index register outside `keeps`
    /// unknown.
    fn forget(&mut self, w: &mut crate::symx::World, (k, [keeps, keeps_i]): (usize, [u16; 2])) {
        let out = |m: u16| move |(n, _): &(usize, _)| m >> n & 1 == 0;
        for (n, i) in self.dag[0].iter_mut().enumerate().filter(out(keeps_i)) {
            *i = w.terms.leaf(format!("call{k}I{n}"));
        }
        for (pe, regs) in self.r.iter_mut().enumerate() {
            for (n, r) in regs.iter_mut().enumerate().filter(out(keeps)) {
                *r = w.terms.leaf(format!("call{k}pe{pe}R{n}"));
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-820
/// Whether condition `c` holds on the ALU result `x` (signed, the flags of a compare or a
/// subtraction).
fn holds(c: Cond, x: u32) -> R<bool> {
    let s = x as i32;
    Ok(match c.if_name() {
        "EQ" => s == 0,
        "NE" => s != 0,
        "LT" => s < 0,
        "LE" => s <= 0,
        "GT" => s > 0,
        "GE" => s >= 0,
        n => return Err(format!("a branch on {n}")),
    })
}

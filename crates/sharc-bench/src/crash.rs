// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Crash detection for simulator runs: the core fetching outside the program's code (a
//! return to a bad address, a jump through a clobbered register) stops the run at once with
//! a report of where it came from, instead of running on until the instruction limit.

use sharc_obj::Object;

/// The executable sections of a program: [first, end) word addresses.
#[derive(Debug)]
pub struct CodeMap {
    ranges: Vec<(u32, u32)>,
}

impl CodeMap {
    // TRLC-LINKS: REQ-TC-527
    /// The code ranges of a linked executable (allocated executable sections).
    pub fn of(exe: &Object) -> CodeMap {
        let ranges = exe
            .sections
            .iter()
            .filter(|s| s.flags.alloc && s.flags.exec && s.size > 0)
            .map(|s| (s.addr, s.addr.saturating_add(s.size)))
            .collect();
        CodeMap { ranges }
    }

    // TRLC-LINKS: REQ-TC-527
    /// Whether `pc` addresses a word of the program's code.
    pub fn contains(&self, pc: u32) -> bool {
        self.ranges.iter().any(|&(a, e)| (a..e).contains(&pc))
    }
}

/// Number of addresses a [`Trail`] keeps.
const TRAIL: usize = 8;

/// The last instruction addresses executed, oldest first (a ring).
#[derive(Debug, Default)]
pub struct Trail {
    pcs: [u32; TRAIL],
    n: usize,
}

impl Trail {
    // TRLC-LINKS: REQ-TC-527
    /// Records the address of the instruction about to execute.
    pub fn push(&mut self, pc: u32) {
        self.pcs[self.n % TRAIL] = pc;
        self.n += 1;
    }

    // TRLC-LINKS: REQ-TC-527
    /// The recorded addresses, oldest first.
    pub fn pcs(&self) -> Vec<u32> {
        let k = self.n.min(TRAIL);
        (self.n - k..self.n).map(|i| self.pcs[i % TRAIL]).collect()
    }
}

// TRLC-LINKS: REQ-TC-527
/// True for a function symbol name (excludes linker section-boundary symbols `__start_*` /
/// `__stop_*` that share the first word of a section with its first function).
fn is_func_sym(name: &str) -> bool {
    name.starts_with('_') && !["__start_", "__stop_"].iter().any(|p| name.starts_with(p))
}

// TRLC-LINKS: REQ-TC-527
/// The function symbol (`_name+offset`) an address lies in, or the address.
fn locate(exe: &Object, pc: u32) -> String {
    exe.symbols
        .iter()
        .filter(|s| s.value <= pc && is_func_sym(&s.name))
        .max_by_key(|s| s.value)
        .map_or(format!("{:#x}", pc), |s| {
            format!("{}+{}", s.name, pc - s.value)
        })
}

// TRLC-LINKS: REQ-TC-527
/// The disassembly of the instruction at `pc` (`?` when it is not in a code section or
/// does not decode for the program's processor).
fn insn_at(exe: &Object, pc: u32) -> String {
    let cpu = sharc_isa::target::Cpu::from_elf_flags(exe.flags).unwrap_or_default();
    exe.sections
        .iter()
        .filter(|s| s.flags.exec && !s.flags.nobits)
        .find_map(|s| s.data.get(pc.checked_sub(s.addr)? as usize))
        .and_then(|w| sharc_isa::target::decode(*w, sharc_isa::Space::Isa, cpu).ok())
        .map_or("?".into(), |i| i.to_string())
}

/// Instructions that change the flow (the branch a bad address came from).
const BRANCHES: [&str; 4] = ["JUMP", "CALL", "RTS", "RTI"];

// TRLC-LINKS: REQ-TC-527
/// The instruction that led to the bad address among the executed ones (`prior`, oldest
/// first, disassembled): the last branch (a delayed branch has its two slot instructions
/// after it), else the last instruction.
fn culprit(prior: &[(u32, String)]) -> Option<&(u32, String)> {
    let branch = |t: &String| BRANCHES.iter().any(|b| t.contains(b));
    prior
        .iter()
        .rev()
        .take(3)
        .find(|(_, t)| branch(t))
        .or(prior.last())
}

// TRLC-LINKS: REQ-TC-527
/// The report of a fetch outside the code at `pc` after the trail's instructions: `crash:`,
/// a return (`RTS`/`RTI`) or another branch and where it was, and the instructions that led
/// there.
pub fn report(exe: &Object, trail: &Trail, pc: u32) -> String {
    let pcs = trail.pcs();
    let prior: Vec<(u32, String)> = pcs[..pcs.len().saturating_sub(1)]
        .iter()
        .map(|p| (*p, insn_at(exe, *p)))
        .collect();
    let from = culprit(&prior);
    let ret = from.is_some_and(|(_, t)| t.contains("RTS") || t.contains("RTI"));
    let what = if ret { "return to" } else { "pc" };
    let mut o = format!("crash: {} {:#x} outside the program", what, pc);
    if let Some((f, t)) = from {
        o += &format!(" from {:#x} {} `{}`", f, locate(exe, *f), t);
    }
    o + &listing(exe, &prior)
}

// TRLC-LINKS: REQ-TC-527
/// The report of a simulator stop (`why`, e.g. a reserved memory access) after the trail's
/// instructions, the last of which stopped: `stopped:` and the instructions that led there.
pub fn stopped(exe: &Object, trail: &Trail, why: &str) -> String {
    let prior: Vec<(u32, String)> = trail
        .pcs()
        .into_iter()
        .map(|p| (p, insn_at(exe, p)))
        .collect();
    format!("stopped: {}", why) + &listing(exe, &prior)
}

// TRLC-LINKS: REQ-TC-527
/// `; last pcs:` and each address with its function and instruction.
fn listing(exe: &Object, prior: &[(u32, String)]) -> String {
    let mut o = String::from("; last pcs:");
    for (p, t) in prior {
        o += &format!(" {:#x} {} `{}`;", p, locate(exe, *p), t);
    }
    o
}

#[cfg(test)]
mod tests {
    use super::{culprit, Trail};

    // TRLC-LINKS: REQ-TC-527
    #[test]
    fn the_culprit_is_the_delayed_branch_before_its_slots() {
        let t = |p: u32, s: &str| (p, s.to_string());
        let prior = [
            t(1, "R2 = I6"),
            t(2, "RTS (DB)"),
            t(3, "I7 = MODIFY (I7, 2)"),
            t(4, "R0 = R1"),
        ];
        assert_eq!(culprit(&prior).map(|c| c.0), Some(2));
        assert_eq!(culprit(&prior[2..]).map(|c| c.0), Some(4));
        assert_eq!(culprit(&[]), None);
    }

    // TRLC-LINKS: REQ-TC-527
    #[test]
    fn trail_keeps_the_last_addresses_in_order() {
        let mut t = Trail::default();
        for pc in 0..20 {
            t.push(pc);
        }
        assert_eq!(t.pcs(), (12..20).collect::<Vec<u32>>());
        let mut u = Trail::default();
        u.push(5);
        u.push(9);
        assert_eq!(u.pcs(), vec![5, 9]);
    }
}

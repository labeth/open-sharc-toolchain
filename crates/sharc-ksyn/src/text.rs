// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Assembly text of the parts of an instruction (docs/design/ksyn.md section 2, `emit`): the
//! compute of an op with its registers, and memory accesses through an index register or an
//! absolute address. An instruction is its parts joined by commas.

use crate::desc::{Cmp, Cond, Opc};
use crate::mrt::Bus;

/// The compute of each opcode: `d` and `e` its destinations, `a` and `b` its operands.
const COMPUTE: [(Opc, &str); 18] = [
    (Opc::FMul, "Fd = Fa * Fb"),
    (Opc::FAdd, "Fd = Fa + Fb"),
    (Opc::FSub, "Fd = Fa - Fb"),
    (Opc::FMin, "Fd = MIN(Fa, Fb)"),
    (Opc::FMax, "Fd = MAX(Fa, Fb)"),
    (Opc::FAbs, "Fd = ABS Fa"),
    (Opc::Swap, "Rd = Sa"),
    (Opc::FAddSub, "Fd = Fa + Fb, Fe = Fa - Fb"),
    (Opc::FloatBy, "Fd = FLOAT Ra BY Rb"),
    (Opc::Trunc, "Rd = TRUNC Fa"),
    (Opc::IAdd, "Rd = Ra + Rb"),
    (Opc::ISub, "Rd = Ra - Rb"),
    (Opc::IAnd, "Rd = Ra AND Rb"),
    (Opc::IMul, "Rd = Ra * Rb (SSI)"),
    (Opc::IMin, "Rd = MIN(Ra, Rb)"),
    (Opc::IMax, "Rd = MAX(Ra, Rb)"),
    (Opc::Recips, "Fd = RECIPS Fa"),
    (Opc::Copy, "Rd = Ra"),
];

// TRLC-LINKS: REQ-TC-781
/// The compute of opcode `opc` writing `d` from `s` (operands in emitted order).
pub fn compute(opc: Opc, d: &[u8], s: &[u8]) -> String {
    let regs = [
        ('d', d[0]),
        ('e', d.get(1).copied().unwrap_or(0)),
        ('a', s[0]),
        ('b', s.get(1).copied().unwrap_or(0)),
    ];
    let form = COMPUTE.iter().find(|c| c.0 == opc).map_or("", |c| c.1);
    let mut out = String::new();
    let mut prev = ' ';
    for c in form.chars() {
        match regs.iter().find(|r| r.0 == c) {
            Some(r) if matches!(prev, 'F' | 'R' | 'S') => out += &r.1.to_string(),
            _ => out.push(c),
        }
        prev = c;
    }
    out
}

// TRLC-LINKS: REQ-TC-788
/// The compare of a select `a CMP b` (operands `x`, `y` in emitted order, crate::desc::Cmp::order).
pub fn compare(float: bool, x: u8, y: u8) -> String {
    let f = if float { 'F' } else { 'R' };
    format!("COMP({f}{x}, {f}{y})")
}

// TRLC-LINKS: REQ-TC-788
/// The conditional copy of a select: `d` takes `c` where condition `cc` holds, in each PE by
/// its own flags (a register transfer: the bits, no compute operand or flag touched).
pub fn cond_copy(cc: Cmp, d: u8, c: u8) -> String {
    format!("IF {} R{d} = R{c}", cc.cc())
}

// TRLC-LINKS: REQ-TC-781
/// The memory operand of an access through index register `i`, post-modified by `m`.
pub fn post(bus: Bus, i: u8, m: u8) -> String {
    format!("{}(I{i}, M{m})", bus_name(bus))
}

// TRLC-LINKS: REQ-TC-819
/// The memory operand at index register `i` plus modify register `m`, without update.
pub fn pre(bus: Bus, i: u8, m: u8) -> String {
    format!("{}(M{m}, I{i})", bus_name(bus))
}

// TRLC-LINKS: REQ-TC-890
/// The memory operand at index register `i`, post-modified by `imm`.
pub fn post_imm(bus: Bus, i: u8, imm: i64) -> String {
    format!("{}(I{i}, {imm})", bus_name(bus))
}

// TRLC-LINKS: REQ-TC-786
/// The memory operand at index register `i` plus `imm`, without update.
pub fn pre_imm(bus: Bus, i: u8, imm: i64) -> String {
    format!("{}({imm}, I{i})", bus_name(bus))
}

// TRLC-LINKS: REQ-TC-781
/// The memory operand of an absolute address.
pub fn abs(bus: Bus, addr: &str) -> String {
    format!("{}({addr})", bus_name(bus))
}

// TRLC-LINKS: REQ-TC-781
/// `DM` or `PM`.
pub fn bus_name(bus: Bus) -> &'static str {
    match bus {
        Bus::Dm => "DM",
        Bus::Pm => "PM",
    }
}

// TRLC-LINKS: REQ-TC-781
/// A load of register `r` from `mem`.
pub fn load(r: u8, mem: &str) -> String {
    format!("R{r} = {mem}")
}

// TRLC-LINKS: REQ-TC-781
/// A store of register `r` to `mem` (`swap`: the lane-exchanged pair, `S` source).
pub fn store(mem: &str, r: u8, swap: bool) -> String {
    format!("{mem} = {}{r}", if swap { "S" } else { "R" })
}

// TRLC-LINKS: REQ-TC-781
/// The guard's conditional call.
pub fn call(cond: Cond, sym: &str) -> String {
    branch(cond, "CALL", sym)
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-820
/// The guard's conditional branch `IF cond OP target` (`OP`: `CALL` or `JUMP`).
pub fn branch(cond: Cond, op: &str, target: &str) -> String {
    let c = match cond {
        Cond::Le => "LE",
        Cond::Lt => "LT",
        Cond::Eq => "EQ",
        Cond::Ne => "NE",
    };
    format!("IF {c} {op} {target}")
}

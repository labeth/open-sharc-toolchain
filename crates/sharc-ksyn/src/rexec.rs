// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Running a routine's decoded words on symbolic values (crate::rvalidate): SISD data
//! registers, index registers, memory and flags, from a block's first instruction to where
//! it leaves the block. The words are read in their canonical disassembly (`Insn`'s
//! `Display`); a form outside the routine emitter's (crate::rgen) is refused.

use std::collections::{BTreeMap, BTreeSet};

use sharc_isa::Insn;

use crate::rsem::{Cc, Flag, Sem};
use crate::sym::V;

type R<T> = Result<T, String>;

const PEYEN: u32 = 0x20_0000;

/// The machine state.
#[derive(Clone, Debug)]
pub struct St {
    pub r: [V; 16],
    pub s: [V; 16],
    pub i: [V; 16],
    pub alu: Option<Flag>,
    pub sz: Option<Flag>,
    pub mem: BTreeMap<u32, V>,
    pub simd: bool,
    /// Index registers with a circular buffer: (B, L) (REQ-TC-887).
    pub circ: BTreeMap<usize, (u32, u32)>,
    /// Each PE's BTF where the routine set it (REQ-TC-902).
    pub btf: [Option<bool>; 2],
}

/// Where a run leaves its block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Out {
    Return,
    Jump(u32),
    Br(Cc, u32, u32),
}

/// The routine's words: decoded, the address of the first, and the block starts (a run
/// reaching one falls through to that block).
pub struct Code<'a> {
    pub insns: &'a [Insn],
    pub base: u32,
    pub stops: &'a BTreeSet<u32>,
}

/// Its name only: the state is large and holds references to shared data.
impl<'a> std::fmt::Debug for Code<'a> {
    // TRLC-LINKS: REQ-TC-785
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Code").finish_non_exhaustive()
    }
}

/// A run over the routine's words.
pub struct Ex<'a> {
    pub sem: &'a mut Sem,
    pub code: Code<'a>,
    /// The run-time division's address.
    pub fdiv: u32,
    /// Second copies of words: their address to the first's (one initial value).
    pub canon: BTreeMap<u32, u32>,
    junk: u32,
    /// The instruction running.
    pc: usize,
}

/// Its name only: the state is large and holds references to shared data.
impl<'a> std::fmt::Debug for Ex<'a> {
    // TRLC-LINKS: REQ-TC-785
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Ex").finish_non_exhaustive()
    }
}

/// A value and the ALU flags its instruction sets.
type Res = (V, Option<Flag>);

/// Unary ALU operations: disassembly prefix, operation.
const UNARY: [(&str, &str); 4] = [
    ("ABS ", "fabs"),
    ("FLOAT ", "float"),
    ("TRUNC ", "trunc"),
    ("-", "fneg"),
];

/// Binary operations: separator, float operation, integer operation.
const BINARY: [(&str, &str, &str); 5] = [
    (" * ", "fmul", ""),
    (" + ", "fadd", "iadd"),
    (" - ", "fsub", "isub"),
    (" AND ", "", "iand"),
    (" OR ", "", "ior"),
];

impl<'a> Ex<'a> {
    // TRLC-LINKS: REQ-TC-785
    pub fn new(sem: &'a mut Sem, code: Code<'a>) -> Ex<'a> {
        Ex {
            sem,
            code,
            fdiv: u32::MAX,
            canon: BTreeMap::new(),
            junk: 0,
            pc: 0,
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// Memory word `a`: written, else its initial value.
    pub fn read(&mut self, st: &St, a: u32) -> V {
        if let Some(v) = st.mem.get(&a) {
            return *v;
        }
        let a = self.canon.get(&a).copied().unwrap_or(a);
        self.sem.t.leaf(format!("m@{a:#x}"))
    }

    // TRLC-LINKS: REQ-TC-785
    fn fresh(&mut self) -> V {
        self.junk += 1;
        self.sem.t.leaf(format!("clobbered{}", self.junk))
    }

    // TRLC-LINKS: REQ-TC-785
    /// The text of instruction `i`.
    fn text(&self, i: usize) -> R<String> {
        let t = self.code.insns.get(i).ok_or("the run leaves the code")?;
        Ok(t.to_string())
    }

    // TRLC-LINKS: REQ-TC-785
    /// Run from instruction `start` until the block is left.
    pub fn run(&mut self, st: &mut St, start: usize) -> R<Out> {
        let mut pending: Option<(Cc, u32)> = None;
        self.pc = start;
        for _ in 0..10_000 {
            let addr = self.code.base + self.pc as u32;
            if self.pc != start && self.code.stops.contains(&addr) {
                return Ok(leave(pending, addr));
            }
            let text = self.text(self.pc)?;
            match self
                .flow(st, &text, &mut pending)
                .map_err(|e| format!("{text}: {e}"))?
            {
                Step::Next(n) => self.pc += n,
                Step::Leave(o) => return Ok(o),
                Step::Rts => return self.ret(st, pending),
            }
        }
        Err("no exit from the block".into())
    }

    // TRLC-LINKS: REQ-TC-785
    /// The return: its two delay slots run.
    fn ret(&mut self, st: &mut St, pending: Option<(Cc, u32)>) -> R<Out> {
        for k in 1..=2 {
            let t = self.text(self.pc + k)?;
            self.exec(st, &t)?;
        }
        match pending {
            None => Ok(Out::Return),
            Some(_) => Err("a return after an undecided branch".into()),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// Branches, calls and returns; other instructions run.
    fn flow(&mut self, st: &mut St, text: &str, pending: &mut Option<(Cc, u32)>) -> R<Step> {
        let (cc, body) = split_cond(text);
        if body == "RTS (DB)" && cc.is_none() {
            return Ok(Step::Rts);
        }
        let jump = body
            .strip_prefix("CJUMP ")
            .or_else(|| body.strip_prefix("JUMP "));
        let Some(j) = jump else {
            self.exec(st, text)?;
            return Ok(Step::Next(1));
        };
        let delayed = j.ends_with(" (DB)");
        let target = number(j.trim_end_matches(" (DB)"))?;
        match (delayed, cc) {
            (true, None) if target == self.fdiv => self.call(st, body.starts_with("JUMP")),
            (true, _) => Err(format!("a delayed branch: {text}")),
            (false, None) => Ok(Step::Leave(leave(*pending, target))),
            (false, Some(cc)) => self.branch(st, (cc, target), pending),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// A conditional jump: taken, not taken, or the block's undecided branch.
    fn branch(
        &mut self,
        st: &St,
        (cc, target): (&str, u32),
        pending: &mut Option<(Cc, u32)>,
    ) -> R<Step> {
        let flag = flag_of(st, cc).ok_or("a branch on unknown flags")?;
        match (self.sem.cc(cc, flag), *pending) {
            (Cc::Known(true), p) => Ok(Step::Leave(leave(p, target))),
            (Cc::Known(false), _) => Ok(Step::Next(1)),
            (c, None) => {
                *pending = Some((c, target));
                Ok(Step::Next(1))
            }
            _ => Err("two undecided branches in one block".into()),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// A call of the run-time division (`frame`: after the frame moves, a plain jump).
    fn call(&mut self, st: &mut St, frame: bool) -> R<Step> {
        self.call_pushes(frame)?;
        if frame {
            // The callee returns the frame pointer the sequence saved in R2.
            st.i[6] = st.r[2];
        }
        self.division(st);
        Ok(Step::Next(3))
    }

    // TRLC-LINKS: REQ-TC-785
    /// The call sequence (docs/abi.md): a plain jump after the frame moves (`frame`), the
    /// delay slots pushing the frame and the return address.
    fn call_pushes(&self, frame: bool) -> R<()> {
        let at = |k: usize| {
            let i = (self.pc + k).checked_sub(2)?;
            self.code.insns.get(i).map(ToString::to_string)
        };
        let mut want = vec![(3, "DM(I7, M7) = R2"), (4, "DM(I7, M7) = PC")];
        if frame {
            want.extend([(0, "R2 = I6"), (1, "I6 = I7")]);
        }
        if want.iter().any(|(k, w)| at(*k).as_deref() != Some(*w)) {
            return Err("a call without its frame sequence".into());
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785
    /// `__sharc_fdiv` (docs/abi.md): R0 = R4 / R8, the caller-saved data and index registers
    /// clobbered.
    fn division(&mut self, st: &mut St) {
        st.r[0] = self.sem.op("fdiv", vec![st.r[4], st.r[8]]);
        for r in [1, 2, 4, 8, 12] {
            st.r[r] = self.fresh();
        }
        for i in [4, 12, 13] {
            st.i[i] = self.fresh();
        }
        st.alu = None;
        st.sz = None;
        // ASTAT is the callee's (docs/abi.md)
        st.btf = [None; 2];
    }

    // TRLC-LINKS: REQ-TC-785
    /// One non-branch instruction.
    pub fn exec(&mut self, st: &mut St, text: &str) -> R<()> {
        let (cc, body) = split_cond(text);
        if body == "NOP" {
            return Ok(());
        }
        if let Some(rest) = body.strip_prefix("BIT ") {
            return mode(st, rest);
        }
        if st.simd {
            return Err(format!("{text} runs in SIMD mode"));
        }
        if self.test(st, body)? {
            return Ok(());
        }
        if let Some(args) = body
            .strip_prefix("MODIFY(")
            .and_then(|b| b.strip_suffix(')'))
        {
            return self.modify(st, args);
        }
        let (lhs, rhs) = body
            .split_once(" = ")
            .ok_or_else(|| format!("unknown form {text}"))?;
        if is_mem(lhs) {
            return self.store(st, (cc, lhs), rhs);
        }
        same_dag_load(lhs, rhs)?;
        let res = self.expr(st, rhs)?;
        self.assign(st, (cc, lhs), res)
    }

    // TRLC-LINKS: REQ-TC-886, REQ-TC-887
    /// `MODIFY(In, k)`: In plus the constant k, wrapped in In's circular buffer (PGR 6-21);
    /// a pre-modify address (`DM(k, In)`) is not wrapped.
    fn modify(&mut self, st: &mut St, args: &str) -> R<()> {
        let (i, k) = args.split_once(", ").ok_or("MODIFY")?;
        let n: usize = i
            .strip_prefix('I')
            .and_then(|n| n.parse().ok())
            .ok_or("MODIFY")?;
        let base = crate::symx::word(st.i[n])?;
        let mut to = base.wrapping_add_signed(number(k)?.cast_signed());
        if let Some(&(b, l)) = st.circ.get(&n) {
            let off = i64::from(to.wrapping_sub(b).cast_signed());
            to = b.wrapping_add(off.rem_euclid(i64::from(l)) as u32);
        }
        st.i[n] = V::C(to);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785
    /// `COMP(a, b)` and `BTST a BY k`: the flags they set (false: not a test).
    fn test(&mut self, st: &mut St, body: &str) -> R<bool> {
        if let Some(args) = body.strip_prefix("COMP(").and_then(|b| b.strip_suffix(')')) {
            let (a, b) = args.split_once(", ").ok_or("COMP")?;
            let float = a.starts_with('F');
            st.alu = Some(Flag::Cmp(self.value(st, a)?, self.value(st, b)?, float));
            return Ok(true);
        }
        let Some(rest) = body.strip_prefix("BTST ") else {
            return Ok(false);
        };
        let (a, k) = rest.split_once(" BY ").ok_or("BTST")?;
        let k = k.parse::<u8>().map_err(|_| "BTST bit")?;
        st.sz = Some(Flag::Bit(self.value(st, a)?, k));
        Ok(true)
    }

    // TRLC-LINKS: REQ-TC-785
    /// A store (the call sequence's `= PC` push stores the return address as 0).
    fn store(&mut self, st: &mut St, (cc, lhs): (Option<&str>, &str), rhs: &str) -> R<()> {
        if cc.is_some() {
            return Err(format!("a conditional store to {lhs}"));
        }
        let a = self.address(st, lhs)?;
        let v = if rhs == "PC" {
            V::C(0)
        } else {
            self.value(st, rhs)?
        };
        st.mem.insert(a, v);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785
    /// Write a value (and its ALU flags) to register `lhs`, under condition `cc`.
    fn assign(&mut self, st: &mut St, (cc, lhs): (Option<&str>, &str), res: Res) -> R<()> {
        let Some((v, flag)) = self.guarded(st, (cc, lhs), res)? else {
            return Ok(());
        };
        set(st, lhs, v)?;
        if flag.is_some() || cc.is_some() {
            st.alu = flag;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-785
    /// The value a conditional write leaves (none: the write does not happen).
    fn guarded(&mut self, st: &St, (cc, lhs): (Option<&str>, &str), res: Res) -> R<Option<Res>> {
        let Some(c) = cc else {
            return Ok(Some(res));
        };
        let f = flag_of(st, c).ok_or("a conditional compute on unknown flags")?;
        let old = self.value(st, lhs)?;
        Ok(match self.sem.cc(c, f) {
            Cc::Known(true) => Some(res),
            Cc::Known(false) => None,
            s => Some((self.sem.sel(s, res.0, old), None)),
        })
    }

    // TRLC-LINKS: REQ-TC-785
    /// A right-hand side: its value and the ALU flags it sets.
    fn expr(&mut self, st: &mut St, e: &str) -> R<Res> {
        if let Ok(n) = number(e) {
            return Ok((V::C(n), None));
        }
        if is_mem(e) {
            let a = self.address(st, e)?;
            return Ok((self.read(st, a), None));
        }
        if let Some(r) = self.unary(st, e)? {
            return Ok(r);
        }
        if let Some(r) = self.binary(st, e)? {
            return Ok(r);
        }
        Ok((self.value(st, e)?, None))
    }

    // TRLC-LINKS: REQ-TC-785
    /// `PASS a`, `BSET a BY k`, `BCLR a BY k` and the unary ALU operations.
    fn unary(&mut self, st: &mut St, e: &str) -> R<Option<Res>> {
        if let Some(a) = e.strip_prefix("PASS ") {
            let v = self.value(st, a)?;
            return Ok(Some((v, Some(Flag::Val(v, a.starts_with('F'))))));
        }
        let bit = |p: &str, name| e.strip_prefix(p).map(|r| (name, r));
        if let Some((name, rest)) = bit("BSET ", "bset").or_else(|| bit("BCLR ", "bclr")) {
            let (a, k) = rest.split_once(" BY ").ok_or("BSET/BCLR")?;
            let v = self.value(st, a)?;
            // A shifter operation: SZ changes, the ALU flags do not.
            st.sz = None;
            return Ok(Some((self.sem.op(&format!("{name}{k}"), vec![v]), None)));
        }
        let op = UNARY
            .iter()
            .find_map(|(p, n)| e.strip_prefix(p).map(|a| (*n, a)));
        op.map(|(n, a)| self.alu(n, &[a], st)).transpose()
    }

    // TRLC-LINKS: REQ-TC-785
    /// `MIN(a, b)`, `MAX(a, b)` and the binary operations.
    fn binary(&mut self, st: &St, e: &str) -> R<Option<Res>> {
        let call = |f: &str, name| {
            e.strip_prefix(f)
                .and_then(|x| x.strip_suffix(')'))
                .map(|a| (name, a))
        };
        if let Some((name, args)) = call("MIN(", "fmin").or_else(|| call("MAX(", "fmax")) {
            let (a, b) = args.split_once(", ").ok_or("MIN/MAX")?;
            return self.alu(name, &[a, b], st).map(Some);
        }
        let Some((a, b, f, i)) = BINARY
            .iter()
            .find_map(|(sep, f, i)| e.split_once(sep).map(|(a, b)| (a, b, f, i)))
        else {
            return Ok(None);
        };
        let name = if a.starts_with('F') { f } else { i };
        match *name {
            "" => Err(format!("unknown form {e}")),
            // The multiplier leaves the ALU flags alone.
            "fmul" => {
                let args = vec![self.value(st, a)?, self.value(st, b)?];
                Ok(Some((self.sem.op(name, args), None)))
            }
            _ => self.alu(name, &[a, b], st).map(Some),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    fn alu(&mut self, name: &str, args: &[&str], st: &St) -> R<Res> {
        let vals = args
            .iter()
            .map(|a| self.value(st, a))
            .collect::<R<Vec<_>>>()?;
        let v = self.sem.op(name, vals);
        let float = name.starts_with('f');
        Ok((v, Some(Flag::Val(v, float))))
    }

    // TRLC-LINKS: REQ-TC-785
    /// A register or an immediate.
    fn value(&mut self, st: &St, x: &str) -> R<V> {
        if let Ok(n) = number(x) {
            return Ok(V::C(n));
        }
        let (kind, n) = reg(x)?;
        match kind {
            'R' | 'F' => Ok(st.r[n]),
            'S' => Ok(st.s[n]),
            'I' => Ok(st.i[n]),
            _ => Err(format!("unknown operand {x}")),
        }
    }

    // TRLC-LINKS: REQ-TC-785
    /// The address of `DM(..)` / `PM(..)`: absolute or `(imm, In)`.
    fn address(&mut self, st: &St, m: &str) -> R<u32> {
        let inner = &m[3..m.len() - 1];
        match inner.split_once(", ") {
            None => number(inner),
            Some((k, i)) => {
                let base = crate::symx::word(self.value(st, i)?)?;
                Ok(base.wrapping_add_signed(number(k)?.cast_signed()))
            }
        }
    }
}

/// What a flow instruction does.
enum Step {
    /// Go on `n` instructions further.
    Next(usize),
    Leave(Out),
    Rts,
}

// TRLC-LINKS: REQ-TC-785
/// The exit to `t`: a jump, or the fall side of an undecided branch.
fn leave(pending: Option<(Cc, u32)>, t: u32) -> Out {
    match pending {
        Some((c, taken)) => Out::Br(c, taken, t),
        None => Out::Jump(t),
    }
}

// TRLC-LINKS: REQ-TC-785
/// A memory operand.
fn is_mem(x: &str) -> bool {
    x.starts_with("DM(") || x.starts_with("PM(")
}

// TRLC-LINKS: REQ-TC-785
/// Write register `lhs`.
fn set(st: &mut St, lhs: &str, v: V) -> R<()> {
    let (kind, n) = reg(lhs)?;
    match kind {
        'R' | 'F' => st.r[n] = v,
        'S' => st.s[n] = v,
        'I' => st.i[n] = v,
        _ => return Err(format!("unknown register {lhs}")),
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-785
/// `IF cc body` -> (cc, body).
fn split_cond(text: &str) -> (Option<&str>, &str) {
    let Some(rest) = text.strip_prefix("IF ") else {
        return (None, text);
    };
    let (cc, body) = match rest.strip_prefix("NOT ") {
        Some(r) => r.split_once(' ').map(|(c, b)| (&rest[..4 + c.len()], b)),
        None => rest.split_once(' '),
    }
    .unwrap_or((rest, ""));
    (Some(cc), body)
}

// TRLC-LINKS: REQ-TC-785
/// The flags condition `cc` reads.
fn flag_of(st: &St, cc: &str) -> Option<Flag> {
    if cc.ends_with("SZ") {
        st.sz
    } else {
        st.alu
    }
}

// TRLC-LINKS: REQ-TC-785
fn mode(st: &mut St, rest: &str) -> R<()> {
    let upper = rest.to_ascii_uppercase();
    let astat = [(" ASTATX ", 0), (" ASTATY ", 1)]
        .into_iter()
        .find_map(|(reg, pe)| upper.split_once(reg).map(|(op, bits)| (op, bits, pe)));
    if let Some(bit) = astat {
        return btf_bit(st, bit, rest);
    }
    let (op, bits) = match rest.split_once(" MODE1 ") {
        Some(x) => x,
        None => return Err(format!("BIT {rest}")),
    };
    if number(bits)? != PEYEN {
        return Err(format!("a mode change other than PEYEN: BIT {rest}"));
    }
    st.simd = op == "SET";
    Ok(())
}

// TRLC-LINKS: REQ-TC-785, REQ-TC-902
/// A set or clear `op` of `bits` in PE `pe`'s ASTAT: only BTF, on both PEs in SIMD.
fn btf_bit(st: &mut St, (op, bits, pe): (&str, &str, usize), rest: &str) -> R<()> {
    if number(bits)? != crate::emit_frame::BTF || !matches!(op, "SET" | "CLR") {
        return Err(format!(
            "an ASTAT bit operation other than on BTF: BIT {rest}"
        ));
    }
    st.btf[pe] = Some(op == "SET");
    if st.simd {
        st.btf[1 - pe] = Some(op == "SET");
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-785
/// A register name: kind letter and number.
fn reg(x: &str) -> R<(char, usize)> {
    let mut c = x.chars();
    let kind = c.next().ok_or("empty operand")?;
    let n: usize = c
        .as_str()
        .parse()
        .map_err(|_| format!("unknown operand {x}"))?;
    if n < 16 {
        Ok((kind, n))
    } else {
        Err(format!("unknown register {x}"))
    }
}

// TRLC-LINKS: REQ-TC-785
/// A number: hexadecimal `0x..` or decimal (possibly negative).
pub fn number(x: &str) -> R<u32> {
    let bad = || format!("not a number: {x}");
    match x.strip_prefix("0x").or_else(|| x.strip_prefix("0X")) {
        Some(h) => u32::from_str_radix(h, 16).map_err(|_| bad()),
        None => x.parse::<i64>().map(|v| v as u32).map_err(|_| bad()),
    }
}

// TRLC-LINKS: REQ-TC-886
/// A DAG register loaded through an index register of its own DAG is refused (PGR 9-13).
fn same_dag_load(lhs: &str, rhs: &str) -> R<()> {
    let dag = |r: &str| {
        let n: u8 = r.get(1..)?.parse().ok()?;
        "IMLB".contains(r.get(..1)?).then_some(n >= 8)
    };
    let via = rhs
        .strip_suffix(')')
        .and_then(|m| m.rsplit_once(", "))
        .map(|x| x.1);
    match (dag(lhs), via.and_then(dag)) {
        (Some(a), Some(b)) if a == b && is_mem(rhs) => {
            Err(format!("{lhs} loaded through a register of its own DAG"))
        }
        _ => Ok(()),
    }
}

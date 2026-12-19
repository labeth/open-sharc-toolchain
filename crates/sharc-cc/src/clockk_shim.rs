// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Lean guard shim for fast-fire clocked kernels (`SIR_CLOCK_FAST_FIRE=1`, REQ-TC-956).
//!
//! Replaces [`crate::clockk::shim`] when [`sir::clock::Request::fast_fire`] is set: saves
//! only the caller-saved DAG registers the kernel uses across the fire, restores constant
//! circular `L` registers directly without stack traffic, and transfers DAG1 registers in
//! one cycle through a free DAG2 pointer (`I12` or `I13`) with pointer latency hidden by
//! frame reservation and argument setup.

use crate::clockk::{arguments, kept, mode_bits, Argument, ARG_REGS, CALLER_SAVED_DAG};
use crate::mir::{MFunc, Reg, Sys, MI};
use sharc_ksyn::emit::Kernel;
use sir::clock::Request;
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-956
/// Whether assembly text `asm` contains register token `reg` at word boundaries.
fn asm_uses_reg(asm: &str, reg: &str) -> bool {
    let bytes = asm.as_bytes();
    let rb = reg.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut from = 0;
    while let Some(pos) = asm[from..].find(reg) {
        let start = from + pos;
        let end = start + rb.len();
        let left_ok = start == 0 || !is_id(bytes[start - 1]);
        let right_ok = end == bytes.len() || !is_id(bytes[end]);
        if left_ok && right_ok {
            return true;
        }
        from = start + 1;
    }
    false
}

// TRLC-LINKS: REQ-TC-956
/// Parses one non-zero `L{n} = <val>;` assignment line into `(n, parsed_literal)`.
fn parse_circular_len(line: &str) -> Option<(u8, Option<i64>)> {
    let stmt = line.trim().strip_suffix(';')?;
    let (reg, val) = stmt.split_once(" = ")?;
    let n = reg.strip_prefix('L')?.parse::<u8>().ok()?;
    let val = val.trim();
    (val != "0").then(|| (n, val.parse::<i64>().ok()))
}

// TRLC-LINKS: REQ-TC-956
/// Circular DAG registers of `asm`, each mapped to its constant non-zero length when every
/// non-zero assignment to `L{n}` uses the same integer literal, else `None`.
fn circular_lens(asm: &str) -> BTreeMap<u8, Option<i64>> {
    let mut out: BTreeMap<u8, Option<i64>> = BTreeMap::new();
    for (n, parsed) in asm.lines().filter_map(parse_circular_len) {
        out.entry(n)
            .and_modify(|cur| {
                if *cur != parsed {
                    *cur = None;
                }
            })
            .or_insert(parsed);
    }
    out
}

// TRLC-LINKS: REQ-TC-956, REQ-TC-942
/// The subset of [`CALLER_SAVED_DAG`] that kernel `k` needs preserved across a guard fire:
/// for an exit guard, only registers in its chains, pointers, live tracked instance
/// register, and loaded modify registers; for a call guard, every caller-saved DAG register
/// mentioned in `k.asm`.
fn caller_saved_used(k: &Kernel) -> Vec<String> {
    if !k.exit {
        return CALLER_SAVED_DAG
            .iter()
            .filter(|r| asm_uses_reg(&k.asm, r))
            .map(|r| (*r).to_string())
            .collect();
    }
    let mut used: BTreeSet<String> = BTreeSet::new();
    for c in &k.addressing.chains {
        used.insert(format!("I{}", c.ireg));
    }
    for p in &k.pointers {
        used.insert(format!("I{}", p.ireg));
    }
    for &(m, _) in &k.addressing.mloads {
        used.insert(format!("M{m}"));
    }
    if let Some(i) = k.track_i {
        used.insert(format!("I{i}"));
    }
    CALLER_SAVED_DAG
        .iter()
        .filter(|r| used.contains(**r))
        .map(|r| (*r).to_string())
        .collect()
}

// TRLC-LINKS: REQ-TC-956
/// Appends `reg` to `dag` if not already present.
fn push_unique(dag: &mut Vec<String>, reg: String) {
    if !dag.contains(&reg) {
        dag.push(reg);
    }
}

// TRLC-LINKS: REQ-TC-956
/// Collects the ordered list of DAG registers saved across the guard fire.
fn collect_saved_dag(k: &Kernel, circ: &BTreeMap<u8, Option<i64>>) -> Vec<String> {
    let mut dag = caller_saved_used(k);
    for (&c, &len) in circ {
        push_unique(&mut dag, format!("B{c}"));
        push_unique(&mut dag, format!("I{c}"));
        if len.is_none() {
            push_unique(&mut dag, format!("L{c}"));
        }
    }
    dag
}

// TRLC-LINKS: REQ-TC-956
/// Whether DAG register name `reg` (`I`/`B`/`M`/`L` + number) belongs to DAG1 (`0..=7`).
fn is_dag1(reg: &str) -> bool {
    reg.get(1..)
        .and_then(|n| n.parse::<u8>().ok())
        .is_some_and(|n| n < 8)
}

// TRLC-LINKS: REQ-TC-956
/// Restore sort key for DAG registers: `B` before `I`/`M` (writing `B` loads `I`), then `L`.
fn dag_restore_order(reg: &str) -> u8 {
    match reg.as_bytes()[0] {
        b'B' => 0,
        b'L' => 2,
        _ => 1,
    }
}

// TRLC-LINKS: REQ-TC-956
/// Selects a free caller-saved DAG2 pointer (`I12` or `I13`) for direct PM-bus DAG1 saves,
/// or `None` when no DAG1 register needs saving or neither pointer is free.
fn pick_pm_ptr(dag1_empty: bool, dag: &[String], args: &[Argument]) -> Option<&'static str> {
    if dag1_empty {
        return None;
    }
    let free = |reg: &&str| {
        !dag.iter().any(|x| x == *reg) && !args.iter().any(|a| asm_uses_reg(&a.from, reg))
    };
    ["I12", "I13"].into_iter().find(free)
}

// TRLC-LINKS: REQ-TC-956
/// Instructions that load [`Argument`] `arg` into data register `to`, using single-cycle
/// `+ 1` / `- 1` increments when `arg.plus` is `1` or `-1`.
fn arg_load_fast(arg: &Argument, to: &str) -> Vec<String> {
    let mut lines = vec![format!("{to} = {}", arg.from)];
    match arg.plus {
        0 => {}
        1 => lines.push(format!("{to} = {to} + 1")),
        -1 => lines.push(format!("{to} = {to} - 1")),
        p => {
            lines.push(format!("R1 = {p}"));
            lines.push(format!("{to} = {to} + R1"));
        }
    }
    lines
}

/// Saved DAG register `(stack_slot, register_name)` pair.
type DagSlot = (usize, String);

/// Planned stack layout and register sets for [`shim_fast`].
struct ShimPlan {
    circ: BTreeMap<u8, Option<i64>>,
    live: Vec<String>,
    kept: Vec<u8>,
    args: Vec<Argument>,
    out: usize,
    dag_len: usize,
    total: usize,
    dag1: Vec<DagSlot>,
    dag2: Vec<DagSlot>,
    pm_ptr: Option<&'static str>,
    /// `SIR_CLOCK_LEAN_FIRE=1` (REQ-TC-1151): the routine whose writes decide, at the
    /// module's emission, which DAG saves stay ([`trim`]).
    lean: Option<String>,
}

impl ShimPlan {
    // TRLC-LINKS: REQ-TC-956, REQ-TC-942
    /// Computes the stack layout, saved DAG register partition, and arguments for `k`.
    fn build(
        k: &Kernel,
        (r, resident, lean): (&Request, bool, bool),
        vals: &[String],
    ) -> Result<Self, String> {
        let circ = circular_lens(&k.asm);
        let dag = collect_saved_dag(k, &circ);
        let lanes = |n: u8| [format!("R{n}"), format!("S{n}")];
        let live: Vec<String> = (0..16u8)
            .filter(|n| k.live >> n & 1 != 0)
            .flat_map(lanes)
            .collect();
        let kept = kept(k, r, vals)?;
        let frame_len = kept.len() * 2;
        let mut args = arguments(k, (r, resident))?;
        let out = (args.len() + usize::from(frame_len > 0)).saturating_sub(ARG_REGS.len());
        if frame_len > 0 {
            args.push(Argument {
                from: "I7".into(),
                plus: (1 + out + dag.len()) as i64,
            });
        }
        let dag_len = dag.len();
        let total = out + dag_len + frame_len + live.len();
        let (dag1, dag2): (Vec<_>, Vec<_>) = dag
            .iter()
            .enumerate()
            .map(|(j, reg)| (out + 1 + j, reg.clone()))
            .partition(|(_, reg)| is_dag1(reg));
        let pm_ptr = pick_pm_ptr(dag1.is_empty(), &dag, &args);
        Ok(Self {
            circ,
            live,
            kept,
            args,
            out,
            dag_len,
            total,
            dag1,
            dag2,
            pm_ptr,
            lean: lean.then(|| r.exact.to_string()),
        })
    }

    // TRLC-LINKS: REQ-TC-1151
    /// Line `l`, which saves or restores DAG register `reg`, with the mark that keeps it only
    /// where the routine may write `reg` (or, for a circular buffer's `I`, its `B`) when the
    /// shim is lean; `l` itself otherwise. An `L` register is the shim's own write: no mark.
    fn marked(&self, l: String, reg: &str) -> String {
        let Some(routine) = &self.lean else { return l };
        let n = reg.get(1..).and_then(|n| n.parse::<u8>().ok());
        let circ = n.is_some_and(|n| self.circ.contains_key(&n));
        let guard = match (reg.as_bytes()[0], n) {
            (b'L', _) => return l,
            (b'I', Some(n)) if circ && CALLER_SAVED_DAG.contains(&reg) => format!("{reg},B{n}"),
            (b'I', Some(n)) if circ => format!("B{n}"),
            _ => reg.to_string(),
        };
        format!("{l}{MARK}{guard} {routine}")
    }

    // TRLC-LINKS: REQ-TC-1151
    /// Line `l`, which sets circular length register `L{c}` for the routine or back for the
    /// kernel, with the mark that keeps it only where the routine reads or writes `I{c}` when
    /// the shim is lean; `l` itself otherwise.
    fn marked_use(&self, l: String, c: u8) -> String {
        match &self.lean {
            Some(routine) => format!("{l}{MARK_USE}I{c} {routine}"),
            None => l,
        }
    }

    // TRLC-LINKS: REQ-TC-956
    /// Base stack offset above `I7_new` where saved live data registers begin.
    fn live_base(&self) -> usize {
        self.out + self.dag_len + self.kept.len() * 2 + 1
    }

    // TRLC-LINKS: REQ-TC-956
    /// Emits frame reservation, live/kept/DAG2 saves, fallback DAG1 saves, and `L{c} = 0`.
    fn emit_saves(&self, lines: &mut Vec<String>) {
        if let Some(ip) = self.pm_ptr {
            lines.push(format!("{ip} = I7"));
        }
        if self.total > 0 {
            lines.push(format!("MODIFY(I7, -{})", self.total));
        }
        let live_base = self.live_base();
        lines.extend(
            self.live
                .iter()
                .enumerate()
                .map(|(j, reg)| format!("DM({}, I7) = {reg}", live_base + j)),
        );
        let frame_base = self.out + self.dag_len + 1;
        for (i, &rn) in self.kept.iter().enumerate() {
            lines.push(format!("DM({}, I7) = R{rn}", frame_base + 2 * i));
            lines.push(format!("DM({}, I7) = S{rn}", frame_base + 2 * i + 1));
        }
        lines.extend(
            self.dag2
                .iter()
                .map(|(slot, reg)| self.marked(format!("DM({slot}, I7) = {reg}"), reg)),
        );
        if self.pm_ptr.is_none() {
            lines.extend(self.dag1.iter().flat_map(|(slot, reg)| {
                [format!("R0 = {reg}"), format!("DM({slot}, I7) = R0")].map(|l| self.marked(l, reg))
            }));
        }
        lines.extend((self.circ.keys()).map(|&c| self.marked_use(format!("L{c} = 0"), c)));
    }

    // TRLC-LINKS: REQ-TC-956
    /// Emits argument loads, outgoing stack argument stores, and PM-bus DAG1 saves.
    fn emit_args_and_pm_saves(&self, lines: &mut Vec<String>) {
        for (j, arg) in self.args.iter().enumerate() {
            let to = ARG_REGS.get(j).copied().unwrap_or("R0");
            lines.extend(arg_load_fast(arg, to));
            if j >= ARG_REGS.len() {
                lines.push(format!("DM({}, I7) = R0", 1 + j - ARG_REGS.len()));
            }
        }
        let Some(ip) = self.pm_ptr else { return };
        for (slot, reg) in &self.dag1 {
            let off_old = (*slot as i64) - (self.total as i64);
            lines.push(self.marked(format!("PM({off_old}, {ip}) = {reg}"), reg));
        }
    }

    // TRLC-LINKS: REQ-TC-956
    /// Emits constant circular length reloads (`L{c} = v`).
    fn emit_const_lens(&self, lines: &mut Vec<String>) {
        lines.extend(
            self.circ
                .iter()
                .filter_map(|(&c, &len)| len.map(|v| self.marked_use(format!("L{c} = {v}"), c))),
        );
    }

    // TRLC-LINKS: REQ-TC-956
    /// Emits register restores after `r.exact` returns using PM-bus pointer `ip`.
    fn emit_restores_pm(
        &self,
        lines: &mut Vec<String>,
        (dag1_back, dag2_back): (&[DagSlot], &[DagSlot]),
        ip: &str,
    ) {
        lines.push(format!("{ip} = I7"));
        lines.extend(
            dag2_back
                .iter()
                .map(|(slot, reg)| self.marked(format!("{reg} = DM({slot}, I7)"), reg)),
        );
        let live_base = self.live_base();
        lines.extend(
            self.live
                .iter()
                .enumerate()
                .map(|(j, reg)| format!("{reg} = DM({}, I7)", live_base + j)),
        );
        self.emit_const_lens(lines);
        lines.extend(
            dag1_back
                .iter()
                .map(|(slot, reg)| self.marked(format!("{reg} = PM({slot}, {ip})"), reg)),
        );
    }

    // TRLC-LINKS: REQ-TC-956
    /// Emits register restores after `r.exact` returns using `R0` staging for DAG1.
    fn emit_restores_r0(
        &self,
        lines: &mut Vec<String>,
        (dag1_back, dag2_back): (&[DagSlot], &[DagSlot]),
    ) {
        lines.extend(
            dag2_back
                .iter()
                .map(|(slot, reg)| self.marked(format!("{reg} = DM({slot}, I7)"), reg)),
        );
        lines.extend(dag1_back.iter().flat_map(|(slot, reg)| {
            [format!("R0 = DM({slot}, I7)"), format!("{reg} = R0")].map(|l| self.marked(l, reg))
        }));
        self.emit_const_lens(lines);
        let live_base = self.live_base();
        lines.extend(
            self.live
                .iter()
                .enumerate()
                .map(|(j, reg)| format!("{reg} = DM({}, I7)", live_base + j)),
        );
    }

    // TRLC-LINKS: REQ-TC-956
    /// Emits the full post-call restore sequence with `B` before `I`/`M` before `L`.
    fn emit_restores(&self, lines: &mut Vec<String>) {
        let mut dag2_back = self.dag2.clone();
        dag2_back.sort_by_key(|(_, reg)| dag_restore_order(reg));
        let mut dag1_back = self.dag1.clone();
        dag1_back.sort_by_key(|(_, reg)| dag_restore_order(reg));
        match self.pm_ptr {
            Some(ip) => self.emit_restores_pm(lines, (&dag1_back, &dag2_back), ip),
            None => self.emit_restores_r0(lines, (&dag1_back, &dag2_back)),
        }
    }
}

// TRLC-LINKS: REQ-TC-956
/// Lean fast-fire guard shim (`SIR_CLOCK_FAST_FIRE=1`): saves only the caller-saved DAG
/// registers the kernel actually holds across the fire, restores constant circular `L`
/// registers directly without stack traffic, saves/restores DAG1 registers in one
/// instruction through a free DAG2 pointer (`I12` or `I13`) with latency hidden by frame
/// reservation and argument loads, and saves/restores DAG2 registers directly via `I7`.
pub(crate) fn shim_fast(
    k: &Kernel,
    (r, resident, lean): (&Request, bool, bool),
    vals: &[String],
) -> Result<String, String> {
    let plan = ShimPlan::build(k, (r, resident, lean), vals)?;
    let bits = mode_bits(&k.asm);
    let mut lines: Vec<String> = bits
        .iter()
        .flat_map(|b| [format!("BIT CLR MODE1 {b}"), "NOP".into()])
        .collect();
    plan.emit_saves(&mut lines);
    plan.emit_args_and_pm_saves(&mut lines);
    lines.push(format!("CJUMP {} (DB)", r.exact));
    lines.extend(["DM(I7, M7) = R2".into(), "DM(I7, M7) = PC".into()]);
    plan.emit_restores(&mut lines);
    if plan.total > 0 {
        lines.push(format!("MODIFY(I7, {})", plan.total));
    }
    lines.push("RTS (DB)".into());
    lines.push(bits.map_or("NOP".into(), |b| format!("BIT SET MODE1 {b}")));
    lines.push("NOP".into());
    let body: String = lines
        .iter()
        .map(|l| match l.split_once(" //@") {
            Some((code, mark)) => format!("    {code}; //@{mark}\n"),
            None => format!("    {l};\n"),
        })
        .collect();
    Ok(format!(".section .text\n{}:\n{body}", r.routine))
}

/// The comment that marks a lean shim's line (REQ-TC-1151): `//@w REGS ROUTINE`, the line
/// kept only where routine `ROUTINE` may write one of the comma-separated `REGS`.
const MARK: &str = " //@w ";

/// As [`MARK`], for a line kept only where the routine may read or write one of `REGS`.
const MARK_USE: &str = " //@u ";

// TRLC-LINKS: REQ-TC-1151
/// Every register the finished function `mf` may write (its return's I12 included), and
/// with `reads` every one it may read too; `None` when that is not known: a call (its
/// callee may write `B` registers, which the per-callee sets of `-fipa-ra` do not track), an
/// indirect jump other than the return, an `RTI`, inline or verbatim assembly, or a register
/// left virtual.
fn touches(mf: &MFunc, reads: bool) -> Option<BTreeSet<Reg>> {
    let mut s = BTreeSet::new();
    mf.insts.iter().try_for_each(|mi| scan(mi, reads, &mut s))?;
    Some(s)
}

// TRLC-LINKS: REQ-TC-1151
/// Adds what `mi` writes (and with `reads` reads) to `s` ([`touches`]); `None` when that
/// is not known.
fn scan(mi: &MI, reads: bool, s: &mut BTreeSet<Reg>) -> Option<()> {
    match mi {
        MI::Raw(_) | MI::Asm(_) | MI::Call(_) | MI::CallInd(_) | MI::Rti => None,
        MI::JumpInd(Reg::M(14), Reg::I(12), _) => {
            s.extend([Reg::M(14), Reg::I(12)].into_iter().filter(|_| reads));
            Some(())
        }
        MI::JumpInd(..) => None,
        MI::Ret => {
            s.insert(Reg::I(12));
            Some(())
        }
        MI::Multi(v) => v.iter().try_for_each(|p| scan(p, reads, s)),
        m => add_regs(m, reads, s),
    }
}

// TRLC-LINKS: REQ-TC-1151
/// Adds the registers `m` defines (and with `reads` uses) to `s`; `None` if one is virtual.
fn add_regs(m: &MI, reads: bool, s: &mut BTreeSet<Reg>) -> Option<()> {
    let (d, u) = m.defs_uses();
    let u = u.into_iter().filter(|_| reads);
    let regs: Vec<Reg> = d.into_iter().chain(u).collect();
    if regs.iter().any(|r| matches!(r, Reg::V(_))) {
        return None;
    }
    s.extend(regs);
    Some(())
}

// TRLC-LINKS: REQ-TC-1151
/// The DAG register named `n` (`I`, `M`, `B` or `L` and its number).
fn dag_reg(n: &str) -> Option<Reg> {
    let k = n.get(1..)?.parse::<u8>().ok()?;
    match n.as_bytes().first()? {
        b'I' => Some(Reg::I(k)),
        b'M' => Some(Reg::M(k)),
        b'B' => Some(Reg::Sys(Sys::B(k))),
        b'L' => Some(Reg::Sys(Sys::L(k))),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1151
/// File-scope assembly line `l` as emitted with the module's finished functions `funcs`: a
/// lean shim's marked save or restore is dropped when the routine it calls is one of
/// `funcs` and writes none of the line's registers (the kernel's value stays where it is
/// across the call), a marked circular length when the routine neither reads nor writes
/// the index register; else the line is kept without its mark. Any other line is `l`.
pub(crate) fn trim<'a>(l: &'a str, funcs: &[MFunc]) -> Option<&'a str> {
    let (code, mark, reads) = match (l.split_once(MARK), l.split_once(MARK_USE)) {
        (Some((code, mark)), _) => (code, mark, false),
        (None, Some((code, mark))) => (code, mark, true),
        (None, None) => return Some(l),
    };
    let (regs, routine) = mark.split_once(' ').unwrap_or((mark, ""));
    let written = funcs
        .iter()
        .find(|f| f.name == routine.trim())
        .and_then(|f| touches(f, reads));
    let keep = written.is_none_or(|w| {
        regs.split(',')
            .any(|r| dag_reg(r).is_none_or(|r| w.contains(&r)))
    });
    keep.then_some(code)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A finished routine `_r` that writes I4 (from R0) and returns.
    fn routine(extra: Vec<MI>) -> MFunc {
        let mut insts = vec![MI::Mov(None, Reg::I(4), Reg::R(0))];
        insts.extend(extra);
        insts.push(MI::Ret);
        MFunc {
            name: "_r".into(),
            insts,
            ..Default::default()
        }
    }

    // TRLC-LINKS: REQ-TC-1151
    /// A marked save stays where the routine writes one of its registers (I4; the return's
    /// I12) and goes where it writes none (B0, M4, a circular I0 whose B0 it leaves); an
    /// unmarked line is kept as it is, a kept one loses its mark.
    #[test]
    fn a_mark_keeps_what_the_routine_writes() {
        let f = [routine(Vec::new())];
        let line = |regs: &str| format!("    DM(3, I7) = R0;{MARK}{regs} _r");
        let kept = Some("    DM(3, I7) = R0;");
        let cases = [("I4,B4", kept), ("I12", kept), ("B0", None), ("M4", None)];
        for (regs, want) in cases {
            assert_eq!(trim(&line(regs), &f), want, "{regs}");
        }
        assert_eq!(trim("    L0 = 0;", &f), Some("    L0 = 0;"));
    }

    // TRLC-LINKS: REQ-TC-1151
    /// A circular length stays where the routine uses the index register (I4) and goes
    /// where it does not (I0).
    #[test]
    fn a_length_stays_where_the_routine_uses_its_index() {
        let f = [routine(Vec::new())];
        let len = |c: u8| format!("    L{c} = 0;{MARK_USE}I{c} _r");
        assert_eq!(trim(&len(4), &f), Some("    L4 = 0;"));
        assert_eq!(trim(&len(0), &f), None);
    }

    // TRLC-LINKS: REQ-TC-1151
    /// Every marked save stays when the routine's writes are not known: it calls, it has
    /// verbatim assembly, or it is not among the module's functions. Trimming these too (the
    /// mutation of [`touches`] that skips a call) would drop saves a callee may need.
    #[test]
    fn an_unknown_routine_keeps_every_save() {
        let line = format!("    DM(3, I7) = R0;{MARK}B0 _r");
        let kept = Some("    DM(3, I7) = R0;");
        for extra in [MI::Call("_g".into()), MI::Raw("B0 = I0".into())] {
            assert_eq!(trim(&line, &[routine(vec![extra])]), kept);
        }
        assert_eq!(trim(&line, &[]), kept);
    }
}

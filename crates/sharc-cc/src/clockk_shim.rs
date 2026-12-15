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
}

impl ShimPlan {
    // TRLC-LINKS: REQ-TC-956, REQ-TC-942
    /// Computes the stack layout, saved DAG register partition, and arguments for `k`.
    fn build(k: &Kernel, (r, resident): (&Request, bool), vals: &[String]) -> Result<Self, String> {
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
        })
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
                .map(|(slot, reg)| format!("DM({slot}, I7) = {reg}")),
        );
        if self.pm_ptr.is_none() {
            lines.extend(
                self.dag1.iter().flat_map(|(slot, reg)| {
                    [format!("R0 = {reg}"), format!("DM({slot}, I7) = R0")]
                }),
            );
        }
        lines.extend(self.circ.keys().map(|c| format!("L{c} = 0")));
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
            lines.push(format!("PM({off_old}, {ip}) = {reg}"));
        }
    }

    // TRLC-LINKS: REQ-TC-956
    /// Emits constant circular length reloads (`L{c} = v`).
    fn emit_const_lens(&self, lines: &mut Vec<String>) {
        lines.extend(
            self.circ
                .iter()
                .filter_map(|(&c, &len)| len.map(|v| format!("L{c} = {v}"))),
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
                .map(|(slot, reg)| format!("{reg} = DM({slot}, I7)")),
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
                .map(|(slot, reg)| format!("{reg} = PM({slot}, {ip})")),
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
                .map(|(slot, reg)| format!("{reg} = DM({slot}, I7)")),
        );
        lines.extend(
            dag1_back
                .iter()
                .flat_map(|(slot, reg)| [format!("R0 = DM({slot}, I7)"), format!("{reg} = R0")]),
        );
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
    (r, resident): (&Request, bool),
    vals: &[String],
) -> Result<String, String> {
    let plan = ShimPlan::build(k, (r, resident), vals)?;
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
    let body: String = lines.iter().map(|l| format!("    {l};\n")).collect();
    Ok(format!(".section .text\n{}:\n{body}", r.routine))
}

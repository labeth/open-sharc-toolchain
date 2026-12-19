// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The lean kernel call (`SIR_CLOCK_LEAN_CALL=1`, docs/design/clocking.md 4.41).
//!
//! A kernel saves every callee-saved register it writes in its frame and restores it on
//! every way out (docs/abi.md), and so does the bound loop's function that calls it: a
//! register both write is saved twice a call. The kernel is the compiler's own leaf, called
//! only from its binding, so whether a save of its protects anything is known once its
//! callers are finished:
//!
//! ```text
//!   the kernel's save and restores of callee-saved register r go when, at every call of the
//!   kernel in the module, the caller's frame saves r (it restores r for its own caller on
//!   every way out) and r is not live after the call (the caller needs nothing in it)
//! ```
//!
//! [`mark`] puts a comment ` //@s REG KERNEL` on each save and restore line of the kernel's
//! frame when the kernel is made; [`trim`] drops or keeps the line when the module is
//! emitted, with the finished functions. A line stays where the callers are not all known:
//! no call of the kernel in the module, a caller with inline or verbatim assembly, an
//! interrupt handler, or a register its frame does not save (a fire's routine keeps its
//! scratch registers unsaved, REQ-TC-1150). The assembly is valid with the comments.

use crate::mir::{MFunc, Reg, MI};

/// The comment of a kernel's save or restore line: ` //@s REG KERNEL`.
const MARK: &str = " //@s ";

// TRLC-LINKS: REQ-TC-1173
/// Kernel `sym`'s assembly `asm` with each save and restore line of its frame marked: the
/// lines that move a callee-saved register to or from frame words `0..saves` (`DM(-2-j, I6)`,
/// or `PM(-2-j, I12)` for the DAG1 registers, sharc-ksyn's frame).
pub(crate) fn mark(asm: &str, sym: &str, saves: u32) -> String {
    let mut out = String::with_capacity(asm.len() + 64);
    for l in asm.lines() {
        out.push_str(l);
        if let Some(r) = saved_reg(l, saves) {
            out.push_str(&format!("{MARK}{r} {sym}"));
        }
        out.push('\n');
    }
    out
}

// TRLC-LINKS: REQ-TC-1173
/// The callee-saved register line `l` saves into or restores from a frame word `0..saves`.
fn saved_reg(l: &str, saves: u32) -> Option<String> {
    let t = l.trim().strip_suffix(';')?;
    let (a, b) = t.split_once(" = ")?;
    let (mem, reg) = match a.starts_with("DM(") || a.starts_with("PM(") {
        true => (a, b),
        false => (b, a),
    };
    let (off, base) = mem.get(3..)?.strip_suffix(')')?.split_once(", ")?;
    let j = -off.parse::<i64>().ok()? - 2;
    let frame = matches!((&mem[..2], base), ("DM", "I6") | ("PM", "I12"));
    let word = (0..i64::from(saves)).contains(&j);
    let r = reg_of(reg)?;
    (frame && word && callee_saved(r)).then(|| reg.to_string())
}

// TRLC-LINKS: REQ-TC-1173
/// The register `n` names among the data, index and modify registers.
fn reg_of(n: &str) -> Option<Reg> {
    let k = n.get(1..)?.parse::<u8>().ok().filter(|k| *k < 16)?;
    match n.as_bytes().first()? {
        b'R' => Some(Reg::R(k)),
        b'I' => Some(Reg::I(k)),
        b'M' => Some(Reg::M(k)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1173
/// Whether `r` is callee-saved and not the stack or frame pointer (docs/abi.md).
fn callee_saved(r: Reg) -> bool {
    !crate::regalloc::caller_saved(r) && !matches!(r, Reg::I(6) | Reg::I(7))
}

// TRLC-LINKS: REQ-TC-1173
/// File-scope assembly line `l` as emitted with the module's finished functions `funcs`: a
/// kernel's marked save or restore ([`mark`]) is dropped when every call of the kernel is
/// in one of `funcs` (at least one), each caller's frame saves the register, has no inline
/// or verbatim assembly and is no interrupt handler, and the register is not live after any
/// of the calls; else the line is kept without its comment.
pub(crate) fn trim<'a>(l: &'a str, funcs: &[MFunc]) -> Option<&'a str> {
    let Some((code, mark)) = l.split_once(MARK) else {
        return Some(l);
    };
    let (reg, sym) = mark.split_once(' ').unwrap_or((mark, ""));
    let free = reg_of(reg).is_some_and(|r| free_in(r, sym.trim(), funcs));
    (!free).then_some(code)
}

// TRLC-LINKS: REQ-TC-1173
/// Whether the kernel `sym` need not save `r` for its callers among `funcs` ([`trim`]).
fn free_in(r: Reg, sym: &str, funcs: &[MFunc]) -> bool {
    let mut calls = 0;
    for f in funcs {
        let sites = calls_of(f, sym);
        if !sites.is_empty() && !frees(f, r, &sites) {
            return false;
        }
        calls += sites.len();
    }
    calls > 0
}

// TRLC-LINKS: REQ-TC-1173
/// The positions of `f`'s calls of `sym`.
fn calls_of(f: &MFunc, sym: &str) -> Vec<usize> {
    let call = |k: &usize| matches!(&f.insts[*k], MI::Call(s) if s == sym);
    (0..f.insts.len()).filter(call).collect()
}

// TRLC-LINKS: REQ-TC-1173
/// Whether caller `f` lets a kernel it calls at `sites` leave `r` unsaved: its frame saves
/// `r`, its code is all known (no inline or verbatim assembly, no interrupt handler) and
/// `r` is not live after any of the calls.
fn frees(f: &MFunc, r: Reg, sites: &[usize]) -> bool {
    let opaque = f.insts.iter().any(|m| matches!(m, MI::Asm(_) | MI::Raw(_)));
    if opaque || f.interrupt || f.fast_interrupt {
        return false;
    }
    let live = |k: &usize| crate::slp_tv::live_after(f, *k).contains(&r);
    f.frame_saves.contains(&r) && !sites.iter().any(live)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A kernel's frame of two save words: R3 through DM, I0 through PM, and a context word.
    const KERNEL: &str = "_k:\n    I12 = I6;\n    DM(-2, I6) = R3;\n    PM(-3, I12) = I0;\n    \
                          DM(-4, I6) = R5;\n    R3 = DM(-2, I6);\n    I0 = PM(-3, I12);\n    RTS;\n";

    /// A finished caller of `_k` whose frame saves `saves`, with `after` after the call.
    fn caller(saves: Vec<Reg>, after: Vec<MI>) -> MFunc {
        let mut insts = vec![MI::Call("_k".into())];
        insts.extend(after);
        insts.push(MI::Ret);
        MFunc {
            name: "_f".into(),
            insts,
            frame_saves: saves,
            ..Default::default()
        }
    }

    /// The lines of [`KERNEL`] marked and trimmed with `funcs`.
    fn trimmed(funcs: &[MFunc]) -> Vec<String> {
        let m = mark(KERNEL, "_k", 2);
        m.lines()
            .filter_map(|l| trim(l, funcs))
            .map(str::to_string)
            .collect()
    }

    // TRLC-LINKS: REQ-TC-1173
    #[test]
    fn the_save_area_alone_is_marked() {
        let m = mark(KERNEL, "_k", 2);
        let marked: Vec<&str> = m.lines().filter(|l| l.contains(MARK)).collect();
        assert_eq!(
            marked,
            [
                "    DM(-2, I6) = R3; //@s R3 _k",
                "    PM(-3, I12) = I0; //@s I0 _k",
                "    R3 = DM(-2, I6); //@s R3 _k",
                "    I0 = PM(-3, I12); //@s I0 _k",
            ]
        );
    }

    // TRLC-LINKS: REQ-TC-1173
    /// A register the caller saves and redefines after the call goes; one it reads after
    /// the call, or does not save, stays.
    #[test]
    fn a_save_goes_where_the_caller_saves_and_needs_nothing() {
        let after = vec![
            MI::Mov(None, Reg::R(3), Reg::R(0)),
            MI::Mov(None, Reg::R(0), Reg::I(0)),
        ];
        let f = caller(vec![Reg::R(3), Reg::I(0)], after);
        let t = trimmed(&[f]);
        assert!(!t.iter().any(|l| l.contains("R3")), "{t:#?}");
        assert_eq!(t.iter().filter(|l| l.contains("I0 = PM")).count(), 1);
        assert!(t.iter().all(|l| !l.contains(MARK)), "{t:#?}");
        let unsaved = caller(vec![Reg::I(0)], vec![MI::Mov(None, Reg::R(3), Reg::R(0))]);
        assert_eq!(
            trimmed(&[unsaved])
                .iter()
                .filter(|l| l.contains("R3"))
                .count(),
            2
        );
    }

    // TRLC-LINKS: REQ-TC-1173
    /// No call of the kernel among the finished functions, or a caller with inline
    /// assembly: every save stays.
    #[test]
    fn an_unknown_caller_keeps_every_save() {
        let all = KERNEL.lines().count();
        assert_eq!(trimmed(&[]).len(), all);
        let asm = caller(
            vec![Reg::R(3), Reg::I(0)],
            vec![MI::Raw("nop".into()), MI::Mov(None, Reg::R(3), Reg::R(0))],
        );
        assert_eq!(trimmed(&[asm]).len(), all);
    }
}

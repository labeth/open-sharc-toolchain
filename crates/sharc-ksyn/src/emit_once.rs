// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The once statements of an emitted kernel (docs/design/ksyn.md section 3.1): run in SISD
//! before the loop, one instruction each in program order, registers by first free fit.
//! Memory objects (their x word) are addressed through a chain over their block, else
//! through the instance pointer (REQ-TC-882); stream words from the stream's start through
//! the stream's index register.

use crate::addr::Place;
use crate::desc::{RegionKind, Stmt};
use crate::emit::Em;
use crate::text;

/// Register of every value of the once statements (`None`: not one of theirs).
type Regs = Vec<Option<u8>>;

impl Em<'_> {
    // TRLC-LINKS: REQ-TC-781
    /// Registers of the once values: each takes the first register free from its definition
    /// to its last use, pins excluded.
    fn once_alloc(&self) -> Result<Regs, String> {
        let d = self.cx.d;
        let mut reg: Regs = vec![None; d.vals.len()];
        let mut free_at = [0usize; 16];
        for (k, s) in d.once.iter().enumerate() {
            for v in defs(s) {
                let end = last_use(&d.once, v).unwrap_or(k);
                let r = (0..16u8)
                    .find(|&r| self.cx.pinned >> r & 1 == 0 && free_at[r as usize] <= k)
                    .ok_or("once statements: out of registers")?;
                free_at[r as usize] = end.max(k + 1);
                reg[v] = Some(r);
            }
        }
        Ok(reg)
    }

    // TRLC-LINKS: REQ-TC-781
    /// The registers the once statements write.
    pub(crate) fn once_regs(&self) -> u16 {
        self.once_alloc()
            .map(|r| r.iter().flatten().fold(0u16, |m, r| m | 1 << r))
            .unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-781
    /// Emit the once statements.
    pub(crate) fn emit_once(&mut self) -> Result<(), String> {
        let reg = self.once_alloc()?;
        let mems = self.once_mems()?;
        let r =
            |v: usize| reg[v].or_else(|| self.cx.d.pins.iter().find(|p| p.val == v).map(|p| p.reg));
        let mut out = Vec::new();
        for (s, mem) in self.cx.d.once.iter().zip(&mems) {
            out.push(match s {
                Stmt::Load { dst, .. } => text::load(r(*dst).unwrap_or(0), mem),
                Stmt::Store { src, .. } => text::store(mem, r(*src).unwrap_or(0), false),
                Stmt::Op { opc, dsts, srcs } => {
                    let dr: Vec<u8> = dsts.iter().map(|v| r(*v).unwrap_or(0)).collect();
                    let sr: Vec<u8> = srcs.iter().map(|v| r(*v).unwrap_or(0)).collect();
                    text::compute(*opc, &dr, &sr)
                }
                Stmt::Guard { .. } | Stmt::Gather { .. } | Stmt::Scatter { .. } => {
                    return Err("a guard, gather or scatter among the once statements".into())
                }
            });
        }
        for l in out {
            self.push(l);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-882
    /// The memory operand of each once statement (empty: none).
    fn once_mems(&mut self) -> Result<Vec<String>, String> {
        let mut mems = Vec::new();
        for s in &self.cx.d.once {
            mems.push(match s {
                Stmt::Load { obj, .. } | Stmt::Store { obj, .. } => self.once_mem(*obj)?,
                _ => String::new(),
            });
        }
        self.inst_regs = [None, None];
        Ok(mems)
    }

    // TRLC-LINKS: REQ-TC-781
    /// The memory operand of object `obj` in a once statement.
    fn once_mem(&mut self, obj: usize) -> Result<String, String> {
        let d = self.cx.d;
        let o = &d.objs[obj];
        match d.regions[o.region].kind {
            RegionKind::Stream { .. } => {
                let c = self
                    .chains_of(Place::Stream(o.region))
                    .first()
                    .map(|c| (c.ireg, c.bus))
                    .ok_or("a stream without a loop access")?;
                Ok(format!(
                    "{}({}, I{})",
                    text::bus_name(c.1),
                    o.at.unwrap_or(0),
                    c.0
                ))
            }
            RegionKind::Ring { .. } => Err("a ring accessed by the once statements".into()),
            _ => {
                let (bus, b, w) = self.l.any(obj).ok_or("an object without a place")?;
                if let Some(lo) = self.frame_block(b) {
                    let j = i64::from(lo) - i64::from(w);
                    // the frame is one memory: through the frame pointer on DM
                    return Ok(format!("DM({}, I6)", -2 - j));
                }
                // after the entry a chain over a block (not a ring's at its phase) points at
                // its start word
                let at = |e: &Em, c: usize| {
                    let ch = &e.a.chains[c];
                    let ring = matches!(ch.place, Place::Block(b) if e.ring_block(b));
                    (!ring || ch.parts.is_empty()).then_some(ch.start)
                };
                self.block_operand((bus, b, w), &at, None)
                    .ok_or_else(|| "out of index registers (a once access)".into())
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-781
/// The values statement `s` defines.
fn defs(s: &Stmt) -> Vec<usize> {
    match s {
        Stmt::Load { dst, .. } => vec![*dst],
        Stmt::Op { dsts, .. } => dsts.clone(),
        _ => vec![],
    }
}

// TRLC-LINKS: REQ-TC-781
/// The index of the last statement reading value `v`.
fn last_use(stmts: &[Stmt], v: usize) -> Option<usize> {
    stmts.iter().rposition(|s| match s {
        Stmt::Store { src, .. } => *src == v,
        Stmt::Op { srcs, .. } => srcs.contains(&v),
        _ => false,
    })
}

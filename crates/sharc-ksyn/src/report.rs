// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The schedule report: one line per placed part, for harnesses and emission checks.
//!
//! `part t=T unit=U op=K obj=REF dsts=v:r,.. srcs=v:r,..` (`obj` for memory parts only).

use crate::desc::Desc;
use crate::ir::Kind;
use crate::mrt::Bus;
use crate::prep::Ctx;
use crate::sched::{PartKind, Schedule};

// TRLC-LINKS: REQ-TC-782
fn unit(k: PartKind) -> &'static str {
    match k {
        PartKind::Mul => "mul",
        PartKind::Alu => "alu",
        PartKind::Move => "move",
        PartKind::Mem(Bus::Dm) => "dm",
        PartKind::Mem(Bus::Pm) => "pm",
        PartKind::Call => "call",
        PartKind::Cond => "cond",
    }
}

// TRLC-LINKS: REQ-TC-782
fn pairs(d: &Desc, vals: &[usize], regs: &[u8]) -> String {
    let p: Vec<String> = vals
        .iter()
        .zip(regs)
        .map(|(v, r)| format!("{}:{r}", d.vals[*v]))
        .collect();
    p.join(",")
}

// TRLC-LINKS: REQ-TC-782
/// The report text of schedule `s`.
pub fn text(cx: &Ctx, s: &Schedule) -> String {
    let mut out = format!("ii {} length {}\n", s.ii, s.length());
    let mut parts: Vec<&crate::sched::Part> = s.parts.iter().collect();
    parts.sort_by_key(|p| (p.t, p.op));
    for p in parts {
        let op = &cx.g.ops[p.op];
        let obj = match op.kind {
            Kind::Load { obj, .. } | Kind::Store { obj, .. } => {
                format!(" obj={}", cx.d.obj_name(obj))
            }
            _ => String::new(),
        };
        let srcs: Vec<usize> = p.vsrc.iter().map(|vi| s.vis[*vi].val).collect();
        out += &format!(
            "part t={} unit={} op={}{obj} dsts={} srcs={}\n",
            p.t,
            unit(p.kind),
            p.op,
            pairs(cx.d, &op.dsts, &p.dsts),
            pairs(cx.d, &srcs, &p.srcs)
        );
    }
    out
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The cost model's estimate per emitted instruction, for comparison with the simulator's
//! cycles per instruction address (`SHARC_CC_COST_DUMP=<file>`, a measurement aid; the
//! output is unchanged).
//! Design: docs/perf.md, "Cost model against the simulator".

use crate::mir::MFunc;
use std::io::Write;

// TRLC-LINKS: REQ-TC-1310, REQ-TC-1370
/// Appends the estimate of `mf` (as emitted) to the file `SHARC_CC_COST_DUMP` names: a line
/// `F <name>`, then per instruction its word offset in the function, its estimated
/// executions, the terms of [`crate::cost_rows`] as the setting has them, the same with
/// crate::costsim's terms (words, extra, flow; the word offset as they count it), the weighted
/// first misses of cached PM-bus conflicts (`SHARC_CC_PM_ENTRY`) and its first assembly line.
pub(crate) fn dump(mf: &MFunc) {
    let Some(path) = std::env::var_os("SHARC_CC_COST_DUMP") else {
        return;
    };
    let at = crate::word_offsets(mf);
    let (sim_at, sim_rows) =
        crate::costsim::with_forced(|| (crate::word_offsets(mf), crate::cost_rows(mf)));
    let mut s = format!("F {}\n", mf.name);
    for (r, q) in crate::cost_rows(mf).into_iter().zip(sim_rows) {
        let text = mf.insts[r.k].asm(&mf.name);
        let first = text.lines().next().unwrap_or("").trim();
        s.push_str(&format!(
            "{} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} | {first}\n",
            at[r.k],
            r.freq,
            r.pm,
            r.dag,
            r.block,
            r.result,
            r.wrap,
            sim_at[q.k],
            q.pm,
            q.dag,
            q.result,
            q.wrap,
            q.words,
            q.extra,
            q.flow,
            r.first
        ));
    }
    let file = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path);
    if let Ok(mut f) = file {
        let _ = f.write_all(s.as_bytes());
    }
}

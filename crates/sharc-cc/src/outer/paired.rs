// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The loop over pairs of rows: the test of both tags, the scalar replay of a pair and the
//! paired code.
use super::*;

pub(super) struct Pair<'a> {
    pub(super) base: &'a MFunc,
    pub(super) rows: &'a Rows,
    pub(super) streams: &'a Streams,
    pub(super) scratch: [Reg; 4],
    /// The end label and the code of the loop over single rows.
    pub(super) scalar: (u32, &'a [MI]),
}

struct Labels {
    /// The replay of both rows.
    fail: u32,
    /// The end of the pair after a replay, and its latch.
    done: u32,
    latch: u32,
    /// Both rows have the expected tag, or neither.
    fast: u32,
    skip: u32,
    finish: u32,
}

impl Labels {
    // TRLC-LINKS: REQ-TC-054
    fn new(mf: &mut MFunc) -> Labels {
        Labels {
            fail: mf.new_label(),
            done: mf.new_label(),
            fast: mf.new_label(),
            skip: mf.new_label(),
            finish: mf.new_label(),
            latch: mf.new_label(),
        }
    }
}

impl Pair<'_> {
    // TRLC-LINKS: REQ-TC-054
    /// The code that replaces the loop, if it is estimated cheap enough.
    pub(super) fn code(&self, mf: &mut MFunc, carried: Carried) -> Option<Vec<MI>> {
        let labels = Labels::new(mf);
        let (label, scalar) = self.scalar;
        let cost = scalar_cost(scalar, &carried.restore)?;
        let mut paired = lanes::emit(mf, self, labels.fail)?;
        paired.push(MI::Label(labels.latch));
        paired.extend(self.streams.advance.iter().cloned());
        // Leave headroom for DAG stalls and the extra frame saves.
        if paired_cost(&paired)? * 10 >= 18 * cost {
            return None;
        }
        let mut out = carried.save;
        out.extend(self.tag_test(&labels)?);
        out.extend(carried.restore);
        out.push(MI::Do(Reg::LoopImm(2), label));
        out.extend_from_slice(scalar);
        out.extend([
            MI::Jump(None, labels.done, false),
            MI::Label(labels.skip),
            MI::SimdOff(0),
            MI::Jump(None, labels.latch, false),
            MI::Label(labels.fast),
            MI::Li(M(12), Imm::Num(2)),
        ]);
        out.extend(paired);
        out.extend([
            MI::Label(labels.done),
            MI::Nop,
            MI::Nop,
            MI::Nop,
            MI::LoopEnd(labels.finish),
        ]);
        out.extend(carried.reload);
        Some(out)
    }

    // TRLC-LINKS: REQ-TC-054
    /// The start of the loop over pairs: to `fast` or `skip` if both rows agree, else on to
    /// the replay.
    fn tag_test(&self, labels: &Labels) -> Option<[MI; 9]> {
        let (tags, _) = *self.streams.regs.get(&self.rows.tags)?;
        let expected = constant(self.base, self.rows.expected)?;
        Some([
            MI::Do(Reg::LoopImm(self.rows.count / 2), labels.finish),
            MI::SimdOn(vec![], 0),
            MI::Ld(R(0), bus(tags), Addr::Off(tags, 0)),
            MI::Li(R(1), Imm::Num(expected)),
            MI::Comp(None, Comp::CompU(R(0), R(1))),
            // SIMD jumps require both lanes. Neither branch fires for a mixed
            // pair. Only those pairs and arithmetic fixups need scalar replay.
            MI::Jump(Some(Cc::Eq), labels.fast, false),
            MI::Jump(Some(Cc::Ne), labels.skip, false),
            MI::Label(labels.fail),
            MI::SimdOff(0),
        ])
    }
}

// TRLC-LINKS: REQ-TC-054
/// The cost of the code for a pair, with mode latency, tag test, taken jumps and latch
/// padding.
fn paired_cost(code: &[MI]) -> Option<usize> {
    let mut cost = code.len() + 24;
    for (i, m) in code.iter().enumerate() {
        if let MI::Do(Reg::LoopImm(n), l) = *m {
            let size = code[i + 1..].iter().position(|m| *m == MI::LoopEnd(l))?;
            cost += size * (usize::from(n) - 1);
        }
    }
    Some(cost)
}

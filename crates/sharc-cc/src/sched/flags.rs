// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! Flag dependences of a pipelined loop body without the dead writes. Every ALU operation
//! writes the ALU flags (PGR A-17..A-18), so treating each write as a definition of one
//! register chains all ALU operations of the body, of this iteration and the next, into one
//! recurrence: a loop with compares and conditional operations (a ring index wrap, a floor)
//! then cannot be scheduled in fewer instructions than its ALU operations in program order.
//!
//! Only the writes some conditional operation reads need that order. A write is dead when,
//! going forward around the loop, an unconditional writer of its group comes before any
//! reader. A dead write must only stay out of the live ranges (from a live write to its last
//! reader): it keeps its place between the reader before it and the live write after it
//! (the reader may share its instruction, as all parts read before any part writes,
//! PGR 3-34; a conditional computation both reads and writes and is never dead; an addition
//! with carry reads, whether its own write is dead or not). The live
//! writes and their readers keep the full register-like order among themselves, so the
//! live ranges stay in their cyclic order across iterations and each dead write stays in
//! its gap.

use super::{flag_read, flags_written, Edge, FLAG_ALL};
use crate::mir::MI;

/// The dead flag writes of a body: per operation, the groups whose write nobody reads.
pub(super) type Dead = Vec<Vec<u8>>;

/// Modulo flag-span reservation constraints for dead flag writers: each live span `(group,
/// writer, reader, dist)` and each operation's dead-written flag groups. The webs of PX are
/// reserved the same way ([`super::pxweb`]): a span per web and reader, and per operation
/// the groups of the halves of PX it writes.
#[derive(Clone, Default, PartialEq, Eq, Hash, Debug)]
pub(super) struct FlagRes {
    pub(super) spans: Vec<(u8, usize, usize, i32)>,
    pub(super) dead: Dead,
}

// TRLC-LINKS: REQ-TC-623
/// Live flag spans `(group, writer, reader, dist)` of `body` for modulo scheduling: every
/// non-dead writer `w` of group `g` paired with each reader `r` reachable around the loop
/// before an unconditional writer of `g` kills `w`.
pub(super) fn flag_res(body: &[MI], dead: &Dead) -> FlagRes {
    let mut spans = Vec::new();
    for (w, mi) in body.iter().enumerate() {
        flags_written(mi)
            .iter()
            .filter(|g| !dead[w].contains(g))
            .for_each(|&g| collect_flag_spans(body, (w, g), &mut spans));
    }
    FlagRes {
        spans,
        dead: dead.clone(),
    }
}

// TRLC-LINKS: REQ-TC-623
/// Appends live flag spans from writer `w` of group `g` to every reachable reader in `body`.
fn collect_flag_spans(body: &[MI], (w, g): (usize, u8), spans: &mut Vec<(u8, usize, usize, i32)>) {
    let n = body.len();
    for step in 1..=n {
        let r = (w + step) % n;
        if flag_read(&body[r]) == Some(g) {
            spans.push((g, w, r, i32::from(r <= w)));
        }
        if writes_always(&body[r], g) {
            break;
        }
    }
}

// TRLC-LINKS: REQ-TC-423
/// An unconditional computation (a conditional one may leave the flags unchanged).
fn writes_always(mi: &MI, g: u8) -> bool {
    !matches!(mi, MI::Comp(Some(_), _)) && flags_written(mi).contains(&g)
}

// TRLC-LINKS: REQ-TC-423
/// Whether the write of group `g` by operation `k` is dead: going forward around the loop,
/// an unconditional writer comes before any reader (or nothing reads the group at all).
fn dead_write(body: &[MI], k: usize, g: u8) -> bool {
    let n = body.len();
    for j in 1..=n {
        let mi = &body[(k + j) % n];
        if flag_read(mi) == Some(g) {
            return false;
        }
        if writes_always(mi, g) {
            return true;
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-423
/// The dead writes of `body` (only unconditional writers can be dead).
pub(super) fn dead_writes(body: &[MI]) -> Dead {
    (0..body.len())
        .map(|k| {
            FLAG_ALL
                .iter()
                .copied()
                .filter(|g| writes_always(&body[k], *g) && dead_write(body, k, *g))
                .collect()
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-423
/// The latency of a flag order: after a write (an output dependence) or a read (an anti
/// dependence), sharc_isa::machine.
fn flag_lat(after_write: bool) -> i32 {
    use sharc_isa::machine::Dep;
    let dep = if after_write { Dep::Output } else { Dep::Anti };
    crate::target::machine().latency(dep)
}

// TRLC-LINKS: REQ-TC-423
/// The edges that keep each dead write in its gap: after the last flag event of its group
/// before it (a reader, latency 0; a conditional writer, latency 1) and before the next live
/// write after it (latency 1), around the loop (distance 1 when the neighbour wraps).
pub(super) fn gap_edges(body: &[MI], dead: &Dead) -> Vec<Edge> {
    let events = FLAG_ALL.map(|g| (g, flag_events(body, dead, g)));
    let of = |g: u8| events.iter().find(|e| e.0 == g).map_or(&[][..], |e| &e.1);
    let mut out = Vec::new();
    for (k, gs) in dead.iter().enumerate() {
        for g in gs {
            out.extend(gap_of(of(*g), k));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-423
/// The live events of flag group `g` in order: the operations that write it (true; not
/// those whose write is dead) or only read it.
fn flag_events(body: &[MI], dead: &Dead, g: u8) -> Vec<(usize, bool)> {
    let event = |(j, mi): (usize, &MI)| {
        let writes = flags_written(mi).contains(&g) && !dead[j].contains(&g);
        (writes || flag_read(mi) == Some(g)).then_some((j, writes))
    };
    body.iter().enumerate().filter_map(event).collect()
}

// TRLC-LINKS: REQ-TC-423
/// The edges that keep dead write `k` of group `g` in its gap ([`gap_edges`]): after every
/// live reader of the preceding live span (since independent readers can reorder in straight-line
/// schedules) and before the next live write after `k`.
///
/// `events` are the group's live events ([`flag_events`]).
fn gap_of(events: &[(usize, bool)], k: usize) -> Vec<Edge> {
    let before = events.partition_point(|e| e.0 < k);
    let (front, rest) = events.split_at(before);
    let others = || rest.iter().chain(front).filter(|e| e.0 != k);
    let mut out = Vec::new();
    for &(j, w) in others().rev() {
        out.push(Edge {
            from: j,
            to: k,
            lat: flag_lat(w),
            dist: i32::from(j > k),
        });
        if w {
            break;
        }
    }
    if let Some(&(j, true)) = others().next() {
        out.push(Edge {
            from: k,
            to: j,
            lat: flag_lat(true),
            dist: i32::from(j < k),
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Cc, Comp, Op2, Reg};

    fn alu(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::Add, Reg::R(d), Reg::R(a), Reg::R(b)))
    }

    // TRLC-LINKS: REQ-TC-423
    #[test]
    fn wrap_loop_dead_and_live_writes() {
        // 0: R0 = R0 + R1 (dead: 1 writes before anyone reads)
        // 1: COMP R2, R3 (live: 2 reads it)
        // 2: IF GE R2 = R2 - R3 (reads, writes conditionally: never dead)
        // 3: R4 = R4 + R1 (dead: 0 of the next iteration writes first)
        let body = vec![
            alu(0, 0, 1),
            MI::Comp(None, Comp::Comp(Reg::R(2), Reg::R(3))),
            MI::Comp(
                Some(Cc::Ge),
                Comp::Op2(Op2::Sub, Reg::R(2), Reg::R(2), Reg::R(3)),
            ),
            alu(4, 4, 1),
        ];
        let dead = dead_writes(&body);
        assert_eq!(dead[0], vec![super::super::FLAG_ALU]);
        assert!(dead[1].is_empty() && dead[2].is_empty());
        assert_eq!(dead[3], vec![super::super::FLAG_ALU]);
        let e = gap_edges(&body, &dead);
        // 3 stays after the conditional write 2 (latency 1) and before 1 of the next
        // iteration; 0 after 2 of the previous iteration and before 1.
        let got: Vec<[i32; 4]> = e
            .iter()
            .map(|x| [x.from as i32, x.to as i32, x.lat, x.dist])
            .collect();
        for want in [[2, 3, 1, 0], [3, 1, 1, 1], [2, 0, 1, 1], [0, 1, 1, 0]] {
            assert!(got.contains(&want), "{:?} not in {:?}", want, got);
        }
    }

    // TRLC-LINKS: REQ-TC-423
    #[test]
    fn nothing_comes_between_a_carry_and_its_addition() {
        // 0: R0 = R0 + R1 (live: the carry); 1: R2 = R2 + R3 + CI (reads it; its own write is
        // dead); 2: R4 = R4 + R1 (dead)
        let high = Comp::Op2(Op2::AddCi, Reg::R(2), Reg::R(2), Reg::R(3));
        let body = vec![alu(0, 0, 1), MI::Comp(None, high), alu(4, 4, 1)];
        let dead = dead_writes(&body);
        assert!(dead[0].is_empty() && !dead[1].is_empty());
        let e = gap_edges(&body, &dead);
        assert!(e.iter().any(|x| (x.from, x.to, x.dist) == (1, 2, 0)));
    }
}

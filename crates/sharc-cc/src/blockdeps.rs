// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The dependences of a straight-line run that decide which operations may move past which
//! (for [`crate::slpblock`]): registers (read after write, write after read, write after
//! write), memory (two accesses of which one is a store, unless provably different words) and
//! the ASTAT flag groups (a conditional operation reads the flags its group's last writer before
//! it set, and later writers wait for it). Unlike the scheduler's graph
//! ([`crate::sched::straight_deps`]), writers of a flag group are not ordered among themselves
//! when no one reads the flags between them: every computation writes flags (PGR 3-1), and
//! that order would chain all of them. The flags the run leaves behind count only when the
//! instruction after the run reads them (`live_out`): then every writer of a group stays before
//! the run's last writer of that group.

use crate::addrspan::{Span, Spans};
use crate::mir::{Addr, Reg, MI};
use std::collections::BTreeMap;

/// A memory access: its address and whether it stores; `version` counts the writes of the
/// base register before it (offsets from different values of a pointer are not comparable).
#[derive(Clone, Copy)]
struct Acc<'a> {
    addr: &'a Addr,
    version: usize,
    store: bool,
    /// The words it can touch ([`crate::addrspan`]).
    span: Option<Span>,
}

// TRLC-LINKS: REQ-TC-175
fn addr_of(mi: &MI) -> Option<(&Addr, bool)> {
    match mi {
        MI::Ld(_, _, a) | MI::LdC(_, _, a) => Some((a, false)),
        MI::St(_, _, a) | MI::StC(_, _, a) => Some((a, true)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-175
/// Whether `mi` reads ASTAT: a conditional operation, a conditional access or jump, or an
/// add/subtract with carry.
pub(crate) fn reads_flags(mi: &MI) -> bool {
    matches!(
        mi,
        MI::Comp(Some(_), _) | MI::Mov(Some(_), ..) | MI::LdC(..) | MI::StC(..)
    ) || matches!(mi, MI::Jump(Some(_), ..))
        || matches!(
            mi,
            MI::Comp(
                _,
                crate::mir::Comp::Op2(crate::mir::Op2::AddCi | crate::mir::Op2::SubCi, ..)
            )
        )
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-352
/// Two accesses that certainly touch different words.
fn disjoint(a: &Acc, b: &Acc, spans: &Spans) -> bool {
    if let (Some(x), Some(y)) = (&a.span, &b.span) {
        if spans.apart(x, y) {
            return true;
        }
    }
    match (a.addr, b.addr) {
        (Addr::Off(p, o), Addr::Off(q, r)) => (p, a.version) == (q, b.version) && o != r,
        (Addr::Abs(s, o), Addr::Abs(t, r)) => (s, o) != (t, r),
        (Addr::Slot(s, o), Addr::Slot(t, r)) => (s, o) != (t, r),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-175
/// The base register of an address, if it has one.
fn base(a: &Addr) -> Option<Reg> {
    match a {
        Addr::Off(p, _) | Addr::Post(p, _) | Addr::PostImm(p, _) | Addr::PreM(_, p) => Some(*p),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-175
/// Register dependences of `ops` as (earlier, later) pairs.
fn register_deps(ops: &[MI], out: &mut Vec<(usize, usize)>) {
    let mut last_def: BTreeMap<Reg, usize> = BTreeMap::new();
    let mut readers: BTreeMap<Reg, Vec<usize>> = BTreeMap::new();
    for (k, mi) in ops.iter().enumerate() {
        let (d, u) = mi.defs_uses();
        out.extend(u.iter().filter_map(|r| last_def.get(r)).map(|&w| (w, k)));
        for r in &u {
            readers.entry(*r).or_default().push(k);
        }
        for r in &d {
            out.extend(last_def.get(r).map(|&w| (w, k)));
            out.extend(
                readers
                    .remove(r)
                    .unwrap_or_default()
                    .into_iter()
                    .map(|j| (j, k)),
            );
            last_def.insert(*r, k);
        }
    }
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-352
/// Memory dependences of `ops`.
fn memory_deps(ops: &[MI], spans: &Spans, out: &mut Vec<(usize, usize)>) {
    let mut writes: BTreeMap<Reg, usize> = BTreeMap::new();
    let mut acc: Vec<(usize, Acc)> = Vec::new();
    for (k, mi) in ops.iter().enumerate() {
        if let Some((addr, store)) = addr_of(mi) {
            let version = base(addr).map_or(0, |p| writes.get(&p).copied().unwrap_or(0));
            let a = Acc {
                addr,
                version,
                store,
                span: spans.of(addr),
            };
            out.extend(
                acc.iter()
                    .filter(|(_, b)| (a.store || b.store) && !disjoint(&a, b, spans))
                    .map(|(j, _)| (*j, k)),
            );
            acc.push((k, a));
        }
        for r in mi.defs_uses().0 {
            *writes.entry(r).or_insert(0) += 1;
        }
    }
}

/// What the flag dependences of a run see: the flag groups the instruction after it reads,
/// and whether a reader counts only for the groups it tests ([`flag_groups_read`]) or, as by
/// default, for every group.
#[derive(Clone, Copy)]
pub(crate) struct FlagsAfter<'a> {
    pub(crate) read: &'a [u8],
    pub(crate) precise: bool,
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-356
/// Flag dependences of `ops`.
fn flag_deps(ops: &[MI], fl: FlagsAfter, out: &mut Vec<(usize, usize)>) {
    for g in crate::sched::FLAG_ALL {
        group_deps(ops, (g, fl), out);
    }
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-312, REQ-TC-356
/// The dependences through flag group `g`: no writer comes between a writer that is read and its
/// readers. Those before it stay before it, those after its readers stay after them; writers
/// whose flags nobody reads have no order among themselves. An operation that reads and writes
/// the group (a conditional computation, `IF cc Rn = Rx op Ry`) is both. When the flags are read
/// after the run, its last writer of the group stays last.
fn group_deps(ops: &[MI], (g, fl): (u8, FlagsAfter), out: &mut Vec<(usize, usize)>) {
    let reads = |mi: &MI| match fl.precise {
        true => flag_groups_read(mi).contains(&g),
        false => reads_flags(mi),
    };
    let writers: Vec<usize> = (0..ops.len())
        .filter(|&k| crate::sched::flags_written(&ops[k]).contains(&g))
        .collect();
    let readers_in = |from: usize, to: usize| (from..to).filter(|&k| reads(&ops[k]));
    // The readers of the last writer that is read, and the writers after it.
    let first = writers.first().map_or(ops.len(), |&w| w + 1);
    let mut readers: Vec<usize> = readers_in(0, first).collect();
    let mut unread: Vec<usize> = Vec::new();
    for (n, &w) in writers.iter().enumerate() {
        out.extend(readers.iter().filter(|&&r| r != w).map(|&r| (r, w)));
        let next = writers.get(n + 1).map_or(ops.len(), |&x| x + 1);
        let mine: Vec<usize> = readers_in(w + 1, next).collect();
        let read_after = fl.read.contains(&g) && n + 1 == writers.len();
        if mine.is_empty() && !read_after {
            unread.push(w);
            continue;
        }
        out.extend(unread.drain(..).map(|x| (x, w)));
        out.extend(mine.iter().map(|&r| (w, r)));
        readers = mine;
    }
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-356
/// The flag groups `mi` reads: the shifter's for SZ, the ALU's for every other condition and
/// the carry (no MIR condition tests the multiplier flags), every group for another reader.
pub(crate) fn flag_groups_read(mi: &MI) -> Vec<u8> {
    use crate::mir::Cc;
    let cc = match mi {
        MI::Comp(Some(c), _) | MI::Mov(Some(c), ..) | MI::Jump(Some(c), ..) => Some(*c),
        _ => None,
    };
    match cc {
        Some(Cc::Sz | Cc::NotSz) => vec![crate::sched::FLAG_SHF],
        Some(_) => vec![crate::sched::FLAG_ALU],
        None if reads_flags(mi) => crate::sched::FLAG_ALL.to_vec(),
        None => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-352, REQ-TC-356
/// The register and memory dependences of the run `ops` (no flag dependences) as (earlier,
/// later) index pairs.
pub(crate) fn data_deps(ops: &[MI], spans: &Spans) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    register_deps(ops, &mut out);
    memory_deps(ops, spans, &mut out);
    out.retain(|(a, b)| a != b);
    out
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-352
/// The dependences of the run `ops` as (earlier, later) index pairs; `fl`: the flags read
/// after the run ([`FlagsAfter`]); `spans`: the address spans of the run's function.
pub(crate) fn deps(ops: &[MI], fl: FlagsAfter, spans: &Spans) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    register_deps(ops, &mut out);
    memory_deps(ops, spans, &mut out);
    flag_deps(ops, fl, &mut out);
    out.retain(|(a, b)| a != b);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Cc, Comp, Op2};

    /// `COMP; IF GE d = d XOR d; COMP; IF GT d = d XOR d`: the second compare waits for the
    /// first conditional operation (it reads the first compare's flags and writes its own).
    // TRLC-LINKS: REQ-TC-175, REQ-TC-312
    #[test]
    fn a_conditional_computation_orders_the_next_flag_writer() {
        let (a, b, c, d) = (Reg::R(1), Reg::R(2), Reg::R(3), Reg::R(4));
        let ops = vec![
            MI::Comp(None, Comp::FComp(a, b)),
            MI::Comp(Some(Cc::Ge), Comp::Op2(Op2::Xor, d, d, d)),
            MI::Comp(None, Comp::FComp(c, b)),
            MI::Comp(Some(Cc::Gt), Comp::Op2(Op2::Xor, d, d, d)),
        ];
        let mf = crate::mir::MFunc::default();
        let fl = FlagsAfter {
            read: &[],
            precise: false,
        };
        let deps = deps(&ops, fl, &Spans::new(&mf));
        for e in [(0, 1), (1, 2), (2, 3)] {
            assert!(deps.contains(&e), "{:?} missing in {:?}", e, deps);
        }
    }

    /// `x = x + 1; COMP; IF GT d = a; IF GT c = b; x = x + 1; x = x + 1`: neither the addition
    /// before the compare nor the two after its readers may come between them.
    // TRLC-LINKS: REQ-TC-175, REQ-TC-356
    #[test]
    fn no_flag_writer_comes_between_a_compare_and_its_readers() {
        let (a, b, c, d) = (Reg::R(1), Reg::R(2), Reg::R(3), Reg::R(4));
        let inc = |r: Reg| MI::Comp(None, Comp::Op1(crate::mir::Op1::Inc, r, r));
        let ops = vec![
            inc(Reg::R(5)),
            MI::Comp(None, Comp::Comp(a, b)),
            MI::Mov(Some(Cc::Gt), d, a),
            MI::Mov(Some(Cc::Gt), c, b),
            inc(Reg::R(6)),
            inc(Reg::R(7)),
        ];
        let fl = FlagsAfter {
            read: &[],
            precise: true,
        };
        let mut got = Vec::new();
        flag_deps(&ops, fl, &mut got);
        got.sort_unstable();
        let after = [(2, 4), (2, 5), (3, 4), (3, 5)];
        assert_eq!(got, [&[(0, 1), (1, 2), (1, 3)], &after[..]].concat());
    }
}

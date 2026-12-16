// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! The split of an exact iteration into a part computed ahead and the rest
//! (docs/design/clocking.md sections 4.6 and 4.7, REQ-TC-835).
//!
//! With lane pairs across iterations a block of N samples runs as `A(0)`, the kernel for
//! N - 1 iterations and `C(N - 1)`, and a fired guard runs `C(k)` and `A(k + 1)`: A is the
//! leading units' part of an iteration (it stores their words and hands values to C in
//! frame words), C the exact iteration without it. That is the exact program only if
//! "A, then C on the memory A left" computes what the exact iteration computes. The
//! obligation here states that on the lifted equations, for any state words and outside
//! values; without a part ahead it holds by identity (both sides are the same nodes).

use super::expr::{Dag, Id, Key, Node};
use super::lift::Lifted;
use super::table::{self, Ob, Sink};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// The part of an iteration that is computed ahead (A).
#[derive(Clone, Debug, Default)]
pub(crate) struct Split {
    /// The words A stores, with the nodes of the values it stores.
    pub stores: BTreeMap<Key, Id>,
    /// The nodes whose values A hands to C in frame words (C does not compute them).
    pub frame: BTreeSet<Id>,
}

// TRLC-LINKS: REQ-TC-835
/// Whether the nodes `a` and `b` differ as words.
fn differs(ob: &mut Ob, (a, b): (Id, Id)) -> Value {
    let (mut x, mut y) = (ob.node(a), ob.node(b));
    if ob.node_ty(a) == Type::F32 {
        x = ob.push((Opcode::Bitcast, Type::I32), Imm::None, vec![x]);
        y = ob.push((Opcode::Bitcast, Type::I32), Imm::None, vec![y]);
    }
    ob.push((Opcode::Cmp, Type::I1), Imm::Cond(Cond::Ne), vec![x, y])
}

impl Split {
    // TRLC-LINKS: REQ-TC-835
    /// Node `n` as C computes it after A ran: a frame value is A's (the node itself); a
    /// word A stored is read as A left it; everything else is computed from that.
    fn after(&self, dag: &mut Dag, n: Id, memo: &mut BTreeMap<Id, Id>) -> Id {
        if self.frame.contains(&n) {
            return n;
        }
        if let Some(m) = memo.get(&n) {
            return *m;
        }
        let m = match dag.node(n).clone() {
            Node::Prev(k) => self.stores.get(&k).copied().unwrap_or(n),
            Node::Op(i, kids) => {
                let kids = kids.iter().map(|k| self.after(dag, *k, memo)).collect();
                let i = Inst {
                    ty: Some(dag.ty(n)),
                    ..i
                };
                dag.op(&i, kids)
            }
            Node::Leaf(_) | Node::Word(_) => n,
        };
        memo.insert(n, m);
        m
    }

    // TRLC-LINKS: REQ-TC-835
    /// What the exact iteration of `lf` leaves (every stored word, every other store's
    /// address and value, the carried values) beside what "A then C" leaves, where the
    /// two are not the same node; with the equations both are nodes of.
    fn differences(&self, lf: &Lifted) -> (Dag, Vec<(Id, Id)>) {
        let mut dag = lf.dag.clone();
        let mut memo = BTreeMap::new();
        let mut pairs = Vec::new();
        for (k, next) in &lf.next {
            let got = match self.stores.get(k) {
                Some(stored) => *stored,
                None => self.after(&mut dag, *next, &mut memo),
            };
            pairs.push((*next, got));
        }
        let outs = lf.outs.iter().flat_map(|o| [o.addr, o.val]);
        for n in outs.chain(lf.carried.iter().copied()) {
            pairs.push((n, self.after(&mut dag, n, &mut memo)));
        }
        pairs.retain(|(a, b)| a != b);
        (dag, pairs)
    }

    // TRLC-LINKS: REQ-TC-835
    /// The obligation "A then C leaves a word, an output or a carried value that the exact
    /// iteration does not", for any state words, loaded samples and outside values;
    /// `None` when both sides are the same equations.
    pub(crate) fn obligation(&self, lf: &Lifted) -> Option<Function> {
        let (dag, pairs) = self.differences(lf);
        if pairs.is_empty() {
            return None;
        }
        let mut ob = Ob::new(&dag);
        // A value loaded through another pointer is any value, the same on both sides.
        let roots: Vec<Id> = pairs.iter().flat_map(|(a, b)| [*a, *b]).collect();
        for n in dag.cone(&roots) {
            if dag.args_of(n, Opcode::Load).is_some() {
                ob.free(n);
            }
        }
        let differ: Vec<Value> = pairs.iter().map(|p| differs(&mut ob, *p)).collect();
        let any = |a, b| ob.push((Opcode::Or, Type::I1), Imm::None, vec![a, b]);
        let bad = differ.into_iter().reduce(any)?;
        Some(ob.finish(bad))
    }

    // TRLC-LINKS: REQ-TC-835
    /// Whether "A then C" is the exact iteration of `lf`: by identity, or by a discharged
    /// obligation.
    pub(crate) fn holds(&self, lf: &Lifted) -> bool {
        match self.obligation(lf) {
            Some(ob) => table::proved(&ob),
            None => true,
        }
    }

    // TRLC-LINKS: REQ-TC-835
    /// The split whose part ahead stores the words of `lf` at the offsets `words` with
    /// their exact next values; C takes those values from A (it reads the stored word
    /// where the exact iteration has the value) and computes everything else.
    pub(crate) fn storing(lf: &Lifted, words: &[i64]) -> Split {
        let stores = lf.next.iter().filter(|(k, _)| words.contains(&k.1));
        let stores: BTreeMap<Key, Id> = stores.map(|(k, n)| (k.clone(), *n)).collect();
        Split {
            frame: stores.values().copied().collect(),
            stores,
        }
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835, REQ-TC-988
    /// The split of `lf` for skewed kernel metadata `skew`: A computes each ahead core
    /// word's exact next value and hands C those next values, every crossing node in
    /// `skew.objs`, and any home ahead word C reads directly before A's store. Returns
    /// `None` if any ahead node differs from `lf`'s exact equations.
    pub(crate) fn for_skew(lf: &Lifted, skew: &super::kdesc::SkewDesc) -> Option<Split> {
        let exact = lf.dag.len() as Id;
        let mut stores = BTreeMap::new();
        let mut frame = BTreeSet::new();
        for aw in &skew.ahead_words {
            insert_ahead_word(lf, aw, (&mut stores, &mut frame))?;
        }
        insert_exact_nodes(skew.objs.iter().map(|o| o.x_node), exact, &mut frame)?;
        insert_exact_nodes(skew.kept_home_reads.iter().copied(), exact, &mut frame)?;
        Some(Split { stores, frame })
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-835, REQ-TC-988
/// Checks that ahead word `aw` matches `lf.next` within `lf.dag` and records it in `(stores, frame)`.
fn insert_ahead_word(
    lf: &Lifted,
    aw: &super::kdesc::AheadWord,
    out: (&mut BTreeMap<Key, Id>, &mut BTreeSet<Id>),
) -> Option<()> {
    if lf.next.get(&aw.home) != Some(&aw.next) || aw.next >= lf.dag.len() as Id {
        return None;
    }
    out.0.insert(aw.home.clone(), aw.next);
    out.1.insert(aw.next);
    Some(())
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-835, REQ-TC-988
/// Inserts every node in `nodes` into `frame`, returning `None` if any node lies outside `0..exact`.
fn insert_exact_nodes(
    nodes: impl IntoIterator<Item = Id>,
    exact: Id,
    frame: &mut BTreeSet<Id>,
) -> Option<()> {
    for n in nodes {
        if n >= exact {
            return None;
        }
        frame.insert(n);
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clock::{kdesc, lanes, lift, plan, rates};
    use crate::loopcopy::innermost_loops;

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835, REQ-TC-988
    /// Entry block declarations and pointer setup for [`trk_like_sir`].
    fn trk_like_entry(half: u32, decay: u32) -> String {
        format!(
            "global @d: dm 160\nglobal @x: dm 64\nglobal @y: dm 64\n\
             func @f(ptr.dm noalias 160, i32, ptr.dm, ptr.dm) export range %0 6 1 0 1 reserve %0 32 120 {{\n\
             bb0(%0: ptr.dm, %1: i32, %2: ptr.dm, %3: ptr.dm):\n\
               %4: i32 = const 0\n  %5: i32 = const 1\n\
               %6: i32 = const 10\n  %7: ptr.dm = ptradd %0, %6\n\
               %8: i32 = const 11\n  %9: ptr.dm = ptradd %0, %8\n\
               %10: i32 = const 12\n %11: ptr.dm = ptradd %0, %10\n\
               %12: i32 = const 13\n %13: ptr.dm = ptradd %0, %12\n\
               %14: i32 = const 14\n %15: ptr.dm = ptradd %0, %14\n\
               %16: i32 = const 0\n  %17: ptr.dm = ptradd %0, %16\n\
               %18: i32 = const 1\n  %19: ptr.dm = ptradd %0, %18\n\
               %20: i32 = const 2\n  %21: ptr.dm = ptradd %0, %20\n\
               %22: i32 = const 3\n  %23: ptr.dm = ptradd %0, %22\n\
               %24: i32 = const 4\n  %25: ptr.dm = ptradd %0, %24\n\
               %26: i32 = const 6\n  %27: ptr.dm = ptradd %0, %26\n\
               %28: i32 = const 7\n  %29: ptr.dm = ptradd %0, %28\n\
               %30: f32 = const 0\n  %31: f32 = const {half}\n  %32: f32 = const {decay}\n\
               br bb1(%4)\n\
             bb1(%40: i32):\n  %41: i1 = cmp.lt %40, %1\n  cbr %41, bb2(), bb3()\n"
        )
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835, REQ-TC-988
    /// Filter cascade (`w0` HP -> `hp_out` -> `w1` E1 -> `w2` E2) and envelopes (`w3`, `w4`).
    fn trk_like_filters() -> &'static str {
        "bb2():\n\
           %42: ptr.dm = ptradd %2, %40\n  %43: f32 = load %42\n\
           %44: f32 = load %7\n  %45: f32 = load %17\n  %46: f32 = mul %44, %45\n\
           %47: f32 = add %46, %43\n  store %17, %47\n\
           %48: f32 = load %9\n  %49: f32 = load %11\n  %50: f32 = mul %48, %47\n\
           %51: f32 = mul %49, %45\n  %52: f32 = add %50, %51\n  %53: f32 = sub %43, %52\n\
           %54: f32 = load %13\n  %55: f32 = load %19\n  %56: f32 = mul %54, %55\n\
           %57: f32 = add %56, %53\n  store %19, %57\n\
           %58: f32 = load %15\n  %59: f32 = load %21\n  %60: f32 = mul %58, %59\n\
           %61: f32 = add %60, %57\n  store %21, %61\n\
           %62: f32 = load %23\n  %63: f32 = mul %32, %62\n  %64: f32 = abs %53\n\
           %65: f32 = max %64, %63\n  store %23, %65\n\
           %66: f32 = load %25\n  %67: f32 = mul %32, %66\n  %68: f32 = abs %61\n\
           %69: f32 = max %68, %67\n  store %25, %69\n"
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835, REQ-TC-988
    /// Hysteresis mode/latch (`w6`/`w7`), output store, loop latch and exit for [`trk_like_sir`].
    fn trk_like_tail() -> &'static str {
        "  %70: i32 = load %27\n  %71: i1 = cmp.ne %70, %4\n  %72: i1 = cmp.eq %70, %4\n\
           %73: f32 = mul %31, %69\n  %74: i1 = cmp.lt %61, %73\n  %75: i1 = cmp.gt %61, %30\n\
           %76: i1 = and %72, %74\n  %77: i1 = and %71, %75\n\
           %78: i32 = select %76, %5, %70\n  %79: i32 = select %77, %4, %78\n  store %27, %79\n\
           %80: f32 = load %29\n  %81: f32 = select %76, %61, %80\n\
           %82: f32 = select %77, %69, %81\n  store %29, %82\n\
           %83: f32 = add %82, %65\n  %84: ptr.dm = ptradd %3, %40\n  store %84, %83\n\
           %85: i32 = add %40, %5\n  br bb1(%85)\nbb3():\n  ret\n}\n"
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835, REQ-TC-988
    /// A trk-like loop: HP filter (`w0`) -> HP tail shared unit (`hp_out` reading `z0`,
    /// `Prev(w0)` and `S0`) -> E1 (`w1`, same class as HP) -> E2 (`w2`, reading E1's `z1`)
    /// plus a total envelope (`w3`, also reading `hp_out`), E2 envelope (`w4`), and
    /// hysteresis mode/latch (`w6`/`w7`).
    fn trk_like_sir() -> String {
        let entry = trk_like_entry(0.5f32.to_bits(), 0.99f32.to_bits());
        format!("{entry}{}{}", trk_like_filters(), trk_like_tail())
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835, REQ-TC-988
    /// Lifts `src` and constructs its skew metadata for split unit tests.
    fn lift_and_skew(src: &str) -> (Lifted, kdesc::SkewDesc) {
        let m = crate::parse_module(src).unwrap();
        crate::verify_module(&m).unwrap();
        let f = m.func("f").unwrap();
        let loops = innermost_loops(f);
        let lf = lift::lift(f, &loops[0]).expect("lifted");
        let header: BTreeSet<Value> = f.blocks[lf.l.header].params.iter().copied().collect();
        let mut r = rates::Rates::new(f, &lf);
        let p = plan::plan(&mut r, &header).expect("plan");
        let (ls, core_of) = lanes::lanes(&p);
        let settled = ls.settled((&p.dag, &core_of));
        let skewed = settled.skewed((&p.dag, &core_of));
        assert!(!skewed.ahead.is_empty(), "expected skew pair");
        let ahead_units = skewed.ahead_closure(&p, &core_of);
        assert!(
            ahead_units.len() > skewed.ahead.len(),
            "expected HP tail shared unit to join ahead closure"
        );
        let w0_key = core_of
            .iter()
            .find(|(k, _)| k.1 == 0)
            .expect("w0")
            .0
            .clone();
        let z0_next = p.stores[&w0_key];
        // The crossing node is the HP tail's root (the single root of the joined shared unit).
        let tail_unit = *ahead_units
            .iter()
            .find(|u| !skewed.ahead.contains(u))
            .expect("shared tail unit");
        let hp_out = skewed.units[tail_unit].roots[0];
        let skew = kdesc::SkewDesc {
            ahead_words: vec![kdesc::AheadWord {
                home: w0_key,
                obj: "w1".into(),
                next: z0_next,
            }],
            objs: vec![kdesc::SkewObj {
                obj: "m0".into(),
                x_node: hp_out,
                y_stream: Some((0, Type::F32)),
            }],
            kept_home_reads: Vec::new(),
            tail: 2,
        };
        (lf, skew)
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835, REQ-TC-988
    /// The split of trk-like equations (HP core + HP tail crossing node) holds by identity.
    #[test]
    fn trk_like_skew_split_holds() {
        let (lf, skew) = lift_and_skew(&trk_like_sir());
        let split = Split::for_skew(&lf, &skew).expect("exact skew split");
        assert!(
            split.obligation(&lf).is_none(),
            "trk-like split should hold by identity"
        );
        assert!(split.holds(&lf));
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835, REQ-TC-988
    /// Leaving a crossing value out of `frame` produces a non-trivial obligation that does
    /// not hold by identity (and fails without a prover discharging it).
    #[test]
    fn split_missing_crossing_value_does_not_hold() {
        let (lf, mut skew) = lift_and_skew(&trk_like_sir());
        skew.objs.clear();
        let bad = Split::for_skew(&lf, &skew).expect("bad split still builds");
        assert!(
            bad.obligation(&lf).is_some(),
            "dropping the crossing node must yield a non-empty split obligation"
        );
        assert!(
            !bad.holds(&lf),
            "incomplete split must not hold without a proof"
        );
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-835, REQ-TC-988
    /// `Split::for_skew` declines when an ahead word's next node differs from `lf.next`.
    #[test]
    fn split_for_skew_rejects_mismatched_next() {
        let (lf, mut skew) = lift_and_skew(&trk_like_sir());
        skew.ahead_words[0].next = lf.dag.len() as Id;
        assert!(Split::for_skew(&lf, &skew).is_none());
    }
}

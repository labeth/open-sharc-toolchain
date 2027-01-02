// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Loads, addresses and stores on both sides of a small guard: shared or moved above it, so
//! that if-conversion can remove the branch (docs/architecture.md).

use super::cse::CseBlock;
use super::{address_keys, Root};
use crate::ir::*;
use crate::opt::util::{apply_subst, int_consts, plain_inst, subst};
use std::collections::{BTreeMap, BTreeSet};

/// Root and offset of the addresses of a function ([`address_keys`]).
type Keys = BTreeMap<Value, (Root, i64)>;

/// The arm of a wrap guard: `load` reads the length that `join` reads again.
struct WrapArm<'a> {
    arm: Block,
    join: Block,
    load: &'a Inst,
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// `if (..) { p += *(base + offset) }` at block `h`, with its arm below no other block.
fn wrap_arm<'a>(f: &'a Function, preds: &[Vec<Block>], h: Block) -> Option<WrapArm<'a>> {
    use Opcode::*;
    let Term::CondBr(_, yes, no) = &f.block(h).term else {
        return None;
    };
    let (arm, join) = (yes.block, no.block);
    let a = f.block(arm);
    let ends = matches!(&a.term, Term::Br(end) if end.block == join);
    if !ends || !a.params.is_empty() || !is_arm(preds, (h, arm, join)) {
        return None;
    }
    let [offset, addr, load, add] = a.insts.as_slice() else {
        return None;
    };
    let ops = [offset.op, addr.op, load.op, add.op] == [Const, PtrAdd, Load, Add];
    let word = (load.flags.vol, load.ty) == (false, Some(Type::I32));
    if !(ops && word) {
        return None;
    }
    let chained = addr.result == Some(load.args[0]) && add.args.contains(&load.result?);
    chained.then_some(WrapArm { arm, join, load })
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// Block `arm` is entered only from `h`, and two ways lead to `join`. Neither is the entry
/// block.
fn is_arm(preds: &[Vec<Block>], (h, arm, join): (Block, Block, Block)) -> bool {
    let later = ![arm, join].contains(&Block(0));
    later && preds[arm.0 as usize] == [h] && preds[join.0 as usize].len() == 2
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// The load of the same word among the first loads of `join`.
fn loaded_again(f: &Function, keys: &Keys, w: &WrapArm) -> Option<Value> {
    use Opcode::*;
    let key = keys.get(&w.load.args[0])?;
    let insts = f.block(w.join).insts.iter();
    insts
        .take_while(|i| !i.flags.vol && matches!(i.op, Const | PtrAdd | Load))
        .filter(|i| i.op == Load && i.ty == w.load.ty)
        .find(|i| keys.get(&i.args[0]) == Some(key))?
        .result
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// `p = head - tap; if (p < 0) p += length; ... length ...`.
/// The join needs length on either path. Make that read available to the
/// add so if-conversion can remove the wrap branch without speculating a load.
pub(in crate::opt) fn share_wrap_length(f: &mut Function) {
    let preds = f.preds();
    let keys = address_keys(f, &int_consts(f));
    let mut replace = BTreeMap::new();
    for h in f.rpo() {
        let Some(w) = wrap_arm(f, &preds, h) else {
            continue;
        };
        let Some(next) = loaded_again(f, &keys, &w) else {
            continue;
        };
        replace.insert(next, w.load.result.unwrap());
        let arm = w.arm;
        let lifted: Vec<_> = f.block_mut(arm).insts.drain(..3).collect();
        f.block_mut(h).insts.extend(lifted);
    }
    apply_subst(f, &replace);
}

/// A guard at `h` whose one arm only computes an address (`setup`) and reads it (`read`); the
/// other arm is empty, and both meet in `join`.
struct GuardedRead<'a> {
    h: Block,
    arm: Block,
    join: Block,
    setup: &'a [Inst],
    read: &'a Inst,
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// The full arm and the join of a guard at `h` with one empty arm.
fn half_diamond(f: &Function, preds: &[Vec<Block>], h: Block) -> Option<(Block, Block)> {
    let Term::CondBr(_, yes, no) = &f.block(h).term else {
        return None;
    };
    let (mut arm, mut skip) = (yes.block, no.block);
    if f.block(arm).insts.is_empty() {
        std::mem::swap(&mut arm, &mut skip);
    }
    let (a, s) = (f.block(arm), f.block(skip));
    let (Term::Br(t), Term::Br(u)) = (&a.term, &s.term) else {
        return None;
    };
    let join = t.block;
    let own = [arm, skip].iter().all(|b| is_arm(preds, (h, *b, join)));
    let bare = s.insts.is_empty() && a.params.is_empty();
    (own && join == u.block && bare).then_some((arm, join))
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
fn guarded_read<'a>(f: &'a Function, preds: &[Vec<Block>], h: Block) -> Option<GuardedRead<'a>> {
    let (arm, join) = half_diamond(f, preds, h)?;
    let (read, setup) = f.block(arm).insts.split_last()?;
    let address = |i: &Inst| !i.flags.vol && matches!(i.op, Opcode::PtrAdd | Opcode::Load);
    if read.op != Opcode::Load || read.flags.vol || !setup.iter().all(address) {
        return None;
    }
    (setup.last()?.result == Some(read.args[0])).then_some(GuardedRead {
        h,
        arm,
        join,
        setup,
        read,
    })
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// Maps the loads of the guard, the set-up and the head of the join that repeat known words,
/// when the guard block already selects an index.
fn know_loads(f: &Function, key: &Keys, (g, map): (&GuardedRead, &mut BTreeMap<Value, Value>)) {
    let guard = &f.block(g.h).insts;
    let selects = |i: &Inst| i.op == Opcode::Select && i.ty == Some(Type::I32);
    if !guard.iter().any(selects) {
        return;
    }
    let mut st = CseBlock {
        f,
        key,
        separate: BTreeSet::new(),
        map,
        known: BTreeMap::new(),
    };
    guard.iter().for_each(|i| st.step(i));
    let saved = st.known.clone();
    g.setup.iter().for_each(|i| st.step(i));
    st.known = saved;
    let loads = f.block(g.join).insts.iter();
    loads
        .take_while(|i| i.op == Opcode::Load && !i.flags.vol)
        .for_each(|i| st.step(i));
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// The definitions of the join before its first store that repeat the whole set-up, mapped to
/// it, if the store writes the address that the guarded load reads. Match definitions in
/// order, including the exact base and index.
fn repeated_setup(f: &Function, g: &GuardedRead) -> Option<BTreeMap<Value, Value>> {
    let join = &f.block(g.join).insts;
    let stop = join
        .iter()
        .position(|i| i.flags.vol || i.op.has_side_effects())?;
    let store = &join[stop];
    if store.op != Opcode::Store || store.flags.vol {
        return None;
    }
    let mut same = BTreeMap::new();
    let mut pending = g.setup.iter().peekable();
    for i in &join[..stop] {
        let Some(def) = pending.peek() else { break };
        let args = i.args.iter().map(|v| subst(&same, *v));
        if (i.op, i.ty, i.flags, &i.imm) == (def.op, def.ty, def.flags, &def.imm)
            && args.eq(def.args.iter().copied())
        {
            same.insert(i.result.unwrap(), def.result.unwrap());
            pending.next();
        }
    }
    (same.get(&store.args[0]) == Some(&g.read.args[0])).then_some(same)
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// `x = ready ? line[head] : 0; line[head] = mix(x)` computes the same
/// address twice. Only lift its setup, never the conditional sample load.
/// The empty arm reaches the same store, so even there the setup was required.
pub(in crate::opt) fn share_guarded_address(f: &mut Function) {
    let preds = f.preds();
    let key = address_keys(f, &int_consts(f));
    let mut replace = BTreeMap::new();
    for h in f.rpo() {
        let Some(g) = guarded_read(f, &preds, h) else {
            continue;
        };
        know_loads(f, &key, (&g, &mut replace));
        let Some(same) = repeated_setup(f, &g) else {
            continue;
        };
        replace.extend(same);
        let (arm, n) = (g.arm, g.setup.len());
        let lifted = f.block_mut(arm).insts.drain(..n).collect::<Vec<_>>();
        let guard = &mut f.block_mut(h).insts;
        let at = guard.len() - usize::from(guard.last().is_some_and(|i| i.op == Opcode::Cmp));
        guard.splice(at..at, lifted);
    }
    apply_subst(f, &replace);
}

/// `*p = next; if (next <op> limit) *p = reset` at the end of a block: the condition, the two
/// values, their type and where both paths go on.
struct StoreReset {
    cond: Value,
    next: Value,
    reset: Value,
    ty: Type,
    join: Target,
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// The store, the load of the limit and the condition at the end of block `b`.
fn stored_then_tested(b: &BlockData) -> Option<(&Inst, &Inst, Value)> {
    use Opcode::*;
    let Term::CondBr(cond, ..) = &b.term else {
        return None;
    };
    let [.., store, load, cmp] = b.insts.as_slice() else {
        return None;
    };
    let plain =
        [store.op, load.op, cmp.op] == [Store, Load, Cmp] && !(store.flags.vol || load.flags.vol);
    let tested = plain && cmp.result == Some(*cond) && cmp.args[0] == store.args[1];
    (tested && Some(cmp.args[1]) == load.result).then_some((store, load, *cond))
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// The last instruction of an arm that only computes an address and stores to it, and then
/// goes to `join`.
fn only_store<'a>(arm: &'a BlockData, join: &Target) -> Option<&'a Inst> {
    let (store, setup) = arm.insts.split_last()?;
    let joins = arm.params.is_empty() && matches!(&arm.term, Term::Br(t) if t == join);
    let address = setup.iter().all(|i| i.op == Opcode::PtrAdd);
    let plain = store.op == Opcode::Store && !store.flags.vol;
    (joins && address && plain).then_some(store)
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
fn store_reset(
    f: &Function,
    (constants, keys): (&BTreeMap<Value, i64>, &Keys),
    n: usize,
) -> Option<StoreReset> {
    let b = &f.blocks[n];
    let (store, load, cond) = stored_then_tested(b)?;
    let Term::CondBr(_, yes, no) = &b.term else {
        return None;
    };
    let next = store.args[1];
    let ty = f.ty(next);
    let reset = only_store(f.block(yes.block), no)?;
    let same_type = load.ty == Some(ty) && f.ty(reset.args[1]) == ty;
    if !matches!(ty, Type::I32 | Type::U32) || !same_type {
        return None;
    }
    let key = |v| keys.get(&v).cloned().unwrap_or((Root::Val(v), 0));
    let head = key(store.args[0]);
    let limit = key(load.args[0]);
    let other_word = head.0 == limit.0 && head.1 as u32 != limit.1 as u32;
    let same_word = constants.contains_key(&reset.args[1]) && key(reset.args[0]) == head;
    (other_word && same_word).then(|| StoreReset {
        cond,
        next,
        reset: reset.args[1],
        ty,
        join: no.clone(),
    })
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// `p->head = next; if (next >= p->limit) p->head = 0` needs one
/// conditional move and one store. Delay the first store only across a
/// nonvolatile read of a different word in the same object.
pub(in crate::opt) fn fold_store_reset(f: &mut Function) {
    let constants = int_consts(f);
    let keys = address_keys(f, &constants);
    for n in 0..f.blocks.len() {
        let Some(r) = store_reset(f, (&constants, &keys), n) else {
            continue;
        };
        let args = vec![r.cond, r.reset, r.next];
        let result = f.new_value(r.ty);
        let b = &mut f.blocks[n];
        let mut store = b.insts.remove(b.insts.len() - 3);
        b.insts
            .push(plain_inst((Some(result), Some(r.ty)), Opcode::Select, args));
        store.args[1] = result;
        b.insts.push(store);
        b.term = Term::Br(r.join);
        b.prob = None;
    }
}

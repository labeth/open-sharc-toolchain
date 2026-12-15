// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Outside-value definition and hash-consed DAG emission for fast-fire routines
//! (docs/design/clocking.md section 4.21, REQ-TC-952).

use super::super::bind::{inst, pure, Cx, Scope, R, STRAY};
use super::super::expr::{Dag, Id, Key, Node};
use super::plan::PromotedEmit;
use super::{baddr, bpush, guard_to_i1};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// Per-scope emitted DAG value and instance-word caches.
#[derive(Clone, Default)]
pub(super) struct EmitCache {
    pub(super) vals: BTreeMap<Id, Value>,
    pub(super) words: BTreeMap<Key, Value>,
}

/// Outside-value definer for `exact_whole_fast`, placing pure recomputations and `env`
/// loads into block 0 to match [`super::super::bind::Exact::define`].
pub(super) struct OutsideDefs<'a> {
    pub(super) cx: &'a Cx<'a>,
    pub(super) scope: Scope<'a>,
    pub(super) env: Value,
    pub(super) kernel: Value,
    pub(super) handed: Vec<Value>,
    pub(super) done: BTreeSet<Value>,
    pub(super) entry: Vec<Inst>,
}

impl OutsideDefs<'_> {
    // TRLC-LINKS: REQ-TC-952
    /// Whether outside value `v` can be recomputed from constants and the instance pointer.
    fn again(&self, v: Value) -> bool {
        if v == self.cx.inst {
            return true;
        }
        let def = self.scope.def(v).filter(|i| !self.cx.special(v) && pure(i));
        def.is_some_and(|i| i.args.iter().all(|a| self.again(*a)))
    }

    // TRLC-LINKS: REQ-TC-952
    /// Loads a non-recomputable outside value `v` from `self.env` in block 0.
    fn define_from_env(&mut self, c: &mut Function, v: Value) -> R<()> {
        let ty = c.ty(v);
        if ty.words() != 1 {
            return Err("an outside value of more than one word".into());
        }
        let at = Imm::Int(self.handed.len() as i64);
        self.handed.push(v);
        let ptr = Type::Ptr(Space::Dm);
        let k = c.new_value(Type::I32);
        self.entry
            .push(inst((k, Type::I32), Opcode::Const, (at, vec![])));
        let a = c.new_value(ptr);
        self.entry.push(inst(
            (a, ptr),
            Opcode::PtrAdd,
            (Imm::None, vec![self.env, k]),
        ));
        self.entry
            .push(inst((v, ty), Opcode::Load, (Imm::None, vec![a])));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-952
    /// Whether `v` is already passed as a parameter of the routine function.
    fn is_param(&self, v: Value) -> bool {
        v == self.cx.inst || v == self.kernel || self.cx.base(v)
    }

    // TRLC-LINKS: REQ-TC-952
    /// Defines outside value `v` in `self.entry` as a parameter, pure recomputation, or
    /// word loaded from `self.env`.
    pub(super) fn define(&mut self, c: &mut Function, v: Value) -> R<()> {
        if self.cx.special(v) {
            return Err(STRAY.into());
        }
        if !self.done.insert(v) || self.is_param(v) {
            return Ok(());
        }
        if !self.again(v) {
            return self.define_from_env(c, v);
        }
        let i = self.scope.def(v).cloned();
        let i = i.ok_or("an outside value without definition")?;
        for a in &i.args {
            self.define(c, *a)?;
        }
        self.entry.push(i);
        Ok(())
    }
}

/// Shared emission context for DAG nodes in `exact_whole_fast` and `fill_fast`.
pub(super) struct DagEmitter<'a, F> {
    pub(super) c: &'a mut Function,
    pub(super) cx: &'a Cx<'a>,
    pub(super) dag: &'a Dag,
    pub(super) shadow_map: &'a BTreeMap<Key, Key>,
    pub(super) saved_prev: &'a BTreeMap<Key, Value>,
    pub(super) stored_word: &'a BTreeMap<Id, Key>,
    pub(super) post_vals: &'a BTreeMap<Key, Value>,
    pub(super) promoted_emit: &'a BTreeMap<Id, PromotedEmit>,
    /// Lazy counters stored unconditionally whose pre-iteration `Prev(k)` reads are fused
    /// with `elapsed` (`Add(Prev(k), 1)` -> `Add(raw, elapsed + 1)`, `Prev(k)` -> `Add(raw,
    /// elapsed)`), REQ-TC-942.
    pub(super) lazy_counters: &'a BTreeSet<Key>,
    /// `(elapsed, elapsed + 1)` SSA values dominating the current emission block, when
    /// `lazy_counters` may be referenced here.
    pub(super) lazy_vals: Option<(Value, Value)>,
    pub(super) define_outside: F,
}

impl<F: FnMut(&mut Function, Value) -> R<()>> DagEmitter<'_, F> {
    // TRLC-LINKS: REQ-TC-952
    /// Loads instance word `k` (remapping any shadow word to its home, reusing `post_vals`
    /// or `word_cache` when present).
    pub(super) fn load_word(
        &mut self,
        b: Block,
        word_cache: &mut BTreeMap<Key, Value>,
        (k, ty): (&Key, Type),
    ) -> Value {
        let home = self.shadow_map.get(k).unwrap_or(k);
        if let Some(&v) = self.post_vals.get(home) {
            return v;
        }
        if let Some(&v) = word_cache.get(home) {
            return v;
        }
        let a = baddr((self.c, b), (self.cx.inst, home.1));
        let v = bpush((self.c, b), (Opcode::Load, ty), (Imm::None, vec![a]));
        word_cache.insert(home.clone(), v);
        v
    }

    // TRLC-LINKS: REQ-TC-952
    /// Emits a downstream read of promoted guarded select `pe` as a branch-free `Select`.
    fn emit_promoted(&mut self, b: Block, cache: &mut EmitCache, pe: &PromotedEmit) -> R<Value> {
        let sv = bpush(
            (self.c, b),
            (Opcode::Load, pe.ty),
            (Imm::None, vec![pe.slot]),
        );
        let iv = self.emit_node(b, cache, pe.inactive)?;
        let cond = guard_to_i1((self.c, b), (pe.guard_val, pe.guard_ty), pe.guard_key);
        Ok(bpush(
            (self.c, b),
            (Opcode::Select, pe.ty),
            (Imm::None, vec![cond, sv, iv]),
        ))
    }

    // TRLC-LINKS: REQ-TC-952
    /// Returns the stream base pointer when `(i, args)` is `PtrAdd(base, ind)`.
    fn stream_ptr_at_ind(&self, i: &Inst, args: &[Id]) -> Option<Value> {
        if i.op != Opcode::PtrAdd || args.len() != 2 {
            return None;
        }
        let (Node::Leaf(base), Node::Leaf(ind)) = (self.dag.node(args[0]), self.dag.node(args[1]))
        else {
            return None;
        };
        (self.cx.base(*base) && *ind == self.cx.count.ind).then_some(*base)
    }

    // TRLC-LINKS: REQ-TC-942
    /// Matches `Add(Prev(k), Const(1))` (either operand order) for an unsaved fused lazy
    /// counter `k`, returning `k` so it can emit `Add(Load(k), elapsed + 1)`.
    fn fused_counter_inc(&self, (n, i, args): (Id, &Inst, &[Id])) -> Option<Key> {
        if self.lazy_counters.is_empty() || i.op != Opcode::Add {
            return None;
        }
        if args.len() != 2 || self.dag.ty(n) != Type::I32 {
            return None;
        }
        let check = |a: Id, b: Id| {
            let Node::Prev(k) = self.dag.node(a) else {
                return None;
            };
            let is_fused = self.lazy_counters.contains(k) && !self.saved_prev.contains_key(k);
            (is_fused && self.dag.const_of(b) == Some(1)).then(|| k.clone())
        };
        check(args[0], args[1]).or_else(|| check(args[1], args[0]))
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-942
    /// Emits operation node `n` with instruction `i` and DAG operands `args`.
    fn emit_op(
        &mut self,
        b: Block,
        cache: &mut EmitCache,
        (n, i, args): (Id, Inst, Vec<Id>),
    ) -> R<Value> {
        if let Some(base) = self.stream_ptr_at_ind(&i, &args) {
            return Ok(base);
        }
        if let Some(k) = self.fused_counter_inc((n, &i, &args)) {
            let (_, step) = self.lazy_vals.ok_or("fused lazy counter step not loaded")?;
            let raw = self.load_word(b, &mut cache.words, (&k, Type::I32));
            let r = self.c.new_value(Type::I32);
            self.c.block_mut(b).insts.push(Inst {
                result: Some(r),
                args: vec![raw, step],
                ..i
            });
            return Ok(r);
        }
        let mut ev = Vec::with_capacity(args.len());
        for a in args {
            ev.push(self.emit_node(b, cache, a)?);
        }
        let r = self.c.new_value(self.dag.ty(n));
        self.c.block_mut(b).insts.push(Inst {
            result: Some(r),
            args: ev,
            ..i
        });
        Ok(r)
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-942
    /// Emits a non-cached, non-promoted, non-stored DAG node `n` directly from its node kind.
    fn emit_raw_node(&mut self, b: Block, cache: &mut EmitCache, n: Id) -> R<Value> {
        match self.dag.node(n).clone() {
            Node::Leaf(v) => {
                (self.define_outside)(self.c, v)?;
                Ok(v)
            }
            Node::Prev(k) => {
                if let Some(&v) = self.saved_prev.get(&k) {
                    return Ok(v);
                }
                let v = self.load_word(b, &mut cache.words, (&k, self.dag.ty(n)));
                if self.lazy_counters.contains(&k) {
                    let (el, _) = self
                        .lazy_vals
                        .ok_or("fused lazy counter elapsed not loaded")?;
                    Ok(bpush(
                        (self.c, b),
                        (Opcode::Add, Type::I32),
                        (Imm::None, vec![v, el]),
                    ))
                } else {
                    Ok(v)
                }
            }
            Node::Word(_) => Err("unexpected coefficient word node".into()),
            Node::Op(i, args) => self.emit_op(b, cache, (n, i, args)),
        }
    }

    // TRLC-LINKS: REQ-TC-952
    /// Emits node `n` of `self.dag` into block `b`, caching results and word loads in `cache`.
    pub(super) fn emit_node(&mut self, b: Block, cache: &mut EmitCache, n: Id) -> R<Value> {
        if let Some(&v) = cache.vals.get(&n) {
            return Ok(v);
        }
        let v = if let Some(pe) = self.promoted_emit.get(&n) {
            self.emit_promoted(b, cache, pe)?
        } else if let Some(k) = self.stored_word.get(&n) {
            self.load_word(b, &mut cache.words, (k, self.dag.ty(n)))
        } else {
            self.emit_raw_node(b, cache, n)?
        };
        cache.vals.insert(n, v);
        Ok(v)
    }
}

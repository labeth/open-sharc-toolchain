// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Function inlining (`inline_calls`) and dead internal function removal
//! (`remove_unused_functions`, docs/architecture.md).

use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// Largest callee (instructions) that [`inline_calls`] copies into its callers.
pub const INLINE_MAX: usize = 60;

/// Allow per-file speed builds to specialize channel helpers and their nested
/// calls on constant channel indices. Whole-program builds set their own limit.
pub(super) const INLINE_MARKED_MAX: usize = 400;

/// Largest callee inlined into an `opt_size` caller: about what the call itself costs
/// (argument moves, CJUMP with its two pushes, the result move), so inlining does not grow
/// the code.
pub const INLINE_MAX_SIZE: usize = 6;

/// Calls a caller inlines that grow its code (callees larger than a call).
const INLINE_BUDGET: usize = 64;

/// Calls of call-sized callees ([`INLINE_MAX_SIZE`] instructions or fewer) a caller inlines
/// besides [`INLINE_BUDGET`]: they do not grow the code, so they cost no budget; this bound
/// only ends a chain of call-sized functions calling each other.
const INLINE_FREE: usize = 1024;

/// A caller is not inlined into once it has this many instructions.
const INLINE_CALLER_MAX: usize = 4000;

/// Inlines direct calls to small functions of the module (at most `max` instructions, not
/// variadic, not interrupt handlers, not `noinline`, not directly recursive). The callee's blocks are copied
/// into the caller; its `stack` slots move to the caller's entry block (one slot per inlined
/// call site, as the call would have had its own frame); `ret v` becomes a branch to the
/// continuation block, whose parameter is the call's result. Calls the copied blocks make are
/// inlined in turn (nested helpers such as `fmaxf`'s bit casts); a call-sized callee costs
/// none of the caller's budget.
// TRLC-LINKS: REQ-TC-205, REQ-TC-520
pub fn inline_calls(m: &mut Module, max: usize) {
    inline_with_limits(m, max, |_| true);
}

// TRLC-LINKS: REQ-TC-205, REQ-TC-457
pub(super) fn inline_with_limits(m: &mut Module, max: usize, extended: impl Fn(&str) -> bool) {
    let eligible = inline_candidates(m, max, extended);
    // An interrupt handler cannot call (docs/abi.md "Interrupts"): it takes the functions of
    // the module it calls whatever their size.
    let handler = |f: &Function| f.attrs.interrupt;
    let any = m.funcs.iter().any(handler);
    let for_handlers = any.then(|| inline_candidates(m, INLINE_CALLER_MAX, |_| true));
    for f in &mut m.funcs {
        match &for_handlers {
            Some(all) if handler(f) => inline_into(f, all, INLINE_CALLER_MAX),
            _ => inline_into(f, &eligible, max),
        }
    }
}

// TRLC-LINKS: REQ-TC-205
/// Instructions of `f` (what the inlining limits count).
fn inst_count(f: &Function) -> usize {
    f.blocks.iter().map(|b| b.insts.len()).sum()
}

// TRLC-LINKS: REQ-TC-205
/// The functions of `m` that calls may be replaced by, by name (before any inlining).
fn inline_candidates(
    m: &Module,
    max: usize,
    extended: impl Fn(&str) -> bool,
) -> BTreeMap<String, Function> {
    m.funcs
        .iter()
        .filter(|g| {
            let n = inst_count(g);
            let wanted = n <= INLINE_MAX || g.attrs.always_inline || extended(&g.name);
            let possible = !never_inlined(g) && !calls_itself_or_va(g);
            n <= max && wanted && possible
        })
        .map(|g| (g.name.clone(), g.clone()))
        .collect()
}

// TRLC-LINKS: REQ-TC-205
/// Variadic functions, interrupt handlers, `noinline` functions and those compiled without the
/// optimiser keep their calls.
fn never_inlined(g: &Function) -> bool {
    let a = &g.attrs;
    [g.sig.variadic, a.interrupt, a.noinline, a.no_opt].contains(&true)
}

// TRLC-LINKS: REQ-TC-205
/// Whether `g` calls itself directly or starts a variable argument list.
fn calls_itself_or_va(g: &Function) -> bool {
    let insts = g.blocks.iter().flat_map(|b| &b.insts);
    insts
        .clone()
        .any(|i| i.op == Opcode::Call && matches!(&i.imm, Imm::Sym(s, _) if *s == g.name))
        || insts
            .into_iter()
            .any(|i| matches!(&i.imm, Imm::Name(n) if n == "va.start"))
}

/// What a caller may still inline: calls that grow its code, and calls of call-sized callees.
struct InlineAllowance {
    /// Largest callee (instructions).
    limit: usize,
    budget: usize,
    free: usize,
}

impl InlineAllowance {
    // TRLC-LINKS: REQ-TC-205, REQ-TC-520
    /// The allowance of caller `f` (callees of at most `max` instructions when it is compiled
    /// for speed, call-sized ones otherwise).
    fn of(f: &Function, max: usize) -> InlineAllowance {
        let limit = if f.attrs.inline_large() || f.attrs.interrupt {
            max
        } else {
            INLINE_MAX_SIZE.min(max)
        };
        InlineAllowance {
            limit,
            // A call left in a handler is an error, not a slower handler.
            budget: if f.attrs.interrupt {
                usize::MAX
            } else {
                INLINE_BUDGET
            },
            free: INLINE_FREE,
        }
    }

    // TRLC-LINKS: REQ-TC-205, REQ-TC-520
    /// Whether a callee of `n` instructions may still be inlined.
    fn admits(&self, n: usize) -> bool {
        n <= self.limit && (self.budget > 0 || self.free_for(n))
    }

    // TRLC-LINKS: REQ-TC-520
    /// Whether a callee of `n` instructions is call-sized and free inlines are left.
    fn free_for(&self, n: usize) -> bool {
        n <= INLINE_MAX_SIZE && self.free > 0
    }

    // TRLC-LINKS: REQ-TC-520
    /// Counts the inlining of a callee of `n` instructions.
    fn take(&mut self, n: usize) {
        if self.free_for(n) {
            self.free -= 1;
        } else {
            self.budget = self.budget.saturating_sub(1);
        }
    }
}

// TRLC-LINKS: REQ-TC-205, REQ-TC-520
/// Inlines the calls of `f` to the `eligible` functions its allowance admits, first call first,
/// until none is left (the copies' own calls included).
fn inline_into(f: &mut Function, eligible: &BTreeMap<String, Function>, max: usize) {
    if f.attrs.no_opt {
        return;
    }
    let mut left = InlineAllowance::of(f, max);
    while inst_count(f) < INLINE_CALLER_MAX {
        let Some((b, k, g)) = next_inline_site(f, eligible, &left) else {
            break;
        };
        left.take(inst_count(g));
        inline_one(f, (b, k), g);
    }
}

// TRLC-LINKS: REQ-TC-205
/// Whether the code of `g`, which must stay scalar (`#pragma no_vectorization`), would become
/// part of a function that may be vectorised. An interrupt handler takes it in, since it cannot
/// call it, and then stays scalar itself ([`inline_one`]).
fn loses_no_simd(f: &Function, g: &Function) -> bool {
    g.attrs.no_simd && !f.attrs.no_simd && !f.attrs.interrupt
}

// TRLC-LINKS: REQ-TC-205, REQ-TC-520
/// The first call of `f` (block, index, callee) that `left` admits.
fn next_inline_site<'a>(
    f: &Function,
    eligible: &'a BTreeMap<String, Function>,
    left: &InlineAllowance,
) -> Option<(usize, usize, &'a Function)> {
    f.blocks.iter().enumerate().find_map(|(b, blk)| {
        blk.insts
            .iter()
            .enumerate()
            .find_map(|(k, i)| match &i.imm {
                Imm::Sym(n, _) if i.op == Opcode::Call && *n != f.name => eligible
                    .get(n)
                    .filter(|g| left.admits(inst_count(g)) && !loses_no_simd(f, g))
                    .map(|g| (b, k, g)),
                _ => None,
            })
    })
}

/// Removes the functions of `m` that nothing can call any more: not exported, not interrupt
/// handlers nor `init` functions, not named in the module's `asm`, and referred to by no
/// other function (`call`, `addr`) nor by any global's initial words, also after the
/// functions that referred to them are removed (the `static inline` helpers of the headers
/// once every call is inlined, as C compilers drop unused static functions). Returns how
/// many functions it removed.
// TRLC-LINKS: REQ-TC-521
pub fn remove_unused_functions(m: &mut Module) -> usize {
    let n = m.funcs.len();
    loop {
        let used = referenced_functions(m);
        let before = m.funcs.len();
        m.funcs.retain(|f| function_kept(f, &used, &m.asm));
        if m.funcs.len() == before {
            return n - before;
        }
    }
}

// TRLC-LINKS: REQ-TC-521
/// Whether `f` stays: it can be called from outside the module, its name is in the module's
/// `asm`, or another function or a global refers to it (`used`).
fn function_kept(f: &Function, used: &BTreeSet<String>, asm: &[String]) -> bool {
    entry_point(f) || used.contains(&f.name) || asm.iter().any(|a| a.contains(f.name.as_str()))
}

// TRLC-LINKS: REQ-TC-521
/// Whether code outside the module may start `f`: exported, an interrupt handler or an
/// `init` function.
fn entry_point(f: &Function) -> bool {
    f.attrs.export || f.attrs.interrupt || f.attrs.init
}

// TRLC-LINKS: REQ-TC-521
/// The symbols referred to by a function other than their own (calls and addresses), and by
/// the initial words of globals.
fn referenced_functions(m: &Module) -> BTreeSet<String> {
    let mut used = BTreeSet::new();
    for f in &m.funcs {
        let syms = f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|i| match &i.imm {
                Imm::Sym(s, _) if *s != f.name => Some(s.clone()),
                _ => None,
            });
        used.extend(syms);
    }
    let words = m.globals.iter().flat_map(|g| g.init.iter().flatten());
    used.extend(words.filter_map(|w| match w {
        InitWord::Addr(s, _) => Some(s.clone()),
        _ => None,
    }));
    used
}

// TRLC-LINKS: REQ-TC-205, REQ-TC-520
/// Allocates caller SSA values for every value of `g`, mapping entry params directly when safe.
fn build_inline_vmap(
    f: &mut Function,
    g: &Function,
    call: &Inst,
) -> (BTreeMap<Value, Value>, bool) {
    let mut vmap: BTreeMap<Value, Value> = g
        .values
        .iter()
        .enumerate()
        .map(|(v, &t)| (Value(v as u32), f.new_value(t)))
        .collect();
    // The callee's parameters become the call's arguments directly when nothing branches to
    // its entry block (a stack slot passed by address then stays promotable by mem2reg).
    let entry_targeted = g
        .blocks
        .iter()
        .any(|b| b.term.targets().iter().any(|t| t.block.0 == 0));
    let direct = !entry_targeted && g.blocks[0].params.len() == call.args.len();
    if direct {
        for (&p, &a) in g.blocks[0].params.iter().zip(&call.args) {
            vmap.insert(p, a);
        }
    }
    (vmap, direct)
}

// TRLC-LINKS: REQ-TC-205, REQ-TC-520
/// Clones one callee block `gb` into caller numbering, hoisting `Stack` slots into `hoisted`.
fn clone_callee_block(
    gb: &BlockData,
    vmap: &BTreeMap<Value, Value>,
    (base, cont, drop_params): (u32, Block, bool),
) -> (BlockData, Vec<Inst>) {
    let mut insts = Vec::new();
    let mut hoisted = Vec::new();
    for i in &gb.insts {
        let mut j = i.clone();
        j.result = i.result.map(|r| vmap[&r]);
        j.args = i.args.iter().map(|v| vmap[v]).collect();
        if j.op == Opcode::Stack {
            hoisted.push(j);
        } else {
            insts.push(j);
        }
    }
    let term = remap_callee_term(&gb.term, vmap, (base, cont));
    let params = if drop_params {
        Vec::new()
    } else {
        gb.params.iter().map(|v| vmap[v]).collect()
    };
    let blk = BlockData {
        params,
        insts,
        term,
        // A loop of the callee stays a loop in each inlined copy.
        loop_count: gb.loop_count,
        prob: gb.prob,
        wcet_guard: gb.wcet_guard,
        private: Vec::new(),
    };
    (blk, hoisted)
}

// TRLC-LINKS: REQ-TC-205, REQ-TC-520
/// Remaps a callee block terminator into caller block/value IDs, turning `Ret` into `Br(cont)`.
fn remap_callee_term(
    term: &Term,
    vmap: &BTreeMap<Value, Value>,
    (base, cont): (u32, Block),
) -> Term {
    if let Term::Ret(v) = term {
        return Term::Br(Target {
            block: cont,
            args: v.iter().map(|a| vmap[a]).collect(),
        });
    }
    let mut out = term.clone();
    match &mut out {
        Term::CondBr(c, ..) | Term::Switch(c, ..) => *c = vmap[c],
        _ => {}
    }
    for t in out.targets_mut() {
        t.block = Block(base + t.block.0);
        t.args = t.args.iter().map(|a| vmap[a]).collect();
    }
    out
}

// TRLC-LINKS: REQ-TC-205, REQ-TC-520
/// Splits caller block `b` at call index `k`, branches into callee entry `base`, and returns `cont`.
fn split_call_block(
    f: &mut Function,
    (b, k): (usize, usize),
    (call, base, direct): (&Inst, u32, bool),
) {
    let rest: Vec<Inst> = f.blocks[b].insts.drain(k..).skip(1).collect();
    // The branch hint moves with the terminator.
    let prob = f.blocks[b].prob.take();
    let entry_args = if direct {
        Vec::new()
    } else {
        call.args.clone()
    };
    let term = std::mem::replace(
        &mut f.blocks[b].term,
        Term::Br(Target {
            block: Block(base),
            args: entry_args,
        }),
    );
    f.blocks.push(BlockData {
        params: call.result.into_iter().collect(),
        insts: rest,
        term,
        loop_count: None,
        prob,
        wcet_guard: None,
        private: Vec::new(),
    });
}

// TRLC-LINKS: REQ-TC-205, REQ-TC-520
/// Inlines callee `g` at call instruction `(b, k)` inside caller `f`.
fn inline_one(f: &mut Function, (b, k): (usize, usize), g: &Function) {
    f.attrs.no_simd |= g.attrs.no_simd;
    let call = f.blocks[b].insts[k].clone();
    let (vmap, direct) = build_inline_vmap(f, g, &call);
    let base = f.blocks.len() as u32;
    let cont = Block(base + g.blocks.len() as u32);
    let mut hoisted = Vec::new();
    for (idx, gb) in g.blocks.iter().enumerate() {
        let drop_params = idx == 0 && direct;
        let (blk, stacks) = clone_callee_block(gb, &vmap, (base, cont, drop_params));
        hoisted.extend(stacks);
        f.blocks.push(blk);
    }
    split_call_block(f, (b, k), (&call, base, direct));
    // A call without a used result to a function returning a value: the continuation
    // takes a parameter anyway (branch arity must match).
    if let (None, Some(t)) = (call.result, g.sig.ret) {
        let p = f.new_value(t);
        f.blocks[cont.0 as usize].params.push(p);
    }
    f.blocks[0].insts.splice(0..0, hoisted);
}

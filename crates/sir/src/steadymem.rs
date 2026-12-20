// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Steady-state versioning of memory words: in a call-free innermost loop, a set of words at
//! loop-invariant addresses whose every store writes the word's constant `K` (directly, or as
//! the value just loaded from another word of the set with the same `K`), while no other
//! store of the loop may touch them, holds `K` in every iteration once every word of the set
//! holds its `K` on entry. Faust's first-sample pulse is such a set when promotion leaves it
//! in memory: `iVec0[0] = 1; fTemp0 = iVec0[1]; ...; iVec0[1] = iVec0[0]` in every sample.
//! The loop gets a copy that is entered when loads of the words before the loop give their
//! constants; in the copy the loads of the words are the constants and the stores to them are
//! gone (they rewrite the value the word already holds). The copies fold as in
//! [`crate::unswitch`].
//!
//! Exact: by induction over the iterations, with every word at `K` on entry every store of the
//! loop to a word writes its `K`, so every load reads `K` and memory after the loop is
//! unchanged. The test before the loop loads words of a `noalias` parameter's extent (Faust's
//! DSP struct pointer, docs/faust.md), which exist whenever the function runs (as for
//! if-conversion's speculative loads, ADR-TC-IFCONV-SPECLOAD). The original loop, which only
//! runs while the words still differ (Faust: the first call), stays as it was, so no path
//! takes more cycles than before apart from the entry test. Size cap: [`STEADY_MEM_MAX`] SIR
//! instructions for both copies; never at `-Os` or with `-fno-version-loops`.

use crate::ir::*;
use crate::loopcopy::{self, Loop};
use crate::opt::{loop_mem, AddrFacts, Assumed, Root};
use crate::unswitch::{push_cmp_eq, push_const, Copied};
use std::collections::{BTreeMap, BTreeSet};

/// Largest number of SIR instructions of both copies of one loop together.
pub const STEADY_MEM_MAX: usize = 2048;
/// Fewest instructions of the loop that must use the words' values for a copy.
const MIN_USES: usize = 4;

/// Root and constant offset of a word ([`AddrFacts::key_of`]).
type Key = (Root, i64);

/// A word the loop only ever sets to one constant.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Word {
    /// A loop-invariant address of the word inside a `noalias` parameter's extent.
    addr: Value,
    ty: Type,
    k: i64,
}

/// The value a store of the loop writes: a constant, or the result of a load of the body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Src {
    Const(i64),
    Load,
    Other,
}

/// Versions every call-free innermost loop of `f` on one set of steady memory words (the set
/// whose values most instructions use); returns the copies made. The caller folds the copies
/// afterwards, as after [`crate::unswitch::unswitch_loops`].
// TRLC-LINKS: REQ-TC-694
pub(crate) fn version_steady_words(f: &mut Function, assume: &Assumed) -> Vec<Copied> {
    version_with(f, assume, crate::unswitch::reentry_on())
}

/// [`version_steady_words`], with the original loop going over to the copy once the words
/// hold their constants if `reenter` ([`reenter`]).
// TRLC-LINKS: REQ-TC-694, REQ-TC-1283
fn version_with(f: &mut Function, assume: &Assumed, reenter: bool) -> Vec<Copied> {
    if f.attrs.opt_size || f.attrs.no_version || off_by_env() {
        return Vec::new();
    }
    let mut copied = Vec::new();
    let small = loopcopy::innermost_loops(f)
        .into_iter()
        .filter(|l| loopcopy::size(f, l) * 2 <= cap());
    for l in small.collect::<Vec<_>>() {
        let Some(plan) = best_set(f, (&l, assume)) else {
            continue;
        };
        let reenter = reenter && settles(f, &l, &plan.set);
        copied.push(apply(f, (l, reenter), &plan));
    }
    copied
}

/// Every word of `set` is stored in a block that every iteration of `l` runs (one that
/// dominates each latch), so the words reach their constants after a few iterations (as many
/// as the longest chain of copies between them; Faust's pulse: one) and a test of them at
/// the back edge soon sends the loop to its steady copy.
// TRLC-LINKS: REQ-TC-1283
fn settles(f: &Function, l: &Loop, set: &BTreeMap<Key, Word>) -> bool {
    let idom = crate::verify::idoms(f);
    let facts = AddrFacts::new(f);
    let latches = loopcopy::latches(f, l);
    let every = |b: usize| {
        latches
            .iter()
            .all(|x| crate::verify::dominates(&idom, Block(b as u32), Block(*x as u32)))
    };
    set.keys().all(|key| {
        l.body.iter().filter(|b| every(**b)).any(|b| {
            f.blocks[*b]
                .insts
                .iter()
                .any(|i| i.op == Opcode::Store && facts.key_of(i.args[0]) == *key)
        })
    })
}

/// `SIR_STEADY_MEM=0` turns the pass off (A/B measurements).
// TRLC-LINKS: REQ-TC-694
fn off_by_env() -> bool {
    std::env::var("SIR_STEADY_MEM").is_ok_and(|v| v == "0")
}

/// [`STEADY_MEM_MAX`], or `SIR_STEADY_MEM_MAX` (experiments).
// TRLC-LINKS: REQ-TC-694
fn cap() -> usize {
    std::env::var("SIR_STEADY_MEM_MAX")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(STEADY_MEM_MAX)
}

/// One load or store of the loop body: address, type, and for a store the stored value.
type Access = (Value, Type, Option<Value>);

/// What the checks of one loop share.
struct Ctx<'a> {
    f: &'a Function,
    l: &'a Loop,
    facts: AddrFacts,
    assume: &'a Assumed,
    acc: Vec<Access>,
    consts: BTreeMap<Value, i64>,
    /// The word each load of the body reads.
    loaded: BTreeMap<Value, Key>,
}

/// The words of `l` worth a copy (a word with the words its stores copy from), if any.
// TRLC-LINKS: REQ-TC-694
fn best_set(f: &Function, (l, assume): (&Loop, &Assumed)) -> Option<Plan> {
    let ctx = Ctx::new(f, (l, assume))?;
    let steady = ctx.steady();
    let set = steady
        .keys()
        .map(|k| ctx.closure(&steady, k))
        .map(|s| (ctx.uses(&s), s))
        .filter(|(n, _)| *n >= MIN_USES)
        .max_by_key(|(n, _)| *n)
        .map(|(_, s)| s)?;
    let hoist = ctx.partners(&set);
    Some(Plan { set, hoist })
}

/// What a copy assumes: the steady words, and the words the loop only reads that are
/// operands beside their values (loaded once before the copy, so that LICM can hoist the
/// computations that become invariant).
struct Plan {
    set: BTreeMap<Key, Word>,
    hoist: BTreeMap<Key, Word>,
}

impl<'a> Ctx<'a> {
    /// The loop's accesses and facts, or `None` if it calls a function or has a volatile
    /// access ([`loop_mem`] decides).
    // TRLC-LINKS: REQ-TC-694
    fn new(f: &'a Function, (l, assume): (&'a Loop, &'a Assumed)) -> Option<Self> {
        let idom = crate::verify::idoms(f);
        let lm = loop_mem(f, (&idom, &f.preds()), l.header)?;
        if lm.calls {
            return None;
        }
        let facts = AddrFacts::new(f);
        let insts = || l.body.iter().flat_map(|b| &f.blocks[*b].insts);
        let acc = insts()
            .filter_map(|i| match i.op {
                Opcode::Load => Some((i.args[0], i.ty?, None)),
                Opcode::Store => Some((i.args[0], f.ty(i.args[1]), Some(i.args[1]))),
                _ => None,
            })
            .collect();
        let loaded = insts()
            .filter(|i| i.op == Opcode::Load)
            .filter_map(|i| Some((i.result?, facts.key_of(i.args[0]))))
            .collect();
        Some(Ctx {
            f,
            l,
            facts,
            assume,
            acc,
            consts: crate::unswitch::int_consts(f),
            loaded,
        })
    }

    /// What store value `v` is.
    // TRLC-LINKS: REQ-TC-694
    fn src(&self, v: Value) -> Src {
        match (self.consts.get(&v), self.loaded.contains_key(&v)) {
            (Some(&k), _) => Src::Const(k),
            (None, true) => Src::Load,
            _ => Src::Other,
        }
    }

    /// The steady words of the loop: the one-word integer words it stores a constant to, and
    /// those it stores a load of such a word to, less those that fail [`Ctx::holds`], until
    /// none fails.
    // TRLC-LINKS: REQ-TC-694
    fn steady(&self) -> BTreeMap<Key, Word> {
        let mut set: BTreeMap<Key, Word> = BTreeMap::new();
        while let Some((key, w)) = self.next_word(&set) {
            set.insert(key, w);
        }
        while let Some(bad) = set.keys().find(|k| !self.holds(&set, k)).cloned() {
            set.remove(&bad);
        }
        set
    }

    /// A stored word not in `set` whose stored value is a constant or a load of a word of
    /// `set`, with that constant.
    // TRLC-LINKS: REQ-TC-694
    fn next_word(&self, set: &BTreeMap<Key, Word>) -> Option<(Key, Word)> {
        self.acc.iter().find_map(|&(a, ty, v)| {
            let key = self.facts.key_of(a);
            let k = match self.src(v?) {
                Src::Const(k) => k,
                Src::Load => set.get(&self.loaded[&v?])?.k,
                Src::Other => return None,
            };
            let fresh = !set.contains_key(&key) && ty.is_int() && ty.words() == 1;
            let addr = fresh.then(|| self.invariant_addr(&key)).flatten()?;
            Some((key, Word { addr, ty, k }))
        })
    }

    /// Every access of the loop agrees with word `key` of `set` staying at its constant.
    // TRLC-LINKS: REQ-TC-694
    fn holds(&self, set: &BTreeMap<Key, Word>, key: &Key) -> bool {
        let w = &set[key];
        self.acc.iter().all(|&(b, tb, v)| {
            if self.facts.key_of(b) != *key {
                return v.is_none()
                    || self
                        .facts
                        .disjoint((self.assume, self.l.header), (w.addr, w.ty), (b, tb));
            }
            tb == w.ty && v.is_none_or(|v| self.writes_k(set, v, w.k))
        })
    }

    /// Stored value `v` is `k` whenever every word of `set` holds its constant.
    // TRLC-LINKS: REQ-TC-694
    fn writes_k(&self, set: &BTreeMap<Key, Word>, v: Value, k: i64) -> bool {
        match self.src(v) {
            Src::Const(c) => c == k,
            Src::Load => set.get(&self.loaded[&v]).is_some_and(|s| s.k == k),
            Src::Other => false,
        }
    }

    /// An address of the word defined outside the loop that lies in a `noalias` extent.
    // TRLC-LINKS: REQ-TC-694
    fn invariant_addr(&self, key: &Key) -> Option<Value> {
        let defs = loopcopy::defined_in(self.f, &self.l.body);
        self.acc
            .iter()
            .map(|x| x.0)
            .filter(|b| self.facts.key_of(*b) == *key && !defs.contains(b))
            .find(|b| crate::ifconv::in_noalias_extent(self.f, *b))
    }

    /// Word `key` and the words of `steady` its stores copy from, transitively.
    // TRLC-LINKS: REQ-TC-694
    fn closure(&self, steady: &BTreeMap<Key, Word>, key: &Key) -> BTreeMap<Key, Word> {
        let mut out: BTreeMap<Key, Word> = BTreeMap::new();
        let mut work = vec![key.clone()];
        while let Some(k) = work.pop() {
            if out.insert(k.clone(), steady[&k].clone()).is_some() {
                continue;
            }
            let from = self.acc.iter().filter(|x| self.facts.key_of(x.0) == k);
            work.extend(from.filter_map(|x| self.loaded.get(&x.2?)).cloned());
        }
        out
    }

    /// Instructions of the loop that use the loaded value of a word of `set`, directly or
    /// through pure instructions whose operands are all known.
    // TRLC-LINKS: REQ-TC-694
    fn uses(&self, set: &BTreeMap<Key, Word>) -> usize {
        self.users(set).len()
    }

    /// The read-only words whose loads are operands of the users of `set` ([`Ctx::users`]).
    // TRLC-LINKS: REQ-TC-694
    fn partners(&self, set: &BTreeMap<Key, Word>) -> BTreeMap<Key, Word> {
        let users = self.users(set);
        let loads = users
            .iter()
            .flat_map(|i| &i.args)
            .filter_map(|a| self.loaded.get(a));
        loads
            .filter_map(|k| Some((k.clone(), self.read_only(k)?)))
            .collect()
    }

    /// Word `key` as a word to load before the loop: no store of the loop may touch it, all
    /// loads have one type, and an invariant address of it lies in a `noalias` extent.
    // TRLC-LINKS: REQ-TC-694
    fn read_only(&self, key: &Key) -> Option<Word> {
        let mine = || self.acc.iter().filter(|x| self.facts.key_of(x.0) == *key);
        let ty = mine().next()?.1;
        let addr = self.invariant_addr(key)?;
        let w = Word { addr, ty, k: 0 };
        let one_type = mine().all(|x| x.1 == ty && x.2.is_none()) && ty.words() == 1;
        let apart = self
            .acc
            .iter()
            .filter(|x| x.2.is_some())
            .all(|&(b, tb, _)| {
                self.facts
                    .disjoint((self.assume, self.l.header), (w.addr, w.ty), (b, tb))
            });
        (one_type && apart).then_some(w)
    }

    /// Extends `known` by `i`'s result if it is a load of a word of `set` or folds from known
    /// operands; returns whether `i` uses a known value.
    // TRLC-LINKS: REQ-TC-694
    fn track(&self, set: &BTreeMap<Key, Word>, i: &Inst, known: &mut BTreeSet<Value>) -> bool {
        let Some(r) = i.result else { return false };
        if self.loaded.get(&r).is_some_and(|k| set.contains_key(k)) {
            known.insert(r);
            return false;
        }
        if !i.args.iter().any(|a| known.contains(a)) {
            return false;
        }
        let all = |a: &Value| known.contains(a) || self.consts.contains_key(a);
        if crate::unswitch::foldable(i) && i.args.iter().all(all) {
            known.insert(r);
        }
        true
    }

    /// The instructions of the loop with an operand derived from a loaded word of `set`.
    // TRLC-LINKS: REQ-TC-694
    fn users(&self, set: &BTreeMap<Key, Word>) -> Vec<&'a Inst> {
        let mut known: BTreeSet<Value> = BTreeSet::new();
        let mut n = Vec::new();
        let order = self.f.rpo().into_iter().map(|b| b.0 as usize);
        let body = order.filter(|b| self.l.body.contains(b));
        for i in body.flat_map(|b| &self.f.blocks[b].insts) {
            if self.track(set, i, &mut known) {
                n.push(i);
            }
        }
        n
    }
}

/// `load addr` (of type `t`) at the end of block `b`.
// TRLC-LINKS: REQ-TC-694
fn push_load(f: &mut Function, b: usize, (addr, t): (Value, Type)) -> Value {
    let r = f.new_value(t);
    f.blocks[b].insts.push(Inst {
        result: Some(r),
        ty: Some(t),
        op: Opcode::Load,
        flags: Flags::default(),
        imm: Imm::None,
        args: vec![addr],
    });
    r
}

/// `and a, b` of two `i1` at the end of block `b`.
// TRLC-LINKS: REQ-TC-694
fn push_and(f: &mut Function, b: usize, (x, y): (Value, Value)) -> Value {
    let r = f.new_value(Type::I1);
    f.blocks[b].insts.push(Inst {
        result: Some(r),
        ty: Some(Type::I1),
        op: Opcode::And,
        flags: Flags::default(),
        imm: Imm::None,
        args: vec![x, y],
    });
    r
}

/// The entry test in block `pre`: every word of `set` holds its constant. Returns the test and
/// each word's constant value.
// TRLC-LINKS: REQ-TC-694
fn entry_test(
    f: &mut Function,
    pre: usize,
    set: &BTreeMap<Key, Word>,
) -> (Value, BTreeMap<Key, Value>) {
    let mut test = None;
    let mut kv = BTreeMap::new();
    for (key, w) in set {
        let e = push_load(f, pre, (w.addr, w.ty));
        let c = push_const(f, pre, (w.ty, w.k));
        let eq = push_cmp_eq(f, pre, (e, c));
        test = Some(test.map_or(eq, |t| push_and(f, pre, (t, eq))));
        kv.insert(key.clone(), c);
    }
    (test.expect("a steady set has a word"), kv)
}

/// Copies `l`, enters the copy when every word of `plan.set` holds its constant before the
/// loop, and in the copy reads the constants for those words (dropping the stores to them) and
/// the values loaded before it for the words of `plan.hoist`. Returns the copy for
/// [`crate::opt`]'s fact inheritance.
// TRLC-LINKS: REQ-TC-694
fn apply(f: &mut Function, (mut l, reenter_on): (Loop, bool), plan: &Plan) -> Copied {
    let copy = loopcopy::copy_loop(f, &mut l);
    let (test, mut repl) = entry_test(f, l.pre, &plan.set);
    let (mut p1, _) = loopcopy::branch_to_copy(f, (&l, &copy), test);
    if crate::clock::settings::switch_on("SIR_LOOP_TRIPS") {
        f.blocks[l.pre].prob = Some(crate::unswitch::STEADY_PROB);
    }
    if reenter_on {
        p1 = reenter(f, (&l, copy.blocks[&l.header]), (p1, &plan.set));
    }
    for (key, w) in &plan.hoist {
        repl.insert(key.clone(), push_load(f, p1, (w.addr, w.ty)));
    }
    let facts = AddrFacts::new(f);
    let mut map = BTreeMap::new();
    for &b in copy.blocks.values() {
        f.blocks[b].insts.retain(|i| {
            let mem = matches!(i.op, Opcode::Load | Opcode::Store);
            let Some(c) = mem.then(|| repl.get(&facts.key_of(i.args[0]))).flatten() else {
                return true;
            };
            map.extend(i.result.map(|r| (r, *c)));
            false
        });
    }
    for &b in copy.blocks.values() {
        loopcopy::subst_in(&mut f.blocks[b], &map);
    }
    let cl = copy.as_loop(&l, p1);
    (l.header, cl.header, copy.vals)
}

/// The share, in thousandths, of the re-entry test's way into the steady copy
/// (`SIR_LOOP_TRIPS`).
const REENTER_PROB: u16 = 999;

/// Re-entry: the copy (header `ch`, entered from `p1`) gets a preheader `E(params): br
/// ch(params)` that `p1` branches to, and every back edge `latch -> header(args)` of the
/// original loop `l` goes through a test `D(params)` of the words of `set` (the entry test
/// again, on memory as the iteration left it): `cbr test, E(params), header(params)`. So the
/// original loop runs only while the words still differ (Faust's first-sample pulse: the first
/// iteration of the first call, not the whole first block) and the rest of the trip runs in
/// the copy. Exact for the same reason as the entry test: the copy is entered, at whatever
/// iteration, only when every word holds its constant. The original loop gets a second exit
/// (to `E`) and its back edges a test; it runs only until the words settle ([`settles`]).
/// Returns `E`, the copy's new single entry, which takes the loads of the read-only words.
// TRLC-LINKS: REQ-TC-1283
fn reenter(
    f: &mut Function,
    (l, ch): (&Loop, usize),
    (p1, set): (usize, &BTreeMap<Key, Word>),
) -> usize {
    let e = loopcopy::copy_entry(f, p1, ch);
    let to = |b: usize, args: &[Value]| Target {
        block: Block(b as u32),
        args: args.to_vec(),
    };
    for lb in loopcopy::latches(f, l) {
        let tys: Vec<Type> = f.blocks[l.header].params.iter().map(|v| f.ty(*v)).collect();
        let xs: Vec<Value> = tys.into_iter().map(|t| f.new_value(t)).collect();
        let d = f.add_block().0 as usize;
        f.blocks[d].params = xs.clone();
        let (test, _) = entry_test(f, d, set);
        f.blocks[d].term = Term::CondBr(test, to(e, &xs), to(l.header, &xs));
        if crate::clock::settings::switch_on("SIR_LOOP_TRIPS") {
            // The words hold their constants after every iteration unless another store
            // aliases them: the way back to the original loop is rare (crate::freq::loop_trips).
            f.blocks[d].prob = Some(REENTER_PROB);
        }
        loopcopy::retarget(f, lb, (l.header, d));
    }
    e
}

#[cfg(test)]
mod tests {
    use crate::{Space, Val};

    /// Faust's first-sample pulse in memory: `a[0] = 1; t = (float)a[1]; ...; a[1] = a[0]`,
    /// with a recursion `a[2]` and a read-only coefficient `a[3]`; `bad` replaces the copy
    /// into `a[1]` (another value: no copy).
    fn pulse(bad: bool) -> String {
        let copy = if bad { "store %5, %1" } else { "store %5, %19" };
        format!(
            "global @a: dm 8
func @f(ptr.dm noalias 8, i32) -> f32 export {{
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 1
  %4: f32 = const 0
  %5: ptr.dm = ptradd %0, %3
  %6: i32 = const 2
  %30: ptr.dm = ptradd %0, %6
  %31: i32 = const 3
  %32: ptr.dm = ptradd %0, %31
  %40: f32 = const 1065353216
  br bb1(%2, %4)
bb1(%7: i32, %8: f32):
  %9: i1 = cmp.lt %7, %1
  cbr %9, bb2(), bb3()
bb2():
  store %0, %3
  %10: i32 = load %5
  %11: f32 = conv %10
  %12: f32 = load %32
  %13: f32 = mul %12, %11
  %14: f32 = sub %40, %13
  %15: f32 = load %30
  %16: f32 = mul %13, %15
  %17: f32 = mul %14, %11
  %22: f32 = mul %15, %11
  %18: f32 = add %16, %17
  %23: f32 = add %18, %22
  store %30, %23
  %19: i32 = load %0
  {copy}
  %20: f32 = add %8, %23
  %21: i32 = add %7, %3
  br bb1(%21, %20)
bb3():
  ret %8
}}
"
        )
    }

    /// [`pulse`] with the pulse copied before it is set (`t = a[0]; ...; a[0] = 1; ...;
    /// a[1] = t`): from `a[0] = 0` the words hold their constants only after two iterations.
    fn late_pulse() -> String {
        pulse(false)
            .replace(
                "  store %0, %3\n  %10: i32",
                "  %19: i32 = load %0\n  store %0, %3\n  %10: i32",
            )
            .replace("  %19: i32 = load %0\n  store %5, %19", "  store %5, %19")
    }

    /// Versions `@f` of `src`, compares it with the original for every pulse state and trip
    /// count, and returns the number of copies made.
    fn check(src: &str) -> usize {
        check_with(src, false)
    }

    /// [`check`] with re-entry ([`super::reenter`]) on or off.
    fn check_with(src: &str, reenter: bool) -> usize {
        let m0 = crate::parse_module(src).unwrap();
        let mut m1 = m0.clone();
        let n = super::version_with(&mut m1.funcs[0], &Default::default(), reenter).len();
        crate::verify_module(&m1).unwrap_or_else(|e| panic!("{e}\n{m1}"));
        for (p0, p1) in [(0, 0), (1, 1), (1, 0), (0, 1), (1, 5)] {
            for trips in [0, 1, 2, 4] {
                let run = |m: &crate::Module| {
                    let mut it = crate::Interp::new(m);
                    let a = it.addr_of("a").unwrap();
                    let ws = [p0, p1, 0.5f32.to_bits(), 0.25f32.to_bits()];
                    for (k, w) in ws.iter().enumerate() {
                        it.mem(Space::Dm).write(a + k as u32, *w);
                    }
                    let r = it.call("f", &[Val::W(a), Val::i32(trips)]).unwrap();
                    (r, it.read_global("a", 8))
                };
                assert_eq!(run(&m0), run(&m1), "{p0} {p1} {trips}\n{m1}");
            }
        }
        n
    }

    // TRLC-LINKS: REQ-TC-694
    #[test]
    fn pulse_in_memory_gets_a_steady_copy() {
        assert_eq!(check(&pulse(false)), 1);
    }

    // TRLC-LINKS: REQ-TC-694
    #[test]
    fn no_copy_when_a_store_writes_another_value() {
        assert_eq!(check(&pulse(true)), 0);
    }

    // TRLC-LINKS: REQ-TC-694
    #[test]
    fn no_copy_at_os() {
        let mut m = crate::parse_module(&pulse(false)).unwrap();
        m.funcs[0].attrs.opt_size = true;
        assert!(super::version_steady_words(&mut m.funcs[0], &Default::default()).is_empty());
    }

    /// Back edges of the original loop that test the words and enter the copy.
    fn reentries(src: &str) -> usize {
        let mut m = crate::parse_module(src).unwrap();
        let f = &mut m.funcs[0];
        super::version_with(f, &Default::default(), true);
        let tests_words = |b: &crate::ir::BlockData| {
            b.insts.iter().any(|i| i.op == crate::Opcode::Load)
                && matches!(b.term, crate::Term::CondBr(..))
                && b.insts.len() <= 8
        };
        let preds = f.preds();
        (0..f.blocks.len())
            .filter(|b| tests_words(&f.blocks[*b]) && preds[*b].len() == 1)
            .filter(|b| preds[*b][0].0 as usize != 0)
            .count()
    }

    // TRLC-LINKS: REQ-TC-1283
    #[test]
    fn reentry_agrees_with_the_original() {
        assert_eq!(check_with(&pulse(false), true), 1);
        assert_ne!(late_pulse(), pulse(false));
        assert_eq!(check_with(&late_pulse(), true), 1);
        assert_eq!(check(&late_pulse()), 1);
    }

    // TRLC-LINKS: REQ-TC-1283
    #[test]
    fn reentry_tests_the_back_edge() {
        assert_eq!(reentries(&pulse(false)), 1);
    }
}

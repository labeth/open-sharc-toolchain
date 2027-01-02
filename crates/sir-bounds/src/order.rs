// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! What the tests on the way to a block say of two values that both change (found in the code, per
//! function): `i + a <= k` for an `i` below the rest `k - a` of a ring, and `x >= y` for a counter
//! that goes on where another loop ended at `y`.
//!
//! A range cannot hold either. The values are those of the program point that asks: a value that is
//! computed again makes everything that is computed from it, and every test of it, be passed again
//! before a use (each definition dominates its uses), so what a test said stays true. Unsigned
//! 32-bit values only.

use sir::{BlockData, Cond, Function, Imm, Inst, Opcode, Term, Type, Value};

/// Steps from one value to another that are followed.
const DEPTH: u32 = 4;
/// Blocks that are followed back from a use, each with one way into it.
const BLOCKS: usize = 16;

/// A way into a block: where from, the condition that is tested there, the values it hands over.
#[derive(Debug)]
struct Edge {
    from: usize,
    test: Option<(Value, bool)>,
    args: Vec<Value>,
}

/// `x < y` (`strict`), or `x <= y`.
#[derive(Clone, Copy, Debug)]
struct Less {
    x: Value,
    y: Value,
    strict: bool,
}

/// The ways into each block, and where each value is defined.
#[derive(Debug)]
pub struct Order {
    into: Vec<Vec<Edge>>,
    /// Block and instruction, or block and number of a parameter.
    def: Vec<Option<(usize, Place)>>,
}

#[derive(Clone, Copy, Debug)]
enum Place {
    Inst(usize),
    Param(usize),
}

// TRLC-LINKS: REQ-TC-120
/// The edges that end a block, with the blocks they go to.
fn edges_of(from: usize, t: &Term) -> Vec<(usize, Edge)> {
    let tests = match t {
        Term::CondBr(c, ..) => vec![Some((*c, true)), Some((*c, false))],
        t => vec![None; t.targets().len()],
    };
    let targets = t.targets().into_iter().zip(tests);
    targets
        .map(|(t, test)| {
            let args = t.args.clone();
            (t.block.0 as usize, Edge { from, test, args })
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-120
/// The values that block `b` defines, with their places.
fn places_of(b: &BlockData) -> impl Iterator<Item = (Value, Place)> + '_ {
    let params = b.params.iter().enumerate();
    let insts = b.insts.iter().enumerate();
    params
        .map(|(k, p)| (*p, Place::Param(k)))
        .chain(insts.filter_map(|(k, i)| Some((i.result?, Place::Inst(k)))))
}

// TRLC-LINKS: REQ-TC-120
pub fn compute(f: &Function) -> Order {
    let mut o = Order {
        into: f.blocks.iter().map(|_| Vec::new()).collect(),
        def: vec![None; f.values.len()],
    };
    for (b, block) in f.blocks.iter().enumerate() {
        for (to, e) in edges_of(b, &block.term) {
            o.into[to].push(e);
        }
        for (v, place) in places_of(block) {
            o.def[v.0 as usize] = Some((b, place));
        }
    }
    o
}

/// The relations of one function at one point; `most` is the largest value of a value.
pub struct Query<'a> {
    pub f: &'a Function,
    pub order: &'a Order,
    pub most: &'a dyn Fn(Value) -> Option<i128>,
}

impl std::fmt::Debug for Query<'_> {
    // TRLC-LINKS: REQ-TC-120
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Query").finish_non_exhaustive()
    }
}

impl Query<'_> {
    // TRLC-LINKS: REQ-TC-120
    fn inst(&self, v: Value) -> Option<&Inst> {
        match self.order.def[v.0 as usize]? {
            (b, Place::Inst(k)) => Some(&self.f.blocks[b].insts[k]),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn konst(&self, v: Value) -> Option<i128> {
        match self.inst(v)? {
            i if i.op != Opcode::Const => None,
            Inst {
                imm: Imm::Int(k), ..
            } => Some(*k as u32 as i128),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// What a test says of its two values.
    fn said(&self, (c, truth): (Value, bool)) -> Option<Less> {
        let i = self.inst(c).filter(|i| i.op == Opcode::Cmp)?;
        let Imm::Cond(cond) = i.imm else { return None };
        if self.f.ty(i.args[0]) != Type::U32 {
            return None;
        }
        let (x, y) = (i.args[0], i.args[1]);
        let (x, y, strict) = match if truth { cond } else { cond.invert() } {
            Cond::Lt => (x, y, true),
            Cond::Le => (x, y, false),
            Cond::Gt => (y, x, true),
            Cond::Ge => (y, x, false),
            _ => return None,
        };
        Some(Less { x, y, strict })
    }

    // TRLC-LINKS: REQ-TC-120
    /// The tests that every way to block `b` passes last.
    fn tests(&self, b: usize) -> Vec<Less> {
        let mut out = Vec::new();
        let mut at = b;
        for _ in 0..BLOCKS {
            let [e] = self.order.into[at].as_slice() else {
                break;
            };
            out.extend(e.test.and_then(|t| self.said(t)));
            at = e.from;
        }
        out
    }

    // TRLC-LINKS: REQ-TC-120
    /// The tests passed on the way over `e`.
    fn tests_over(&self, e: &Edge) -> Vec<Less> {
        let mut out = self.tests(e.from);
        out.extend(e.test.and_then(|t| self.said(t)));
        out
    }

    // TRLC-LINKS: REQ-TC-120
    /// The ways into the block that `v` is a parameter of, with what each hands over for it.
    fn arrivals(&self, v: Value) -> Option<impl Iterator<Item = (&Edge, Value)>> {
        let Some((b, Place::Param(k))) = self.order.def[v.0 as usize] else {
            return None;
        };
        let into = &self.order.into[b];
        // (the parameters of a function have no such way)
        let known = !into.is_empty() && b != 0;
        known.then(|| into.iter().map(move |e| (e, e.args[k])))
    }

    // TRLC-LINKS: REQ-TC-120
    /// The `k` with `i + a <= k` in block `b`: `i` was tested against the rest `k - a`.
    pub fn sum_most(&self, b: usize, (i, a): (Value, Value)) -> Option<i128> {
        self.below_rest(&self.tests(b), (i, a), DEPTH)
    }

    // TRLC-LINKS: REQ-TC-120
    fn below_rest(&self, tests: &[Less], (i, a): (Value, Value), depth: u32) -> Option<i128> {
        let of = tests.iter().filter(|t| t.x == i);
        of.filter_map(|t| Some(self.rest((t.y, a), depth)? - t.strict as i128))
            .min()
    }

    // TRLC-LINKS: REQ-TC-120
    /// The `k` with `v <= k - a`.
    fn rest(&self, (v, a): (Value, Value), depth: u32) -> Option<i128> {
        let depth = depth.checked_sub(1)?;
        if self.f.ty(v) != Type::U32 {
            return None;
        }
        if let Some(i) = self.inst(v) {
            return self.rest_of_inst(i, a, depth);
        }
        // one limit for all ways into the block
        let mut most = None;
        for (e, x) in self.arrivals(v)? {
            let own = self.rest((x, a), depth);
            let k = own.or_else(|| self.below_rest(&self.tests_over(e), (x, a), depth))?;
            most = most.max(Some(k));
        }
        most
    }

    // TRLC-LINKS: REQ-TC-120
    fn rest_of_inst(&self, i: &Inst, a: Value, depth: u32) -> Option<i128> {
        match i.op {
            Opcode::Sub if i.args[1] == a => {
                let k = self.konst(i.args[0])?;
                ((self.most)(a)? <= k).then_some(k)
            }
            Opcode::Min => i
                .args
                .iter()
                .filter_map(|x| self.rest((*x, a), depth))
                .min(),
            Opcode::Select => {
                let arm = |x: Value, truth: bool| {
                    let test: Vec<Less> = self.said((i.args[0], truth)).into_iter().collect();
                    let own = self.rest((x, a), depth);
                    own.or_else(|| self.below_rest(&test, (x, a), depth))
                };
                Some(arm(i.args[1], true)?.max(arm(i.args[2], false)?))
            }
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Whether `x >= y` in block `b`.
    pub fn at_least(&self, b: usize, (x, y): (Value, Value)) -> bool {
        self.reaches(&self.tests(b), (x, y), DEPTH)
    }

    // TRLC-LINKS: REQ-TC-120
    fn reaches(&self, tests: &[Less], (x, y): (Value, Value), depth: u32) -> bool {
        if x == y || tests.iter().any(|t| (t.x, t.y) == (y, x)) {
            return true;
        }
        let Some(depth) = depth.checked_sub(1) else {
            return false;
        };
        let Some(mut ways) = self.arrivals(x) else {
            return false;
        };
        ways.all(|(e, from)| {
            let tests = self.tests_over(e);
            self.counts_up(&tests, from, x) || self.reaches(&tests, (from, y), depth)
        })
    }

    // TRLC-LINKS: REQ-TC-120
    /// Whether `next` is `x + 1` of an `x` below another number, so that it cannot be 0.
    fn counts_up(&self, tests: &[Less], next: Value, x: Value) -> bool {
        let Some(i) = self.inst(next).filter(|i| i.op == Opcode::Add) else {
            return false;
        };
        let one = i.args[0] == x && self.konst(i.args[1]) == Some(1);
        one && tests.iter().any(|t| t.x == x && t.strict)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A ring of 64 words read from `a` on: `i < min(64 - a, n)`, then on to `n`.
    const RING: &str = "func @f(u32, u32) {\n\
        bb0(%0: u32, %1: u32):\n  %2: u32 = const 64\n  %3: u32 = const 0\n  %4: u32 = const 1\n  %5: u32 = sub %2, %0\n  %6: i1 = cmp.gt %5, %1\n  cbr %6, bb1(), bb2(%5)\n\
        bb1():\n  br bb2(%1)\n\
        bb2(%7: u32):\n  br bb3(%3)\n\
        bb3(%8: u32):\n  %9: i1 = cmp.lt %8, %7\n  cbr %9, bb4(), bb5(%8)\n\
        bb4():\n  %10: u32 = add %8, %4\n  br bb3(%10)\n\
        bb5(%11: u32):\n  %12: i1 = cmp.lt %11, %1\n  cbr %12, bb6(), bb7()\n\
        bb6():\n  %13: u32 = sub %11, %7\n  %14: u32 = add %11, %4\n  br bb5(%14)\n\
        bb7():\n  ret\n}\n";

    // TRLC-LINKS: REQ-TC-120
    #[test]
    fn the_two_halves_of_a_ring() {
        let m = sir::parse_module(RING).unwrap();
        let f = &m.funcs[0];
        let order = compute(f);
        let at = |most: i128| {
            let most = move |_: Value| Some(most);
            let q = Query {
                f,
                order: &order,
                most: &most,
            };
            let least = q.at_least(6, (Value(11), Value(7)));
            (q.sum_most(4, (Value(8), Value(0))), least)
        };
        assert_eq!(at(63), (Some(63), true));
        // a place behind the ring: the rest wraps
        assert_eq!(at(65), (None, true));
    }

    // TRLC-LINKS: REQ-TC-120
    #[test]
    fn no_relation_without_the_test() {
        let m = sir::parse_module(RING).unwrap();
        let f = &m.funcs[0];
        let order = compute(f);
        let q = Query {
            f,
            order: &order,
            most: &|_| Some(63),
        };
        // behind the loop, and for a number that only the second loop is limited by
        assert_eq!(q.sum_most(5, (Value(8), Value(0))), None);
        assert_eq!(q.sum_most(6, (Value(11), Value(0))), None);
        assert!(!q.at_least(4, (Value(8), Value(7))));
    }
}

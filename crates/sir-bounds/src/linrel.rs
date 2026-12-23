// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! Linear relations between SSA values, found syntactically per function: integers of the
//! form `k * root + c` (through `add`/`sub`/`mul`/`shl` by constants and 32-bit `conv`/
//! `bitcast`), and pointers of the form `B + O + k * I` where `I` is an integer block
//! parameter of the same loop (pointer induction variables made by address strength
//! reduction, `p = a + i` stepped as `p += 1; i += 1`); and a counter that no test limits as
//! `c + k * I` of one that a test does (a loop down to 0 that got a count of its passes; `k` beside
//! the `k + 1` that is tested).
//!
//! Every relation holds modulo 2^32 (32-bit integer and address arithmetic wraps alike), so
//! it is valid whatever the values: at an access, the pointer's offset is `O + k * I` for the
//! value range of `I` there (refined by the loop test), and when that range lies inside the
//! object, the address is exactly that word.

use sir::{Function, Imm, Inst, Opcode, Type, Value};

/// `k * root + c`; `root == None` is the constant `c`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ILin {
    pub root: Option<Value>,
    pub k: i128,
    pub c: i128,
}

/// `base + off + kv * inv + k * var`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PLin {
    pub base: Value,
    pub off: i128,
    pub var: Option<(Value, i128)>,
    /// A loop-invariant term (a value defined before the loop) of a solved block parameter.
    pub inv: Option<(Value, i128)>,
}

#[derive(Debug)]
pub struct Rel {
    pub ilin: Vec<ILin>,
    pub plin: Vec<PLin>,
}

// TRLC-LINKS: REQ-TC-120
fn is32(t: Type) -> bool {
    matches!(t, Type::I32 | Type::U32)
}

// TRLC-LINKS: REQ-TC-120
/// The block each value is defined in (a parameter or an instruction result).
fn def_blocks(f: &Function) -> Vec<usize> {
    let mut d = vec![0usize; f.values.len()];
    for (bi, b) in f.blocks.iter().enumerate() {
        let results = b.insts.iter().filter_map(|i| i.result);
        for v in b.params.iter().copied().chain(results) {
            d[v.0 as usize] = bi;
        }
    }
    d
}

// TRLC-LINKS: REQ-TC-120
/// The argument lists of the edges into block `bi`.
fn incoming(f: &Function, bi: usize) -> Vec<&[Value]> {
    f.blocks
        .iter()
        .flat_map(|b| b.term.targets())
        .filter(|t| t.block.0 as usize == bi)
        .map(|t| t.args.as_slice())
        .collect()
}

// TRLC-LINKS: REQ-TC-120
/// The relation of an integer constant.
fn const_lin(i: &Inst, rt: Type) -> Option<ILin> {
    let Imm::Int(k) = i.imm else { return None };
    let c = if rt == Type::U32 {
        k as u32 as i128
    } else {
        k as i32 as i128
    };
    Some(ILin {
        root: None,
        k: 0,
        c,
    })
}

/// The relations of one function, computed in reverse post-order.
struct Solver<'f> {
    f: &'f Function,
    order: Vec<usize>,
    def_block: Vec<usize>,
    ilin: Vec<ILin>,
    plin: Vec<PLin>,
}

/// A candidate relation `P = B + O + k * I`: block `bi`'s pointer parameter `p` (number
/// `pi`) and integer parameter `iv` (number `ii`).
struct Cand {
    bi: usize,
    pi: usize,
    p: Value,
    ii: usize,
    iv: Value,
}

/// What the incoming edges say about a candidate relation.
#[derive(Default)]
struct Fit {
    base: Option<Value>,
    k: Option<i128>,
    off: Option<i128>,
    /// (base-offset o, constant start c0) of edges whose counter is a constant.
    pending: Vec<(i128, i128)>,
    inv: Option<(Value, i128)>,
    /// The value `r` the counter starts at (plus a constant) where P starts at `B + o`.
    start: Option<Value>,
    /// P-relative steps (d, c') of the back edges.
    back: Vec<(i128, i128)>,
}

impl Fit {
    // TRLC-LINKS: REQ-TC-120
    /// An entry edge with `P = B + o + kr*r, I = r + cI`.
    fn same_counter(&mut self, o: i128, kr: i128) -> Option<()> {
        if self.k.is_some_and(|x| x != kr) || self.off.is_some_and(|x| x != o) {
            return None;
        }
        self.k = Some(kr);
        self.off = Some(o);
        Some(())
    }

    // TRLC-LINKS: REQ-TC-120
    /// The loop-invariant term of an entry edge (`before`: defined before the loop).
    fn set_inv(&mut self, x: (Value, i128), before: bool) -> Option<()> {
        if !before || self.inv.is_some_and(|y| y != x) {
            return None;
        }
        self.inv = Some(x);
        Some(())
    }

    // TRLC-LINKS: REQ-TC-120
    /// An entry edge with `P = B + o, I = r + cI` (`before`: r is defined before the loop).
    fn counts_from(&mut self, (o, r, c): (i128, Value, i128), before: bool) -> Option<()> {
        let same = match self.start {
            Some(x) => x == r,
            None => self.pending.is_empty(),
        };
        if !before || !same {
            return None;
        }
        self.start = Some(r);
        self.pending.push((o, c));
        Some(())
    }

    // TRLC-LINKS: REQ-TC-120
    /// The loop-invariant term, for the factor `k`: `P = B + O + k * (I - r)`.
    fn invariant(&self, k: i128, entries: usize) -> Option<Option<(Value, i128)>> {
        match (self.start, self.inv) {
            (None, inv) => Some(inv),
            (Some(r), None) if self.pending.len() == entries => Some(Some((r, -k))),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The factor k of the back edges: P steps by d while I steps by c'.
    fn apply_back(&mut self) -> Option<()> {
        for (d, c) in std::mem::take(&mut self.back) {
            if c == 0 {
                (d == 0).then_some(())?;
                continue;
            }
            if d % c != 0 {
                return None;
            }
            let kk = d / c;
            if self.k.is_some_and(|x| x != kk) {
                return None;
            }
            self.k = Some(kk);
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-120
    /// The offset O of the entry edges whose counter starts at a constant.
    fn apply_pending(&mut self, kk: i128) -> Option<()> {
        for (o, c0) in std::mem::take(&mut self.pending) {
            let oo = o - kk * c0;
            if self.off.is_some_and(|x| x != oo) {
                return None;
            }
            self.off = Some(oo);
        }
        Some(())
    }
}

impl<'f> Solver<'f> {
    // TRLC-LINKS: REQ-TC-120
    fn new(f: &'f Function, rpo: &[sir::Block]) -> Solver<'f> {
        let n = f.values.len();
        let mut order = vec![usize::MAX; f.blocks.len()];
        for (i, b) in rpo.iter().enumerate() {
            order[b.0 as usize] = i;
        }
        Solver {
            f,
            order,
            def_block: def_blocks(f),
            ilin: (0..n)
                .map(|v| ILin {
                    root: Some(Value(v as u32)),
                    k: 1,
                    c: 0,
                })
                .collect(),
            plin: (0..n)
                .map(|v| PLin {
                    base: Value(v as u32),
                    off: 0,
                    var: None,
                    inv: None,
                })
                .collect(),
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn block(&mut self, bi: usize) {
        self.solve_params(bi);
        for i in &self.f.blocks[bi].insts {
            self.inst(i);
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn konst(&self, v: Value) -> Option<i128> {
        let l = self.ilin[v.0 as usize];
        l.root.is_none().then_some(l.c)
    }

    // TRLC-LINKS: REQ-TC-120
    fn inst(&mut self, i: &Inst) {
        let Some(r) = i.result else { return };
        let ri = r.0 as usize;
        if i.op == Opcode::PtrAdd {
            self.plin[ri] = self.ptr_add(i, ri);
            return;
        }
        if let Some(l) = self.int_lin(i) {
            self.ilin[ri] = l;
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// The relation of a 32-bit integer result.
    fn int_lin(&self, i: &Inst) -> Option<ILin> {
        let rt = i.ty.unwrap_or(Type::I32);
        if !is32(rt) {
            return None;
        }
        match i.op {
            Opcode::Const => const_lin(i, rt),
            Opcode::Add | Opcode::Sub => self.add_lin(i),
            Opcode::Mul => self.mul_lin(i),
            Opcode::Shl => self.shl_lin(i),
            Opcode::Conv | Opcode::Bitcast if is32(self.f.ty(i.args[0])) => {
                Some(self.ilin[i.args[0].0 as usize])
            }
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn add_lin(&self, i: &Inst) -> Option<ILin> {
        let (x, y) = (i.args[0], i.args[1]);
        let sgn = if i.op == Opcode::Sub { -1 } else { 1 };
        if let Some(c) = self.konst(y) {
            let l = self.ilin[x.0 as usize];
            return Some(ILin {
                c: l.c + sgn * c,
                ..l
            });
        }
        // c + y, or c - y = -1 * y + c
        let c = self.konst(x)?;
        let l = self.ilin[y.0 as usize];
        Some(ILin {
            root: l.root,
            k: sgn * l.k,
            c: c + sgn * l.c,
        })
    }

    // TRLC-LINKS: REQ-TC-120
    fn mul_lin(&self, i: &Inst) -> Option<ILin> {
        let (x, y) = (i.args[0], i.args[1]);
        let (v, c) = match (self.konst(x), self.konst(y)) {
            (_, Some(c)) => (x, c),
            (Some(c), _) => (y, c),
            _ => return None,
        };
        let l = self.ilin[v.0 as usize];
        Some(ILin {
            root: l.root,
            k: l.k * c,
            c: l.c * c,
        })
    }

    // TRLC-LINKS: REQ-TC-120
    fn shl_lin(&self, i: &Inst) -> Option<ILin> {
        let s = self.konst(i.args[1]).filter(|s| (0..31).contains(s))?;
        let l = self.ilin[i.args[0].0 as usize];
        Some(ILin {
            root: l.root,
            k: l.k << s,
            c: l.c << s,
        })
    }

    // TRLC-LINKS: REQ-TC-120
    fn ptr_add(&self, i: &Inst, ri: usize) -> PLin {
        let p = self.plin[i.args[0].0 as usize];
        let l = self.ilin[i.args[1].0 as usize];
        match (p.var, l.root) {
            (_, None) => PLin {
                off: p.off + l.c,
                ..p
            },
            (None, Some(r)) if p.inv.is_none() => PLin {
                base: p.base,
                off: p.off + l.c,
                var: Some((r, l.k)),
                inv: None,
            },
            (Some((v, k)), Some(r)) if v == r => PLin {
                base: p.base,
                off: p.off + l.c,
                var: Some((v, k + l.k)),
                inv: p.inv,
            },
            _ => PLin {
                base: Value(ri as u32),
                off: 0,
                var: None,
                inv: None,
            },
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Whether `v` is defined before block `bi` (in the entry block, or earlier in RPO).
    fn before(&self, v: Value, bi: usize) -> bool {
        let d = self.def_block[v.0 as usize];
        self.order[d] < self.order[bi] || d == 0
    }

    // TRLC-LINKS: REQ-TC-120
    /// For each pointer parameter P of block `bi`, tries `P = B + O + k * I` with I an
    /// integer parameter of the same block, checked on every incoming edge.
    fn solve_params(&mut self, bi: usize) {
        let edges = incoming(self.f, bi);
        if edges.is_empty() {
            return;
        }
        for (pi, p) in self.f.blocks[bi].params.iter().enumerate() {
            if is32(self.f.ty(*p)) {
                let l = self.solve_counter(bi, (pi, *p), &edges);
                self.ilin[p.0 as usize] = l.unwrap_or(self.ilin[p.0 as usize]);
            } else if matches!(self.f.ty(*p), Type::Ptr(_)) {
                let l = self.solve_param(bi, (pi, *p), &edges);
                self.plin[p.0 as usize] = l.unwrap_or(self.plin[p.0 as usize]);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    /// Whether some comparison is of `v` or of a sum with it.
    fn tested(&self, v: Value) -> bool {
        let insts = self.f.blocks.iter().flat_map(|b| &b.insts);
        insts
            .filter(|i| i.op == Opcode::Cmp)
            .flat_map(|i| &i.args)
            .any(|a| self.ilin[a.0 as usize].root == Some(v))
    }

    // TRLC-LINKS: REQ-TC-120
    /// The relation of the untested integer parameter `p` with a tested one, when both start at
    /// constants or at the same value and move by constants.
    fn solve_counter(
        &self,
        bi: usize,
        (pi, p): (usize, Value),
        edges: &[&[Value]],
    ) -> Option<ILin> {
        if self.ilin[p.0 as usize].root != Some(p) || self.tested(p) {
            return None;
        }
        let other = |iv: &Value| *iv != p && is32(self.f.ty(*iv)) && self.tested(*iv);
        let params = &self.f.blocks[bi].params;
        let mut counters = params.iter().enumerate().filter(|(_, iv)| other(iv));
        counters.find_map(|(ii, iv)| {
            let mut fit = Fit::default();
            for args in edges {
                let lin = |i: usize| self.ilin[args[i].0 as usize];
                counter_edge((p, *iv), (lin(pi), lin(ii)), &mut fit)?;
            }
            fit.apply_back()?;
            let k = fit.k?;
            fit.apply_pending(k)?;
            Some(ILin {
                root: Some(*iv),
                k,
                c: fit.off?,
            })
        })
    }

    // TRLC-LINKS: REQ-TC-120
    /// The relation of pointer parameter `p` with the first integer parameter that fits: one that
    /// needs no other value, if there is one.
    fn solve_param(&self, bi: usize, (pi, p): (usize, Value), edges: &[&[Value]]) -> Option<PLin> {
        let params = self.f.blocks[bi].params.iter().enumerate();
        params
            .filter(|(_, iv)| is32(self.f.ty(**iv)))
            .filter_map(|(ii, iv)| {
                let c = Cand {
                    bi,
                    pi,
                    p,
                    ii,
                    iv: *iv,
                };
                self.try_counter(&c, edges)
            })
            .min_by_key(|l| l.inv.is_some())
            .map(|l| self.by_tested(l))
    }

    // TRLC-LINKS: REQ-TC-120
    /// `l` by the counter that its own one is computed from (`solve_counter`), if there is one: a
    /// test limits that one alone.
    fn by_tested(&self, l: PLin) -> PLin {
        let Some((iv, k)) = l.var else { return l };
        let of = self.ilin[iv.0 as usize];
        let Some(root) = of.root else { return l };
        PLin {
            off: l.off + k * of.c,
            var: Some((root, k * of.k)),
            ..l
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn try_counter(&self, c: &Cand, edges: &[&[Value]]) -> Option<PLin> {
        let mut fit = Fit::default();
        for args in edges {
            self.edge(c, args, &mut fit)?;
        }
        let entries = edges.len() - fit.back.len();
        fit.apply_back()?;
        let kk = fit.k?;
        // (every entry starts the counter at the same value: one relation for all)
        let inv = fit.invariant(kk, entries)?;
        fit.apply_pending(kk)?;
        Some(PLin {
            base: fit.base?,
            off: fit.off?,
            var: Some((c.iv, kk)),
            inv,
        })
    }

    // TRLC-LINKS: REQ-TC-120
    /// What one incoming edge says (`None`: the candidate does not fit).
    fn edge(&self, c: &Cand, args: &[Value], fit: &mut Fit) -> Option<()> {
        let ap = self.plin[args[c.pi].0 as usize];
        let ai = self.ilin[args[c.ii].0 as usize];
        if ap.base == c.p && ap.var.is_none() {
            return back_edge(c, (ap, ai), fit);
        }
        // entry edge: base must be defined before this block
        if !self.before(ap.base, c.bi) || fit.base.is_some_and(|b| b != ap.base) {
            return None;
        }
        fit.base = Some(ap.base);
        self.entry_edge(c, (ap, ai), fit)
    }

    // TRLC-LINKS: REQ-TC-120
    fn entry_edge(&self, c: &Cand, (ap, ai): (PLin, ILin), fit: &mut Fit) -> Option<()> {
        if let (Some((r, kr)), Some(ri)) = (ap.var, ai.root) {
            // P = B + o + kr*r, I = r + cI
            let same = r == ri && ai.k == 1;
            return same.then(|| fit.same_counter(ap.off - kr * ai.c, kr))?;
        }
        self.first_edge(c, (ap, ai), fit)
            .filter(|()| ap.inv.is_none())
    }

    // TRLC-LINKS: REQ-TC-120
    /// An entry edge on which the pointer and the counter do not move with the same value.
    fn first_edge(&self, c: &Cand, (ap, ai): (PLin, ILin), fit: &mut Fit) -> Option<()> {
        match (ap.var, ai.root) {
            (None, None) if fit.start.is_none() => {
                fit.pending.push((ap.off, ai.c));
                Some(())
            }
            (None, Some(r)) if ai.k == 1 => {
                fit.counts_from((ap.off, r, ai.c), self.before(r, c.bi) && r != c.iv)
            }
            (Some((r, kr)), None) => {
                // P = B + o + kr*r with r defined before the loop, I = c0
                fit.set_inv((r, kr), self.before(r, c.bi))?;
                fit.pending.push((ap.off, ai.c));
                Some(())
            }
            _ => None,
        }
    }
}

// TRLC-LINKS: REQ-TC-120
/// What an incoming edge says of the counters `p` and `iv`, which are `ap` and `ai` there.
fn counter_edge((p, iv): (Value, Value), (ap, ai): (ILin, ILin), fit: &mut Fit) -> Option<()> {
    match (ap.root, ai.root) {
        (None, None) => fit.pending.push((ap.c, ai.c)),
        (Some(x), Some(y)) if (x, y, ap.k, ai.k) == (p, iv, 1, 1) => fit.back.push((ap.c, ai.c)),
        // both come from one value r: p = k*r + c, iv = r + c'
        (Some(x), Some(y)) if x == y && ai.k == 1 => {
            fit.same_counter(ap.c - ap.k * ai.c, ap.k)?;
        }
        _ => return None,
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-120
/// A back edge: P + d, counter I + c'.
fn back_edge(c: &Cand, (ap, ai): (PLin, ILin), fit: &mut Fit) -> Option<()> {
    if ai.root != Some(c.iv) || ai.k != 1 {
        return None;
    }
    fit.back.push((ap.off, ai.c));
    Some(())
}

// TRLC-LINKS: REQ-TC-120
pub fn compute(f: &Function) -> Rel {
    let rpo = f.rpo();
    let mut s = Solver::new(f, &rpo);
    // two rounds: block parameters use relations of values defined later in RPO (back edges)
    for _round in 0..2 {
        for b in &rpo {
            s.block(b.0 as usize);
        }
    }
    Rel {
        ilin: s.ilin,
        plin: s.plin,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-120
    #[test]
    fn strength_reduced_pointer() {
        let src = "global @a: dm 32\n\
                   func @f() {\n\
                   bb0():\n  %0: u32 = const 0\n  %1: ptr.dm = addr @a\n  %2: i32 = conv %0\n  %3: ptr.dm = ptradd %1, %2\n  br bb1(%0, %3)\n\
                   bb1(%4: u32, %5: ptr.dm):\n  %6: u32 = const 1\n  %7: u32 = add %4, %6\n  %8: i32 = const 1\n  %9: ptr.dm = ptradd %5, %8\n  %10: u32 = const 32\n  %11: i1 = cmp.lt %7, %10\n  cbr %11, bb1(%7, %9), bb2()\n\
                   bb2():\n  ret\n}\n";
        let m = sir::parse_module(src).unwrap();
        let r = compute(&m.funcs[0]);
        assert_eq!(
            r.plin[5],
            PLin {
                base: Value(1),
                off: 0,
                var: Some((Value(4), 1)),
                inv: None
            }
        );
    }
}

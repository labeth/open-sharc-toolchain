// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! The interpreter's check of `lanes` facts ([`crate::ir::Lanes`]): no value computed from one
//! lane's block reaches another lane's block of the same group.
//!
//! While a function with `lanes` runs, every value carries a taint: the set of lanes whose
//! words it was computed from. A load from a lane's block is tainted by that lane; any result
//! by its arguments; a word in memory by what was stored there (so state outside the lanes and
//! spilled values carry it from one call to the next); and every value computed under a branch
//! by the branch condition, until the branch's immediate post-dominator (implicit flows). A
//! store into a lane's block whose value, address or branch condition is tainted by another
//! lane of the same group breaks the fact. Values of lanes of different groups may meet.
//!
//! Up to 128 lanes per run are checked (the first ones entered); the lanes of a group beyond
//! that are not checked.
//!
//! Sources: dynamic taint tracking with implicit flows bounded by the immediate post-dominator
//! (Denning and Denning, "Certification of programs for secure information flow", CACM 1977;
//! the post-dominator bound as in dynamic information-flow trackers), and the immediate
//! (post-)dominators by Cooper, Harvey and Kennedy, "A Simple, Fast Dominance Algorithm" (2001);
//! the `lanes` fact is that of the Faust backend design (research note
//! compiler-ideas/faust-backend/DESIGN.md §2, Faust `par`).

use crate::interp::Val;
use crate::ir::*;
use std::collections::BTreeMap;

/// A set of lanes, one bit per lane.
pub type Taint = u128;

/// A lane block of a running call.
#[derive(Clone, Copy, Debug)]
struct Open {
    space: Space,
    /// Words lo, lo + stride, .. below hi.
    stride: u32,
    lo: u32,
    hi: u32,
    bit: Taint,
    /// The bits of the other lanes of its group.
    others: Taint,
    depth: u32,
}

/// Where a call's lane object lies, and the call's frame depth.
#[derive(Clone, Copy, Debug)]
struct Site {
    space: Space,
    base: u32,
    depth: u32,
}

/// The taints of one call's values and its branch conditions in force.
#[derive(Clone, Debug, Default)]
pub struct Frame {
    taint: Vec<Taint>,
    /// (immediate post-dominator block, condition taint) of the branches in force.
    pc: Vec<(Option<usize>, Taint)>,
    ipdom: Vec<Option<usize>>,
}

impl Frame {
    // TRLC-LINKS: REQ-TC-436
    /// The taint of value `v`.
    fn of(&self, v: &Value) -> Taint {
        self.taint.get(v.0 as usize).copied().unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-436
    /// The taint of the branch conditions in force.
    fn pc(&self) -> Taint {
        self.pc.iter().fold(0, |a, p| a | p.1)
    }

    // TRLC-LINKS: REQ-TC-436
    /// The union of the taints of `vs`.
    fn all(&self, vs: &[Value]) -> Taint {
        vs.iter().fold(0, |a, v| a | self.of(v))
    }

    // TRLC-LINKS: REQ-TC-436
    /// Sets the taint of `v`.
    fn set(&mut self, v: Value, t: Taint) {
        if let Some(x) = self.taint.get_mut(v.0 as usize) {
            *x = t;
        }
    }
}

/// The state of the lane check across calls.
#[derive(Clone, Debug, Default)]
pub struct LaneCheck {
    on: bool,
    /// The bit of each (function, group, lane).
    bits: BTreeMap<(String, usize, usize), u32>,
    open: Vec<Open>,
    /// Taint of words in memory.
    mem: BTreeMap<(Space, u32), Taint>,
    /// Taints of the arguments of the call being made, and of the last return value.
    args: Vec<Taint>,
    ret: Taint,
    /// The branch taint in force at the call being made: the callee runs under it.
    call_pc: Taint,
}

/// A jump's target and the parameters of the block it enters.
pub type Edge<'a> = (&'a Target, &'a [Value]);

/// An instruction about to run: its argument values and types.
#[derive(Debug)]
pub struct Step<'a> {
    pub inst: &'a Inst,
    pub args: &'a [Val],
    pub tys: &'a [Type],
}

impl Open {
    // TRLC-LINKS: REQ-TC-176
    /// Whether one of the words `a..hi` is a word of the lane (every stride-th from `lo`,
    /// below `self.hi`).
    fn holds(&self, a: u32, hi: u32) -> bool {
        let first = a.max(self.lo);
        let k = first.wrapping_sub(self.lo).div_ceil(self.stride);
        let w = self.lo.wrapping_add(k * self.stride);
        w < hi.min(self.hi)
    }
}

impl LaneCheck {
    // TRLC-LINKS: REQ-TC-436
    /// The check for module `m`: on when a function of it has `lanes`.
    pub fn for_module(m: &Module) -> LaneCheck {
        LaneCheck {
            on: m.funcs.iter().any(|f| !f.attrs.lanes.is_empty()),
            ..Default::default()
        }
    }

    // TRLC-LINKS: REQ-TC-383, REQ-TC-436
    /// Entering `f` at frame `depth` with argument words `args`: opens its lane blocks (`addr`
    /// resolves globals) and returns the frame, its parameters tainted as the call's arguments
    /// and its code under the branch taint of the call.
    pub fn enter(
        &mut self,
        f: &Function,
        (args, depth): (&[u32], u32),
        addr: impl Fn(&str) -> Option<(Space, u32)>,
    ) -> Frame {
        if !self.on {
            return Frame::default();
        }
        for (g, l) in f.attrs.lanes.iter().enumerate() {
            let base = match &l.obj {
                ObjRef::Param(k) => param_base(f, args, *k),
                ObjRef::Global(n) => addr(n),
            };
            if let Some((space, base)) = base {
                let at = Site { space, base, depth };
                self.open_group(&f.name, (g, l), at);
            }
        }
        // The callee runs under the caller's branches (implicit flows through a call): a
        // condition with no post-dominator in the callee, in force until it returns.
        let pc = std::mem::take(&mut self.call_pc);
        let mut fr = Frame {
            taint: vec![0; f.values.len()],
            pc: if pc == 0 {
                Vec::new()
            } else {
                vec![(None, pc)]
            },
            ipdom: ipdoms(f),
        };
        let args = std::mem::take(&mut self.args);
        for (p, t) in f.params().iter().zip(args) {
            fr.set(*p, t);
        }
        fr
    }

    // TRLC-LINKS: REQ-TC-436
    /// Opens the lanes of group `g` (fact `l`) of function `name`, its object at `at`.
    fn open_group(&mut self, name: &str, (g, l): (usize, &Lanes), at: Site) {
        let bits: Option<Vec<Taint>> = (0..l.offs.len()).map(|k| self.bit(name, g, k)).collect();
        let Some(bits) = bits else {
            return;
        };
        let group = bits.iter().fold(0, |a, b| a | b);
        for (k, (&off, &bit)) in l.offs.iter().zip(&bits).enumerate() {
            let lo = at.base.wrapping_add(off);
            let stride = l.stride(k);
            self.open.push(Open {
                space: at.space,
                stride,
                lo,
                hi: lo.wrapping_add(stride * (l.width - 1) + 1),
                bit,
                others: group & !bit,
                depth: at.depth,
            });
        }
    }

    // TRLC-LINKS: REQ-TC-436
    /// The bit of lane `k` of group `g` of function `name` (None once 128 lanes are in use).
    fn bit(&mut self, name: &str, g: usize, k: usize) -> Option<Taint> {
        let n = self.bits.len() as u32;
        let b = *self.bits.entry((name.to_string(), g, k)).or_insert(n);
        (b < Taint::BITS).then(|| 1 << b)
    }

    // TRLC-LINKS: REQ-TC-436
    /// Leaving the frame at `depth`: its lane blocks close.
    pub fn exit(&mut self, depth: u32) {
        if self.on {
            self.open.retain(|o| o.depth != depth);
        }
    }

    // TRLC-LINKS: REQ-TC-436
    /// The lanes whose blocks words `a..a + words` of `space` touch.
    fn lanes_at(&self, space: Space, a: u32, words: u32) -> impl Iterator<Item = &Open> {
        let hi = a.wrapping_add(words);
        self.open
            .iter()
            .filter(move |o| o.space == space && o.holds(a, hi))
    }

    // TRLC-LINKS: REQ-TC-436
    /// The taint of words `a..a + words` in memory: the lanes holding them and what was stored.
    fn mem_taint(&self, space: Space, a: u32, words: u32) -> Taint {
        let held = self.lanes_at(space, a, words).fold(0, |t, o| t | o.bit);
        (0..words).fold(held, |t, k| {
            t | self
                .mem
                .get(&(space, a.wrapping_add(k)))
                .copied()
                .unwrap_or(0)
        })
    }

    // TRLC-LINKS: REQ-TC-436
    /// Before instruction `s` of a frame: a store's rule and the stored words' taint; the
    /// arguments of a call. Err names the broken lane.
    pub fn before(&mut self, fr: &Frame, s: &Step) -> Result<(), String> {
        if !self.on {
            return Ok(());
        }
        let i = s.inst;
        match i.op {
            Opcode::Store => self.store(fr, s),
            Opcode::Call | Opcode::Intrin => {
                self.call_args(fr, &i.args);
                Ok(())
            }
            Opcode::CallInd => {
                self.call_args(fr, &i.args[1..]);
                Ok(())
            }
            _ => Ok(()),
        }
    }

    // TRLC-LINKS: REQ-TC-436, REQ-TC-383
    /// The taints of a call's arguments and of the branches the call is made under; the
    /// return taint until the callee sets it (a host function returns what its arguments
    /// carry).
    fn call_args(&mut self, fr: &Frame, args: &[Value]) {
        let pc = fr.pc();
        self.args = args.iter().map(|v| fr.of(v) | pc).collect();
        self.ret = fr.all(args) | pc;
        self.call_pc = pc;
    }

    // TRLC-LINKS: REQ-TC-436
    /// A store: the value, address and branch taint must not hold another lane of the group of
    /// a lane block it writes; the words take that taint.
    fn store(&mut self, fr: &Frame, s: &Step) -> Result<(), String> {
        let Type::Ptr(space) = s.tys[0] else {
            return Ok(());
        };
        let (a, words) = (s.args[0].w(), s.tys[1].words());
        let t = fr.all(&s.inst.args) | fr.pc();
        if let Some(o) = self.lanes_at(space, a, words).find(|o| t & o.others != 0) {
            return Err(format!(
                "lanes: store to {:#x} in the lane {:#x}..{:#x} depends on another lane of its group",
                a, o.lo, o.hi
            ));
        }
        for k in 0..words {
            let key = (space, a.wrapping_add(k));
            if t == 0 {
                self.mem.remove(&key);
            } else {
                self.mem.insert(key, t);
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-436
    /// After instruction `s` of a frame: its result's taint.
    pub fn result(&self, fr: &mut Frame, s: &Step) {
        let Some(d) = s.inst.result.filter(|_| self.on) else {
            return;
        };
        let i = s.inst;
        let t = match (i.op, s.tys.first()) {
            (Opcode::Load, Some(Type::Ptr(space))) => {
                let words = i.ty.map_or(1, |t| t.words());
                fr.of(&i.args[0]) | self.mem_taint(*space, s.args[0].w(), words)
            }
            (Opcode::Call | Opcode::CallInd | Opcode::Intrin, _) => self.ret,
            _ => fr.all(&i.args),
        };
        fr.set(d, t | fr.pc());
    }

    // TRLC-LINKS: REQ-TC-436
    /// A return of `v` from the frame.
    pub fn ret(&mut self, fr: &Frame, v: Option<Value>) {
        if self.on {
            self.ret = v.map_or(0, |v| fr.of(&v)) | fr.pc();
        }
    }

    // TRLC-LINKS: REQ-TC-436
    /// Leaving block `from` through target `t` (to parameters `to`), the terminator's
    /// condition `cond` (None for `br`): the branch comes into force until its post-dominator,
    /// the arguments pass their taint and the branch's, and branches end at their
    /// post-dominator.
    pub fn jump(&self, fr: &mut Frame, (from, cond): (usize, Option<&Value>), (t, to): Edge) {
        if !self.on {
            return;
        }
        if let Some(c) = cond {
            let ct = fr.of(c);
            let ip = fr.ipdom.get(from).copied().flatten();
            match fr.pc.iter_mut().find(|p| p.0 == ip) {
                Some(p) => p.1 |= ct,
                None => fr.pc.push((ip, ct)),
            }
        }
        let pc = fr.pc();
        let ts: Vec<Taint> = t.args.iter().map(|v| fr.of(v) | pc).collect();
        for (p, x) in to.iter().zip(ts) {
            fr.set(*p, x);
        }
        let b = t.block.0 as usize;
        fr.pc.retain(|p| p.0 != Some(b));
    }
}

// TRLC-LINKS: REQ-TC-436
/// The space and address of pointer parameter `k`'s argument.
fn param_base(f: &Function, args: &[u32], k: u32) -> Option<(Space, u32)> {
    match (args.get(k as usize), f.sig.params.get(k as usize)) {
        (Some(&a), Some(Type::Ptr(s))) => Some((*s, a)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-436
/// The immediate post-dominator of each block of `f` (None: the exit, or no path to it).
pub fn ipdoms(f: &Function) -> Vec<Option<usize>> {
    let n = f.blocks.len();
    // the reverse graph, with node n the exit after every block without successors
    let mut rsucc = vec![Vec::new(); n + 1];
    let mut rpred = vec![Vec::new(); n + 1];
    for (i, b) in f.blocks.iter().enumerate() {
        let ts = b.term.targets();
        let succs: Vec<usize> = if ts.is_empty() {
            vec![n]
        } else {
            ts.iter().map(|t| t.block.0 as usize).collect()
        };
        for s in succs {
            rsucc[s].push(i);
            rpred[i].push(s);
        }
    }
    let order = rpo(&rsucc, n);
    let mut idom = dominators(&order, &rpred, n);
    idom.truncate(n);
    idom.iter().map(|d| d.filter(|&x| x != n)).collect()
}

// TRLC-LINKS: REQ-TC-436
/// The nodes reachable from `root` in reverse post-order.
fn rpo(succ: &[Vec<usize>], root: usize) -> Vec<usize> {
    let mut seen = vec![false; succ.len()];
    let mut post = Vec::new();
    let mut stack = vec![(root, 0usize)];
    seen[root] = true;
    while let Some(&(v, i)) = stack.last() {
        let next = succ[v].get(i).copied();
        match next {
            Some(s) => {
                let top = stack.len() - 1;
                stack[top].1 += 1;
                visit(&mut seen, &mut stack, s);
            }
            None => {
                post.push(v);
                stack.pop();
            }
        }
    }
    post.reverse();
    post
}

// TRLC-LINKS: REQ-TC-436
/// Pushes node `s` on the depth-first stack unless it was seen.
fn visit(seen: &mut [bool], stack: &mut Vec<(usize, usize)>, s: usize) {
    if !seen[s] {
        seen[s] = true;
        stack.push((s, 0));
    }
}

/// Immediate dominators under construction, and each node's reverse post-order rank.
struct Dom {
    idom: Vec<Option<usize>>,
    rank: Vec<usize>,
}

impl Dom {
    // TRLC-LINKS: REQ-TC-436
    /// The nearest common dominator of `a` and `b`.
    fn intersect(&self, mut a: usize, mut b: usize) -> usize {
        while a != b {
            while self.rank[a] > self.rank[b] {
                a = self.idom[a].unwrap_or(a);
            }
            while self.rank[b] > self.rank[a] {
                b = self.idom[b].unwrap_or(b);
            }
        }
        a
    }

    // TRLC-LINKS: REQ-TC-436
    /// The new immediate dominator of a node with predecessors `preds`.
    fn meet(&self, preds: &[usize]) -> Option<usize> {
        preds
            .iter()
            .filter(|p| self.idom[**p].is_some())
            .fold(None, |acc, &p| {
                Some(acc.map_or(p, |x| self.intersect(x, p)))
            })
    }
}

// TRLC-LINKS: REQ-TC-436
/// Immediate dominators of the nodes in `order` (reverse post-order from `root`), with
/// predecessors `pred` (Cooper, Harvey and Kennedy). Unreached nodes get None.
fn dominators(order: &[usize], pred: &[Vec<usize>], root: usize) -> Vec<Option<usize>> {
    let mut d = Dom {
        idom: vec![None; pred.len()],
        rank: vec![usize::MAX; pred.len()],
    };
    for (k, &v) in order.iter().enumerate() {
        d.rank[v] = k;
    }
    d.idom[root] = Some(root);
    let mut changed = true;
    while changed {
        changed = false;
        for &v in order.iter().skip(1) {
            let new = d.meet(&pred[v]);
            changed |= new != d.idom[v];
            d.idom[v] = new;
        }
    }
    d.idom
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Pointers that certainly point into internal memory, for the long-word move of a 40-bit
//! float (`PX = DM(a) (LW)`, docs/abi.md "Alignment and the long-word move").
//!
//! The long-word modifier does not apply to external memory (ADSP-214xx Hardware Reference
//! 4-170, "External Memory Access Restrictions", item 1), and the SHARC+ manuals do not say
//! that it reaches memory outside L1 (docs/open-questions.md #lw-outside-l1). So the move is
//! selected only where every object the address can point into is one the linker keeps in
//! internal memory:
//!
//! - a global this module defines, aligned to two words, in no `.ext*` section
//!   ([`internal_global`]); the linker checks its address (`.sharc.lw`, crate::emit);
//! - an automatic object (`stack`): the stack is internal memory;
//! - a pointer parameter that every caller passes into such a global (sir `objects`, from
//!   the whole-program specialisation).
//!
//! A pointer keeps its objects through pointer arithmetic (the C rule: it stays within its
//! object), selects and block parameters. Anything else (another parameter, a loaded pointer,
//! a call's result, an external object, a ring) is not known, and its 40-bit accesses move
//! through the halves of PX, which are legal at any address.

use sir::{Function, Imm, Module, Opcode, Type, Value};
use std::collections::{BTreeMap, BTreeSet};

/// What is known of a pointer value.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Pt {
    /// Not yet reached (optimistic start).
    Top,
    /// Points into internal memory: an automatic object or one of these globals.
    In(BTreeSet<String>),
    Unknown,
}

// TRLC-LINKS: REQ-TC-1524
/// Lattice meet.
fn meet(a: &Pt, b: &Pt) -> Pt {
    match (a, b) {
        (Pt::Top, x) | (x, Pt::Top) => x.clone(),
        (Pt::In(x), Pt::In(y)) => Pt::In(x.union(y).cloned().collect()),
        _ => Pt::Unknown,
    }
}

// TRLC-LINKS: REQ-TC-1524
/// Whether the long-word move may address global `name` of `m`: defined here, aligned to two
/// words, and in a section the default memory descriptions keep in internal memory (the
/// source names external memory with a `.ext*` section, docs/abi.md).
pub(crate) fn internal_global(m: &Module, name: &str) -> bool {
    m.globals.iter().any(|g| {
        g.name == name
            && g.align >= 2
            && !g.section.as_deref().is_some_and(|s| s.starts_with(".ext"))
    })
}

/// The analysis of one function.
struct Scan<'a> {
    m: &'a Module,
    f: &'a Function,
    pt: Vec<Pt>,
}

impl Scan<'_> {
    // TRLC-LINKS: REQ-TC-1524
    /// A global as a pointer's object.
    fn global(&self, name: &str) -> Pt {
        if internal_global(self.m, name) {
            Pt::In(BTreeSet::from([name.to_string()]))
        } else {
            Pt::Unknown
        }
    }

    // TRLC-LINKS: REQ-TC-1524
    /// The entry state: pointers unreached, everything else and the parameters unknown,
    /// except a parameter with an `objects` fact.
    fn start(&mut self) {
        let f = self.f;
        let pointer = |v: usize| matches!(f.values[v], Type::Ptr(_));
        for v in (0..f.values.len()).filter(|v| !pointer(*v)) {
            self.pt[v] = Pt::Unknown;
        }
        let params = f.blocks.first().map_or(&[][..], |b| &b.params[..]);
        for (k, p) in params.iter().enumerate() {
            self.pt[p.0 as usize] = self.param(k, pointer(p.0 as usize));
        }
    }

    // TRLC-LINKS: REQ-TC-1524
    /// Parameter `k` of the function: the global of its `objects` fact when it is a
    /// `pointer`, else unknown.
    fn param(&self, k: usize, pointer: bool) -> Pt {
        let fact = self.f.attrs.objects.iter().find(|(i, _)| *i as usize == k);
        match fact {
            Some((_, g)) if pointer => self.global(g),
            _ => Pt::Unknown,
        }
    }

    // TRLC-LINKS: REQ-TC-1524
    /// What instruction `i` makes of its pointer result.
    fn result(&self, i: &sir::Inst) -> Pt {
        let of = |k: usize| self.pt[i.args[k].0 as usize].clone();
        match (i.op, &i.imm) {
            (Opcode::Addr, Imm::Sym(s, _)) => self.global(s),
            (Opcode::Stack, _) => Pt::In(BTreeSet::new()),
            (Opcode::PtrAdd, _) => of(0),
            (Opcode::Select, _) => meet(&of(1), &of(2)),
            _ => Pt::Unknown,
        }
    }

    // TRLC-LINKS: REQ-TC-1524
    /// Lowers `pt[v]` to its meet with `x`; whether it changed.
    fn lower(&mut self, v: Value, x: &Pt) -> bool {
        let new = meet(&self.pt[v.0 as usize], x);
        let changed = new != self.pt[v.0 as usize];
        self.pt[v.0 as usize] = new;
        changed
    }

    // TRLC-LINKS: REQ-TC-1524
    /// One pass over the instructions and the block arguments; whether anything changed.
    fn pass(&mut self) -> bool {
        let f = self.f;
        let mut changed = false;
        for b in &f.blocks {
            for i in &b.insts {
                changed |= self.inst(i);
            }
            for t in b.term.targets() {
                changed |= self.edge(t);
            }
        }
        changed
    }

    // TRLC-LINKS: REQ-TC-1524
    /// Updates the result of instruction `i`; whether it changed.
    fn inst(&mut self, i: &sir::Inst) -> bool {
        let Some(r) = i.result.filter(|r| self.pt[r.0 as usize] != Pt::Unknown) else {
            return false;
        };
        let x = self.result(i);
        x != Pt::Top && self.lower_to(r, x)
    }

    // TRLC-LINKS: REQ-TC-1524
    /// Lowers the parameters of the block of `t` by its arguments; whether one changed.
    fn edge(&mut self, t: &sir::Target) -> bool {
        let params = &self.f.blocks[t.block.0 as usize].params;
        let mut changed = false;
        for (p, a) in params.iter().zip(&t.args) {
            let x = self.pt[a.0 as usize].clone();
            changed |= self.lower(*p, &x);
        }
        changed
    }

    // TRLC-LINKS: REQ-TC-1524
    /// Sets the result of an instruction (one definition: no meet with its old state,
    /// which only ever was `Top` or an earlier, higher result).
    fn lower_to(&mut self, v: Value, x: Pt) -> bool {
        let changed = self.pt[v.0 as usize] != x;
        self.pt[v.0 as usize] = x;
        changed
    }
}

// TRLC-LINKS: REQ-TC-1524
/// The pointer values of `f` that certainly point into internal memory, each with the
/// globals it may point into (none: automatic objects only).
pub(super) fn internal_pointers(m: &Module, f: &Function) -> BTreeMap<Value, BTreeSet<String>> {
    let mut s = Scan {
        m,
        f,
        pt: vec![Pt::Top; f.values.len()],
    };
    s.start();
    while s.pass() {}
    let known = |(v, p): (usize, &Pt)| match p {
        Pt::In(g) => Some((Value(v as u32), g.clone())),
        _ => None,
    };
    s.pt.iter().enumerate().filter_map(known).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A global in each kind of place, an external object, and pointers made from them.
    const SRC: &str = "\
extern data @_xa: dm
global @_ea: dm 16 export align 2 section @.ext
global @_ia: dm 16 export align 2
global @_ib: dm 16 export align 2
global @_w: dm 16 export
func @_f(ptr.dm, ptr.dm, i32, i32) -> ptr.dm export {
bb0(%0: ptr.dm, %1: ptr.dm, %2: i32, %3: i32):
  %4: ptr.dm = stack.al 4
  %5: i32 = const 0
  %6: i1 = cmp.ne %2, %5
  %7: ptr.dm = addr @_ia
  %8: ptr.dm = addr @_ib
  %9: ptr.dm = select %6, %7, %8
  %10: ptr.dm = addr @_ea
  %11: ptr.dm = select %6, %7, %10
  %12: ptr.dm = addr @_xa
  %13: ptr.dm = ptradd %9, %3
  %14: ptr.dm = addr @_w
  %15: ptr.dm = ptradd %1, %3
  br bb1(%4, %0)
bb1(%16: ptr.dm, %17: ptr.dm):
  %18: ptr.dm = ptradd %16, %3
  %19: ptr.dm = ptradd %17, %3
  cbr %6, bb1(%13, %19), bb2()
bb2():
  ret %18
}
";

    // TRLC-LINKS: REQ-TC-1533
    #[test]
    fn only_objects_kept_in_internal_memory_are_internal() {
        let mut m = sir::text::parse_module(SRC).unwrap();
        // The whole-program fact (it has no text form): every caller passes `_ia` as %1.
        m.funcs[0].attrs.objects.push((1, "_ia".to_string()));
        let got = internal_pointers(&m, &m.funcs[0]);
        let objects = |v: u32| {
            got.get(&Value(v))
                .map(|g| g.iter().map(String::as_str).collect::<Vec<_>>())
        };
        // An automatic object, a global, either of two globals, and pointers into them; a
        // parameter that every caller passes into a global; a block parameter that is the
        // automatic object or one of the two globals.
        let both = Some(vec!["_ia", "_ib"]);
        let one = Some(vec!["_ia"]);
        let want = [
            (4, Some(vec![])),
            (7, one.clone()),
            (9, both.clone()),
            (13, both.clone()),
            (1, one.clone()),
            (15, one),
            (16, both.clone()),
            (18, both),
            // A parameter of which nothing is known, an object in .ext, a pointer that may
            // be it, another unit's object, an object that is not aligned, and what derives
            // from them.
            (0, None),
            (10, None),
            (11, None),
            (12, None),
            (14, None),
            (17, None),
            (19, None),
        ];
        for (v, w) in want {
            assert_eq!(objects(v), w, "%{v}");
        }
    }
}

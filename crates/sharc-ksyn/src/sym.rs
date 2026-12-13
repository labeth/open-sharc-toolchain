// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Symbolic values of the lane-aware check (docs/design/ksyn.md section 6): a value is a
//! concrete word (addresses, counts, constants) or a term, an uninterpreted operation keyed
//! by its name and operands (hash-consed, so equal terms are equal ids). Integer operations
//! on concrete words compute; float operations always build terms. Commutative operations
//! order their operands, so `a * b` and `b * a` are one term.

use std::collections::BTreeMap;

use crate::desc::Opc;

/// A symbolic word.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum V {
    /// A concrete word.
    C(u32),
    /// Term number.
    T(u32),
}

/// The term table.
#[derive(Clone, Debug, Default)]
pub struct Terms {
    ids: BTreeMap<(String, Vec<V>), u32>,
    list: Vec<(String, Vec<V>)>,
}

impl Terms {
    // TRLC-LINKS: REQ-TC-784
    /// The term `name(args)`.
    pub fn term(&mut self, name: &str, args: Vec<V>) -> V {
        let key = (name.to_string(), args);
        if let Some(&t) = self.ids.get(&key) {
            return V::T(t);
        }
        let t = self.list.len() as u32;
        self.ids.insert(key.clone(), t);
        self.list.push(key);
        V::T(t)
    }

    // TRLC-LINKS: REQ-TC-784
    /// An opaque initial value named `label`.
    pub fn leaf(&mut self, label: String) -> V {
        self.term(&label, Vec::new())
    }

    // TRLC-LINKS: REQ-TC-784
    /// Operation `op` on `args` (concrete integer results where defined).
    pub fn apply(&mut self, op: Opc, mut args: Vec<V>) -> V {
        if let Some(c) = concrete(op, &args) {
            return V::C(c);
        }
        if crate::prep::commutes(&crate::ir::Kind::Compute(op)) {
            args.sort();
        }
        self.term(&name(op), args)
    }

    // TRLC-LINKS: REQ-TC-788
    /// The flags of `COMP(x, y)` (float or integer compare).
    pub fn compare(&mut self, float: bool, x: V, y: V) -> V {
        self.term(if float { "comp.f" } else { "comp.i" }, vec![x, y])
    }

    // TRLC-LINKS: REQ-TC-788
    /// A conditional copy: `then` where condition `cc` (an IF mnemonic) holds on `flags`, else
    /// `els`.
    pub fn cond(&mut self, cc: &str, flags: V, (then, els): (V, V)) -> V {
        self.term(&format!("if.{}", cc.to_lowercase()), vec![flags, then, els])
    }

    // TRLC-LINKS: REQ-TC-788
    /// A select `c` where `a CMP b` holds, else `d`, as the engine emits it: the compare of
    /// [`crate::desc::Cmp::order`], then the conditional copy.
    pub fn select(&mut self, (float, cmp): (bool, crate::desc::Cmp), [a, b, c, d]: [V; 4]) -> V {
        let (swap, cc) = cmp.order(float);
        let flags = if swap {
            self.compare(float, b, a)
        } else {
            self.compare(float, a, b)
        };
        self.cond(cc.cc(), flags, (c, d))
    }

    // TRLC-LINKS: REQ-TC-893
    /// Where `a` and `b` first differ: while both are the same operation on as many
    /// operands, the first operand pair that differs (`(a, b)` itself when they differ at
    /// the top or are equal).
    pub fn difference(&self, mut a: V, mut b: V) -> (V, V) {
        while let (V::T(x), V::T(y)) = (a, b) {
            let ((n, p), (m, q)) = (&self.list[x as usize], &self.list[y as usize]);
            if n != m || p.len() != q.len() {
                break;
            }
            let Some((u, v)) = p.iter().zip(q).find(|(u, v)| u != v) else {
                break;
            };
            (a, b) = (*u, *v);
        }
        (a, b)
    }

    // TRLC-LINKS: REQ-TC-893
    /// For a failure report of `got` where `want` was expected: the subterms where they
    /// first differ, `depth` levels deep, when that is below the top (two different terms
    /// shown cut short may read the same); empty otherwise.
    pub fn differing(&self, (got, want): (V, V), depth: u32) -> String {
        match self.difference(got, want) {
            d if d == (got, want) => String::new(),
            (g, w) => format!(
                " (first differing: {} against {})",
                self.show(g, depth),
                self.show(w, depth)
            ),
        }
    }

    // TRLC-LINKS: REQ-TC-784
    /// A readable form of `v` (for failure reports), at most `depth` levels deep.
    pub fn show(&self, v: V, depth: u32) -> String {
        match v {
            V::C(c) => format!("{c:#x}"),
            V::T(t) => {
                let (n, a) = &self.list[t as usize];
                if a.is_empty() || depth == 0 {
                    return n.clone();
                }
                let args: Vec<String> = a.iter().map(|x| self.show(*x, depth - 1)).collect();
                format!("{n}({})", args.join(", "))
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-784
/// The term name of an operation: its name in lower case (`fmul`, `faddsub`).
pub fn name(op: Opc) -> String {
    format!("{op:?}").to_lowercase()
}

// TRLC-LINKS: REQ-TC-784
/// The concrete result of an integer operation on concrete operands.
fn concrete(op: Opc, args: &[V]) -> Option<u32> {
    let (V::C(a), V::C(b)) = (*args.first()?, *args.get(1)?) else {
        return None;
    };
    match op {
        Opc::IAdd => Some(a.wrapping_add(b)),
        Opc::ISub => Some(a.wrapping_sub(b)),
        Opc::IAnd => Some(a & b),
        Opc::IMul => Some(a.wrapping_mul(b)),
        Opc::IMin => Some((a as i32).min(b as i32) as u32),
        Opc::IMax => Some((a as i32).max(b as i32) as u32),
        _ => None,
    }
}

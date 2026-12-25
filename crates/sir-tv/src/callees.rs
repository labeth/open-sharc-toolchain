// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! What stands in for the functions that a replayed function calls ([`crate::replay`]).
//!
//! A function without a body gets a stand-in whose result is a hash of its name and arguments,
//! the same on both sides. It leaves memory alone, or it changes every word of a list
//! ([`Written`]): each is one of the callees that the encoding's uninterpreted calls stand for.

use sir::interp::{Interp, Mem, Trap, Val};
use sir::{Extern, Function, Module, Opcode, Space, Type};
use std::collections::BTreeSet;
use std::hash::{Hash, Hasher};

/// Words that the stand-ins of one replay may change before it counts as endless.
const MOST_WRITES: usize = 1 << 22;

/// The words that a stand-in changes, and the functions whose stand-in changes none.
#[derive(Debug, Default)]
pub struct Written {
    words: Vec<(Space, u32)>,
    quiet: BTreeSet<String>,
}

impl Written {
    // TRLC-LINKS: REQ-TC-550
    /// What a callee of `f` may change of the words `probe`, when `f` runs with `args`: not a
    /// constant, and nothing that `f` or its module states a promise about. `None`: `f` calls no
    /// function that may change memory.
    pub fn new(
        m: &Module,
        f: &Function,
        (args, probe): (&[Val], &[(Space, u32)]),
    ) -> Option<Written> {
        let calls = || f.blocks.iter().flat_map(|b| &b.insts);
        let calls = || calls().filter(|i| matches!(i.op, Opcode::Call | Opcode::CallInd));
        if calls().all(|i| i.flags.nomem) || !f.attrs.regions.is_empty() {
            return None;
        }
        let quiet = calls().filter(|i| i.flags.nomem);
        let quiet = quiet.filter_map(|i| match &i.imm {
            sir::Imm::Sym(name, _) => Some(name.clone()),
            _ => None,
        });
        let it = Interp::new(m);
        let held = m
            .globals
            .iter()
            .filter(|g| g.readonly || g.facts != sir::GlobalFacts::default());
        let mut held: Vec<(Space, u32, u32)> = held
            .filter_map(|g| it.symbols.get(&g.name).map(|(s, a)| (*s, *a, g.words)))
            .collect();
        for (k, words) in &f.attrs.noalias {
            if let (Some(Val::W(a)), Type::Ptr(s)) =
                (args.get(*k as usize), f.sig.params[*k as usize])
            {
                held.push((s, *a, *words));
            }
        }
        let stack = it.layout.stack_top - it.layout.stack_words..it.layout.stack_top;
        let free = |(s, a): &&(Space, u32)| {
            let own = *s == Space::Dm && stack.contains(a);
            !own && !held
                .iter()
                .any(|(t, b, n)| s == t && a.wrapping_sub(*b) < *n)
        };
        Some(Written {
            words: probe.iter().filter(free).copied().collect(),
            quiet: quiet.collect(),
        })
    }
}

// TRLC-LINKS: REQ-TC-550
/// Changes the words, each to a value that depends on the call `key` and on the old one. A float
/// keeps its magnitude, so that it does not hide later differences behind a NaN.
fn change(words: &[(Space, u32)], (dm, pm): (&mut Mem, &mut Mem), key: &str) {
    for (s, a) in words {
        let mem = match s {
            Space::Dm => &mut *dm,
            Space::Pm => &mut *pm,
        };
        let old = mem.read(*a);
        let new = old ^ (hash((key, a, old)) as u32 & 0x007F_FFFF);
        mem.write(*a, if old == 0 { new | 0x3F00_0000 } else { new });
    }
}

// TRLC-LINKS: REQ-TC-550
/// `m` with every function but `name` external.
pub fn outside(m: &Module, name: &str) -> Module {
    let mut out = m.clone();
    let (kept, others) = out.funcs.into_iter().partition(|f| f.name == name);
    out.funcs = kept;
    let others: Vec<Function> = others;
    let others = others.into_iter().map(|f| Extern::Func(f.name, f.sig));
    out.externs.extend(others);
    out
}

// TRLC-LINKS: REQ-TC-550
/// Gives every external function of `m` with a word or double-word result (or none) a stand-in:
/// its result is hashed from its name and arguments ([`stand_in`]), and it changes `written`.
pub fn hook_externs(it: &mut Interp, m: &Module, written: &Written) {
    for e in &m.externs {
        let Extern::Func(name, sig) = e else { continue };
        let Some(ret) = stand_in_type(sig.ret) else {
            continue;
        };
        let words = match written.quiet.contains(name) {
            true => Vec::new(),
            false => written.words.clone(),
        };
        let (key, mut writes) = (name.clone(), 0);
        it.hook(
            name,
            Box::new(move |dm, pm, args| {
                writes += words.len();
                if writes > MOST_WRITES {
                    return Err(Trap::OutOfFuel);
                }
                change(&words, (dm, pm), &format!("{key}{args:?}"));
                Ok(ret.map(|t| stand_in(t, &key, args)))
            }),
        );
    }
}

// TRLC-LINKS: REQ-TC-550
fn hash(of: impl Hash) -> u64 {
    let mut hs = std::collections::hash_map::DefaultHasher::new();
    of.hash(&mut hs);
    hs.finish()
}

// TRLC-LINKS: REQ-TC-550
/// The result types a stand-in can return (`Some(None)`: no result). Pointers are left out (a
/// made-up address is no object the caller may use), and so are accumulators, circular
/// pointers and lane pairs (no libm or runtime function returns one).
fn stand_in_type(ret: Option<Type>) -> Option<Option<Type>> {
    match ret {
        None => Some(None),
        Some(Type::Ptr(_) | Type::Acc | Type::Circ(_) | Type::V2(_)) => None,
        Some(t) => Some(Some(t)),
    }
}

// TRLC-LINKS: REQ-TC-550
/// The stand-in result of type `t` of external function `name` on `args`: a hash of both
/// (the same on both sides), a finite float of magnitude in [0.5, 1) for float types (so it
/// does not hide later differences behind a NaN).
fn stand_in(t: Type, name: &str, args: &[Val]) -> Val {
    let h = hash((name, format!("{args:?}")));
    let f32_bits = (h as u32 & 0x807F_FFFF) | 0x3F00_0000;
    match t {
        Type::I1 => Val::W(h as u32 & 1),
        Type::F32 => Val::W(f32_bits),
        Type::F40 | Type::N40 => Val::D((u64::from(f32_bits) << 8) | (h >> 56)),
        Type::F64 => Val::D((h & 0x800F_FFFF_FFFF_FFFF) | 0x3FE0_0000_0000_0000),
        Type::I64 | Type::U64 => Val::D(h),
        _ => Val::W(h as u32),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-550
    #[test]
    fn stand_ins_are_functions_of_their_arguments_with_finite_floats() {
        let a = [Val::W(7)];
        assert_eq!(
            stand_in(Type::F32, "_sinf", &a),
            stand_in(Type::F32, "_sinf", &a)
        );
        for k in 0..64 {
            let x = f32::from_bits(stand_in(Type::F32, "_sinf", &[Val::W(k)]).w());
            assert!(x.is_finite() && (0.5..1.0).contains(&x.abs()), "{x}");
            let d = f64::from_bits(stand_in(Type::F64, "_sin", &[Val::W(k)]).d());
            assert!(d.is_finite() && (0.5..1.0).contains(&d.abs()), "{d}");
        }
        assert_eq!(stand_in_type(Some(Type::Ptr(Space::Dm))), None);
        assert_eq!(stand_in_type(None), Some(None));
    }
}

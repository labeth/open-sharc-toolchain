// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The arrays the rows walk, one cursor each, and the registers the paired loop must keep.
use super::*;

/// The index register and the stride of each cursor.
pub(super) type Strides = BTreeMap<Reg, (Reg, i32)>;

pub(super) struct Streams {
    pub(super) regs: Strides,
    /// The latch of a pair of rows.
    pub(super) advance: Vec<MI>,
}

impl Streams {
    // TRLC-LINKS: REQ-TC-054
    /// The streams of `rows`; `code` ends with the allocated latch.
    pub(super) fn of(
        (module, base): (&sir::Module, &MFunc),
        rows: &Rows,
        code: &[MI],
    ) -> Option<Streams> {
        let mut regs = BTreeMap::new();
        let mut roots = BTreeSet::new();
        let mut advance = vec![];
        let mut strides = BTreeSet::new();
        for m in rows.active.iter().rev() {
            let MI::Modify(v, _, step) = *m else { break };
            let (p, n) = allocated_step(code.iter().rev().nth(advance.len())?)?;
            if n != step || !strides.insert(n) {
                return None;
            }
            let root = row_array((module, base), v, n as u32 * u32::from(rows.count))?;
            fresh_base(base, (v, n), (&root, rows.start))?;
            if !roots.insert(root) {
                return None;
            }
            regs.insert(v, (p, n));
            advance.push(MI::Modify(p, p, 2 * n));
        }
        let distinct: BTreeSet<_> = regs.values().map(|s| s.0).collect();
        (distinct.len() == advance.len()).then_some(Streams { regs, advance })
    }

    // TRLC-LINKS: REQ-TC-054
    /// Whether a stream walks through `r`.
    pub(super) fn holds(&self, r: Reg) -> bool {
        self.regs.values().any(|(p, _)| *p == r)
    }
}

// TRLC-LINKS: REQ-TC-054
/// Register and stride of a latch step in allocated code.
fn allocated_step(m: &MI) -> Option<(Reg, i32)> {
    match *m {
        MI::Modify(p @ I(0..=5 | 8..=15), q, n @ 1..=32767) if p == q => Some((p, n)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-054
/// The global array `v` walks, if it holds `words` words.
fn row_array((module, base): (&sir::Module, &MFunc), v: Reg, words: u32) -> Option<String> {
    let root = crate::ptr_roots::root(base, v)?;
    let g = module.globals.iter().find(|g| g.name == root)?;
    (base.data_syms.contains_key(&root) && !g.wide && g.words >= words).then_some(root)
}

// TRLC-LINKS: REQ-TC-054
/// The cursor `v` of stride `n` gets the start of `root` before each execution of the loop at
/// `start`: a fresh base, not an offset into a larger array.
fn fresh_base(base: &MFunc, (v, n): (Reg, i32), (root, start): (&str, usize)) -> Option<()> {
    let mut defs = base
        .insts
        .iter()
        .filter(|m| m.defs_uses().0.contains(&v) && **m != MI::Modify(v, v, n));
    let MI::Mov(None, _, s) = *defs.next()? else {
        return None;
    };
    let set_before = base.insts[..start]
        .iter()
        .rev()
        .take_while(|m| {
            matches!(
                m,
                MI::Li(..) | MI::Mov(None, ..) | MI::Jump(None, ..) | MI::Label(_)
            )
        })
        .any(|m| *m == MI::Mov(None, v, s));
    let array_start = MI::Li(s, Imm::Sym(root.to_string(), 0));
    let only_start = base
        .insts
        .iter()
        .filter(|m| m.defs_uses().0.contains(&s))
        .all(|m| *m == array_start);
    (set_before && only_start && defs.next().is_none()).then_some(())
}

/// How the registers that the scalar code reads, or the code after the loop, survive the
/// paired code.
#[derive(Default)]
pub(super) struct Carried {
    /// Before the loop.
    pub(super) save: Vec<MI>,
    /// Before the scalar replay of a pair.
    pub(super) restore: Vec<MI>,
    /// After the loop.
    pub(super) reload: Vec<MI>,
}

impl Carried {
    // TRLC-LINKS: REQ-TC-054
    /// `live` and `after` are the registers live in the loop at `start` and after it.
    pub(super) fn of(
        mf: &mut MFunc,
        (start, scalar): (usize, &[MI]),
        (live, after, scratch): (&BTreeSet<Reg>, &BTreeSet<Reg>, &[Reg]),
    ) -> Option<Carried> {
        let mut out = Carried::default();
        let overwritten = |r: &&Reg| matches!(r, R(_) | M(12)) || scratch.contains(r);
        for &r in live.union(after).filter(overwritten) {
            let init = mf.insts[..start]
                .iter()
                .rev()
                .take_while(|m| matches!(m, MI::Li(..)))
                .find(|m| m.defs_uses().0.contains(&r))
                .cloned();
            let written = scalar.iter().any(|m| m.defs_uses().0.contains(&r));
            if written && (after.contains(&r) || init.is_none()) {
                return None;
            }
            let recover = init.unwrap_or_else(|| {
                let addr = Addr::Slot(mf.slot(1), 0);
                out.save.push(MI::St(r, false, addr.clone()));
                MI::Ld(r, false, addr)
            });
            if scalar.iter().any(|m| m.defs_uses().1.contains(&r)) {
                out.restore.push(recover.clone());
            }
            if after.contains(&r) {
                out.reload.push(recover);
            }
        }
        Some(out)
    }
}

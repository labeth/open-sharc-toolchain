// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Straight-line lane code for the scalar arithmetic of a pair of rows: both arms of a branch
//! are computed and selected, stores are kept as values with a mask.
use super::*;
use crate::mir::{Fixup, Sys};

pub(super) type Word = (Reg, i32);

#[derive(Clone, Default)]
pub(super) struct Values {
    pub(super) regs: BTreeMap<Reg, Reg>,
    pub(super) stores: BTreeMap<Word, (Reg, Reg)>,
}

pub(super) struct Plan<'a> {
    base: &'a MFunc,
    streams: &'a Strides,
    next: u32,
    code: Vec<MI>,
    fields: BTreeMap<Word, Reg>,
    pub(super) literals: BTreeMap<u32, Reg>,
}

/// A flag test and the condition under which the second of two values holds.
struct Choice {
    test: MI,
    cc: Cc,
}

/// How deep in branches a block is, and whether extended precision is on.
struct Scope {
    depth: u8,
    extended: bool,
}

impl Scope {
    // TRLC-LINKS: REQ-TC-054
    /// Whether `m` runs unchanged in both lanes; passes a change of the precision.
    fn passes(&mut self, m: &MI) -> bool {
        match m {
            MI::Nop => true,
            MI::Bit(op, Sys::Mode1, 0x10000) => {
                let toggle = if self.extended { "SET" } else { "CLR" };
                let change = self.depth == 0 && *op == toggle;
                self.extended ^= change;
                change
            }
            MI::Comp(Some(_), Comp::Fixup(Fixup::Sqrt | Fixup::UnsignedFloat, ..)) => {
                self.depth == 0 && !self.extended
            }
            _ => false,
        }
    }
}

// TRLC-LINKS: REQ-TC-054
/// Never speculate using flags inherited from another block: whether `m` has no condition or
/// the instruction before it sets the flags for it.
fn flags_known(m: &MI, previous: Option<&MI>) -> bool {
    let (MI::Jump(Some(cc), ..) | MI::Comp(Some(cc), _) | MI::Mov(Some(cc), ..)) = m else {
        return true;
    };
    matches!(
        (cc, previous),
        (Cc::Sz | Cc::NotSz, Some(MI::Comp(None, Comp::Btst(..))))
            | (
                Cc::Eq | Cc::Ne | Cc::Lt | Cc::Le | Cc::Gt | Cc::Ge,
                Some(MI::Comp(
                    None,
                    Comp::Comp(..)
                        | Comp::CompU(..)
                        | Comp::FComp(..)
                        | Comp::Op1(Op1::Pass | Op1::Rnd, ..)
                        | Comp::Op2(Op2::Add | Op2::Sub, ..),
                )),
            )
    )
}

// TRLC-LINKS: REQ-TC-054
/// Whether `m` is a label or a jump to `next`.
fn falls_through(m: &MI, next: Option<&MI>) -> bool {
    match m {
        MI::Label(_) => true,
        MI::Jump(None, l, false) => next == Some(&MI::Label(*l)),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-054
/// Arithmetic that both lanes can compute at once.
fn computes(m: &MI) -> bool {
    matches!(
        m,
        MI::Comp(
            _,
            Comp::Op2(
                Op2::FAdd
                    | Op2::FSub
                    | Op2::FMul
                    | Op2::Add
                    | Op2::Sub
                    | Op2::Mul(..)
                    | Op2::FloatBy,
                ..,
            ) | Comp::Op1(..)
                | Comp::Comp(..)
                | Comp::FComp(..)
                | Comp::CompU(..)
                | Comp::Btst(..),
        ) | MI::Mov(Some(_), ..)
    )
}

impl<'a> Plan<'a> {
    // TRLC-LINKS: REQ-TC-054
    pub(super) fn new(base: &'a MFunc, streams: &'a Strides) -> Plan<'a> {
        Plan {
            base,
            streams,
            next: base.vclass.len() as u32,
            code: vec![],
            fields: BTreeMap::new(),
            literals: BTreeMap::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-054
    fn temp(&mut self) -> Reg {
        self.next += 1;
        Reg::V(self.next)
    }

    // TRLC-LINKS: REQ-TC-054
    fn literal(&mut self, n: u32) -> Reg {
        if let Some(&v) = self.literals.get(&n) {
            return v;
        }
        let v = self.temp();
        self.literals.insert(n, v);
        self.code.push(MI::Li(v, Imm::Num(n)));
        v
    }

    // TRLC-LINKS: REQ-TC-054
    pub(super) fn read(&mut self, env: &Values, r: Reg) -> Option<Reg> {
        if let Some(&v) = env.regs.get(&r) {
            return Some(v);
        }
        Some(self.literal(constant(self.base, r)?))
    }

    // TRLC-LINKS: REQ-TC-054
    fn load(&mut self, word: Word) -> Option<Reg> {
        if let Some(&v) = self.fields.get(&word) {
            return Some(v);
        }
        let (p, n) = *self.streams.get(&word.0)?;
        let k = word.1 & !1;
        if k < 0 || k + 1 >= n {
            return None;
        }
        let (a, b) = (self.temp(), self.temp());
        self.code.extend([
            MI::Ld(a, bus(p), Addr::Off(p, k)),
            MI::Ld(b, bus(p), Addr::Off(p, k + n)),
            MI::Swap(b, a),
        ]);
        self.fields.insert((word.0, k), a);
        self.fields.insert((word.0, k + 1), b);
        self.fields.get(&word).copied()
    }

    // TRLC-LINKS: REQ-TC-054
    fn select(&mut self, choice: &Choice, a: Reg, b: Reg) -> Reg {
        if a == b {
            return a;
        }
        let d = self.temp();
        self.code.extend([
            MI::Mov(None, d, a),
            choice.test.clone(),
            MI::Mov(Some(choice.cc), d, b),
        ]);
        d
    }

    // TRLC-LINKS: REQ-TC-054
    fn merge(&mut self, choice: &Choice, a: Values, b: Values) -> Values {
        let mut out = Values::default();
        for (key, x) in a.regs {
            if let Some(&y) = b.regs.get(&key) {
                out.regs.insert(key, self.select(choice, x, y));
            }
        }
        let words: BTreeSet<_> = a.stores.keys().chain(b.stores.keys()).copied().collect();
        for w in words {
            let zero = self.literal(0);
            let (x, m) = a.stores.get(&w).copied().unwrap_or((zero, zero));
            let (y, n) = b.stores.get(&w).copied().unwrap_or((zero, zero));
            let value = self.select(choice, x, y);
            let mask = self.select(choice, m, n);
            out.stores.insert(w, (value, mask));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-054
    /// Appends the lane code of `code`, `depth` branches deep.
    pub(super) fn block(&mut self, mut code: &[MI], env: &mut Values, depth: u8) -> Option<()> {
        if depth > 4 {
            return None;
        }
        let mut scope = Scope {
            depth,
            extended: false,
        };
        let mut previous: Option<&MI> = None;
        while let Some((m, rest)) = code.split_first() {
            code = rest;
            if !flags_known(m, previous) {
                return None;
            }
            previous = Some(m);
            match *m {
                _ if falls_through(m, code.first()) => {}
                _ if scope.passes(m) => self.code.push(m.clone()),
                MI::Jump(Some(cc), yes, false) if !scope.extended => {
                    code = self.branch((cc, yes), code, (env, depth))?;
                }
                _ => self.step(m, env)?,
            }
        }
        (!scope.extended).then_some(())
    }

    // TRLC-LINKS: REQ-TC-054
    /// Both arms of the branch to `yes` where `cc` holds, whose other arm `code` starts with;
    /// the code after them.
    fn branch<'c>(
        &mut self,
        (cc, yes): (Cc, u32),
        code: &'c [MI],
        (env, depth): (&mut Values, u8),
    ) -> Option<&'c [MI]> {
        let test = self.flag_test(env)?;
        let split = code.iter().position(|m| *m == MI::Label(yes))?;
        let MI::Jump(None, join, false) = code[split.checked_sub(1)?] else {
            return None;
        };
        let end = code.iter().position(|m| *m == MI::Label(join))?;
        if end <= split + 1 || code[end - 1] != MI::Jump(None, join, false) {
            return None;
        }
        let mut taken = env.clone();
        let mut fall = code[..split].to_vec();
        fall.push(MI::Label(join));
        self.block(&fall, env, depth + 1)?;
        self.block(&code[split + 1..end - 1], &mut taken, depth + 1)?;
        *env = self.merge(&Choice { test, cc }, std::mem::take(env), taken);
        Some(&code[end + 1..])
    }

    // TRLC-LINKS: REQ-TC-054
    /// Takes the compare that ends the code so far. A PASS may also feed either arm: retain
    /// the original value and replay only its flag test at each select.
    fn flag_test(&mut self, env: &Values) -> Option<MI> {
        let test = self.code.pop()?;
        match test {
            MI::Comp(None, Comp::Op1(Op1::Pass, d, _)) => {
                if env.regs.values().any(|&r| r == d) {
                    self.code.push(test.clone());
                }
                Some(test)
            }
            MI::Comp(None, Comp::FComp(..) | Comp::Comp(..) | Comp::CompU(..)) => Some(test),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-054
    /// The lane code of the move or computation `m`.
    fn step(&mut self, m: &MI, env: &mut Values) -> Option<()> {
        match *m {
            MI::Ld(d, _, Addr::Off(p, k)) if !env.stores.contains_key(&(p, k)) => {
                env.regs.insert(d, self.load((p, k))?);
            }
            MI::St(s, _, Addr::Off(p, k)) => {
                let v = self.read(env, s)?;
                env.stores.insert((p, k), (v, self.literal(1)));
            }
            MI::Mov(None, d, s) => {
                let v = self.read(env, s)?;
                env.regs.insert(d, v);
            }
            _ if computes(m) => self.compute(m, env)?,
            _ => return None,
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-054
    /// `m` on the lane values, its result in a register of its own.
    fn compute(&mut self, m: &MI, env: &mut Values) -> Option<()> {
        let (defs, uses) = m.defs_uses();
        let mut args = BTreeMap::new();
        for r in uses {
            args.insert(r, self.read(env, r)?);
        }
        let dst = self.temp();
        if let Some(&d) = defs.first() {
            if matches!(m, MI::Comp(Some(_), _) | MI::Mov(Some(_), ..)) {
                self.code.push(MI::Mov(None, dst, *args.get(&d)?));
            }
            env.regs.insert(d, dst);
        }
        let mut op = m.clone();
        op.map_regs(&mut |r, def| if def { dst } else { args[&r] });
        self.code.push(op);
        Some(())
    }

    // TRLC-LINKS: REQ-TC-054
    /// The index of the last instruction that reads each value; `outputs` live on.
    fn last_uses(&self, outputs: &[Reg]) -> BTreeMap<Reg, usize> {
        let fixup = |m: &MI| matches!(m, MI::Comp(_, Comp::Fixup(..)));
        let mut last = BTreeMap::new();
        for (i, m) in self.code.iter().enumerate().filter(|(_, m)| !fixup(m)) {
            last.extend(m.defs_uses().1.into_iter().map(|r| (r, i)));
        }
        last.extend(outputs.iter().map(|&r| (r, self.code.len())));
        last
    }

    // TRLC-LINKS: REQ-TC-054
    /// The code with data registers (`acc` starts in R11), a jump to `fail` where an operand is
    /// exceptional, and the registers of `outputs`.
    pub(super) fn allocate(
        &self,
        mf: &mut MFunc,
        (acc, outputs): (Reg, &[Reg]),
        fail: u32,
    ) -> Option<(Vec<MI>, Vec<Reg>)> {
        let last = self.last_uses(outputs);
        let mut out = vec![];
        let mut regs = BTreeMap::from([(acc, R(11))]);
        for (i, m) in self.code.iter().enumerate() {
            if let MI::Comp(Some(cc), Comp::Fixup(..)) = m {
                // An inverted jump would mean "both exceptional" instead of
                // "either exceptional". Keep the two branches apart in layout.
                let ok = mf.new_label();
                out.extend([
                    MI::Jump(Some(cc.invert()), ok, false),
                    MI::Nop,
                    MI::Jump(None, fail, false),
                    MI::Label(ok),
                ]);
                continue;
            }
            regs.retain(|r, _| last.get(r).is_some_and(|&n| n >= i));
            for r in m.defs_uses().0 {
                give_register(&mut regs, r)?;
            }
            let mut op = m.clone();
            op.map_regs(&mut |r, _| regs.get(&r).copied().unwrap_or(r));
            out.push(op);
        }
        let outputs: Option<Vec<Reg>> = outputs.iter().map(|r| regs.get(r).copied()).collect();
        Some((out, outputs?))
    }
}

// TRLC-LINKS: REQ-TC-054
/// The first free data register for `r` if it has none.
fn give_register(regs: &mut BTreeMap<Reg, Reg>, r: Reg) -> Option<()> {
    if !regs.contains_key(&r) {
        let p = (0..16).map(R).find(|p| !regs.values().any(|v| v == p))?;
        regs.insert(r, p);
    }
    Some(())
}

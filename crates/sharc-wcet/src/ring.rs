// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Ring facts (README "Ring facts"): `ring SYM buf=B len=L pos=P lens=LO..HI` states that at
//! every call of the function at SYM, argument B points to the first of L words of memory
//! (argument L, `LO <= L <= HI`) that are an object of their own (no other object or pointer
//! the call uses reaches them: a ring allocated by itself), and argument P, the ring position,
//! is below L (unsigned). An unknown buffer pointer at entry becomes that object
//! ([`RING_OBJ`]), so the pipeliner's alias checks against the other pointers compare
//! distinct objects (guards.rs).
//! A program states it for its ring kernels (a ring's `pos < len` invariant); it is an
//! assumption of the proof, printed with the result.
//!
//! The analysis follows exact linear forms of the entry arguments through the function
//! ([`Syms`]: per R, I, M and B register, `value = sum of c_k * arg_k + k` modulo 2^32, kept
//! only through moves, fixed-point additions and subtractions, constant loads and
//! non-circular DAG updates; anything else forgets the register). A conditional branch whose
//! comparison (COMP/COMPU of two registers) the fact decides is then infeasible on one side
//! ([`Syms::excludes`], called by `State::refine`), as the versioned ring loops of sharc-cc
//! need: the ring version's entry test `p < len` and the pipeliner's ring checks `ptr - base
//! < len` and `base + len - 1 >= base` (no wrap).
//!
//! Decided are comparisons of two numbers whose every value under the fact lies in
//! `[0, 2^31)` (then signed, unsigned and integer order agree; the order is that of their
//! difference over the corners of the fact's (P, L) region), and unsigned comparisons of two
//! addresses `B + e` with both offsets in `[0, L - 1]` (words of the ring: no wrap). Anything
//! else is left to the interval analysis.

use crate::image::{parse_num, Image};
use crate::state::State;
use crate::val::{Base, Val};
use sharc_isa::compute::{AluOp, Compute};
use sharc_isa::{Addr, Cond, Insn, Kind, MoveReg, Op, Ureg};

/// Largest ring length a fact admits (sums of positions and lengths stay far from 2^31).
const MAX_LEN: i64 = (1 << 30) - 1;
/// Largest coefficient magnitude of a tracked form.
const MAX_COEF: i8 = 2;
/// The object of a ring buffer whose pointer is unknown at the entry of its function (one for
/// every such ring: never distinct from another, distinct from every annotated object and
/// section; no annotation creates that many objects). Its region is the unknown one.
pub const RING_OBJ: u16 = u16::MAX;
/// The data register of argument 0, 1, 2 (docs/abi.md).
const ARG_REG: [usize; 3] = [4, 8, 12];

/// A ring fact: the argument numbers (0..=2) of the buffer, its length and the position, and
/// the length's range.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct RingFact {
    pub buf: u8,
    pub len: u8,
    pub pos: u8,
    pub lens: (i64, i64),
}

/// `sum of c[k] * arg_k + k` modulo 2^32 (arg_k: entry argument k).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Lin {
    c: [i8; 3],
    k: i32,
}

impl Lin {
    // TRLC-LINKS: REQ-TC-491
    pub fn arg(a: u8) -> Lin {
        let mut c = [0; 3];
        c[a as usize] = 1;
        Lin { c, k: 0 }
    }

    // TRLC-LINKS: REQ-TC-491
    pub fn konst(k: i32) -> Lin {
        Lin { c: [0; 3], k }
    }

    // TRLC-LINKS: REQ-TC-491
    /// `self + sign * o` (sign 1 or -1); `None` when a coefficient grows too large.
    fn combine(self, o: Lin, sign: i8) -> Option<Lin> {
        let mut c = [0; 3];
        for (k, ck) in c.iter_mut().enumerate() {
            let v = self.c[k] + sign * o.c[k];
            if v.abs() > MAX_COEF {
                return None;
            }
            *ck = v;
        }
        let k = self.k.wrapping_add(o.k.wrapping_mul(sign as i32));
        Some(Lin { c, k })
    }

    // TRLC-LINKS: REQ-TC-491
    pub fn plus(self, o: Lin) -> Option<Lin> {
        self.combine(o, 1)
    }

    // TRLC-LINKS: REQ-TC-491
    pub fn minus(self, o: Lin) -> Option<Lin> {
        self.combine(o, -1)
    }
}

/// Parse a `key=N` word of a ring line.
// TRLC-LINKS: REQ-TC-490
fn keyed<'a>(word: &'a str, key: &str) -> Option<&'a str> {
    word.strip_prefix(key)?.strip_prefix('=')
}

// TRLC-LINKS: REQ-TC-490
/// An argument number 0..=2 of `key=K`.
fn arg_of(words: &[&str], key: &str) -> Result<u8, String> {
    let v = words
        .iter()
        .find_map(|w| keyed(w, key))
        .ok_or_else(|| format!("ring needs {key}=K"))?;
    v.parse::<u8>()
        .ok()
        .filter(|k| *k <= 2)
        .ok_or_else(|| format!("ring: {key}={v} is not a register argument (0..2)"))
}

// TRLC-LINKS: REQ-TC-490
/// The length range `lens=LO..HI` (default 1..2^30 - 1).
fn lens_of(words: &[&str]) -> Result<(i64, i64), String> {
    let Some(v) = words.iter().find_map(|w| keyed(w, "lens")) else {
        return Ok((1, MAX_LEN));
    };
    let r = v
        .split_once("..")
        .and_then(|(a, b)| Some((parse_num(a)?, parse_num(b)?)));
    r.filter(|&(a, b)| 1 <= a && a <= b && b <= MAX_LEN)
        .ok_or_else(|| format!("ring: bad lens `{v}` (1 <= LO <= HI < 2^30)"))
}

// ENGMODEL-LINKS: IF-TC-WCET-ANNOT, DO-TC-WCET-FACTS
// TRLC-LINKS: REQ-TC-490
/// `ring SYM buf=B len=L pos=P [lens=LO..HI]`: the function's address and the fact (`None`:
/// no such symbol, the line bounds nothing).
pub fn parse_line(rest: &str, im: &Image) -> Result<Option<(u32, RingFact)>, String> {
    let words: Vec<&str> = rest.split_whitespace().collect();
    let sym = words.first().ok_or("ring needs a symbol")?;
    let f = RingFact {
        buf: arg_of(&words, "buf")?,
        len: arg_of(&words, "len")?,
        pos: arg_of(&words, "pos")?,
        lens: lens_of(&words)?,
    };
    if f.buf == f.len || f.buf == f.pos || f.len == f.pos {
        return Err("ring: buf, len and pos must be different arguments".into());
    }
    Ok(im.resolve(sym).ok().map(|a| (a, f)))
}

/// The tracked forms of the registers (L registers are not tracked), under one fact.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Syms {
    fact: RingFact,
    r: [Option<Lin>; 16],
    i: [Option<Lin>; 16],
    m: [Option<Lin>; 16],
    b: [Option<Lin>; 16],
}

// TRLC-LINKS: REQ-TC-490, REQ-TC-491
/// Applies the ring facts of the function at `entry` to its entry state `s`: the length's
/// range and the position's (`0..=HI - 1`) on their registers, the buffer as its own object
/// when its pointer is unknown, and the arguments' forms. A fact the entry values contradict
/// is not used (the state stays as it was).
pub fn at_entry(rings: &[(u32, RingFact)], entry: u32, s: &mut State) {
    let Some(&(_, f)) = rings.iter().find(|r| r.0 == entry) else {
        return;
    };
    let (lr, pr) = (ARG_REG[f.len as usize], ARG_REG[f.pos as usize]);
    let len = s.r[lr].meet(f.lens.0, f.lens.1);
    let pos = s.r[pr].meet(0, f.lens.1 - 1);
    let (Some(len), Some(pos)) = (len, pos) else {
        return;
    };
    s.r[lr] = len;
    s.r[pr] = pos;
    let br = ARG_REG[f.buf as usize];
    if s.r[br] == Val::Top {
        s.r[br] = Val::Rel(Base::Obj(RING_OBJ), 0, 0);
    }
    let mut sy = Syms {
        fact: f,
        r: [None; 16],
        i: [None; 16],
        m: [None; 16],
        b: [None; 16],
    };
    for a in 0..3u8 {
        sy.r[ARG_REG[a as usize]] = Some(Lin::arg(a));
    }
    s.sym = Some(Box::new(sy));
}

/// Join of two optional forms: equal or unknown.
// TRLC-LINKS: REQ-TC-491
fn same(a: [Option<Lin>; 16], b: [Option<Lin>; 16]) -> [Option<Lin>; 16] {
    std::array::from_fn(|k| if a[k] == b[k] { a[k] } else { None })
}

// TRLC-LINKS: REQ-TC-491
/// The form of a fixed-point ALU result: additions, subtractions and passes.
fn alu_form(op: AluOp, (x, y): (Option<Lin>, Option<Lin>)) -> Option<Lin> {
    let one = Some(Lin::konst(1));
    match op {
        AluOp::Add => arith(x, y, false),
        AluOp::Sub => arith(x, y, true),
        AluOp::Pass => x,
        AluOp::Inc => arith(x, one, false),
        AluOp::Dec => arith(x, one, true),
        _ => None,
    }
}

/// Both forms known: their sum or difference.
// TRLC-LINKS: REQ-TC-491
fn arith(x: Option<Lin>, y: Option<Lin>, sub: bool) -> Option<Lin> {
    let (x, y) = (x?, y?);
    if sub {
        x.minus(y)
    } else {
        x.plus(y)
    }
}

impl Syms {
    // TRLC-LINKS: REQ-TC-491
    /// Least upper bound (`None`: different facts).
    pub fn join(&self, o: &Syms) -> Option<Syms> {
        (self.fact == o.fact).then(|| Syms {
            fact: self.fact,
            r: same(self.r, o.r),
            i: same(self.i, o.i),
            m: same(self.m, o.m),
            b: same(self.b, o.b),
        })
    }

    // TRLC-LINKS: REQ-TC-491
    /// The form of a universal register (R, I, M, B; others unknown).
    fn get(&self, u: Ureg) -> Option<Lin> {
        let n = u.index() as usize;
        match u.group() {
            0 => self.r[n],
            1 => self.i[n],
            2 => self.m[n],
            4 => self.b[n],
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-491
    /// A register loaded from memory (a long word: its neighbour too) is unknown.
    fn loaded(&mut self, reg: MoveReg, lw: bool) {
        let MoveReg::Reg(u) = reg else { return };
        self.set(u, None);
        if lw {
            self.set(Ureg(u.0 ^ 1), None);
        }
    }

    // TRLC-LINKS: REQ-TC-491
    /// Sets a universal register's form (a B write also loads I, PGR 6-24).
    fn set(&mut self, u: Ureg, v: Option<Lin>) {
        let n = u.index() as usize;
        match u.group() {
            0 => self.r[n] = v,
            1 => self.i[n] = v,
            2 => self.m[n] = v,
            4 => {
                self.b[n] = v;
                self.i[n] = v;
            }
            _ => {}
        }
    }

    // TRLC-LINKS: REQ-TC-491
    /// The forms after `insn` executes from `old` (this state's forms), in the order of
    /// `State::exec`: the compute, the loads, the DAG updates, the instruction kind.
    pub fn step(&self, insn: &Insn, old: &State) -> Syms {
        let mut n = self.clone();
        let w = crate::induction::r_writes(insn);
        for k in (0..16).filter(|k| w >> k & 1 != 0) {
            n.r[k] = None;
        }
        self.compute(insn, &mut n);
        self.moves(insn, old, &mut n);
        self.kind(insn, old, &mut n);
        n
    }

    // TRLC-LINKS: REQ-TC-491
    /// A fixed-point ALU result: additions, subtractions and passes of tracked registers.
    fn compute(&self, insn: &Insn, n: &mut Syms) {
        let c = match insn.op {
            Op::Compute(c) => c,
            Op::Short(s) => s.to_compute(),
            _ => return,
        };
        let Compute::Alu { op, rn, rx, ry } = c else {
            return;
        };
        n.r[rn as usize] = alu_form(op, (self.r[rx as usize], self.r[ry as usize]));
    }

    // TRLC-LINKS: REQ-TC-491
    /// `I[i]` stepped by `d`: exact only when `L[i]` is known 0 (no circular wrap).
    fn dag_step(&self, (i, d): (usize, Option<Lin>), old: &State) -> Option<Lin> {
        if old.l[i].konst() != Some(0) {
            return None;
        }
        arith(self.i[i], d, false)
    }

    // TRLC-LINKS: REQ-TC-491
    /// Data moves: a register loaded from memory is unknown (a long word: its neighbour
    /// too); post-modify addressing steps the I register.
    fn moves(&self, insn: &Insn, old: &State, n: &mut Syms) {
        for mv in insn.mv.iter().flatten().filter(|mv| !mv.write) {
            n.loaded(mv.reg, mv.lw);
        }
        for mv in insn.mv.iter().flatten() {
            let (i, d) = match mv.addr {
                Addr::Post { i, m } => (i as usize, self.m[m as usize]),
                Addr::PostImm { i, imm } => (i as usize, Some(Lin::konst(imm))),
                _ => continue,
            };
            n.i[i] = self.dag_step((i, d), old);
        }
    }

    // TRLC-LINKS: REQ-TC-491
    /// Register moves, immediate loads, MODIFY, CJUMP and RFRAME.
    fn kind(&self, insn: &Insn, old: &State, n: &mut Syms) {
        match insn.kind {
            Kind::UregMove { dst, src } => n.set(dst, self.get(src)),
            Kind::LoadImm { dst, data } => n.set(dst, Some(Lin::konst(data as i32))),
            Kind::Modify {
                is,
                id,
                m,
                imm,
                bitrev,
            } => {
                let d = m.map_or(Some(Lin::konst(imm)), |m| self.m[m as usize]);
                let v = self.dag_step((is as usize, d), old);
                n.i[id as usize] = v.filter(|_| !bitrev);
            }
            Kind::Cjump(_) | Kind::Rframe => {
                n.i[6] = None;
                n.i[7] = None;
            }
            _ => {}
        }
    }
}

/// Orders a comparison may have: bit 0 less, bit 1 equal, bit 2 greater.
const LESS: u8 = 1;
const EQUAL: u8 = 2;
const GREATER: u8 = 4;
const ANY: u8 = 7;

// TRLC-LINKS: REQ-TC-491
/// The orders under which a relation (code 0 EQ, 1 LT, 2 LE; whether it holds) is true.
fn orders_of((code, holds): (u8, bool)) -> u8 {
    let o = match code {
        0 => EQUAL,
        1 => LESS,
        _ => LESS | EQUAL,
    };
    if holds {
        o
    } else {
        ANY & !o
    }
}

// TRLC-LINKS: REQ-TC-491
/// The orders a value range of `x - y` allows.
fn orders_of_diff((lo, hi): (i64, i64)) -> u8 {
    let mut o = 0;
    if lo < 0 {
        o |= LESS;
    }
    if lo <= 0 && hi >= 0 {
        o |= EQUAL;
    }
    if hi > 0 {
        o |= GREATER;
    }
    o
}

impl Syms {
    // TRLC-LINKS: REQ-TC-491
    /// The integer range of `e` (no buffer term) over the fact's region `0 <= P <= L - 1`,
    /// `LO <= L <= HI`: a linear form takes its extremes at the region's corners.
    fn span(&self, e: Lin) -> (i64, i64) {
        let f = self.fact;
        let (lo, hi) = f.lens;
        let corners = [(0, lo), (lo - 1, lo), (0, hi), (hi - 1, hi)];
        let (cp, cl) = (e.c[f.pos as usize] as i64, e.c[f.len as usize] as i64);
        let vals = corners.map(|(p, l)| cp * p + cl * l + e.k as i64);
        let min = vals.iter().copied().min().unwrap_or(0);
        let max = vals.iter().copied().max().unwrap_or(0);
        (min, max)
    }

    // TRLC-LINKS: REQ-TC-491
    /// `e` (no buffer term) is a word offset of the ring: `0 <= e <= L - 1` everywhere.
    fn in_ring(&self, e: Lin) -> bool {
        let last = Lin::arg(self.fact.len)
            .minus(Lin::konst(1))
            .and_then(|l| l.minus(e));
        self.span(e).0 >= 0 && last.is_some_and(|r| self.span(r).0 >= 0)
    }

    // TRLC-LINKS: REQ-TC-491
    /// The orders `x` against `y` may have under the fact (`unsigned`: COMPU).
    fn order(&self, (x, y): (Lin, Lin), unsigned: bool) -> u8 {
        let b = self.fact.buf as usize;
        let Some(d) = x.minus(y) else { return ANY };
        match (x.c[b], y.c[b]) {
            (0, 0) => {
                let small = |e: Lin| {
                    let (lo, hi) = self.span(e);
                    lo >= 0 && hi < 1 << 31
                };
                if small(x) && small(y) {
                    orders_of_diff(self.span(d))
                } else {
                    ANY
                }
            }
            (1, 1) if unsigned => {
                let base = Lin::arg(self.fact.buf);
                let off = |e: Lin| e.minus(base).filter(|o| self.in_ring(*o));
                match (off(x), off(y)) {
                    (Some(_), Some(_)) => orders_of_diff(self.span(d)),
                    _ => ANY,
                }
            }
            _ => ANY,
        }
    }

    // TRLC-LINKS: REQ-TC-491
    /// The form of data register `r`, or its constant value.
    fn reg(&self, s: &State, r: u8) -> Option<Lin> {
        let k = s.r[r as usize].konst().and_then(|c| i32::try_from(c).ok());
        self.r[r as usize].or(k.map(Lin::konst))
    }

    // TRLC-LINKS: REQ-TC-491
    /// Whether the fact makes `cond` evaluating to `truth` impossible in state `s`: a SISD
    /// condition on a COMP/COMPU of two registers whose forms decide it.
    pub fn excludes(&self, s: &State, cond: Cond, truth: bool) -> bool {
        let Some((f, rel)) = s.tracked(cond, truth) else {
            return false;
        };
        let crate::state::Rhs::Reg(ry) = f.rhs else {
            return false;
        };
        let (Some(x), Some(y)) = (self.reg(s, f.x), self.reg(s, ry)) else {
            return false;
        };
        self.order((x, y), f.unsigned) & orders_of(rel) == 0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// rv_allpass_ring's fact: buf R4, len R8, pos R12, 2..400.
    fn fact() -> Syms {
        let mut s = State::abi_entry();
        at_entry(
            &[(
                0x100,
                RingFact {
                    buf: 0,
                    len: 1,
                    pos: 2,
                    lens: (2, 400),
                },
            )],
            0x100,
            &mut s,
        );
        *s.sym.expect("fact applies")
    }

    fn lin(c: [i8; 3], k: i32) -> Lin {
        Lin { c, k }
    }

    // TRLC-LINKS: REQ-TC-491
    #[test]
    fn position_below_length() {
        let s = fact();
        let (p, l) = (Lin::arg(2), Lin::arg(1));
        assert_eq!(s.order((p, l), true), LESS);
        assert_eq!(s.order((l, p), false), GREATER);
        // p + 1 may reach len
        assert_eq!(
            s.order((p.plus(Lin::konst(1)).unwrap(), l), true),
            LESS | EQUAL
        );
    }

    // TRLC-LINKS: REQ-TC-491
    #[test]
    fn length_against_the_entry_test_bounds() {
        let (s, l) = (fact(), Lin::arg(1));
        assert_eq!(s.order((l, Lin::konst(1)), true), GREATER);
        assert_eq!(s.order((l, Lin::konst(1 << 30)), true), LESS);
    }

    // TRLC-LINKS: REQ-TC-491
    #[test]
    fn ring_addresses_do_not_wrap() {
        let s = fact();
        let base = Lin::arg(0);
        let last = lin([1, 1, 0], -1);
        let pos = lin([1, 0, 1], 0);
        assert_eq!(s.order((last, base), true), GREATER);
        assert_eq!(s.order((pos, last), true), LESS | EQUAL);
    }

    // TRLC-LINKS: REQ-TC-491
    #[test]
    fn other_address_comparisons_stay_undecided() {
        let (s, base) = (fact(), Lin::arg(0));
        let last = lin([1, 1, 0], -1);
        // one past the end may wrap; signed address order is never decided
        assert_eq!(s.order((lin([1, 1, 0], 0), base), true), ANY);
        assert_eq!(s.order((last, base), false), ANY);
        // an address against a number
        assert_eq!(s.order((base, Lin::konst(0)), true), ANY);
    }

    // TRLC-LINKS: REQ-TC-491
    #[test]
    fn unknown_magnitudes_stay_undecided() {
        let s = fact();
        // a negative constant (2^32 - 1 unsigned) lies outside [0, 2^31)
        assert_eq!(s.order((Lin::konst(-1), Lin::arg(1)), true), ANY);
        assert_eq!(Lin::arg(1).plus(Lin::arg(1)).unwrap().c, [0, 2, 0]);
        let three = Lin::arg(1).plus(lin([0, 2, 0], 0));
        assert_eq!(three, None, "coefficients stay small");
    }

    // TRLC-LINKS: REQ-TC-491
    #[test]
    fn contradicted_fact_is_not_used() {
        let mut s = State::abi_entry();
        s.r[8] = Val::int(1);
        let f = RingFact {
            buf: 0,
            len: 1,
            pos: 2,
            lens: (2, 400),
        };
        at_entry(&[(0x100, f)], 0x100, &mut s);
        assert!(s.sym.is_none());
        assert_eq!(s.r[8], Val::int(1));
    }

    // TRLC-LINKS: REQ-TC-490
    #[test]
    fn unknown_buffer_becomes_its_own_object() {
        let f = RingFact {
            buf: 0,
            len: 1,
            pos: 2,
            lens: (2, 400),
        };
        let mut s = State::abi_entry();
        at_entry(&[(0x100, f)], 0x100, &mut s);
        assert_eq!(s.r[4], Val::Rel(Base::Obj(RING_OBJ), 0, 0));
        let mut k = State::abi_entry();
        k.r[4] = Val::Rel(Base::Sec(3), 8, 8);
        at_entry(&[(0x100, f)], 0x100, &mut k);
        assert_eq!(
            k.r[4],
            Val::Rel(Base::Sec(3), 8, 8),
            "a known pointer stays"
        );
    }

    // TRLC-LINKS: REQ-TC-491
    #[test]
    fn forms_join_to_the_common_part() {
        let a = fact();
        let mut b = a.clone();
        b.r[12] = None;
        let j = a.join(&b).unwrap();
        assert_eq!(j.r[12], None);
        assert_eq!(j.r[8], Some(Lin::arg(1)));
    }
}

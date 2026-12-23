// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! Integer operations on abstract values: exact on small sets, intervals beyond (then
//! fitted to the result type).

use sir::{Opcode, Type};

use crate::dom::*;

// TRLC-LINKS: REQ-TC-120
/// The full range of type `t`.
fn full(t: Type) -> Int {
    let (lo, hi) = type_range(t);
    Int::range(lo, hi)
}

// TRLC-LINKS: REQ-TC-120
fn bits_of(t: Type) -> u32 {
    if t.is_64() {
        64
    } else {
        32
    }
}

// TRLC-LINKS: REQ-TC-120
/// `f` over every pair of values of two small sets (`None`: not small sets, or `f`
/// undefined for a pair).
fn pairs(a: &[Int], f: &dyn Fn(i128, i128) -> Option<i128>) -> Option<Int> {
    let (xs, ys) = (a[0].values()?, a.get(1)?.values()?);
    if xs.len() * ys.len() > SET_MAX * 4 {
        return None;
    }
    let mut v = Vec::new();
    for p in xs {
        for q in ys {
            v.push(f(*p, *q)?);
        }
    }
    Some(Int::from_set(v))
}

// TRLC-LINKS: REQ-TC-120
/// The smallest and largest product of the ends of two ranges.
pub(super) fn products(x: &Int, y: &Int) -> (i128, i128) {
    let c = [x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi];
    (*c.iter().min().unwrap(), *c.iter().max().unwrap())
}

// TRLC-LINKS: REQ-TC-120
/// Integer operations on exact values (then fitted to the result type).
pub(super) fn int_op((op, t): (Opcode, Type), a: &[Int], syms: &Syms) -> Int {
    use Opcode::*;
    let r = match op {
        Add => add_int(&a[0], &a[1], syms),
        Sub => add_int(&a[0], &neg_int(&a[1]), syms),
        Neg => neg_int(&a[0]),
        Mul | Div | Rem => mul_div(op, a, t),
        Abs | Min | Max | Clip => min_max(op, a),
        And | Or | Xor | Not => bitwise(op, a, t),
        _ => shifts(op, a, t),
    };
    fit(r, t)
}

// TRLC-LINKS: REQ-TC-120
/// The products of a short range and a constant, one by one: the elements of a table lie
/// `y` words apart, which their range would not say.
fn multiples(x: &Int, y: &Int) -> Option<Int> {
    let k = y.as_const()?;
    let short = !x.is_bot() && x.set.is_none() && x.hi - x.lo < SET_MAX as i128;
    (short && k.abs() > 1).then(|| Int::from_set((x.lo..=x.hi).map(|v| v * k).collect()))
}

// TRLC-LINKS: REQ-TC-120
fn mul_div(op: Opcode, a: &[Int], t: Type) -> Int {
    let (x, y) = (&a[0], &a[1]);
    match op {
        Opcode::Mul => multiples(x, y)
            .or_else(|| multiples(y, x))
            .or_else(|| pairs(a, &|p, q| Some(p * q)))
            .unwrap_or_else(|| {
                let (lo, hi) = products(x, y);
                match (x.as_const(), y.as_const()) {
                    (_, Some(k)) => x.times(k),
                    (Some(k), _) => y.times(k),
                    _ => Int::range(lo, hi),
                }
            }),
        Opcode::Div => pairs(a, &|p, q| p.checked_div(q)).unwrap_or_else(|| div_range(x, y, t)),
        _ => pairs(a, &|p, q| p.checked_rem(q)).unwrap_or_else(|| rem_range(x, y, t)),
    }
}

// TRLC-LINKS: REQ-TC-120
fn div_range(x: &Int, y: &Int, t: Type) -> Int {
    if y.lo <= 0 {
        return full(t);
    }
    let c = [x.lo / y.lo, x.lo / y.hi, x.hi / y.lo, x.hi / y.hi];
    Int::range(*c.iter().min().unwrap(), *c.iter().max().unwrap())
}

// TRLC-LINKS: REQ-TC-120
fn rem_range(x: &Int, y: &Int, t: Type) -> Int {
    if y.lo <= 0 {
        return full(t);
    }
    let m = y.hi - 1;
    if x.lo < 0 {
        return Int::range(-m, m);
    }
    if let Some(n) = y.as_const() {
        return x.modulo(n);
    }
    let mut r = Int::range(0, m.min(x.hi));
    if y.ub.is_some() {
        r.ub = y.ub.map(|(s, c)| (s, c - 1));
    }
    r
}

// TRLC-LINKS: REQ-TC-120
fn min_max(op: Opcode, a: &[Int]) -> Int {
    let x = &a[0];
    match op {
        Opcode::Abs if x.lo >= 0 => x.clone(),
        Opcode::Abs => Int::range(0, x.lo.abs().max(x.hi.abs())),
        Opcode::Min => {
            let y = &a[1];
            let mut r = pairs(a, &|p, q| Some(p.min(q)))
                .unwrap_or_else(|| Int::range(x.lo.min(y.lo), x.hi.min(y.hi)));
            r.ub = x.ub.or(y.ub);
            r
        }
        Opcode::Max => {
            let y = &a[1];
            let mut r = pairs(a, &|p, q| Some(p.max(q)))
                .unwrap_or_else(|| Int::range(x.lo.max(y.lo), x.hi.max(y.hi)));
            r.lb = x.lb.or(y.lb);
            r
        }
        _ => {
            // clip
            let m = a[1].lo.abs().max(a[1].hi.abs());
            x.clamp(-m, m)
        }
    }
}

// TRLC-LINKS: REQ-TC-120
fn bitop(op: Opcode, p: i128, q: i128) -> i128 {
    match op {
        Opcode::And => p & q,
        Opcode::Or => p | q,
        _ => p ^ q,
    }
}

// TRLC-LINKS: REQ-TC-120
fn bitwise(op: Opcode, a: &[Int], t: Type) -> Int {
    if op == Opcode::Not {
        return pairs(a, &|p, _| Some(!p)).unwrap_or_else(|| full(t));
    }
    let bits = bits_of(t);
    let u = |v: i128| (v as u128 & ((1u128 << bits) - 1)) as i128;
    match pairs(a, &|p, q| Some(bitop(op, u(p), u(q)))) {
        Some(r) => fit_signed(r, t, bits),
        None => logic_range(op, (&a[0], &a[1]), t),
    }
}

// TRLC-LINKS: REQ-TC-120
/// `2^p - 1` for the smallest `p` with `m < 2^p` (0 for `m <= 0`).
fn ones_above(m: i128) -> i128 {
    let p = if m <= 0 {
        0
    } else {
        128 - (m as u128).leading_zeros()
    };
    (1i128 << p) - 1
}

// TRLC-LINKS: REQ-TC-120
/// The range of a bit operation on ranges: non-negative operands bound the result.
fn logic_range(op: Opcode, (x, y): (&Int, &Int), t: Type) -> Int {
    let both = x.lo >= 0 && y.lo >= 0;
    match op {
        Opcode::And => and_range(x, y)
            .or_else(|| and_range(y, x))
            .unwrap_or_else(|| full(t)),
        Opcode::Or | Opcode::Xor if both => Int::range(0, ones_above(x.hi.max(y.hi))),
        _ => full(t),
    }
}

// TRLC-LINKS: REQ-TC-120
/// The range of `x & y` when `x` is not negative: it cuts `y` down to its own size at most.
fn and_range(x: &Int, y: &Int) -> Option<Int> {
    if x.lo < 0 {
        return None;
    }
    if is_mask(y) {
        return Some(x.modulo(y.hi + 1));
    }
    let of_mask = is_mask(x) && y.lo >= 0;
    let most = if y.lo >= 0 { x.hi.min(y.hi) } else { x.hi };
    (!of_mask).then(|| Int::range(0, most))
}

// TRLC-LINKS: REQ-TC-120
/// Whether `m` is one number `2^k - 1`.
fn is_mask(m: &Int) -> bool {
    m.as_const() == Some(ones_above(m.hi))
}

// TRLC-LINKS: REQ-TC-120
fn shifts(op: Opcode, a: &[Int], t: Type) -> Int {
    let bits = bits_of(t);
    match op {
        Opcode::Shl => shl(a, t, bits),
        Opcode::Shr => shr(a, t, bits),
        Opcode::Clz => Int::range(0, bits as i128),
        _ => full(t),
    }
}

// TRLC-LINKS: REQ-TC-120
fn shl(a: &[Int], t: Type, bits: u32) -> Int {
    let (x, y) = (&a[0], &a[1]);
    let width = 0..bits as i128;
    match y.as_const() {
        Some(k) if width.contains(&k) => x.map_set(|v| v << k).unwrap_or_else(|| x.times(1 << k)),
        _ => pairs(a, &|p, q| width.contains(&q).then(|| p << q)).unwrap_or_else(|| full(t)),
    }
}

// TRLC-LINKS: REQ-TC-120
/// Arithmetic for signed types, logical for unsigned (values are already in the type's
/// range, so both are floor division by 2^k).
fn shr(a: &[Int], t: Type, bits: u32) -> Int {
    let (x, y) = (&a[0], &a[1]);
    match y.as_const() {
        Some(k) if (0..bits as i128).contains(&k) => x
            .map_set(|v| v >> k)
            .unwrap_or_else(|| Int::range(x.lo >> k, x.hi >> k)),
        _ if x.lo >= 0 && y.lo >= 0 => Int::range(0, x.hi),
        _ => full(t),
    }
}

// TRLC-LINKS: REQ-TC-120
/// Results of bit operations computed on unsigned words, seen in a signed type.
fn fit_signed(r: Int, t: Type, bits: u32) -> Int {
    if t.is_signed() {
        Int::from_set(
            r.values()
                .unwrap_or(&[])
                .iter()
                .map(|v| {
                    if *v >= 1i128 << (bits - 1) {
                        v - (1i128 << bits)
                    } else {
                        *v
                    }
                })
                .collect(),
        )
    } else {
        r
    }
}

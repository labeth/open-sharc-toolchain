// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! The table of counted loops of `tests/loop_table.rs`: every comparison with every step, sign
//! and way into the loop; first value, bound, body and arguments are drawn. `short` and `char`
//! have 32 bits on this processor, so they are not types of their own.

use crate::rgen::Rng;

/// Most rounds of a loop that runs to its end.
pub const MOST: u32 = 64;
/// Where the signed and the unsigned order begin and end.
const EDGES: [u32; 5] = [0, 1, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff];
/// How far the bound lies from the first value, in the direction of the step.
const NEAR: [i32; 8] = [-7, -1, 0, 1, 2, 3, 5, 9];
const COMPARE: [&str; 6] = ["<", "<=", ">", ">=", "!=", "=="];

#[derive(Clone, Copy, Debug, PartialEq)]
enum Step {
    Const(i32),
    /// The argument `d`.
    Arg,
}
const STEPS: [Step; 5] = [
    Step::Const(1),
    Step::Const(-1),
    Step::Const(2),
    Step::Const(3),
    Step::Arg,
];

/// How the loop is reached and left, where that decides the number of rounds.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Way {
    Plain,
    /// A jump into the body, round the first test.
    IntoBody,
    /// One of two first values.
    TwoStarts,
    /// A second way out, in round number [`OUT`] (from 0).
    Leaves,
    /// A call in that round that does not come back.
    Stops,
}
const OUT: u32 = 2;

/// Each way with the statement before the loop and the one at the head of its body.
const WAYS: [(Way, &str, &str); 10] = [
    (Way::Plain, "", ""),
    (Way::IntoBody, "if (m) goto in;", "in: ;"),
    (Way::TwoStarts, "if (m == 0u) i += 1;", ""),
    // A test that proves the bound to be 1 to 8; of another value; with a path round it.
    (Way::Plain, "if (n - 1u >= 8u) return 0u;", ""),
    (Way::Plain, "if (m - 1u >= 8u) return 0u;", ""),
    (
        Way::Plain,
        "if (n - 1u >= 8u) { if (m) return 0u; seen; }",
        "",
    ),
    (Way::Leaves, "", "if (b++ == 2u) break;"),
    (Way::Leaves, "", "if (b++ == 2u) return h + 40u;"),
    (Way::Stops, "", "if (b++ == 2u) stop();"),
    // A second way back to the test.
    (Way::Plain, "", "if (h & 1u) { h += 9u; continue; }"),
];

/// What the loop does, and what of it the function returns.
const BODIES: [(&str, &str); 4] = [
    ("h = h * 31u + 7u;", "h"),
    ("p[(u)i & 7u] += h; h += 3u;", "h"),
    ("seen; h += 5u;", "h ^ (u)i"),
    ("seen = (u)i; h += 5u;", "h"),
];

/// How many rounds a loop runs that does not end soon.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Rounds {
    Number(u64),
    Endless,
    /// Something else than first value, bound and step decides.
    Unknown,
}

/// Arguments for one call.
#[derive(Clone, Debug)]
pub struct Case {
    first: u32,
    bound: u32,
    way: u32,
    step: i32,
    pub rounds: Rounds,
}

impl Case {
    /// The arguments of `entry` for loop `k`.
    pub fn args(&self, k: u32) -> [u32; 5] {
        [k, self.first, self.bound, self.way, self.step as u32]
    }
}

/// One loop of the table and the arguments it is called with.
#[derive(Clone, Debug)]
pub struct Loop {
    kind: Kind,
    /// Constants, or the arguments `a` and `n`.
    first: Option<u32>,
    bound: Option<u32>,
    /// The loop lowers its bound by one in every second round.
    changes: bool,
    body: usize,
    pub cases: Vec<Case>,
}

/// The loops of table `seed`: every comparison, step, sign and way once, those that count
/// towards their bound by one, which become hardware loops, several times.
pub fn table(seed: u64) -> Vec<Loop> {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let cells = 0..COMPARE.len() * STEPS.len() * WAYS.len() * 2;
    let kinds = cells.map(Kind::of);
    let repeated = kinds.flat_map(|k| std::iter::repeat_n(k, if k.towards() { 7 } else { 1 }));
    repeated.map(|k| Loop::draw(&mut rng, k)).collect()
}

/// What every table has all combinations of.
#[derive(Clone, Copy, Debug)]
struct Kind {
    compare: &'static str,
    signed: bool,
    step: Step,
    /// One of [`WAYS`].
    way: (Way, &'static str, &'static str),
}

impl Kind {
    /// Combination number `cell`.
    fn of(cell: usize) -> Kind {
        let (compare, rest) = (cell % COMPARE.len(), cell / COMPARE.len());
        let (step, rest) = (rest % STEPS.len(), rest / STEPS.len());
        Kind {
            compare: COMPARE[compare],
            signed: rest / WAYS.len() == 1,
            step: STEPS[step],
            way: WAYS[rest % WAYS.len()],
        }
    }

    /// Whether the loop counts towards its bound by one.
    fn towards(&self) -> bool {
        match self.compare {
            "<" | "<=" => self.step == Step::Const(1),
            ">" | ">=" => self.step == Step::Const(-1),
            "!=" => matches!(self.step, Step::Const(1 | -1)),
            _ => false,
        }
    }
}

impl Loop {
    fn draw(rng: &mut Rng, kind: Kind) -> Loop {
        let first = match rng.below(6) {
            0..=2 => None,
            3 | 4 => Some(0),
            _ => Some(rng.pick(&EDGES)),
        };
        let mut l = Loop {
            kind,
            first,
            bound: None,
            changes: rng.below(5) == 0,
            body: rng.below(BODIES.len() as u64) as usize,
            cases: Vec::new(),
        };
        l.bound = match rng.below(8) {
            0..=4 => None,
            5 => Some(rng.pick(&EDGES)),
            _ => Some(l.near(first.unwrap_or(0), 1, rng.pick(&NEAR))),
        };
        let cases = (0..NEAR.len() + 6).filter_map(|j| l.case(rng, j));
        l.cases = cases.collect();
        l
    }

    /// The value `far` rounds of step `step` on from `from`.
    fn near(&self, from: u32, step: i32, far: i32) -> u32 {
        let down = matches!(self.kind.compare, ">" | ">=") || step < 0;
        let far = far.wrapping_mul(step.abs().max(1));
        from.wrapping_add(if down { -far } else { far } as u32)
    }

    /// Arguments number `j`: bounds near the first value, then edges against edges. `None` if C
    /// says nothing about the loop with them, or if it runs neither few rounds nor many.
    fn case(&self, rng: &mut Rng, j: usize) -> Option<Case> {
        let step = match self.kind.step {
            Step::Const(s) => s,
            Step::Arg => rng.pick(&[1, 2, 3, -1, 0]),
        };
        let from = match (self.first, self.bound) {
            (Some(a), _) => a,
            (None, _) => rng.pick(&EDGES).wrapping_add(rng.below(3) as u32),
        };
        let mut c = Case {
            first: from,
            bound: match NEAR.get(j) {
                Some(far) => self.near(from, step, *far),
                None => rng.pick(&EDGES),
            },
            way: rng.below(3) as u32,
            step,
            rounds: Rounds::Unknown,
        };
        if let (None, Some(n), Some(far)) = (self.first, self.bound, NEAR.get(j)) {
            c.first = self.near(n, step, -*far);
        }
        c.rounds = self.rounds(&c)?;
        Some(c)
    }

    /// Whether a hardware loop with `count` rounds is right for case `c`, which runs many. Only
    /// a body with an access that must not be left out, joined or moved keeps its rounds.
    pub fn may_count(&self, c: &Case, count: Option<u32>) -> bool {
        let keeps = BODIES[self.body].0.starts_with("seen");
        match (count, c.rounds) {
            (Some(count), Rounds::Number(n)) if keeps => n == u64::from(count),
            (Some(_), Rounds::Endless) => !keeps,
            _ => true,
        }
    }

    fn holds(&self, (i, n): (i64, i64)) -> bool {
        match self.kind.compare {
            "<" => i < n,
            "<=" => i <= n,
            ">" => i > n,
            ">=" => i >= n,
            "!=" => i != n,
            _ => i == n,
        }
    }

    /// `v` as a value of the counter's type.
    fn value(&self, v: u32) -> i64 {
        match self.kind.signed {
            true => i64::from(v as i32),
            false => i64::from(v),
        }
    }

    /// `v + by`; `None` where C gives the sum no meaning.
    fn plus(&self, v: i64, by: i64) -> Option<i64> {
        let sum = self.value((v + by) as u32);
        (sum == v + by || !self.kind.signed).then_some(sum)
    }

    /// The number of rounds with the arguments `c`, with no way out but the test. `None`: see
    /// [`Loop::case`].
    fn rounds(&self, c: &Case) -> Option<Rounds> {
        let mut at = self.start(c)?;
        for k in 0..MOST {
            if let Some(end) = self.ends(c, (k, at)) {
                return Some(end);
            }
            at = self.next(at, i64::from(c.step))?;
        }
        match self.changes || self.kind.way.0 == Way::IntoBody {
            true => Some(Rounds::Unknown),
            false => self.long(at, i64::from(c.step)),
        }
    }

    /// How the loop ends if it does before round `k` or in it, with counter and bound `at`.
    fn ends(&self, c: &Case, (k, at): (u32, (i64, i64))) -> Option<Rounds> {
        match self.kind.way.0 {
            // The jump into the body goes round the first test.
            Way::IntoBody if k == 0 && c.way != 0 => None,
            _ if !self.holds(at) => Some(Rounds::Number(u64::from(k))),
            Way::Leaves | Way::Stops if k == OUT => Some(Rounds::Unknown),
            _ => None,
        }
    }

    /// Counter and bound before the first test.
    fn start(&self, c: &Case) -> Option<(i64, i64)> {
        let second = self.kind.way.0 == Way::TwoStarts && c.way == 0;
        let first = self.value(self.first.unwrap_or(c.first));
        let bound = self.value(self.bound.unwrap_or(c.bound));
        Some((self.plus(first, i64::from(second))?, bound))
    }

    /// Counter and bound one round after `(i, n)`.
    fn next(&self, (i, n): (i64, i64), by: i64) -> Option<(i64, i64)> {
        let less = i64::from(self.changes && i & 1 != 0);
        Some((self.plus(i, by)?, self.plus(n, -less)?))
    }

    /// The rounds of a loop that has run [`MOST`] and is at `i`. `None`: as [`Loop::rounds`].
    fn long(&self, (i, n): (i64, i64), by: i64) -> Option<Rounds> {
        if by == 0 {
            return Some(Rounds::Endless);
        }
        // How far `i` goes until the test fails; the step may lead beyond that.
        let far = match self.kind.compare {
            "!=" => (n - i) * by.signum(),
            "<" | ">" => (n - i).abs(),
            _ => (n - i).abs() + 1,
        };
        let rounds = (far + by.abs() - 1) / by.abs();
        let end = i + rounds * by;
        let ends = !self.holds((end, n)) && far > 0 && self.value(end as u32) == end;
        if !ends {
            // Round the end of the value range: C gives a signed counter no meaning there.
            return self.round_the_end((i, n), by);
        }
        (rounds > 10_000).then_some(Rounds::Number(rounds as u64 + u64::from(MOST)))
    }

    /// [`Loop::long`] of an unsigned counter that starts again at the other end of its values.
    fn round_the_end(&self, (i, n): (i64, i64), by: i64) -> Option<Rounds> {
        if self.kind.signed || by.abs() != 1 {
            return None;
        }
        let rounds = ((n - i) * by).rem_euclid(1 << 32) as u64;
        Some(match self.kind.compare {
            "!=" => Rounds::Number(rounds + u64::from(MOST)),
            _ => Rounds::Endless,
        })
    }

    /// The text of the function `f<k>`.
    pub fn function(&self, k: usize) -> String {
        let ty = if self.kind.signed { "int" } else { "u" };
        let text = |c: Option<u32>, arg: &str| {
            let value = c.map_or(arg.to_string(), |c| format!("{c:#x}u"));
            format!("({ty}){value}")
        };
        let step = match self.kind.step {
            Step::Const(s) => s.to_string(),
            Step::Arg => format!("({ty})d"),
        };
        let (_, before, head) = self.kind.way;
        let change = if self.changes { "e -= i & 1, " } else { "" };
        let (body, result) = BODIES[self.body];
        format!(
            "__attribute__((noinline)) u f{k}(u a, u n, u m, u d)\n{{\nu h = 1u, b = 0u;\n{ty} i = {}, \
             e = {};\n{before}\nfor (; i {} e; {change}i += {step}) {{ {head} {body} }}\n\
             return {result};\n}}\n",
            text(self.first, "a"),
            text(self.bound, "n"),
            self.kind.compare
        )
    }
}

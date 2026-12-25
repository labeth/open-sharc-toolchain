// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Random C functions about memory: loops over a few pointers that often reach the same words,
//! values kept from earlier rounds, work in the test of a loop, bounds in memory that the loop
//! may overwrite, and words that are only read. A pass that keeps a word in a register, moves an
//! access or tests two addresses for meeting has to be right for all of them.

pub mod calling;
pub mod ran;
mod rng;
pub mod waiting;

pub use rng::Rng;

/// Words of the array that every pointer points into, and the one that offset 0 names.
pub const WORDS: u32 = 1 << 12;
pub const MIDDLE: u32 = WORDS / 2;

/// The variables of the data's type; `i` and `j` are integers.
const DATA: [&str; 4] = ["s", "t", "v", "w"];

/// The arrays that only the function itself names, and their size.
pub const OWN: [&str; 2] = ["st", "out"];
pub const OWN_WORDS: u32 = 64;

/// Where counters turn: the ends of `int` and of `unsigned`.
const TURNS: [u32; 4] = [0, 0x7fff_fffe, 0x8000_0000, 0xffff_fff0];

/// The forms of an index: `@` stands for a counter, `C` for a number below 4, `C1` for the next
/// one and `C8` for one far from the others.
const INDEX: [&str; 17] = [
    "C",
    "C",
    "C",
    "C",
    "i",
    "(j < C ? i : j)",
    "@ * C1",
    "@ - C",
    "((@ + C) & 3)",
    "(@ * 3 + C) % 5u",
    "@",
    "@",
    "@ + C",
    "@ + C",
    "@ + C",
    "(i < C ? j : C)",
    "C8",
];

/// One function being written: `T f(P *p, P *q, P *g, int *r, int n, int a, int z)`. `P` is `T`,
/// or a union of four of them with two of twice the size.
struct Writer<'r> {
    rng: &'r mut Rng,
    float: bool,
    /// Whether the pointers are to unions.
    wide: bool,
    /// Counters of the loops around this place.
    counters: Vec<String>,
    loops: usize,
    /// Values loaded before the first loop, enough to fill the registers.
    kept: u64,
    /// The words the function is about, with `@` for a loop's counter: most of its accesses are
    /// to one of these, since a pass acts where the same few words are used again and again.
    places: Vec<String>,
    /// Most operations in a value.
    size: u32,
}

impl Writer<'_> {
    /// The index of a word: `@` stands for a counter.
    fn index(&mut self) -> String {
        let c = self.rng.below(4);
        let form = INDEX[self.rng.below(17) as usize];
        let numbers = [("C1", c + 1), ("C8", 8 * c + 5), ("C", c)];
        let filled = numbers.iter();
        filled.fold(form.into(), |s: String, (n, x)| {
            s.replace(n, &x.to_string())
        })
    }

    fn place(&mut self) -> String {
        if self.rng.once_in(5) {
            let own = self.rng.pick(&OWN);
            return format!("{own}[({}) & {}]", self.index(), OWN_WORDS - 1);
        }
        let base = self.rng.pick(&["p", "p", "q", "q", "g"]);
        let at = match self.rng.below(3) {
            0 => "0".into(),
            _ => self.index(),
        };
        let part = match self.wide {
            true => self
                .rng
                .pick(&[".i[0]", ".i[1]", ".i[2]", ".i[3]", ".d[0]", ".d[1]"]),
            false => "",
        };
        format!("{base}[{at}]{part}")
    }

    /// A word of memory of the data's type.
    fn word(&mut self) -> String {
        let place = match self.rng.once_in(8) {
            true => self.place(),
            false => self.places[self.rng.below(self.places.len() as u64) as usize].clone(),
        };
        let at = self.rng.below(self.counters.len().max(1) as u64) as usize;
        place.replace('@', self.counters.get(at).map_or("i", |k| k))
    }

    fn constant(&mut self) -> String {
        let c = self.rng.below(7);
        match self.float {
            true => format!("{c}.{}f", self.rng.pick(&["0", "5", "25"])),
            false => c.to_string(),
        }
    }

    /// A value without an operation.
    fn operand(&mut self) -> String {
        match self.rng.below(8) {
            0..=3 => self.word(),
            4 => self.constant(),
            5 if self.kept > 0 => format!("k{}", self.rng.below(self.kept)),
            _ => self.rng.pick(&DATA).into(),
        }
    }

    fn value(&mut self, depth: u32) -> String {
        if depth == 0 || self.rng.once_in(3) {
            return self.operand();
        }
        let (x, y) = (self.value(depth - 1), self.value(depth - 1));
        match self.rng.below(6) {
            0 => format!("({x} - {y})"),
            1 => format!("({x} * {})", self.constant()),
            2 => format!("({} ? {x} : {y})", self.condition()),
            _ => format!("({x} + {y})"),
        }
    }

    fn condition(&mut self) -> String {
        let cmp = self.rng.pick(&["<", ">", "==", "!=", "<=", ">="]);
        match self.rng.below(5) {
            0 => format!("i {cmp} {}", self.rng.below(6)),
            1 if !self.counters.is_empty() => {
                format!("({} & a) != 0", self.counters[self.counters.len() - 1])
            }
            2 => format!("a {cmp} j"),
            _ => format!("{} {cmp} {}", self.value(0), self.value(0)),
        }
    }

    /// The assignment of kind `k`: to a word, a variable or an index.
    fn assignment(&mut self, k: u64) -> String {
        match k {
            0..=4 => format!("{} = {};\n", self.word(), self.value(self.size)),
            5 | 6 => format!("{} += {};\n", self.word(), self.value(1)),
            7..=9 => format!("{} = {};\n", self.rng.pick(&DATA), self.value(self.size)),
            10 => {
                let from = ["r[1] & 7", "j", "(i * 5 + 1) & 7", "a & 7"];
                format!("i = {};\n", self.rng.pick(&from))
            }
            _ => self.next_index(),
        }
    }

    /// One statement, with at most `depth` loops or branches in it.
    fn statement(&mut self, depth: u32) -> String {
        let inside = !self.counters.is_empty();
        match self.rng.below(16) {
            k @ 0..=11 => self.assignment(k),
            12 if inside => format!("{}++;\n", self.rng.pick(&["p", "q", "g"])),
            13 if inside && depth > 0 => {
                let leave = self.rng.pick(&["break;", "continue;"]);
                format!("if ({}) {leave}\n", self.condition())
            }
            12..=15 if depth > 0 => self.branch_or_loop(depth - 1),
            _ => format!("{} = {};\n", self.word(), self.rng.pick(&DATA)),
        }
    }

    /// `j` keeps the index of the round before, `i` gets a new one: any small number, or one of
    /// the far indices of [`Writer::index`].
    fn next_index(&mut self) -> String {
        match (self.rng.below(3), self.counters.last()) {
            (0, _) | (_, None) => "j = i; i = r[2] & 7;\n".into(),
            (_, Some(k)) => {
                let by = self.rng.pick(&["", " * 3", " + a"]);
                format!("j = i; i = (({k}{by}) & 3) * 8 + 5;\n")
            }
        }
    }

    fn inner_loop(&mut self, depth: u32) -> String {
        match self.rng.below(8) {
            0 | 1 => self.turning(depth),
            2 => self.running(),
            3 => self.two_running(),
            4 => self.filling(),
            5 => self.choosing(),
            _ => self.counted(depth),
        }
    }

    fn branch_or_loop(&mut self, depth: u32) -> String {
        if self.counters.len() < 2 && self.rng.once_in(2) {
            return self.inner_loop(depth);
        }
        let then = self.block(depth, 3);
        let other = match self.rng.below(2) {
            0 => format!(" else {{\n{}}}", self.block(depth, 2)),
            _ => String::new(),
        };
        format!("if ({}) {{\n{then}}}{other}\n", self.condition())
    }

    fn block(&mut self, depth: u32, most: u64) -> String {
        let n = 1 + self.rng.below(most);
        (0..n).map(|_| self.statement(depth)).collect()
    }

    /// A counted loop; its test may write, and its bound may be a word of memory.
    fn counted(&mut self, depth: u32) -> String {
        let k = self.counter();
        let bound = self.rng.pick(&["n", "n", "n", "a", "*r", "r[3]", "8", "3"]);
        let step = self.rng.pick(&["1", "1", "1", "2"]);
        self.counters.push(k.clone());
        let work = match self.rng.below(5) {
            0 => format!("{} = {}, ", self.word(), self.value(1)),
            1 => {
                let on = self.rng.pick(&["p", "q"]);
                format!("{} += {}, {on}++, ", self.word(), self.value(0))
            }
            _ => String::new(),
        };
        let body = self.block(depth, 4);
        self.counters.pop();
        match self.rng.below(6) {
            0 => {
                format!("{k} = 0;\ndo {{\n{body}{k} += {step};\n}} while ({work}{k} < {bound});\n")
            }
            1 => format!("for ({k} = {bound}; {work}{k} > 0; {k} -= {step}) {{\n{body}}}\n"),
            _ => format!("for ({k} = 0; {work}{k} < {bound}; {k} += {step}) {{\n{body}}}\n"),
        }
    }

    /// A new counter of rounds.
    fn counter(&mut self) -> String {
        self.loops += 1;
        format!("c{}", self.loops - 1)
    }

    /// A loop whose own counter starts near an end of its type, or goes on to one; it leaves
    /// after a few rounds, before an `int` could overflow.
    fn turning(&mut self, depth: u32) -> String {
        let (k, most) = (self.counter(), 1 + self.rng.below(6));
        self.counters.push(k.clone());
        let body = self.block(depth, 3);
        self.counters.pop();
        if self.rng.once_in(2) {
            let from = TURNS[self.rng.below(4) as usize].wrapping_sub(self.rng.below(4) as u32);
            let (to, cmp) = (
                from.wrapping_add(most as u32),
                self.rng.pick(&["<", "!=", "<="]),
            );
            return format!(
                "{k} = 0;\nfor (unsigned u = {from}u; u {cmp} {to}u; u++) {{\n{body}\
                 if (++{k} > {most}) break;\n}}\n"
            );
        }
        let (test, step) = match self.rng.below(4) {
            0 => ("e >= z", "e--"),
            1 => ("e != z", "e++"),
            2 => ("e < z", "e++"),
            _ => ("e <= z", "e++"),
        };
        format!(
            "{k} = 0;\nfor (int e = a; {test}; {step}) {{\nif ({k} == {most}) break;\n{body}\
             {k}++;\n}}\n"
        )
    }

    /// How `x` takes up the next word of a window.
    fn gathering(&mut self, x: &str, c: &str) -> String {
        match self.rng.below(4) {
            0 => format!("{x} = {x} * {c} + *x"),
            1 => format!("{x} = {x} < *x ? *x : {x}"),
            2 => format!("{x} += *x * *x"),
            _ => format!("{x} += *x"),
        }
    }

    /// The head of a loop over the words of a window.
    fn window_loop(&mut self) -> String {
        let from = TURNS[self.rng.below(4) as usize].wrapping_sub(self.rng.below(9) as u32);
        let rounds = 1 + self.rng.below(20) as u32;
        match self.rng.below(3) {
            0 => format!(
                "for (unsigned u = {from}u; u < {}u; u++)",
                from.wrapping_add(rounds)
            ),
            1 => "for (int u = 0; u < n; u++)".into(),
            _ => format!("for (int u = 0; u < {rounds}; u++)"),
        }
    }

    /// A value that runs through an inner loop over a window of words and is kept in memory
    /// from one round of the outer loop to the next: a sum, a filter or a maximum.
    fn running(&mut self) -> String {
        let (k, home) = (self.counter(), self.place_of_round());
        let own = self.rng.once_in(4).then(|| self.own_window());
        let (base, by) = (self.rng.pick(&["p", "q", "g"]), self.rng.below(3));
        let part = if self.wide { ".i[1]" } else { "" };
        let (x, c) = (self.rng.pick(&DATA), self.constant());
        let (step, inner) = (self.gathering(x, &c), self.window_loop());
        let bound = self.rng.pick(&["n", "n", "r[3]", "3"]);
        let window = match self.rng.once_in(4) {
            true => format!("{base}[(r[{k}] & 7) * 4]"),
            false => format!("{base}[{k} * {by}]"),
        };
        let (home, window) = own.unwrap_or((home, window + part));
        let window = window.replace('@', &k);
        let after = match self.rng.below(3) {
            0 => "if (++r[1] >= a) r[2]++;\n".to_string(),
            _ => String::new(),
        };
        let home = home.replace('@', &k);
        format!(
            "for ({k} = 0; {k} < {bound}; {k}++) {{\n{x} = {home};\nconst T *x = &{window};\n\
             {inner} {{\n{step};\nx++;\n}}\n{home} = {x};\n}}\n{after}"
        )
    }

    /// [`Writer::running`] with two values, a maximum and a sum, over the same words; the values
    /// and the index of the window are in one of the function's own arrays, the words in the other.
    fn two_running(&mut self) -> String {
        let k = self.counter();
        let bound = self.rng.pick(&["n", "3", "r[3]"]);
        let kind = self.rng.pick(&["int", "unsigned"]);
        let (home, rounds) = (self.rng.below(8), 1 + self.rng.below(32));
        let after = self.rng.pick(&["", "if (++r[1] >= a) r[2]++;\n"]);
        format!(
            "for ({k} = 0; {k} < {bound}; {k}++) {{\ns = out[({k} + {home}) & 15];\n\
             t = out[(({k} + {home}) & 15) + 16];\n\
             const T *x = &st[((int)out[({k} & 15) + 32] & 1) * 32];\n\
             for ({kind} u = 0; u < {rounds}; u++) {{\n\
             s = s < x[u] ? x[u] : s;\nt += x[u] * x[u];\n}}\n\
             out[({k} + {home}) & 15] = s;\nout[(({k} + {home}) & 15) + 16] = t;\n}}\n{after}"
        )
    }

    /// A loop that stores at the index of the round before when this round's index is small, and
    /// reads a word that lies past the small ones.
    fn choosing(&mut self) -> String {
        let (k, small) = (self.counter(), 1 + self.rng.below(4));
        let from = self.rng.pick(&["r[KK & 3]", "(KK * 5 + 3)", "(a - KK)"]);
        let from = from.replace("KK", &k);
        let base = self.rng.pick(&["p", "q", "st"]);
        let part = match self.wide && base != "st" {
            true => ".i[1]",
            false => "",
        };
        let (far, new) = (small + self.rng.below(3), self.value(0));
        format!(
            "j = 0;\nfor ({k} = 0; {k} < n; {k}++) {{\ni = {from} & 7;\n\
             {base}[i < {small} ? j : 0]{part} = {new};\ns += {base}[{far}]{part};\nj = i;\n}}\n"
        )
    }

    /// Rows of words in a loop whose bound is a word of memory, which a row may reach.
    fn rows(&mut self) -> String {
        let k = self.counter();
        self.counters.push(k.clone());
        let row = self.filling();
        self.counters.pop();
        format!("for ({k} = 0; {k} < *r; {k}++) {{\nif ({k} == 9) break;\n{row}}}\n")
    }

    /// A loop that writes a row of words, and its counter's last value as the index of one more.
    fn filling(&mut self) -> String {
        let k = self.counter();
        let base = self.rng.pick(&["p", "q", "g"]);
        let part = if self.wide { ".i[2]" } else { "" };
        let bound = self.rng.pick(&["n", "a", "3"]);
        let (each, last) = (self.value(1), self.value(1));
        format!(
            "for ({k} = 0; {k} < {bound}; {k}++) {base}[{k}]{part} = {each};\n\
             {base}[{k}]{part} = {last};\n"
        )
    }

    /// A loop with a state of two words: every way through a round writes the new one, then the
    /// old one is read and becomes the new.
    fn stepping(&mut self) -> String {
        let k = self.counter();
        let part = if self.wide { ".i[3]" } else { "" };
        let mut home = || {
            let base = self.rng.pick(&["p", "q", "g", "st"]);
            let part = if base == "st" { "" } else { part };
            format!("{base}[{}]{part}", self.rng.below(3))
        };
        let (new, old) = (home(), home());
        self.counters.push(k.clone());
        let (cond, one, other) = (self.condition(), self.value(1), self.value(1));
        let more = self.block(0, 2);
        self.counters.pop();
        let x = self.rng.pick(&DATA);
        format!(
            "for ({k} = 0; {k} < n; {k}++) {{\nif ({cond}) {new} = {one};\nelse {new} = {other};\n\
             {x} += {old};\n{old} = {new};\n{more}}}\n"
        )
    }

    /// The windows of [`Writer::running`] in one of the function's own arrays, at an index from
    /// the other one, where the kept value is too.
    fn own_window(&mut self) -> (String, String) {
        let (home, from) = (self.rng.below(9), 8 + self.rng.below(30));
        (
            format!("out[@ + {home}]"),
            format!("st[((int)out[@ + {from}] & 7) * 4]"),
        )
    }

    /// A word that moves with the round of a loop.
    fn place_of_round(&mut self) -> String {
        let (base, c) = (self.rng.pick(&["p", "q", "g"]), self.rng.below(9));
        let part = if self.wide { ".i[0]" } else { "" };
        format!("{base}[@ + {c}]{part}")
    }

    /// The loads of the kept values, and the stores of a few of them at the end.
    fn keep(&mut self) -> (String, String) {
        let (mut before, mut after) = (String::new(), String::new());
        let from = if self.wide {
            "st"
        } else {
            self.rng.pick(&["p", "st"])
        };
        let stored = self.rng.once_in(2);
        for k in 0..self.kept {
            before += &format!("T k{k} = {from}[{k}];\n");
            if stored && self.rng.once_in(5) {
                after += &format!("{from}[{k}] = k{k};\n");
            }
        }
        (before, after)
    }

    /// A loop that uses every kept value and changes one or two of them.
    fn crowded(&mut self) -> String {
        let sum: Vec<String> = (0..self.kept).map(|k| format!("k{k}")).collect();
        let (x, y) = (self.rng.below(self.kept), self.rng.below(self.kept));
        self.counters.push("c9".into());
        let (cond, place) = (self.condition(), self.word());
        self.counters.pop();
        format!(
            "for (int c9 = 0; c9 < n; c9++) {{\ns = {};\nif ({cond}) {place} = s - k{x};\n\
             if (c9 & 1) k{y} = t;\nk{x} = s;\n}}\n",
            sum.join(" + ")
        )
    }

    fn main_loop(&mut self, depth: u32) -> String {
        match self.rng.below(12) {
            0 => self.turning(depth),
            1 => self.running(),
            2 => self.stepping(),
            3 => self.two_running(),
            4 => self.choosing(),
            5 => self.rows(),
            _ => self.counted(depth),
        }
    }

    /// The statements of the function: a loop, often with something before and after it.
    fn body(&mut self, depth: u32) -> String {
        let mut body = String::new();
        if self.rng.once_in(3) {
            body += &self.block(0, 2);
        }
        if self.kept > 0 {
            body += &self.crowded();
        }
        body += &self.main_loop(depth);
        if self.rng.once_in(3) {
            body += &self.block(0, 2);
        }
        body
    }
}

/// The types of the data and of what the pointers point to.
fn types(float: bool, wide: bool) -> String {
    let data = if float { "float" } else { "int" };
    let elements = if wide {
        "union { T i[4]; long long d[2]; }"
    } else {
        "T"
    };
    format!("typedef {data} T;\ntypedef {elements} P;\n")
}

/// The C of function number `seed`: `f(p, q, g, r, n, a)`.
pub fn function(seed: u64) -> String {
    let rng = &mut Rng::new(seed);
    let kept = if rng.once_in(5) { 14 + rng.below(8) } else { 0 };
    let wide = rng.once_in(6);
    let float = !wide && rng.once_in(2);
    let size = 1 + rng.below(2) as u32;
    let depth = rng.below(3) as u32;
    let mut w = Writer {
        rng,
        float,
        wide,
        counters: Vec::new(),
        loops: 0,
        kept,
        places: Vec::new(),
        size,
    };
    let about = 2 + w.rng.below(3);
    w.places = (0..about).map(|_| w.place()).collect();
    let (before, after) = w.keep();
    let body = w.body(depth);
    let counters: Vec<String> = (0..w.loops).map(|k| format!("c{k} = 0")).collect();
    format!(
        "{}T st[{OWN_WORDS}], out[{OWN_WORDS}];\n\
         T f(P *p, P *q, P *g, int *r, int n, int a, int z)\n{{\n\
         T s = 0, t = 1, v = 2, w = 3;\nint i = 0, j = 1;\nint {};\n{before}{body}{after}\
         return s + t + v + w + i + j;\n}}\n",
        types(float, wide),
        counters.join(", ")
    )
}

/// One call: where `p`, `q`, `g` and `r` point (words from the middle of the array), `n`, `a`,
/// `z`, and what the array holds.
#[derive(Debug, Clone, Copy)]
pub struct Call {
    pub places: [i32; 4],
    pub n: i32,
    pub a: i32,
    pub z: i32,
    pub fill: u64,
}

/// Calls for function `seed`: pointers apart, equal, and a few words from each other; at even
/// words for one with double words (`wide`).
pub fn calls(seed: u64, wide: bool) -> Vec<Call> {
    let mut rng = Rng::new(seed ^ 0xCA11);
    let mut near = |spread: u64| rng.below(2 * spread + 1) as i32 - spread as i32;
    (0..10)
        .map(|k| {
            let places = match k {
                0 => [0, 300, 600, 900],
                1 => [0, 0, 0, 900],
                _ => [near(3), near(3 + 2 * k as u64), near(9), near(4)],
            };
            Call {
                places: places.map(|p| if wide { p & !1 } else { p }),
                n: [5, 0, 1, 2, 9, 3, 8, 1, 4, 17][k],
                a: near(2) + 3,
                z: [i32::MAX, i32::MIN, 3, 7, i32::MAX - 1][k % 5],
                fill: k as u64,
            }
        })
        .collect()
}

/// The small numbers that the array holds around the places of call `c`, and the function's own
/// arrays from their first word.
pub fn contents(float: bool, c: &Call) -> (Vec<(u32, u32)>, Vec<u32>) {
    let mut rng = Rng::new(c.fill + 77);
    let mut words: Vec<i32> = c.places.iter().flat_map(|p| p - 24..p + 48).collect();
    words.sort_unstable();
    words.dedup();
    let counts = c.places[3]..c.places[3] + 4;
    let value = |k: i32, x: u32| match float && !counts.contains(&k) {
        true => (x as f32 * 0.5).to_bits(),
        false => x,
    };
    let mut number = |k: i32| {
        let most = if rng.below(8) == 0 { 40 } else { 9 };
        let most = if counts.contains(&k) { 9 } else { most };
        value(k, rng.below(most) as u32)
    };
    let at = |k: i32| MIDDLE.wrapping_add_signed(k);
    let shared = words.into_iter().map(|k| (at(k), number(k))).collect();
    (shared, (0..OWN_WORDS).map(|_| number(i32::MAX)).collect())
}

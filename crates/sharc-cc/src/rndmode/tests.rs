// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The claims [`super`] rests on, against `sir::arith`; the cut against all cuts of small
//! networks; the shapes of placed code.

use super::cut::{Net, NEVER};
use sir::arith::{self, FMode, Round};

struct Rng(u64);

impl Rng {
    // TRLC-LINKS: REQ-TC-1541
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    // TRLC-LINKS: REQ-TC-1541
    /// A 32-bit float pattern in 40 bits: any bits, near the range's ends, or special.
    fn narrow(&mut self) -> u64 {
        let special = [
            0,
            0x8000_0000,
            0x7F80_0000,
            0xFF80_0000,
            0x7FC0_0001,
            1,
            0x807F_FFFF,
            0x0080_0000,
            0x7F7F_FFFF,
            0x4F00_0000,
            0x3F80_0000,
        ];
        let w = self.next() as u32;
        let bits = match self.next() % 4 {
            0 => special[w as usize % special.len()],
            1 => (w & 0x807F_FFFF) | (120 + (w >> 24) % 16) << 23,
            _ => w,
        };
        if self.next().is_multiple_of(32) {
            return arith::NAN40;
        }
        arith::f32_to_40(bits)
    }
}

const TRIES: usize = 200_000;

// TRLC-LINKS: REQ-TC-1540
/// The operations of [`Class::Exact`] give the same bits in both modes for 32-bit operands.
#[test]
fn exact_operations_do_not_depend_on_the_mode() {
    let (n, w) = (FMode::ABI, FMode::EXT);
    let mut r = Rng(0x1234_5678_9ABC_DEF1);
    for _ in 0..TRIES {
        let (x, y, by) = (r.narrow(), r.narrow(), r.next() as i32 % 300);
        let all = |m: FMode| {
            let b = m.boundary;
            let logb = arith::flogb(x, b);
            let one = [arith::fpass(x, b), arith::fneg(x, b), arith::fabs(x, b)];
            let two = [
                arith::fmin(x, y, b),
                arith::fmax(x, y, b),
                arith::fcopysign(x, y, b),
            ];
            let seeds = [
                arith::frecips(x, b),
                arith::frsqrts(x, b),
                arith::fscalb(x, by, m),
            ];
            (
                one,
                two,
                seeds,
                arith::fmant(x, b),
                logb,
                arith::fcmp(x, y, b),
            )
        };
        assert_eq!(all(n), all(w), "{x:010x} {y:010x} {by}");
    }
}

// TRLC-LINKS: REQ-TC-1540
/// A `float` sum computed in 40 bits and then rounded is another number: it stays in its mode.
#[test]
fn float_addition_depends_on_the_mode() {
    let one = arith::f32_to_40(1.0f32.to_bits());
    let y = arith::f32_to_40(((2f32).powi(-24) + (2f32).powi(-40)).to_bits());
    let once = arith::fadd(one, y, FMode::ABI);
    let twice = arith::frnd(arith::fadd(one, y, FMode::EXT), Round::Nearest);
    assert_ne!(once, twice);
}

// TRLC-LINKS: REQ-TC-1544
/// The operations of `isel::conv::reads_floats` read an operand as `PASS` does.
#[test]
fn float_operations_need_no_pass_before_them() {
    let (m, b) = (FMode::EXT, FMode::EXT.boundary);
    let mut r = Rng(0x0FED_CBA9_8765_4321);
    for _ in 0..TRIES {
        let (x, y) = (r.narrow(), r.next() & arith::NAN40);
        let all = |x: u64| {
            let sums = [
                arith::fadd(x, y, m),
                arith::fsub(x, y, m),
                arith::fsub(y, x, m),
            ];
            let one = [arith::fmul(x, y, m), arith::fneg(x, b), arith::fabs(x, b)];
            let two = [
                arith::fmin(x, y, b),
                arith::fmin(y, x, b),
                arith::fmax(x, y, b),
                arith::fmax(y, x, b),
            ];
            (sums, one, two, arith::fcmp(x, y, b), arith::fcmp(y, x, b))
        };
        assert_eq!(all(x), all(arith::fpass(x, b)), "{x:010x} {y:010x}");
    }
}

// TRLC-LINKS: REQ-TC-1540
/// The capacity between the two sides.
fn weight(joins: &[(usize, usize, u64)], side: &dyn Fn(usize) -> bool) -> u64 {
    let across = |j: &&(usize, usize, u64)| side(j.0) != side(j.1);
    joins.iter().filter(across).map(|j| j.2).sum()
}

// TRLC-LINKS: REQ-TC-1540
/// On random networks the cut found is as cheap as the cheapest of all, and no smaller sink
/// side is.
#[test]
fn the_cut_is_a_cheapest_one() {
    let mut r = Rng(99);
    for _ in 0..500 {
        let n = 2 + (r.next() % 7) as usize;
        let mut pick = |k: u64| r.next() % k;
        let joins: Vec<(usize, usize, u64)> = (0..2 * n)
            .map(|_| {
                (
                    pick(n as u64) as usize,
                    pick(n as u64) as usize,
                    1 + pick(9),
                )
            })
            .filter(|j| j.0 != j.1)
            .collect();
        let mut net = Net::new(n);
        joins.iter().for_each(|j| net.join(j.0, j.1, j.2));
        let got = net.sink_side(0, 1).unwrap();
        assert!(got[1] && !got[0]);
        let cuts = (0..1u32 << n).filter(|c| c & 3 == 2);
        let best = cuts
            .map(|c| (weight(&joins, &|k| c >> k & 1 == 1), c.count_ones()))
            .min()
            .unwrap();
        let size = got.iter().filter(|s| **s).count() as u32;
        assert_eq!((weight(&joins, &|k| got[k]), size), best, "{joins:?}");
    }
    let mut net = Net::new(2);
    net.join(0, 1, NEVER);
    assert!(net.sink_side(0, 1).is_none());
}

// TRLC-LINKS: REQ-TC-1540
/// The function `f` of the C source, compiled for both CPUs.
fn listing(body: &str) -> Vec<String> {
    let src = format!("float a[9], b[9]; __f40 x[9], y[9]; void g(void);\n{body}");
    let cpus = [
        sharc_isa::target::Cpu::Adsp2146x,
        sharc_isa::target::Cpu::Adsp2156x,
    ];
    let build = |cpu| {
        let o = crate::driver::Opts {
            cpu,
            ..Default::default()
        };
        crate::driver::to_asm(&src, "t.c", &o).unwrap()
    };
    cpus.into_iter().map(build).collect()
}

// TRLC-LINKS: REQ-TC-1540
fn switches(asm: &str) -> usize {
    asm.matches("MODE1 0x10000").count()
}

// TRLC-LINKS: REQ-TC-1542
/// Straight code whose float and 40-bit operations alternate without depending on each other
/// takes one window.
#[test]
fn alternating_operations_are_grouped() {
    let body = "void f(void) { float s = a[0] * b[0]; __f40 u = x[0] * y[0];
        float t = a[1] + b[1]; __f40 v = x[1] + y[1];
        float r = a[2] - b[2]; __f40 w = x[2] - y[2];
        a[3] = s; x[3] = u; a[4] = t; x[4] = v; a[5] = r; x[5] = w; }";
    for asm in listing(body) {
        assert_eq!(switches(&asm), 2, "{asm}");
    }
}

// TRLC-LINKS: REQ-TC-1540
/// A function of 40-bit operations over branches and loops switches at its entry and exit only,
/// and around a call.
#[test]
fn forty_bit_code_switches_at_its_borders() {
    let body = "__f40 f(int n, __f40 s) { for (int i = 0; i < n; i++) { if (s < x[i]) s = s * y[i];
        else s = s + y[i]; for (int k = 0; k < i; k++) s = s * x[k] + y[k]; } return s * s; }";
    for asm in listing(body) {
        assert_eq!(switches(&asm), 2, "{asm}");
    }
    let body = "void f(void) { x[0] = x[0] * y[0]; x[1] = x[0] + y[1]; g(); x[2] = x[1] * y[2]; }";
    for asm in listing(body) {
        assert_eq!(switches(&asm), 4, "{asm}");
    }
}

// TRLC-LINKS: REQ-TC-1543
/// A function that reads MODE1 itself (system register 0) keeps one window per group of operations.
#[test]
fn a_function_that_reads_mode1_keeps_its_windows() {
    let body = "int f(int n) { __f40 s = x[0]; for (int i = 0; i < n; i++) s = s * x[1] + y[1];
        x[2] = s; return (int)__builtin_sysreg_read(0); }";
    for asm in listing(body) {
        let lines: Vec<&str> = asm.lines().map(str::trim).collect();
        let start = lines.iter().position(|l| l.contains(", DO ")).unwrap();
        assert!(
            lines[start..]
                .iter()
                .any(|l| l.contains("CLR MODE1 0x10000")),
            "{asm}"
        );
    }
}

// TRLC-LINKS: REQ-TC-1540
/// One `float` arm in a loop of 40-bit operations: the switches stand in the arm.
#[test]
fn a_branch_keeps_its_switches_to_itself() {
    let body = "void f(int n) { __f40 s = 0.0w; float t = 1.0f; for (int i = 0; i < n; i++) {
        s = s * 0.9w + (__f40)a[i]; if (i == 5) { t = t * a[i]; t = t + b[i]; } }
        x[2] = s; a[0] = t; }";
    for asm in listing(body) {
        let lines: Vec<&str> = asm.lines().map(str::trim).collect();
        let from = lines.iter().position(|l| l.contains(", DO ")).unwrap();
        let switch = |l: &&str| l.contains("MODE1 0x10000");
        let k = from + lines[from..].iter().position(switch).unwrap();
        assert!(lines[k].starts_with("BIT SET"), "{asm}");
        assert!(lines[from..k].iter().any(|l| l.contains("JUMP")), "{asm}");
    }
}

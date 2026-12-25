// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! An interrupt changes nothing in the code that it interrupts (docs/abi.md "Interrupt
//! handlers"), on both processors: programs that compare each result with the one computed
//! without an interrupt, at many moments, and every register compared around one interrupt.

mod simrun;

use sharc::{NullBus, Sharc};
use sharc_cc::driver::{parse_args, Opts};

const TIMER_H: &str = include_str!("interrupts/timer.h");
const PROGRAMS: [(&str, &str); 7] = [
    ("division", include_str!("interrupts/division.c")),
    ("wide_few", include_str!("interrupts/wide_few.c")),
    ("wide_many", include_str!("interrupts/wide_many.c")),
    ("sum", include_str!("interrupts/sum.c")),
    ("ring", include_str!("interrupts/ring.c")),
    ("simd", include_str!("interrupts/simd.c")),
    ("wide_memory", include_str!("interrupts/wide_memory.c")),
];
const CPUS: [&str; 2] = ["-mcpu=adsp-2146x", "-mcpu=adsp-2156x"];
/// The timer's periods: primes, so that the interrupts wander through the loops.
const PERIODS: [u32; 6] = [1009, 1117, 1223, 1327, 1433, 1543];

fn options(flags: &[&str]) -> Opts {
    let args = ["-S", "x.c"].iter().chain(flags);
    parse_args(&args.map(|s| s.to_string()).collect::<Vec<_>>()).unwrap()
}

/// `result` and `ticks` of a program that the timer interrupts every `period` cycles.
fn run(program: &str, flags: &[&str], period: u32) -> (u32, u32) {
    let source = format!("{TIMER_H}{program}").replace('@', &period.to_string());
    let sources = [("x.c", source.as_str())];
    let (_, _, s, exe) = simrun::run_c_program_opts(&sources, &options(flags)).unwrap();
    let word = |n: &str| {
        let at = exe.symbols.iter().find(|x| x.name == n).unwrap().value;
        s.read_dm32(at).unwrap()
    };
    (word("_result"), word("_ticks"))
}

// TRLC-LINKS: REQ-TC-1623
#[test]
fn no_result_depends_on_the_moment_of_an_interrupt() {
    let builds = CPUS.iter().flat_map(|c| [["-O2", c], ["-Os", c]]);
    let all = PROGRAMS
        .iter()
        .flat_map(|p| builds.clone().map(move |b| (p, b)));
    let wrong: Vec<String> = all
        .filter_map(|(program, build)| changed_results(program, &build))
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// How often an interrupt changed a result of the program `name` built with `build`, if one did.
fn changed_results((name, program): &(&str, &str), build: &[&str]) -> Option<String> {
    let mut flags = build.to_vec();
    if *name == "simd" {
        flags.push("-ffast-math"); // a sum becomes SIMD code when its order is free
    }
    let runs = PERIODS.map(|p| run(program, &flags, p));
    let sum = |f: fn(&(u32, u32)) -> u32| runs.iter().map(f).sum::<u32>();
    let (changed, ticks) = (sum(|r| r.0), sum(|r| r.1));
    assert!(ticks > 150, "{name} {flags:?}: {ticks} interrupts");
    (changed != 0).then(|| format!("{name} {flags:?}: {changed} of {ticks}"))
}

/// A handler for the dispatcher that changes every register an ordinary function may change.
const TRASH: &str = r#"
#include <sharc.h>
int ticks, w[10];
void trash(void)
{
    int a = w[0], b = w[1], c = w[2], d = w[3], e = w[4];
    int f = w[5], g = w[6], h = w[7], i = w[8], j = w[9];
    ticks++;
    asm("PX1 = 1; PX2 = 2; USTAT1 = 3; USTAT2 = 4; USTAT3 = 5; USTAT4 = 6;\n"
        "B4 = 7; B12 = 8; B13 = 9; M4 = 10; M12 = 11;\n"
        "R0 = I0; B0 = 12; I0 = R0; R0 = I1; B1 = 13; I1 = R0; R0 = I2; B2 = 14; I2 = R0;\n"
        "R0 = I3; B3 = 15; I3 = R0; R0 = I5; B5 = 16; I5 = R0; R0 = I8; B8 = 17; I8 = R0;\n"
        "R0 = I9; B9 = 18; I9 = R0; R0 = I10; B10 = 19; I10 = R0; R0 = I11; B11 = 20; I11 = R0;\n"
        "R0 = I14; B14 = 21; I14 = R0; R0 = I15; B15 = 22; I15 = R0;\n"
        "R0 = 0x7FFFFFFF; R1 = R0; R2 = R0; R4 = R0; R8 = R0; R12 = R0;\n"
        "S0 = R0; S1 = R0; S2 = R0; S3 = R0; S4 = R0; S5 = R0; S6 = R0; S7 = R0;\n"
        "S8 = R0; S9 = R0; S10 = R0; S11 = R0; S12 = R0; S13 = R0; S14 = R0; S15 = R0;\n"
        "BIT SET MODE1 0x200000; NOP; MRF = R0 * R1 (SSI); MRB = R0 * R1 (SSI); R0 = R0 + R1;\n"
        "F0 = F1 * F2; BIT CLR MODE1 0x200000; NOP;"
        : : : "R0", "R1", "R2", "R4", "R8", "R12", "I4", "I12", "I13", "M4", "M12", "MRF", "MRB");
    w[0] = b ^ c, w[1] = c + d, w[2] = d ^ e, w[3] = e + f, w[4] = f ^ g;
    w[5] = g + h, w[6] = h ^ i, w[7] = i + j, w[8] = j ^ a, w[9] = a + b;
}
int main(void)
{
    sharc_install_isr(TIMER, trash);
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 22);
    asm(".global _spin; _spin: NOP; NOP; JUMP _spin;");
    return 0;
}
"#;

/// Handlers that stand in the vector themselves, with many values, sums of products, 40-bit
/// arithmetic and a USTAT register.
const OWN: &str = r#"
#include <sharc.h>
#include <stdfix.h>
int ticks, w[10];
volatile _Fract x = 0.5r, y = 0.5r;
volatile float p = 1.5f, q = 0.3f;
__attribute__((interrupt KIND)) void own(void)
{
    int a = w[0], b = w[1], c = w[2], d = w[3], e = w[4];
    int f = w[5], g = w[6], h = w[7], i = w[8], j = w[9];
    _Accum s = 0;
    ticks++;
    for (int k = 0; k < 9; k++)
        s = __builtin_mac(s, x, y);
    x = __builtin_acc_sat_fract(s);
    __f40 z = (__f40)p * (__f40)q;
    p = (float)(z + (__f40)1.0f);
    __builtin_sysreg_write(SYSREG_USTAT1, 5);
    w[0] = b ^ c, w[1] = c + d, w[2] = d ^ e, w[3] = e + f, w[4] = f ^ g;
    w[5] = g + h, w[6] = h ^ i, w[7] = i + j, w[8] = j ^ a, w[9] = a + b;
}
int main(void)
{
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 22);
    asm(".global _spin; _spin: NOP; NOP; JUMP _spin;");
    return 0;
}
"#;

/// A program that waits at `_spin`.
struct Waiting {
    s: Sharc,
    symbol: Box<dyn Fn(&str) -> u32>,
    timer: u32,
    /// The bit of the timer's interrupt of high priority.
    high_timer: u32,
}

impl Waiting {
    /// `source` built for `cpu`, run from reset to `_spin`.
    fn new(source: &str, cpu: &str) -> Waiting {
        let plus = cpu.ends_with("2156x");
        let (timer, high_timer) = if plus { (22, 11) } else { (32, 4) };
        let o = options(&["-O2", cpu]);
        let source = source
            .replace("HIGH", &high_timer.to_string())
            .replace("TIMER", &timer.to_string());
        let asm = sharc_cc::driver::to_asm(&source, "x.c", &o).unwrap();
        let object = sharc_cc::driver::assemble(&asm, "x.c", &o).unwrap();
        let linked = sharc_cc::driver::link(vec![("x.c".into(), object)], &o);
        let exe = linked.unwrap().exe;
        let s = simrun::load(&exe).unwrap();
        let find = move |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
        let symbol = Box::new(find);
        let mut w = Waiting {
            s,
            symbol,
            timer,
            high_timer,
        };
        w.s.core.pc = (w.symbol)("_start");
        w.until(|w| w.s.core.pc == (w.symbol)("_spin"));
        w
    }

    /// The timer's vector jumps straight to `handler`.
    fn put_in_vector(&mut self, handler: &str, cpu: &str) {
        let code = format!(
            ".section .text;\nJUMP {:#X}; NOP; NOP; NOP;",
            (self.symbol)(handler)
        );
        let o = options(&["-O2", cpu]);
        let object = sharc_cc::driver::assemble(&code, "v.s", &o).unwrap();
        let text = object.sections.iter().find(|x| x.name == ".text").unwrap();
        let vector = (self.symbol)("__sharc_ivt") + 4 * self.timer;
        self.s.load_pm48(vector, &text.data).unwrap();
    }

    /// Runs until `done`; the cycles that took.
    fn until(&mut self, mut done: impl FnMut(&Waiting) -> bool) -> u32 {
        let mut cycles = 0;
        for _ in 0..200_000 {
            if done(self) {
                return cycles;
            }
            cycles += self.s.step(&mut NullBus).unwrap();
        }
        panic!("the program is still at {:#x}", self.s.core.pc);
    }

    /// Values that no register has by chance, all bits of each in use.
    fn fill(&mut self) {
        let c = &mut self.s.core;
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for pe in &mut c.pe {
            pe.r = pe.r.map(|_| next() >> 24);
            pe.stky = next() as u32 & 0x3FF;
            pe.mr = pe
                .mr
                .map(|_| (u128::from(next()) << 16 | 0x226) & ((1 << 80) - 1));
        }
        for n in (0..16).filter(|n| *n != 6 && *n != 7) {
            c.dag.i[n] = next() as u32 >> 13;
            c.dag.b[n] = next() as u32 >> 13;
            c.dag.l[n] = 1 + (next() as u32 >> 20);
        }
        for n in [0, 1, 2, 3, 4, 8, 9, 10, 11, 12] {
            c.dag.m[n] = next() as u32 >> 13;
        }
        c.px = next();
        c.ustat = c.ustat.map(|_| next() as u32);
    }

    /// Every register that a program can see, by name.
    fn registers(&self) -> Vec<(String, u128)> {
        let c = &self.s.core;
        let mut out = Vec::new();
        let mut put = |name: &str, values: &[u128]| {
            let named = values.iter().enumerate();
            out.extend(named.map(|(n, v)| (format!("{name}{n}"), *v)));
        };
        for (pe, [r, mr, astat, stky]) in c.pe.iter().zip([
            ["R", "MR", "ASTATx", "STKYx"],
            ["S", "MS", "ASTATy", "STKYy"],
        ]) {
            put(r, &pe.r.map(u128::from));
            put(mr, &pe.mr);
            put(astat, &[pe.astat.into()]);
            put(stky, &[(pe.stky & 0x3FF).into()]);
        }
        for (name, bank) in [
            ("I", &c.dag.i),
            ("M", &c.dag.m),
            ("L", &c.dag.l),
            ("B", &c.dag.b),
        ] {
            put(name, &bank.map(u128::from));
        }
        put("PX", &[c.px.into()]);
        put("USTAT", &c.ustat.map(u128::from));
        put("MODE1", &[c.mode1.into()]);
        put("stack", &[c.pcstkp.into(), c.lsp as u128, c.ssp as u128]);
        out
    }

    /// One interrupt from its vector to its return; the cycles that took.
    fn interrupt(&mut self) -> u32 {
        self.s.core.irptl |= 1 << 22;
        self.until(|w| !w.s.core.isr.is_empty());
        self.until(|w| w.s.core.isr.is_empty())
    }

    /// An interrupt, and another one of a higher priority `after` cycles later.
    fn nested(&mut self, after: u32) {
        self.s.core.irptl |= 1 << 22;
        self.until(|w| !w.s.core.isr.is_empty());
        let mut cycles = 0;
        while cycles < after {
            cycles += self.s.step(&mut NullBus).unwrap();
        }
        assert_eq!(self.s.core.isr.len(), 1, "the first one has returned");
        self.s.core.irptl |= 1 << self.high_timer;
        self.until(|w| w.s.core.isr.len() == 2);
        self.until(|w| w.s.core.isr.is_empty());
    }

    /// The registers that one interrupt of the program changes.
    fn changed(&mut self) -> Vec<String> {
        self.changed_by(|w| {
            w.interrupt();
        })
    }

    /// The registers that `interrupts` change.
    fn changed_by(&mut self, interrupts: impl Fn(&mut Waiting)) -> Vec<String> {
        self.fill();
        let before = self.registers();
        interrupts(self);
        // The mode that the handler puts back takes effect an instruction later (PGR 4-40).
        let mut steps = 0;
        self.until(|_| {
            steps += 1;
            steps > 4
        });
        let after = self.registers();
        assert_ne!(self.s.read_dm32((self.symbol)("_ticks")), Some(0));
        let pairs = before.into_iter().zip(after).filter(|(b, a)| b != a);
        pairs
            .map(|((n, b), (_, a))| format!("{n}: {b:#x}, then {a:#x}"))
            .collect()
    }
}

// TRLC-LINKS: REQ-TC-1623
#[test]
fn the_dispatcher_gives_every_register_back() {
    for cpu in CPUS {
        let changed = Waiting::new(TRASH, cpu).changed();
        assert!(changed.is_empty(), "{cpu}: {changed:#?}");
    }
}

// TRLC-LINKS: REQ-TC-1623
/// The second interrupt comes at every fifth cycle of the first one, its saves and restores
/// included.
#[test]
fn an_interrupt_in_an_interrupt_changes_nothing() {
    let nestm = "BIT SET MODE1 0x800; .global _spin;";
    let source = TRASH
        .replace(".global _spin;", nestm)
        .replace("1u << 22", "1u << 22 | 1u << HIGH")
        .replace(
            "    __builtin",
            "    sharc_install_isr(HIGH, trash);\n    __builtin",
        );
    for cpu in CPUS {
        let mut w = Waiting::new(&source, cpu);
        assert_ne!(w.s.core.mode1 & 0x800, 0, "nesting is on");
        for after in (0..440).step_by(5) {
            let changed = w.changed_by(|w| w.nested(after));
            assert!(changed.is_empty(), "{cpu}, after {after}: {changed:#?}");
        }
    }
}

// TRLC-LINKS: REQ-TC-1623
#[test]
fn interrupt_functions_give_every_register_back() {
    for cpu in CPUS {
        for kind in ["", "(\"fast\")"] {
            let mut w = Waiting::new(&OWN.replace("KIND", kind), cpu);
            w.put_in_vector("_own", cpu);
            // The sticky flags are for the program to read; its handlers may set them.
            let mut changed = w.changed();
            changed.retain(|r| !r.starts_with("STKY"));
            assert!(changed.is_empty(), "{cpu} {kind}: {changed:#?}");
        }
    }
}

/// The cycles that the dispatcher takes around a handler that does nothing (docs/abi.md).
// TRLC-LINKS: REQ-TC-1623
#[test]
fn an_interrupt_costs_what_the_abi_page_says() {
    let source = r#"
#include <sharc.h>
void nothing(void) {}
int main(void)
{
    sharc_install_isr(TIMER, nothing);
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 22);
    asm(".global _spin; _spin: NOP; NOP; JUMP _spin;");
    return 0;
}
"#;
    let cost = CPUS.map(|cpu| Waiting::new(source, cpu).interrupt());
    assert_eq!(
        cost,
        [442, 467],
        "cycles of an interrupt on the two processors"
    );
}

/// What a called function may change is more than such a handler keeps, so it is refused.
// TRLC-LINKS: REQ-TC-1623
#[test]
fn interrupt_functions_with_calls_are_refused() {
    let source = "void g(void); __attribute__((interrupt)) void h(void) { g(); }";
    let e = sharc_cc::driver::to_asm(source, "x.c", &Opts::default()).unwrap_err();
    assert!(
        e.contains("cannot call") && e.contains("sharc_install_isr"),
        "{e}"
    );
}

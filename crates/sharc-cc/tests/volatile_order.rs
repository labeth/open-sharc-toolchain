// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Random functions that talk to a device: `volatile` words whose value is another at each read.
//! The finished program makes the same accesses as the function as lowered, each as often, with
//! the same values and in the same order, and leaves the same memory.
//!
//! The order of the source is that of the front end, which `cfront`'s tests hold; everything
//! after it is under this test. Not in the programs: `volatile` words of more than 32 bits,
//! interrupts, and accesses in a function that is called through a pointer.
//!
//! `SHARC_CC_ORDER_SEEDS=n` runs n functions (default 20), `SHARC_CC_ORDER_SEED0` sets the first.

#[path = "meeting/rng.rs"]
mod rng;
mod simrun;

use rng::Rng;
use sharc::{CoreSide, MemWrite, SharcBus, Width};
use sharc_cc::driver::{assemble, link, parse_args, to_asm, Opts};
use sharc_obj::Object;
use sir::interp::{Interp, Val};
use std::cell::RefCell;
use std::rc::Rc;

const BUILDS: [&[&str]; 5] = [
    &["-O0"],
    &["-O2"],
    &["-Os"],
    &["-O2", "-mcpu=adsp-2156x"],
    &["-Os", "-mcpu=adsp-2156x"],
];

/// Where the device's words lie, and how many there are.
const DEVICE: u32 = 0x0020_0000;
const DEVICE_WORDS: u32 = 32;

/// What every program declares. `d`, `b` and `w` point to the device, `st` and `out` are ordinary
/// memory.
const DECLARED: &str = "
struct ports { volatile unsigned control, data, state, fifo[4]; volatile unsigned low : 5, high : 9; };
struct pair { unsigned word, full; };
struct box { unsigned count, words[4]; struct pair one, many[3]; };
unsigned st[32], out[32];
";

/// The device: what it was asked, in order.
#[derive(Default)]
struct Device {
    /// Place, value and whether it was a store.
    log: Vec<(u32, u32, bool)>,
}

impl Device {
    /// The value of an access to address `at`, which is new at each load.
    fn ask(&mut self, at: u32, stored: Option<u32>) -> Option<u32> {
        let place = at.checked_sub(DEVICE).filter(|k| *k < DEVICE_WORDS)?;
        let mixed = (self.log.len() as u32 * 0x9E37 + place + 1).wrapping_mul(0x9E37_79B9);
        let x = stored.unwrap_or(mixed ^ mixed >> 13);
        self.log.push((place, x, stored.is_some()));
        Some(x)
    }
}

impl SharcBus for Device {
    fn iop_read(&mut self, _addr: u32, _side: &mut CoreSide) -> u32 {
        0
    }

    fn iop_write(&mut self, _addr: u32, _v: u32, _side: &mut CoreSide) {}

    fn ext_read(&mut self, addr: u32, w: Width, _side: &mut CoreSide) -> Option<u64> {
        assert_eq!(w, Width::W32);
        self.ask(addr, None).map(u64::from)
    }

    fn ext_write(&mut self, wr: MemWrite, _side: &mut CoreSide) -> bool {
        assert_eq!(wr.w, Width::W32);
        self.ask(wr.addr, Some(wr.v as u32)).is_some()
    }
}

/// What a call does: its result, the device's log, and the two arrays.
#[derive(PartialEq, Debug)]
struct Ran {
    result: u32,
    log: Vec<(u32, u32, bool)>,
    memory: Vec<u32>,
}

/// The arguments of `f` after the three pointers.
const CALLS: [[u32; 2]; 3] = [[0, 3], [3, 0x1234_5678], [9, 0xffff_fff1]];

/// The rarer statements: with `X` a variable, `K` a number below 32, `K1` the next one and `K3` one
/// below 3.
const STATEMENTS: [&str; 12] = [
    "X += PORT;",
    "PORT = OTHER;",
    "PORT |= VALUE;",
    "PORT;",
    "st[K] = VALUE;",
    "out[X & 31] = PORT;",
    "X = VALUE;",
    "if (PORT & K1) PORT = X;",
    "if (X & 4) X = PORT; else OTHER = VALUE;",
    "m = b->one; X ^= m.full + m.word;",
    "m.word = X; b->many[K3] = m;",
    "X = X * VALUE + K;",
];

/// A function being written.
struct Writer {
    rng: Rng,
    /// Loops open now, whose counters are `i0`, `i1`, ...
    depth: u32,
}

impl Writer {
    /// A volatile word, for reading and writing.
    fn port(&mut self) -> String {
        let k = self.rng.below(4);
        let index = match self.depth {
            0 => format!("{k}"),
            n => format!("(i{} + {k}) & 3", n - 1),
        };
        let ports = [
            "d->control",
            "d->control",
            "d->data",
            "d->data",
            "d->state",
            "d->fifo[@]",
            "w[K]",
            "w[@]",
            "b->words[@]",
        ];
        let port = match self.rng.below(12) as usize {
            9 => self.rng.pick(&["b->count", "b->one.full"]),
            10 => return format!("b->many[{}].word", k % 3),
            n => match ports.get(n) {
                Some(port) => port,
                None => self.rng.pick(&["d->low", "d->high"]),
            },
        };
        port.replace('@', &index).replace('K', &k.to_string())
    }

    /// An ordinary value.
    fn value(&mut self) -> String {
        let (x, y, k) = (self.rng.below(6), self.rng.below(6), self.rng.below(32));
        match self.rng.below(8) {
            0 => format!("{k}"),
            1 => format!("x{x} * x{y} + a * {k}"),
            2 => format!("st[{k}]"),
            3 => format!("(x{x} ^ x{y} >> {k})"),
            4 => format!("st[x{x} & 31]"),
            5 => format!("x{x} + x{y} * {k}"),
            _ => format!("x{x}"),
        }
    }

    fn statement(&mut self) -> String {
        let (x, k) = (self.rng.below(6), self.rng.below(32));
        let (port, other, value) = (self.port(), self.port(), self.value());
        let form = match self.rng.below(20) as usize {
            0..=3 => "X = PORT;",
            4..=7 => "PORT = VALUE;",
            n => STATEMENTS[n - 8],
        };
        let words = [
            ("PORT", port),
            ("OTHER", other),
            ("VALUE", value),
            ("X", format!("x{x}")),
            ("K3", (k % 3).to_string()),
            ("K1", (k + 1).to_string()),
            ("K", k.to_string()),
        ];
        let text = words
            .iter()
            .fold(form.to_string(), |s, (from, to)| s.replace(from, to));
        text + "\n"
    }

    fn block(&mut self) -> String {
        let n = 2 + self.rng.below(5);
        (0..n).map(|_| self.statement()).collect()
    }

    /// A loop that ends: counted, or waiting for the device with a limit.
    fn repeat(&mut self) -> String {
        let (i, k) = (self.depth, 1 + self.rng.below(7));
        self.depth += 1;
        let inner = match self.depth < 3 && self.rng.once_in(4) {
            true => self.repeat(),
            false => String::new(),
        };
        let port = self.port();
        let head = match self.rng.below(5) {
            0 => format!("for (unsigned i{i} = 0; i{i} < {k}; i{i}++)"),
            1 => format!("for (unsigned i{i} = n + {k}; i{i}--; )"),
            2 => format!("for (unsigned i{i} = 0; !({port} & 8) && i{i} < 20; i{i}++)"),
            _ => format!("for (unsigned i{i} = 0; i{i} < n; i{i}++)"),
        };
        let body = match self.rng.below(4) {
            0 => format!("x1 += st[i{i} & 31] * a; out[i{i} & 31] = x1;\n"),
            _ => self.block(),
        };
        self.depth -= 1;
        format!("{head} {{\n{body}{inner}}}\n")
    }
}

/// The C of function number `seed`.
fn function(seed: u64) -> String {
    let mut w = Writer {
        rng: Rng::new(seed ^ 0x0DE1),
        depth: 0,
    };
    let mut body = String::new();
    for _ in 0..1 + w.rng.below(4) {
        body += &w.block();
        if !w.rng.once_in(3) {
            body += &w.repeat();
        }
    }
    format!(
        "{DECLARED}unsigned f(struct ports *d, volatile struct box *b, volatile unsigned *w,
           unsigned n, unsigned a)
{{
unsigned x0 = a, x1 = n, x2 = a * 3, x3 = n ^ a, x4 = 5, x5 = a >> 3;
struct pair m = {{1, 2}};
{body}return x0 + x1 * 3 + x2 * 5 + x3 * 7 + x4 * 11 + x5 * 13 + m.word + m.full;
}}
"
    )
}

/// The addresses in the device that the three pointers have.
fn pointers() -> [u32; 3] {
    [DEVICE, DEVICE + 8, DEVICE + 24]
}

/// Call `c` of the function as lowered.
fn reference(m: &sir::Module, c: [u32; 2]) -> Ran {
    let mut it = Interp::new(m);
    let device = Rc::new(RefCell::new(Device::default()));
    let asked = Rc::clone(&device);
    it.device = Some(Box::new(move |at, x| asked.borrow_mut().ask(at, x)));
    let args: Vec<Val> = pointers().into_iter().chain(c).map(Val::W).collect();
    let result = it.call("_f", &args).unwrap().expect("a result").w();
    let arrays = ["_st", "_out"].map(|name| it.addr_of(name).unwrap());
    let memory = arrays.iter().flat_map(|a| *a..a + 32);
    let memory = memory.map(|at| it.mem(sir::Space::Dm).read(at)).collect();
    let log = device.take().log;
    Ran {
        result,
        log,
        memory,
    }
}

/// Calls `f` with the arguments that the test writes into `args`.
const MAIN: &str = "
volatile unsigned args[5];
unsigned result;
unsigned f(unsigned, unsigned, unsigned, unsigned, unsigned);
int main(void)
{
    result = f(args[0], args[1], args[2], args[3], args[4]);
    return 0;
}
";

/// Call `c` of the program `exe`.
fn run(exe: &Object, c: [u32; 2]) -> Ran {
    let address = |name: &str| {
        let mut all = exe.symbols.iter();
        all.find(|s| s.name == name).expect(name).value
    };
    let mut s = simrun::load(exe).unwrap();
    s.side.ext = None;
    let mut device = Device::default();
    let args: Vec<u32> = pointers().into_iter().chain(c).collect();
    s.core.pc = address("_start");
    let main = address("_main");
    for _ in 0..200_000 {
        // The start-up code clears the variables.
        if s.core.pc == main {
            s.write_dm32(address("_args"), &args).unwrap();
        }
        if s.core.idle {
            break;
        }
        s.step(&mut device).unwrap();
    }
    assert!(s.core.idle, "the program does not end");
    let arrays = ["_st", "_out"].map(address);
    let memory = arrays.iter().flat_map(|a| *a..a + 32);
    Ran {
        result: s.read_dm32(address("_result")).unwrap(),
        log: device.log,
        memory: memory.map(|at| s.read_dm32(at).unwrap()).collect(),
    }
}

/// What `got` does differently, if anything.
fn difference(right: &Ran, got: &Ran) -> Option<String> {
    let n = right.log.iter().zip(&got.log).take_while(|(a, b)| a == b);
    let n = n.count();
    if n < right.log.len().max(got.log.len()) {
        let (want, have) = (right.log.get(n), got.log.get(n));
        return Some(format!("access {n}: right {want:x?}, got {have:x?}"));
    }
    (right != got).then(|| format!("right {right:x?}, got {got:x?}"))
}

/// The first call of `c`, built with `flags`, that differs from the function as lowered; the
/// number of accesses compared.
fn check(c: &str, flags: &[&str]) -> Result<usize, String> {
    let o: Opts = parse_args(&flags.iter().map(|s| s.to_string()).collect::<Vec<_>>()).unwrap();
    let lowered = sharc_cc::c_lower(c, "f.c", &o).unwrap();
    let mut files = Vec::new();
    for (name, text) in [("f.c", c), ("main.c", MAIN)] {
        let asm = to_asm(text, name, &o)?;
        files.push((name.to_string(), assemble(&asm, name, &o).unwrap()));
    }
    let exe = link(files, &o).unwrap().exe;
    let mut accesses = 0;
    for call in CALLS {
        let right = reference(&lowered, call);
        accesses += right.log.len();
        if let Some(how) = difference(&right, &run(&exe, call)) {
            return Err(format!("{call:x?}: {how}"));
        }
    }
    Ok(accesses)
}

/// Interrupts off, two accesses, interrupts on, with an assembly statement, reads of system
/// registers whose value nobody uses, and IDLE.
const SYSTEM: &str = "
#include <sharc.h>
int shared, seen;
volatile int v1, v2, v3, v4, v5, v6;
void f(int a, int b)
{
    __builtin_sysreg_bit_clr(SYSREG_MODE1, 0x1000);
    v1 = a * b + 7;
    shared += a;
    v2 = shared;
    __builtin_sysreg_bit_set(SYSREG_MODE1, 0x1000);
    __builtin_sysreg_read(SYSREG_IRPTL);
    seen = v3;
    asm(\"BIT SET FLAGS 0x10;\");
    v4 = b * 3;
    __builtin_idle();
    while (!v5)
        __builtin_idle();
    __builtin_sysreg_write(SYSREG_IMASK, v6);
}
";

// TRLC-LINKS: REQ-TC-1622
#[test]
fn system_registers_and_assembly_keep_their_place_among_the_accesses() {
    let marks = [
        "BIT CLR MODE1 0x1000",
        "DM(_v1) = ",
        "DM(_v2) = ",
        "BIT SET MODE1 0x1000",
        "= IRPTL",
        "= DM(_v3)",
        "BIT SET FLAGS 0x10",
        "DM(_v4) = ",
        "IDLE",
        "= DM(_v5)",
        "= DM(_v6)",
        "IMASK = ",
    ];
    for flags in BUILDS {
        let o = parse_args(&flags.iter().map(|s| s.to_string()).collect::<Vec<_>>()).unwrap();
        let asm = to_asm(SYSTEM, "f.c", &o).unwrap();
        let mut rest = asm.as_str();
        for mark in marks {
            let at = rest.find(mark);
            let at = at.unwrap_or_else(|| panic!("{flags:?}: {mark} is not in its place\n{asm}"));
            rest = &rest[at + mark.len()..];
        }
    }
}

fn number(name: &str, or: u64) -> u64 {
    std::env::var(name).ok().map_or(or, |v| v.parse().unwrap())
}

// TRLC-LINKS: REQ-TC-1622
#[test]
fn a_device_sees_the_accesses_of_the_source_in_their_order() {
    let first = number("SHARC_CC_ORDER_SEED0", 1);
    let n = number("SHARC_CC_ORDER_SEEDS", 20);
    let (mut compared, mut wrong) = (0, Vec::new());
    let all = (first..first + n).flat_map(|seed| BUILDS.map(|flags| (seed, flags)));
    for (seed, flags) in all {
        let c = function(seed);
        match check(&c, flags) {
            Ok(accesses) => compared += accesses as u64,
            Err(how) => wrong.push((format!("function {seed} {flags:?}: {how}"), c)),
        }
    }
    let list: Vec<&str> = wrong.iter().map(|w| w.0.as_str()).collect();
    let one = wrong.first().map_or("", |w| w.1.as_str());
    assert!(wrong.is_empty(), "{}\n{one}", list.join("\n"));
    assert!(compared >= 200 * n, "only {compared} accesses compared");
}

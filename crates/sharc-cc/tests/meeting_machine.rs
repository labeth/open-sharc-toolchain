// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The random functions about memory (`meeting`) as the finished program runs them: the array
//! that the pointers are to lies in external memory, whose every access the simulated core asks
//! of this test. The result and the memory are those of the function as lowered, no word is
//! stored that it leaves alone, and none is loaded outside the words that it reaches, so that
//! neither pipelining nor spilling touches what may be a handler's or a register.
//!
//! `SHARC_CC_MEETING_SEEDS=n` runs n functions (default 20), `SHARC_CC_MEETING_SEED0` sets the
//! first.

mod meeting;
mod simrun;

use meeting::calling::calling;
use meeting::ran::{quiet, Ran, Reference, ARRAY, FUEL};
use meeting::waiting::waiting;
use meeting::{contents, function, Call, MIDDLE, OWN, OWN_WORDS, WORDS};
use sharc::{CoreSide, MemWrite, SharcBus, Width};
use sharc_cc::driver::{assemble, link, parse_args, to_asm, Opts};
use sharc_obj::Object;
use std::collections::{BTreeMap, BTreeSet};

const BUILDS: [&[&str]; 4] = [
    &["-O2"],
    &["-Os"],
    &["-O2", "-mcpu=adsp-2156x"],
    &["-Os", "-mcpu=adsp-2156x"],
];

/// Instructions after which a call counts as endless.
const STEPS: u64 = 2_000_000;

/// Instructions of a call that does not end in the source: many rounds of its loop.
const ROUNDS: u64 = 20_000;

/// Calls `f` with the arguments that the test writes into `args`.
const MAIN: &str = "
volatile int args[7];
int result;
int f(int, int, int, int, int, int, int);
int main(void)
{
    result = f(args[0], args[1], args[2], args[3], args[4], args[5], args[6]);
    return 0;
}
";

/// External memory that keeps a list of the words that are read and written.
#[derive(Default)]
struct Watched {
    words: BTreeMap<u32, u32>,
    loaded: BTreeSet<u32>,
    stored: BTreeSet<u32>,
}

impl SharcBus for Watched {
    fn iop_read(&mut self, _addr: u32, _side: &mut CoreSide) -> u32 {
        0
    }

    fn iop_write(&mut self, _addr: u32, _v: u32, _side: &mut CoreSide) {}

    fn ext_read(&mut self, addr: u32, w: Width, _side: &mut CoreSide) -> Option<u64> {
        assert_eq!(w, Width::W32);
        self.loaded.insert(addr);
        Some(u64::from(self.words.get(&addr).copied().unwrap_or(0)))
    }

    fn ext_write(&mut self, wr: MemWrite, _side: &mut CoreSide) -> bool {
        assert_eq!(wr.w, Width::W32);
        self.stored.insert(wr.addr);
        self.words.insert(wr.addr, wr.v as u32);
        true
    }
}

fn address(exe: &Object, name: &str) -> u32 {
    let mut all = exe.symbols.iter();
    let symbol = all.find(|s| s.name == name);
    symbol.unwrap_or_else(|| panic!("no {name}")).value
}

/// Runs call `c` of the program `exe` for at most `most` instructions.
fn run(exe: &Object, (float, c): (bool, &Call), most: u64) -> Ran {
    let mut s = simrun::load(exe).unwrap();
    s.side.ext = None;
    let mut bus = Watched::default();
    let (shared, own) = contents(float, c);
    bus.words
        .extend(shared.iter().map(|(k, x)| (ARRAY + k, *x)));
    let arrays = OWN.map(|name| address(exe, &format!("_{name}")));
    let places = c.places.map(|p| (ARRAY + MIDDLE).wrapping_add_signed(p));
    let numbers = [c.n, c.a, c.z].map(i32::cast_unsigned);
    let args: Vec<u32> = places.into_iter().chain(numbers).collect();
    s.core.pc = address(exe, "_start");
    let main = address(exe, "_main");
    let mut steps = 0;
    while !s.core.idle && steps < most {
        // The start-up code clears the variables.
        if s.core.pc == main {
            s.write_dm32(address(exe, "_args"), &args).unwrap();
            arrays.iter().for_each(|a| s.write_dm32(*a, &own).unwrap());
        }
        s.step(&mut bus).unwrap();
        steps += 1;
    }
    let result = s.read_dm32(address(exe, "_result")).unwrap();
    let own = arrays.iter().flat_map(|a| *a..a + OWN_WORDS);
    let own: Vec<u32> = own.map(|at| s.read_dm32(at).unwrap()).collect();
    let shared = (ARRAY..ARRAY + WORDS).map(|at| bus.words.get(&at).copied().unwrap_or(0));
    let words = (0..).zip(shared.chain(own).map(|x| quiet(float, x)));
    let among = |set: BTreeSet<u32>| set.into_iter().map(|at| at.wrapping_sub(ARRAY)).collect();
    Ran {
        ended: s.core.idle,
        left: (quiet(float, result), words.filter(|w| w.1 != 0).collect()),
        stored: among(bus.stored),
        loaded: among(bus.loaded),
    }
}

/// The program of the function `c` built with `o`.
fn program(c: &str, o: &Opts) -> Object {
    let files = [("f.c", c), ("main.c", MAIN)].map(|(name, text)| {
        let asm = to_asm(text, name, o).unwrap_or_else(|e| panic!("{e}\n{c}"));
        (name.to_string(), assemble(&asm, name, o).unwrap())
    });
    link(files.into(), o).unwrap().exe
}

/// Compares the program of the function `c` with the function itself: how many calls, and what is
/// wrong with one.
fn compare(seed: u64, c: &str, flags: &[&str]) -> (u64, Option<String>) {
    let o = parse_args(&flags.iter().map(|s| s.to_string()).collect::<Vec<_>>()).unwrap();
    let lowered = sharc_cc::c_lower(c, "f.c", &o).unwrap();
    let right = Reference::new(&lowered, (seed, c));
    let exe = program(c, &o);
    let fault = right.fault(|call, ends| {
        let most = if ends { STEPS } else { ROUNDS };
        run(&exe, (right.float, call), most)
    });
    (right.calls.len() as u64, fault)
}

fn number(name: &str, or: u64) -> u64 {
    std::env::var(name).ok().map_or(or, |v| v.parse().unwrap())
}

// TRLC-LINKS: REQ-TC-1618, REQ-TC-1621
#[test]
fn the_program_touches_what_the_function_touches() {
    let first = number("SHARC_CC_MEETING_SEED0", 1);
    let n = number("SHARC_CC_MEETING_SEEDS", 20);
    let (mut compared, mut wrong) = (0, Vec::new());
    let texts = (first..first + n)
        .flat_map(|seed| [function(seed), waiting(seed), calling(seed)].map(|c| (seed, c)));
    for ((seed, c), flags) in texts.flat_map(|t| BUILDS.map(|b| (t.clone(), b))) {
        let (calls, fault) = compare(seed, &c, flags);
        compared += calls;
        wrong.extend(fault.map(|how| format!("function {seed} {flags:?}: {how}\n{c}")));
    }
    let count = wrong.len();
    assert!(
        wrong.is_empty(),
        "{count} programs wrong, one is\n{}",
        wrong[0]
    );
    assert!(compared >= 60 * n, "only {compared} calls compared");
}

/// Loops over the words of `p` that may run no round: a counted one, one with a way out in the
/// middle, one whose counter is used behind it, and one that goes on as long as a word says so.
const ROUNDS_OR_NONE: [&str; 4] = [
    "for (i = 0; i < n; i++) { p[0] = p[0] * 3 + i; p[1] += p[0]; }",
    "for (i = 0; i < n; i++) { p[0] += a; if (p[0] == z) break; p[1] += p[0]; }",
    "while (i < n) { p[1] += i; p[2] = p[1] ^ a; i++; }\n    a += i;",
    "for (r[0] = n; r[0] > 0; r[0]--) { p[3] += r[0]; p[4] = p[3] * a; }",
];

// TRLC-LINKS: REQ-TC-1621
/// With no round, with one and with some the program stores the same words as the function, and
/// without a round none of the loop's.
#[test]
fn a_loop_of_no_round_stores_nothing() {
    for (body, flags) in ROUNDS_OR_NONE.iter().flat_map(|x| BUILDS.map(|b| (x, b))) {
        let c = format!(
            "int st[{OWN_WORDS}], out[{OWN_WORDS}];
int f(int *p, int *q, int *g, int *r, int n, int a, int z)
{{
    int i = 0;
    {body}
    return a + i;
}}
"
        );
        let o = parse_args(&flags.iter().map(|s| s.to_string()).collect::<Vec<_>>()).unwrap();
        let (lowered, exe) = (sharc_cc::c_lower(&c, "f.c", &o).unwrap(), program(&c, &o));
        for n in [0, 1, 7] {
            let call = Call {
                places: [0, 8, 16, 24],
                n,
                a: 5,
                z: 1 << 20,
                fill: 1,
            };
            let right = meeting::ran::run(&lowered, (false, &call), FUEL);
            let got = run(&exe, (false, &call), STEPS);
            assert!(right.ended && got.ended, "{flags:?} n {n}\n{c}");
            assert_eq!(got.left, right.left, "{flags:?} n {n}\n{c}");
            assert_eq!(got.stored, right.stored, "{flags:?} n {n}\n{c}");
            let p = MIDDLE..MIDDLE + 8;
            let rounds = got.stored.iter().any(|k| p.contains(k));
            assert_eq!(rounds, n > 0, "{flags:?} n {n}\n{c}");
        }
    }
}

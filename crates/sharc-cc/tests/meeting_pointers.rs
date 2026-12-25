// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Random functions about memory (`meeting`): every function runs in the interpreter as it is
//! lowered and as the optimiser leaves it, with pointers that are apart, equal or a few words
//! from each other. The result and every word of memory are the same, no word is stored that the
//! function as lowered leaves alone, and none is loaded outside the words that it reaches: an
//! interrupt handler may own the one, and the other may be a register. For a function where that
//! does not hold, and for one in [`EACH`] of the others, that is checked after every pass, which
//! names the pass that is wrong.
//!
//! `SHARC_CC_MEETING_SEEDS=n` runs n functions (default 2000), `SHARC_CC_MEETING_SEED0` sets the
//! first.

mod meeting;

use meeting::calling::calling;
use meeting::function;
use meeting::ran::{run, Reference, FUEL};
use meeting::waiting::waiting;
use sharc_cc::driver::{parse_args, Opts};
use sir::opt::{optimize, optimize_observed, OptEvent};
use sir::{Function, Module};
use std::collections::BTreeMap;

/// The builds that every function gets.
const BUILDS: [&[&str]; 2] = [&["-O2"], &["-Os"]];
/// One function in so many is checked after every pass, also when the end is right.
const EACH: u64 = 20;

/// What a call of `m` in the interpreter does otherwise than `right`.
fn fault_in(right: &Reference, m: &Module) -> Option<String> {
    right.fault(|c, _| run(m, (right.float, c), 4 * FUEL))
}

/// Optimises the function of `m` pass by pass; the first pass after which it is wrong, and how.
fn first_fault(m: &mut Module, right: &Reference) -> Option<(String, String)> {
    let mut found = None;
    let mut last = String::new();
    let mut check = |pass: &str, f: &Function, whole: &Module| {
        let text = f.to_string();
        if found.is_some() || text == last {
            return;
        }
        last = text;
        let mut now = whole.clone();
        for old in now.funcs.iter_mut().filter(|old| old.name == f.name) {
            *old = f.clone();
        }
        found = fault_in(right, &now).map(|how| (pass.to_string(), how));
    };
    optimize_observed(
        m,
        Some(&mut |e| match e {
            OptEvent::Function {
                pass,
                after,
                module,
                ..
            } => check(pass, after, module),
            OptEvent::Module { pass, after, .. } => {
                check(pass, after.func("_f").expect("the function"), after);
            }
        }),
    );
    found
}

fn options(flags: &[&str]) -> Opts {
    parse_args(&flags.iter().map(|s| s.to_string()).collect::<Vec<_>>()).unwrap()
}

/// Compares the builds of the text `c` of function `seed`: how many of its calls end, or the pass that is wrong.
fn compare(seed: u64, c: &str) -> Result<usize, (String, String)> {
    let mut ended = 0;
    for flags in BUILDS {
        let lowered = sharc_cc::c_lower(c, "f.c", &options(flags));
        let mut m = lowered.unwrap_or_else(|e| panic!("function {seed}: {e}\n{c}"));
        let right = Reference::new(&m, (seed, c));
        ended += right.calls.len();
        let mut whole = m.clone();
        optimize(&mut whole);
        let end = fault_in(&right, &whole);
        if end.is_none() && !seed.is_multiple_of(EACH) {
            continue;
        }
        let fault = first_fault(&mut m, &right);
        if let Some((pass, how)) = fault.or(end.map(|how| ("the last pass".into(), how))) {
            let text = format!("function {seed} {flags:?} after {pass}: {how}\n{c}");
            return Err((pass, text));
        }
    }
    Ok(ended)
}

fn number(name: &str, or: u64) -> u64 {
    std::env::var(name).ok().map_or(or, |v| v.parse().unwrap())
}

// TRLC-LINKS: REQ-TC-1618
#[test]
fn every_pass_keeps_result_and_memory() {
    let first = number("SHARC_CC_MEETING_SEED0", 1);
    let n = number("SHARC_CC_MEETING_SEEDS", 2000);
    let mut ended = 0;
    let mut wrong: BTreeMap<String, (usize, String)> = BTreeMap::new();
    let texts = |seed| [function(seed), waiting(seed), calling(seed)].map(|c| (seed, c));
    for (seed, c) in (first..first + n).flat_map(texts) {
        match compare(seed, &c) {
            Ok(calls) => ended += calls as u64,
            Err((pass, how)) => wrong.entry(pass).or_insert((0, how)).0 += 1,
        }
    }
    let list: String = wrong
        .iter()
        .map(|(pass, (count, how))| {
            format!("{count} functions wrong after {pass}, one is\n{how}\n")
        })
        .collect();
    assert!(wrong.is_empty(), "{list}");
    assert!(ended >= 8 * n, "only {ended} calls compared");
}

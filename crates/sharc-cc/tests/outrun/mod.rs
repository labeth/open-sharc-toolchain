// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! C programs that leave their results in the global array `out` of `OUT` words and return 7:
//! compiled and run in the simulator, compared with the interpreter on the unoptimised IR.

use crate::simrun;
use sharc_cc::driver::{parse_args, Opts};

/// Words of the result array `out` of every program.
pub const OUT: u32 = 128;

/// The default options for both processors.
pub const BOTH: [&[&str]; 2] = [&[], &["-mcpu=adsp-2156x"]];

fn run_interp(m: &sir::Module) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 400_000_000;
    it.call("_main", &[]).unwrap();
    it.read_global("_out", OUT).unwrap()
}

pub fn opts(flags: &[&str]) -> Opts {
    let args: Vec<String> = ["-S", "x.c"]
        .iter()
        .chain(flags)
        .map(|s| s.to_string())
        .collect();
    parse_args(&args).unwrap()
}

/// `src` with `OUT` defined.
pub fn with_out(src: &str) -> String {
    format!("#define OUT {OUT}\n{src}")
}

/// `src` compiled with each option set of `options` gives, in the simulator, the results of the
/// interpreter on the unoptimised IR that the same options give.
pub fn check(name: &str, src: &str, options: &[&[&str]]) {
    let src = with_out(src);
    for flags in options {
        let want = run_interp(&sharc_cc::c_lower(&src, "js.c", &opts(flags)).unwrap());
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("js.c", &src)], &opts(flags))
            .unwrap_or_else(|e| panic!("{name} {flags:?}: {e}"));
        assert_eq!(code, 7, "{name} {flags:?}");
        let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
        let got: Vec<u32> = (0..OUT).map(|k| s.read_dm32(base + k).unwrap()).collect();
        assert_eq!(got, want, "{name} {flags:?}");
    }
}

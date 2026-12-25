// SPDX-License-Identifier: GPL-3.0-or-later
//! One instruction with an access over DM and one over PM to the same word: the DM access is
//! complete before the PM access (PGR 7-20), in mirsim as in the simulator.

mod probe;
mod simrun;

use probe::{mirsim, simulator};
use sharc_cc::mir::{Addr, Imm, Reg, MI};

const OLD: u32 = 7;
const NEW: u32 = 42;

/// Both pointers at `out[0]`, which holds `OLD`; then `pair`, and what it loaded into `out[2]`.
fn around(pair: [MI; 2]) -> Vec<MI> {
    let out = |k| Addr::Abs("out".into(), k);
    let at_out = |r| MI::Li(r, Imm::Sym("out".into(), 0));
    vec![
        at_out(Reg::I(4)),
        at_out(Reg::I(12)),
        MI::Li(Reg::R(2), Imm::Num(OLD)),
        MI::St(Reg::R(2), false, out(0)),
        MI::Li(Reg::R(8), Imm::Num(NEW)),
        MI::Multi(pair.to_vec()),
        MI::St(Reg::R(1), false, out(2)),
    ]
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn the_dm_access_comes_first() {
    let over_dm = || Addr::Post(Reg::I(4), Reg::M(6));
    let over_pm = || Addr::Post(Reg::I(12), Reg::M(14));
    let store = |pm, to| MI::St(Reg::R(8), pm, to);
    let load = |pm, from| MI::Ld(Reg::R(1), pm, from);
    for (pair, loaded) in [
        ([store(false, over_dm()), load(true, over_pm())], NEW),
        ([load(false, over_dm()), store(true, over_pm())], OLD),
    ] {
        let seq = around(pair);
        for (name, out) in [("mirsim", mirsim(&seq)), ("simulator", simulator(&seq))] {
            assert_eq!((out[0], out[2]), (NEW, loaded), "{name}: {:?}", seq[5]);
        }
    }
}

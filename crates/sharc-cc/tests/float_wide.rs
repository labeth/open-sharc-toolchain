// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! FLOAT is exact at the 40-bit boundary and RND then rounds once (PGR 3-37, 11-33): the
//! value between them is a 40-bit float. Instruction selection marks it wide, so the
//! allocator spills it through PX (all 40 bits). Spilled as a plain 32-bit word it was
//! truncated, and the RND after the reload rounded nothing: one ulp off the interpreter
//! (run9 subset promotion, Faust tape_echo on ADSP-2156x: a noise generator's
//! `(float)seed * 4.656613e-10f` lost the rounding of its FLOAT when the scheduler placed
//! a spill between FLOAT and RND).

use sharc_cc::driver::Opts;
use sharc_cc::hooks::{self, Event, PassObserver};
use sharc_cc::mir::{Comp, MFunc, Op1, Op2, Reg, MI};
use std::sync::{Arc, Mutex};

const SRC: &str = r#"
float out[64];
unsigned seed;
void noise(const int *v, const unsigned *u, float g)
{
    for (int k = 0; k < 64; k++) {
        seed = seed * 1103515245u + 12345u;
        float a = (float)(int)seed * 4.656613e-10f;
        float b = (float)v[k];
        float c = (float)u[k];
        out[k] = a * g + b - c + 1.0f / (b + 3.0f);
    }
}
"#;

/// The FLOAT results (virtual registers) of an instruction list that an RND reads, with
/// whether each one is marked wide.
// TRLC-LINKS: REQ-TC-052
fn float_before_rnd(mf: &MFunc) -> Vec<(Reg, bool)> {
    let floats: Vec<Reg> = mf
        .insts
        .iter()
        .filter_map(|mi| match mi {
            MI::Comp(_, Comp::Op1(Op1::Float, d, _)) => Some(*d),
            MI::Comp(_, Comp::Op2(Op2::FloatBy, d, _, _)) => Some(*d),
            _ => None,
        })
        .collect();
    let rounded = |r: &Reg| {
        mf.insts
            .iter()
            .any(|mi| matches!(mi, MI::Comp(_, Comp::Op1(Op1::Rnd, _, a)) if a == r))
    };
    floats
        .into_iter()
        .filter(rounded)
        .map(|r| match r {
            Reg::V(n) => (r, mf.wide.contains(&n)),
            _ => (r, false),
        })
        .collect()
}

/// After instruction selection: every FLOAT result that an RND reads.
struct Seen(Mutex<Vec<(Reg, bool)>>);
impl PassObserver for Seen {
    // TRLC-LINKS: REQ-TC-052
    fn observe(&self, e: &Event) -> Result<(), String> {
        if let Event::Mir { stage, after, .. } = e {
            if *stage == "isel" && after.name == "_noise" {
                self.0.lock().unwrap().extend(float_before_rnd(after));
            }
        }
        Ok(())
    }
}

// TRLC-LINKS: REQ-TC-052
/// Signed, scaled (FLOAT BY) and unsigned conversions to `float` (and the FLOATs of the
/// inline division) leave a 40-bit value for their RND: each one is wide, on both
/// processors.
#[test]
fn float_results_before_rnd_are_wide() {
    let seen = Arc::new(Seen(Mutex::new(Vec::new())));
    hooks::register_observer("test-float-wide", seen.clone());
    for cpu in ["adsp-2146x", "adsp-2156x"] {
        let args: Vec<String> = [
            "-O2",
            "-ffast-math",
            "-ftest-float-wide",
            &format!("-mcpu={}", cpu),
            "-S",
            "h.c",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        let o: Opts = sharc_cc::driver::parse_args(&args).unwrap();
        seen.0.lock().unwrap().clear();
        sharc_cc::driver::to_asm(SRC, "h.c", &o).unwrap();
        let got = seen.0.lock().unwrap().clone();
        assert!(got.len() >= 3, "{}: FLOATs before an RND: {:?}", cpu, got);
        assert!(
            got.iter().all(|x| x.1),
            "{}: a FLOAT result before its RND is not wide: {:?}",
            cpu,
            got
        );
    }
}

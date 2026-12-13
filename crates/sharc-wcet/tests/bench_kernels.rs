//! Soundness against the simulator: the compiler's benchmark kernels (sharc-cc
//! tests/bench, the hot C loops of the project's DSP code) compiled, linked with libsharc-rt
//! and run; every call's measured cycles must stay within the static bound of `bench_run`.

mod common;

use sharc_wcet::Config;

const MAIN: &str = "void bench_init(void);\nvoid bench_run(void);\n\
                    int main(void) { bench_init(); bench_run(); return 7; }\n";
const RT: &str = include_str!("../annot/libsharc-rt.wcet");

fn kernel(file: &str, src: &str, ann: &str) -> (u64, u64) {
    let o = sharc_cc::driver::Opts::default();
    let mut objs = vec![];
    for (n, s) in [(file, src), ("main.c", MAIN)] {
        let asm = sharc_cc::driver::to_asm(s, n, &o).unwrap();
        objs.push((
            n.to_string(),
            sharc_cc::driver::assemble(&asm, n, &o).unwrap(),
        ));
    }
    let exe = sharc_cc::driver::link(objs, &o).unwrap().exe;
    let mut s = common::load(&exe);
    let f = common::sym(&exe, "_bench_run");
    let calls = common::measure_calls(&mut s, (common::sym(&exe, "_start"), f), 200_000_000);
    let r = common::bound(
        &exe,
        ("_bench_run", &format!("{RT}\n{ann}")),
        &Config::default(),
    );
    common::check(file, &r, &calls)
}

macro_rules! bench {
    ($name:ident, $file:literal, $ann:expr) => {
        #[test]
        fn $name() {
            kernel(
                $file,
                include_str!(concat!("../../sharc-cc/tests/bench/", $file)),
                $ann,
            );
        }
    };
    ($name:ident, $file:literal) => {
        bench!($name, $file, "");
    };
}

// the section count and the coefficient/state pointers live in a global struct that the
// stores through the state pointer may alias (facts that bench_init establishes)
bench!(
    biquad_cascade,
    "biquad_cascade.c",
    "mem _bq = 8\nmem _bq+1 = obj internal\nmem _bq+2 = obj internal"
);
bench!(bq_block, "bq_block.c");
bench!(svf_voices, "svf_voices.c");
bench!(fir_cab, "fir_cab.c");
bench!(node_mix, "node_mix.c");
bench!(conv_cmac, "conv_cmac.c");
bench!(lstm_cell, "lstm_cell.c");
bench!(wavenet_layers, "wavenet_layers.c");

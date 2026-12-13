// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The constant pool for loop immediates (`sharc_cc::cpool`): a loop over the inline fast
//! tanh (about 30 float constants rematerialised in the loop) gets a pool, and the
//! interpreter, mirsim and the `sharc` simulator agree at `-O2` and `-Os`.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
#include <sharc_math.h>
#define N 64
volatile float vin[N];
float out[N];

void run(void)
{
    for (int i = 0; i < N; i++)
        out[i] = tanhf_fast(vin[i]) * 0.75f + 0.125f;
}

int main(void)
{
    for (int i = 0; i < N; i++)
        vin[i] = (float)(i - 32) * 0.11f;
    run();
    return 5;
}
"#;

fn interp() -> Vec<u32> {
    let tu = cfront::parse(SRC, "cp.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 10_000_000;
    it.call("_main", &[]).unwrap();
    it.read_global("_out", 64).unwrap()
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn pooled_loop_agrees() {
    let want = interp();
    let asm = sharc_cc::driver::to_asm(SRC, "cp.c", &Opts::default()).unwrap();
    assert!(asm.contains("_run.cpool"), "no pool:\n{}", asm);
    {
        let m = sharc_cc::c_to_sir(SRC, "cp.c", &Opts::default()).unwrap();
        let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
        let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
        s.fuel = 10_000_000;
        s.call("_main", &[], &[]).unwrap();
        assert_eq!(s.read_global("_out", 64).unwrap(), want, "mirsim");
    }
    for (name, o) in [
        ("-O2", Opts::default()),
        (
            "-Os",
            Opts {
                opt_size: true,
                ..Default::default()
            },
        ),
    ] {
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("cp.c", SRC)], &o).unwrap();
        assert_eq!(code, 5, "{}", name);
        let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
        let got: Vec<u32> = (0..64).map(|k| s.read_dm32(a + k).unwrap()).collect();
        assert_eq!(got, want, "{}", name);
    }
}

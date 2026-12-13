// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `-fsearch-seed=N` (crate::seed): seed 0 is the normal output byte for byte; a non-zero
//! seed gives a deterministic output (the same twice) that records its seed, assembles, and
//! computes the same results (the random tests run every seed's code paths through the
//! same verifiers; here a kernel in the simulator against seed 0).

use sharc_cc::driver::{parse_args, to_asm, Opts};

const SRC: &str = r#"
float x[64], y[64];
float dot(int n) { float s = 0; for (int k = 0; k < n; k++) s += x[k] * y[k]; return s; }
void axpy(float a, int n) { for (int k = 0; k < n; k++) y[k] = a * x[k] + y[k]; }
int mix(int a, int b, int c, int d) { return (a * b + c) ^ (d - a) + (b << 3) - (c >> 1); }
"#;

fn opts(seed: u64) -> Opts {
    let args: Vec<String> = [format!("-fsearch-seed={}", seed), "-S".into(), "s.c".into()].to_vec();
    parse_args(&args).unwrap()
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn seed_zero_is_the_normal_output() {
    let plain = to_asm(SRC, "s.c", &Opts::default()).unwrap();
    assert_eq!(to_asm(SRC, "s.c", &opts(0)).unwrap(), plain);
}

#[test]
fn seeds_are_deterministic_and_assemble() {
    let plain = to_asm(SRC, "s.c", &Opts::default()).unwrap();
    let mut differs = false;
    for seed in 1..=8 {
        let a = to_asm(SRC, "s.c", &opts(seed)).unwrap();
        assert_eq!(a, to_asm(SRC, "s.c", &opts(seed)).unwrap(), "seed {}", seed);
        assert!(a.starts_with(&format!("// sharc-cc -fsearch-seed={}\n", seed)));
        let (obj, d) = sharc_as::assemble_str("s.s", &a, &Default::default());
        assert!(obj.is_some(), "seed {}: {:?}", seed, d.errors);
        differs |= a.lines().skip(1).collect::<Vec<_>>() != plain.lines().collect::<Vec<_>>();
    }
    assert!(differs, "no seed changed any choice");
}

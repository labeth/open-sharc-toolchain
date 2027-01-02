// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The work of a compile stays small for a small ring program: the places tried by the modulo
//! scheduler and the straight-line runs scheduled after allocation, counted (not timed: the
//! counts do not depend on the computer). Both once grew with the number of forms the SIMD
//! trials compare, each searched from the start (the ring program below took 80 seconds).
//! Print the counts with `cargo test -p sharc-cc --test search_work -- --nocapture`.

use sharc_cc::driver::Opts;

/// A delay line read at its oldest sample and six back, a ring of 12 words; the two tap
/// indices take a division each, which the SIMD trials build in many forms.
const RING: &str = r#"
typedef struct { float g, b[12], h, c[12], low; int p; } ring;
float ring_run(ring *d, float *x, int n)
{
    float acc = 0, *b = d->b;
    int i, p = d->p;
    for (i = 0; i < n; i++) {
        float v0 = x[i];
        float v1 = b[(p + 12 - 11) % 12];
        d->low = (v0) * 0.25f + -7.0f / 16.0f;
        b[p] = (((14.0f / 16.0f) * (v1) * 0.25f)) * 0.25f + 5.0f / 16.0f;
        acc = acc + b[(p + 12 - 6) % 12];
        acc = acc * 0.5f + v0;
        if (++p >= 12) p = 0;
    }
    d->p = p;
    return acc;
}
"#;

/// The most places the modulo scheduler may try for [`RING`], and the most runs it may
/// schedule after allocation: about a quarter more than measured.
const PLACES: u64 = 120_000;
const RUNS: u64 = 440;

// TRLC-LINKS: REQ-TC-1630
#[test]
fn a_small_ring_program_takes_little_search() {
    // One thread and no kernel cache: every search is made here, once.
    std::env::set_var("SIR_CLOCK_JOBS", "1");
    std::env::set_var("SIR_CLOCK_CACHE", "0");
    let m = sharc_cc::c_to_sir(RING, "ring.c", &Opts::default()).unwrap();
    let count = || {
        let places = sharc_cc::sched::slots_tried();
        (places, sharc_cc::postsched::runs_scheduled())
    };
    let before = count();
    sharc_cc::compile_mir(&m).unwrap();
    let after = count();
    let (places, runs) = (after.0 - before.0, after.1 - before.1);
    println!("places tried {places}, runs scheduled {runs}");
    assert!(places > 0 && runs > 0, "nothing was counted");
    assert!(places <= PLACES, "{places} places tried, most {PLACES}");
    assert!(runs <= RUNS, "{runs} runs scheduled, most {RUNS}");
}

// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Seeded exploration (`-fsearch-seed=N`): a deterministic source of tie-breaks for the
//! heuristic choices of the backend (scheduler ready-list ties, register choice among
//! equally good registers, the order in which loop transformations are tried, block order).
//! Seed 0 is today's deterministic choice: every function here then returns the value that
//! leaves the original order alone, so the output is byte-identical to a build without the
//! flag. A non-zero seed gives another, equally valid, deterministic choice: the same source
//! with the same seed gives the same output in every process. A build records its seed
//! (the driver writes `// sharc-cc -fsearch-seed=N` at the top of the assembly).
//!
//! The generator is splitmix64, re-seeded per function from the seed and a hash of the
//! function name (FNV-1a), so a function's choices do not depend on the order in which
//! functions are compiled. Callers perturb only true ties: an order key stays
//! `(priority, seed::perturb(id))`.

use std::cell::Cell;

thread_local! {
    pub(crate) static SEED: Cell<u64> = const { Cell::new(0) };
    static STATE: Cell<u64> = const { Cell::new(0) };
}

// TRLC-LINKS: REQ-TC-202
fn fnv1a(s: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in s.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

// TRLC-LINKS: REQ-TC-202
fn splitmix(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

// TRLC-LINKS: REQ-TC-202
/// Sets the seed for the functions compiled next on this thread (the driver, from
/// `Opts.search_seed`).
pub fn set(seed: u64) {
    SEED.with(|s| s.set(seed));
    STATE.with(|s| s.set(0));
}

// TRLC-LINKS: REQ-TC-202
/// The seed `SHARC_CC_SEARCH_SEED` asks for (0 when unset), for the library entry points
/// without driver options (the random tests run seeded builds through it).
pub fn from_env() -> u64 {
    std::env::var("SHARC_CC_SEARCH_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-202
/// The seed in effect.
pub fn get() -> u64 {
    SEED.with(|s| s.get())
}

// TRLC-LINKS: REQ-TC-202
/// Starts a function: its choices depend only on the seed and its name.
pub fn begin_function(name: &str) {
    let seed = get();
    STATE.with(|s| {
        s.set(if seed == 0 {
            0
        } else {
            splitmix(seed ^ fnv1a(name))
        })
    });
}

// TRLC-LINKS: REQ-TC-202
/// Whether choices are perturbed (a non-zero seed).
pub fn active() -> bool {
    get() != 0
}

// TRLC-LINKS: REQ-TC-202
fn next() -> u64 {
    STATE.with(|s| {
        let v = splitmix(s.get());
        s.set(v);
        v
    })
}

// TRLC-LINKS: REQ-TC-202
/// An index in `0..n` for choosing among `n` equally good alternatives: 0 (the first, as
/// without a seed) when the seed is 0 or `n <= 1`.
pub fn pick(n: usize) -> usize {
    if !active() || n <= 1 {
        return 0;
    }
    (next() % n as u64) as usize
}

// TRLC-LINKS: REQ-TC-202
/// A tie-break key for `id` (use as the last component of an order key): 0 for every `id`
/// when the seed is 0, so ties keep their original order; otherwise a pseudo-random but
/// deterministic value of the function's state and `id` (it does not advance the state, so
/// it may be called any number of times in any order).
pub fn perturb(id: u64) -> u64 {
    if !active() {
        return 0;
    }
    let base = STATE.with(|s| s.get());
    splitmix(base ^ splitmix(id))
}

// TRLC-LINKS: REQ-TC-202
/// Runs `f` with `seed` in effect, restoring the previous seed afterwards.
pub fn with<R>(seed: u64, f: impl FnOnce() -> R) -> R {
    let old = get();
    let old_state = STATE.with(|s| s.get());
    set(seed);
    let r = f();
    SEED.with(|s| s.set(old));
    STATE.with(|s| s.set(old_state));
    r
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-202
    #[test]
    fn seed_zero_keeps_the_order() {
        with(0, || {
            begin_function("f");
            assert!(!active());
            assert_eq!(pick(5), 0);
            assert_eq!(perturb(17), 0);
        });
    }

    // TRLC-LINKS: REQ-TC-202
    #[test]
    fn same_seed_same_choices() {
        let run = |seed| {
            with(seed, || {
                begin_function("g");
                (0..20).map(|_| pick(7)).collect::<Vec<_>>()
            })
        };
        assert_eq!(run(3), run(3));
        assert_ne!(run(3), run(4));
        assert!(run(3).iter().all(|&k| k < 7));
    }

    // TRLC-LINKS: REQ-TC-202
    #[test]
    fn choices_depend_on_the_function_not_the_order() {
        let a = with(9, || {
            begin_function("a");
            pick(1000)
        });
        let a2 = with(9, || {
            begin_function("b");
            let _ = pick(1000);
            begin_function("a");
            pick(1000)
        });
        assert_eq!(a, a2);
    }

    // TRLC-LINKS: REQ-TC-202
    #[test]
    fn perturb_is_stable() {
        with(5, || {
            begin_function("h");
            let x = perturb(1);
            let _ = pick(3);
            begin_function("h");
            assert_eq!(perturb(1), x);
        });
    }
}

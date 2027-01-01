// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! The RECIPS and RSQRTS seed ROM tables (PGR 11-41, 11-43): the one model the simulator, the
//! compiler's reference interpreter and other references share, so their results stay
//! bit-identical.
//!
//! The PGR gives the accuracy ("8-bit" / "4-bit accurate"), the index bits and the seed
//! exponents, not the table contents or width; the exact tables are unknown until the probe run
//! on hardware (open question #recips in open-sharc-sim's docs/open-questions.md). Model:
//! - RECIPS: indexed by the 7 MSBs of the fraction; entry k is the seed with the least relative
//!   error over its input interval [a, b) = [1 + k/128, 1 + (k+1)/128), 2/(a+b), as a mantissa
//!   in [1, 2) (times 2) rounded to 23 fraction bits: |seed * x - 1| <= 1/257 < 2^-8 for every
//!   input. Seed exponent -e - 1 (e: unbiased input exponent); every mantissa is below 2.
//! - RSQRTS: indexed by the LSB of the biased exponent and the 6 MSBs of the fraction; entry is
//!   1/sqrt of the lower endpoint, normalized and truncated to 7 fraction bits: error < 2^-6.
//!   Seed exponent -floor(e/2) - 1. PGR 11-43 gives an accuracy of 4 bits, not the values.
//!   Observed: the results of the simulator of CrossCore Embedded Studio for the ADSP-21371 and
//!   the ADSP-21489 (version not recorded; the other comparisons here name 2.12.1) are those of
//!   this formula. It is not in a public manual and not confirmed on hardware. The compiler's
//!   iterations need the 4 bits only, and no correctly rounded result depends on the seed.

/// RECIPS seed fractions (23 bits), by the 7 MSBs of the input fraction:
/// round((255 - 2k) * 2^23 / (257 + 2k)), that is round((4/(a+b) - 1) * 2^23).
pub const RECIPS_FRAC: [u32; 128] = {
    let mut t = [0u32; 128];
    let mut k = 0;
    while k < 128 {
        let num = (255 - 2 * k as u64) << 23;
        let den = 257 + 2 * k as u64;
        // the denominator is odd: never a tie; the quotient is below 2^23
        #[allow(
            clippy::cast_possible_truncation,
            reason = "below 2^23 (const context)"
        )]
        {
            t[k] = ((2 * num + den) / (2 * den)) as u32;
        }
        k += 1;
    }
    t
};

/// For lower endpoint m = n/64, floor(256/sqrt(m)) = isqrt(256² * 64 / n).
/// At m = 1 the fixed seed exponent requires clamping the mantissa below 2.
pub const RSQRTS_FRAC: [u8; 128] = {
    let mut t = [0; 128];
    let mut k = 0;
    while k < 128 {
        let n = (64 + (k & 63)) * if k < 64 { 2 } else { 1 };
        let seed = (256usize * 256 * 64 / n).isqrt();
        #[allow(clippy::cast_possible_truncation, reason = "seed is in 128..=256")]
        {
            t[k] = if seed == 256 { 127 } else { (seed - 128) as u8 };
        }
        k += 1;
    }
    t
};

// TRLC-LINKS: REQ-TC-050
/// The RECIPS seed of a normal input with unbiased exponent `e` and 31-bit fraction field
/// `frac31` (40-bit layout): Some((unbiased seed exponent, 31-bit seed fraction)), or None when
/// e > 125 (the result is a signed zero). The sign is the input's; zero, infinity and NaN
/// inputs are the caller's (PGR 11-41).
pub fn recips(e: i32, frac31: u64) -> Option<(i32, u64)> {
    if e > 125 {
        return None;
    }
    let k = usize::try_from((frac31 >> 24) & 0x7F).unwrap_or(0);
    Some((-e - 1, u64::from(RECIPS_FRAC[k]) << 8))
}

// TRLC-LINKS: REQ-TC-050
/// The RSQRTS seed of a positive normal input with unbiased exponent `e` and 31-bit fraction
/// field `frac31`: (unbiased seed exponent, 31-bit seed fraction). Zero, infinity, negative and
/// NaN inputs are the caller's (PGR 11-43).
pub fn rsqrts(e: i32, frac31: u64) -> (i32, u64) {
    // LSB of the biased exponent e + 127: set for an even e
    let odd = usize::from(e & 1 == 0);
    let k = odd << 6 | usize::try_from((frac31 >> 25) & 0x3F).unwrap_or(0);
    (-e.div_euclid(2) - 1, u64::from(RSQRTS_FRAC[k]) << 24)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn value(e: i32, frac31: u64) -> f64 {
        (1.0 + frac31 as f64 / f64::from(1u32 << 31)) * 2f64.powi(e)
    }

    /// Both ends of every table interval of `bits` index bits (fraction bits 30 down).
    fn interval_ends(bits: u32) -> impl Iterator<Item = u64> {
        let shift = 31 - bits;
        (0..1u64 << bits).flat_map(move |k| [k << shift, (k << shift) | ((1 << shift) - 1)])
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn seeds_meet_the_documented_accuracy() {
        // both ends of every table interval, for even and odd exponents
        for e in [-126, -3, -2, -1, 0, 1, 2, 77, 125] {
            for frac31 in interval_ends(7) {
                let x = value(e, frac31);
                let (se, sf) = recips(e, frac31).unwrap();
                let r = (value(se, sf) * x - 1.0).abs();
                assert!(
                    r <= 1.0 / 257.0 + 1e-9,
                    "RECIPS e {e} frac {frac31:#x}: {r}"
                );
            }
            for frac31 in interval_ends(6) {
                let x = value(e, frac31);
                let (se, sf) = rsqrts(e, frac31);
                let r = (value(se, sf) * x.sqrt() - 1.0).abs();
                assert!(r < 1.0 / 64.0, "RSQRTS e {e} frac {frac31:#x}: {r}");
            }
        }
        assert_eq!(recips(126, 0), None);
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn rsqrts_truncates_the_lower_endpoint_to_seven_fraction_bits() {
        for e in [-1, 0, 1, 2] {
            for frac in interval_ends(6) {
                let lower = value(e, frac >> 25 << 25);
                let (se, sf) = rsqrts(e, frac);
                let scaled = 128.0 / (lower.sqrt() * 2f64.powi(se));
                assert_eq!(value(0, sf) * 128.0, scaled.floor().min(255.0));
            }
        }
    }

    /// The RSQRTS seed this model had before: the interval's midpoint, rounded to 4 fraction
    /// bits. Another reading of the same 4 bits of accuracy.
    fn midpoint_seed(e: i32, frac31: u64) -> f64 {
        let m = 1.0 + ((frac31 >> 25) as f64 + 0.5) / 64.0;
        let m = if e & 1 == 0 { m } else { 2.0 * m };
        value(-e.div_euclid(2) - 1, 0) * (32.0 / m.sqrt()).round().min(31.0) / 16.0
    }

    /// Largest and mean error, relative to 2^-24, of `steps` steps of PGR 11-43 in single
    /// precision.
    fn newton(steps: u32, seed: impl Fn(i32, u64) -> f64) -> (f64, f64) {
        let (mut state, mut worst, mut sum) = (1u64, 0f64, 0f64);
        const N: u32 = 400_000;
        for _ in 0..N {
            state = state
                .wrapping_mul(0x5851_F42D_4C95_7F2D)
                .wrapping_add(0x1405_7B7E_F767_814F);
            #[allow(clippy::cast_possible_truncation, reason = "0..=252")]
            let e = ((state >> 32) % 253) as i32 - 126;
            let frac31 = state >> 41 << 8;
            #[allow(clippy::cast_possible_truncation, reason = "single precision is meant")]
            let (x, mut y) = (value(e, frac31) as f32, seed(e, frac31) as f32);
            for _ in 0..steps {
                y = 0.5 * y * (3.0 - x * y * y);
            }
            let error = (f64::from(y) * value(e, frac31).sqrt() - 1.0).abs() * 2f64.powi(24);
            (worst, sum) = (worst.max(error), sum + error);
        }
        (worst, sum / f64::from(N))
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn newton_steps_are_as_accurate_as_from_the_rounded_midpoint() {
        let seed = |e, frac31| {
            let (se, sf) = rsqrts(e, frac31);
            value(se, sf)
        };
        for steps in 0..=3 {
            let (new, old) = (newton(steps, seed), newton(steps, midpoint_seed));
            eprintln!("{steps} steps: {new:?} from this seed, {old:?} from the midpoint");
            // (rounding alone is left after three steps: the same within a hundredth)
            assert!(
                new.0 <= old.0 * 1.01 && new.1 <= old.1 * 1.01,
                "{steps} steps"
            );
        }
    }
}

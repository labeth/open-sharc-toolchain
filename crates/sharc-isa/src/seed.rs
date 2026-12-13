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
//!   1/sqrt of the interval midpoint as a mantissa in [1, 2) rounded to 4 fraction bits (clamped
//!   below 2): error < 2^-4. Seed exponent -floor(e/2) - 1.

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

/// RSQRTS seed fractions (4 bits), by (LSB of the biased exponent) << 6 | (6 MSBs of the
/// fraction): min(round(32 / sqrt(m)), 31) - 16 with m = 1 + (k + 0.5)/64, doubled for an even
/// biased exponent.
pub const RSQRTS_FRAC: [u8; 128] = [
    7, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 11,
    11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8,
    8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7,
];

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
    (-e.div_euclid(2) - 1, u64::from(RSQRTS_FRAC[k]) << 27)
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
                assert!(r < 1.0 / 16.0, "RSQRTS e {e} frac {frac31:#x}: {r}");
            }
        }
        assert_eq!(recips(126, 0), None);
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn rsqrts_table_is_its_formula() {
        for (k, &t) in RSQRTS_FRAC.iter().enumerate() {
            let odd = k >> 6;
            let m = (1.0 + ((k & 63) as f64 + 0.5) / 64.0) * if odd == 1 { 1.0 } else { 2.0 };
            let m5 = (32.0 / m.sqrt()).round().min(31.0);
            assert_eq!(f64::from(t), m5 - 16.0, "entry {k}");
        }
    }
}

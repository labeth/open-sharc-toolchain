// ENGMODEL-OWNER-UNIT: FU-TC-OBJ
//! Kani proof harnesses, built only by `cargo kani` (scripts/kani.sh): every SHARC relocation
//! type writes its field and nothing else (docs/object-format.md). A proof that the object reader
//! never panics did not fit in 4 GB of CBMC even for 60-byte inputs with one section header; the
//! reader stays covered by its tests and the elf fuzz target.

#![cfg(kani)]

use crate::reloc::{RelocType, ALL};

// TRLC-LINKS: REQ-TC-012
/// For every relocation type and every value it accepts, applying it changes only the bits of
/// its field, and reading the field back gives the value (modulo the field width; exactly for
/// a value in the range of the field's own signedness).
#[kani::proof]
fn reloc_apply_writes_only_its_field() {
    let i: usize = kani::any();
    kani::assume(i < ALL.len());
    let r = ALL[i];
    let word: u64 = kani::any();
    let value: i64 = kani::any();
    let applied = r.apply(word, value);
    kani::cover!(applied.is_err());
    let Ok(out) = applied else { return };
    let m = r.mask();
    assert_eq!(out & !m, word & !m);
    kani::cover!(r.signed && value < 0);
    if r.width == 0 {
        return;
    }
    let back = r.extract(out);
    let fm = (1u64 << r.width) - 1;
    assert_eq!((back as u64) & fm, (value as u64) & fm);
    if in_own_range(&r, value) {
        assert_eq!(back, value);
    }
}

/// Whether `value` is in the range of the field read with its own signedness.
fn in_own_range(r: &RelocType, value: i64) -> bool {
    let w = u32::from(r.width);
    if r.signed {
        value >= -(1i64 << (w - 1)) && value < (1i64 << (w - 1))
    } else {
        value >= 0 && value < (1i64 << w)
    }
}

// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! Kani proof harnesses, built only by `cargo kani` (scripts/kani.sh).
//!
//! Each harness proves its property for every input of the stated width, not for samples: the
//! decode and encode tables of PGR chapters 10-12 give back the field they decoded. The whole
//! 48-bit decode/encode round trip (every form in both spaces) did not finish within 20 minutes
//! and 4 GB of CBMC; it stays covered by the round_trip_random test and the isa_decode fuzz
//! target.

use crate::compute::{Compute, MulOp, ShortCompute};
use crate::insn::{size_mask, FORMS};

// TRLC-LINKS: REQ-TC-002
/// Every 23-bit COMPUTE field (PGR table 12-1) decodes to an operation that encodes back to
/// the same field, the invalid encodings included (they are kept as `Compute::Invalid`).
#[kani::proof]
#[kani::unwind(50)]
fn compute_field_round_trip() {
    let c: u32 = kani::any::<u32>() & 0x7F_FFFF;
    let d = Compute::decode(c);
    assert_eq!(d.encode(), Some(c));
    kani::cover!(matches!(d, Compute::MulAlu { .. }));
    kani::cover!(matches!(d, Compute::Invalid(_)));
}

// TRLC-LINKS: REQ-TC-002
/// Every 8-bit multiplier opcode that decodes (PGR table 12-5) encodes back to itself.
#[kani::proof]
#[kani::unwind(50)]
fn mul_opcode_round_trip() {
    let op: u8 = kani::any();
    let d = MulOp::decode(op);
    if let Some(m) = d {
        assert_eq!(m.encode(), op);
    }
    kani::cover!(d.is_some());
    kani::cover!(d.is_none());
}

// TRLC-LINKS: REQ-TC-002
/// Every 12-bit short compute field of the VISA type 2c form (PGR 11-94) round-trips.
#[kani::proof]
#[kani::unwind(50)]
fn short_compute_round_trip() {
    let sc: u32 = kani::any::<u32>() & 0xFFF;
    assert_eq!(ShortCompute::decode(sc).encode(), sc);
}

// TRLC-LINKS: REQ-TC-001
/// For every form of the table and every word with its fixed bits, extracting the fields and
/// packing them again gives back exactly the bits the form defines (fixed bits and fields): no
/// field is out of its range and none loses a bit.
#[kani::proof]
#[kani::unwind(16)]
fn form_fields_pack_what_they_extract() {
    let i: usize = kani::any();
    kani::assume(i < FORMS.len());
    let f = &FORMS[i];
    let w = (kani::any::<u64>() & size_mask(f.size) & !f.mask) | f.value;
    assert_eq!(f.pack(&f.extract(w)), Ok(w & f.used_mask()));
    assert_eq!(f.used_mask() & f.reserved_mask(), 0);
    kani::cover!(f.size == 1);
    kani::cover!(f.size == 3);
}

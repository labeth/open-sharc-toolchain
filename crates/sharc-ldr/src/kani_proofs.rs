// ENGMODEL-OWNER-UNIT: FU-TC-LDR
//! Kani proof harnesses, built only by `cargo kani` (scripts/kani.sh): the packing of the loader
//! format (Loader manual 5-26..5-28) loses no bit, and block tags are recognised exactly. A proof
//! that the stream walker never panics did not fit in 4 GB of CBMC even for five-word streams
//! (the cost is the formatting of its messages); the walker stays covered by its tests.

use crate::stream::{pack16, pack48, pack64, unpack16, unpack48, unpack64, Tag};

const W48: u64 = 0xFFFF_FFFF_FFFF;

// TRLC-LINKS: REQ-TC-030
/// Two 48-bit instructions packed into three 32-bit words (Table 5-13) unpack to themselves.
#[kani::proof]
#[kani::unwind(20)]
fn pack48_round_trip() {
    let a: u64 = kani::any::<u64>() & W48;
    let b: u64 = kani::any::<u64>() & W48;
    let words = pack48(&[a, b]);
    assert_eq!(words.len(), 3);
    assert_eq!(unpack48(&words), [a, b]);
}

// TRLC-LINKS: REQ-TC-030
/// An odd count of 48-bit instructions is padded with one zero instruction (5-26).
#[kani::proof]
#[kani::unwind(20)]
fn pack48_pads_odd_count_with_zero() {
    let a: u64 = kani::any::<u64>() & W48;
    let words = pack48(&[a]);
    assert_eq!(unpack48(&words), [a, 0]);
}

// TRLC-LINKS: REQ-TC-030
/// 16-bit words packed two per 32-bit word (Table 5-14) and 64-bit words packed low half first
/// (Table 5-15) unpack to themselves.
#[kani::proof]
#[kani::unwind(20)]
fn pack16_and_pack64_round_trip() {
    let a: u64 = kani::any::<u64>() & 0xFFFF;
    let b: u64 = kani::any::<u64>() & 0xFFFF;
    assert_eq!(unpack16(&pack16(&[a, b])), [a, b]);
    let x: u64 = kani::any();
    assert_eq!(unpack64(&pack64(&[x])), [x]);
}

// TRLC-LINKS: REQ-TC-032
/// A block tag word is recognised exactly when it is one of the twelve tags of Table 5-12, and
/// a recognised tag gives back its word.
#[kani::proof]
fn tag_word_round_trip() {
    let w: u32 = kani::any();
    let t = Tag::from_word(w);
    if let Some(t) = t {
        assert_eq!(t.code(), w);
    }
    assert_eq!(t.is_some(), w <= 0xB);
    kani::cover!(t == Some(Tag::FinalInit));
}

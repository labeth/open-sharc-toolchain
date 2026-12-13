// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! The C front end (preprocess, parse, check) on arbitrary source: diagnostics, never a panic.
#![no_main]
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Ok(src) = std::str::from_utf8(data) {
        let _ = cfront::parse(src, "fuzz.c", &cfront::Options::default());
    }
});

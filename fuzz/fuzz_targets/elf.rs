// ENGMODEL-OWNER-UNIT: FU-TC-OBJ
//! The object-file reader on arbitrary bytes: an error, never a panic.
#![no_main]
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let _ = sharc_obj::Object::parse(data);
});

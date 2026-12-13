// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! The assembler on arbitrary source text: diagnostics, never a panic. `.include` finds no files.
#![no_main]
use libfuzzer_sys::fuzz_target;
use std::path::Path;

struct NoFiles;
impl sharc_as::pp::Fs for NoFiles {
    // TRLC-LINKS: REQ-TC-011
    fn read(&self, _: &Path) -> Option<String> {
        None
    }
}

fuzz_target!(|data: &[u8]| {
    if let Ok(text) = std::str::from_utf8(data) {
        let _ = sharc_as::assemble_with_fs(
            (Path::new("fuzz.s"), text),
            &sharc_as::Options::default(),
            &NoFiles,
        );
    }
});

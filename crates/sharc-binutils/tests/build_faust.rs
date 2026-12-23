// ENGMODEL-OWNER-UNIT: FU-TC-BINUTILS
//! `sharc-build -o app.ldr main.c gain.dsp`: a Faust program as an input (docs/faust.md). Needs
//! the SIR backend (`$FAUST_SIR` or `target/faust-sir/bin/faust-sir`, tools/faust-sir/build.sh)
//! and sharc-cc.

mod common;

use repo_policy::needs::have;
use std::path::{Path, PathBuf};
use std::process::Command;

const GAIN: &str = "import(\"stdfaust.lib\");\nprocess = *(hslider(\"gain\", 0.5, 0, 1, 0.01)) : fi.lowpass(2, 1000);\n";
const MAIN: &str = "#include \"gain.h\"\nstatic gain dsp;\nstatic float in0[32], out0[32];\n\
int main(void)\n{\n    float *ins[1] = {in0};\n    float *outs[1] = {out0};\n    initgain(&dsp, 48000);\n\
    computegain(&dsp, 32, ins, outs);\n    return 0;\n}\n";

/// The Faust compiler with the SIR backend, if it is built.
fn faust_sir() -> Option<PathBuf> {
    let built = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/faust-sir/bin/faust-sir");
    let p = std::env::var_os("FAUST_SIR").map_or(built, PathBuf::from);
    have(
        p.exists(),
        "faust-sir (FAUST_SIR or tools/faust-sir/build.sh)",
    )
    .then_some(p)
}

// TRLC-LINKS: REQ-TC-030, REQ-TC-055
#[test]
fn sharc_build_takes_a_faust_program() {
    let (Some(fs), Some(cc)) = (faust_sir(), common::sharc_cc()) else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("sharc-build-faust-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("gain.dsp"), GAIN).unwrap();
    std::fs::write(dir.join("main.c"), MAIN).unwrap();
    std::fs::write(
        dir.join("rev.dsp"),
        "import(\"stdfaust.lib\");\nprocess = re.satrev;\n",
    )
    .unwrap();
    let build = |dsp: &str| {
        Command::new(env!("CARGO_BIN_EXE_sharc-build"))
            .current_dir(&dir)
            .env("FAUST_SIR", &fs)
            .env("SHARC_CC", &cc)
            .env("SIR_CLOCK_CACHE", "0")
            .args(["-o", "app.ldr", "main.c", dsp])
            .output()
            .unwrap()
    };
    let o = build("gain.dsp");
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let h = std::fs::read_to_string(dir.join("gain.h")).unwrap();
    assert!(h.contains("typedef struct { float w[") && h.contains("void computegain(gain* dsp"));
    assert!(h.contains("filters.lib/lowpass:license: MIT-style STK-4.3 license"));
    assert!(dir.join("app.ldr").exists());
    // re.satrev uses fb_comb_common, which declares no licence: the gate stops the build
    let o = build("rev.dsp");
    assert!(!o.status.success());
    let err = String::from_utf8_lossy(&o.stderr);
    assert!(err.contains("fb_comb_common"), "{err}");
    let _ = std::fs::remove_dir_all(&dir);
}

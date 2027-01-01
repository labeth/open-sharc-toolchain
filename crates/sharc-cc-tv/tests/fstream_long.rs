// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! A long frame stream (sharc-cc `fstream`, more than 33 words: the last read steps back
//! through a modify register set before the loop) under the machine-IR check of stage
//! `fstream`: PROVEN.

use sharc_cc::driver::parse_args;

/// Sixty loop invariants that spill to the frame and are read once per iteration, in order.
const SRC: &str = r#"
void run(float *out, const float *in, const float *k, int n)
{
    float c0 = k[0] * k[1];
    float c1 = k[1] * k[2];
    float c2 = k[2] * k[3];
    float c3 = k[3] * k[4];
    float c4 = k[4] * k[5];
    float c5 = k[5] * k[6];
    float c6 = k[6] * k[7];
    float c7 = k[7] * k[8];
    float c8 = k[8] * k[9];
    float c9 = k[9] * k[10];
    float c10 = k[10] * k[11];
    float c11 = k[11] * k[12];
    float c12 = k[12] * k[13];
    float c13 = k[13] * k[14];
    float c14 = k[14] * k[15];
    float c15 = k[15] * k[16];
    float c16 = k[16] * k[17];
    float c17 = k[17] * k[18];
    float c18 = k[18] * k[19];
    float c19 = k[19] * k[20];
    float c20 = k[20] * k[21];
    float c21 = k[21] * k[22];
    float c22 = k[22] * k[23];
    float c23 = k[23] * k[24];
    float c24 = k[24] * k[25];
    float c25 = k[25] * k[26];
    float c26 = k[26] * k[27];
    float c27 = k[27] * k[28];
    float c28 = k[28] * k[29];
    float c29 = k[29] * k[30];
    float c30 = k[30] * k[31];
    float c31 = k[31] * k[32];
    float c32 = k[32] * k[33];
    float c33 = k[33] * k[34];
    float c34 = k[34] * k[35];
    float c35 = k[35] * k[36];
    float c36 = k[36] * k[37];
    float c37 = k[37] * k[38];
    float c38 = k[38] * k[39];
    float c39 = k[39] * k[40];
    float c40 = k[40] * k[41];
    float c41 = k[41] * k[42];
    float c42 = k[42] * k[43];
    float c43 = k[43] * k[44];
    float c44 = k[44] * k[45];
    float c45 = k[45] * k[46];
    float c46 = k[46] * k[47];
    float c47 = k[47] * k[48];
    float c48 = k[48] * k[49];
    float c49 = k[49] * k[50];
    float c50 = k[50] * k[51];
    float c51 = k[51] * k[52];
    float c52 = k[52] * k[53];
    float c53 = k[53] * k[54];
    float c54 = k[54] * k[55];
    float c55 = k[55] * k[56];
    float c56 = k[56] * k[57];
    float c57 = k[57] * k[58];
    float c58 = k[58] * k[59];
    float c59 = k[59] * k[60];
    for (int i = 0; i < n; i++) {
        float y = in[i];
        y = y * c0 + c1;
        y = y * c2 + c3;
        y = y * c4 + c5;
        y = y * c6 + c7;
        y = y * c8 + c9;
        y = y * c10 + c11;
        y = y * c12 + c13;
        y = y * c14 + c15;
        y = y * c16 + c17;
        y = y * c18 + c19;
        y = y * c20 + c21;
        y = y * c22 + c23;
        y = y * c24 + c25;
        y = y * c26 + c27;
        y = y * c28 + c29;
        y = y * c30 + c31;
        y = y * c32 + c33;
        y = y * c34 + c35;
        y = y * c36 + c37;
        y = y * c38 + c39;
        y = y * c40 + c41;
        y = y * c42 + c43;
        y = y * c44 + c45;
        y = y * c46 + c47;
        y = y * c48 + c49;
        y = y * c50 + c51;
        y = y * c52 + c53;
        y = y * c54 + c55;
        y = y * c56 + c57;
        y = y * c58 + c59;
        out[i] = y;
    }
}
"#;

// TRLC-LINKS: REQ-TC-467
/// An immediate of the assembly text as a signed word.
fn immediate(value: &str) -> Option<i32> {
    match value.strip_prefix("0x") {
        Some(hex) => u32::from_str_radix(hex, 16).ok().map(|n| n as i32),
        None => value.parse::<i32>().ok(),
    }
}

// TRLC-LINKS: REQ-TC-467
/// What the parts of `line` last load into modify register `m`: whether it is negative.
fn sets_negative(line: &str, m: usize) -> Option<bool> {
    let set = format!("M{m}=");
    let value = line
        .split([',', ';'])
        .filter_map(|part| part.strip_prefix(&set))
        .next_back()?;
    Some(immediate(value).is_some_and(|n| n < 0))
}

// TRLC-LINKS: REQ-TC-467
/// A load `DM(Ix, My)` whose modify register is negative. Tracks the register's set-up and
/// matches a load's right side, not e.g. DM(I4,M4) = R0 with M4 = 2 (an unrelated SIMD store).
fn loads_backwards(asm: &str) -> bool {
    let mut negative = [false; 5];
    asm.lines().any(|l| {
        let line: String = l.chars().filter(|c| !c.is_whitespace()).collect();
        for (m, is_negative) in negative.iter_mut().enumerate() {
            *is_negative = sets_negative(&line, m).unwrap_or(*is_negative);
        }
        negative.iter().enumerate().any(|(m, &is_negative)| {
            is_negative && (0..8).any(|i| line.contains(&format!("=DM(I{i},M{m})")))
        })
    })
}

// TRLC-LINKS: REQ-TC-467
/// The stream variant is forced (`SHARC_CC_FSTREAM=only`, `SHARC_CC_CSTREAM_TRACE=force`) and
/// validated without SIMD; its last read is `DM(Ix, My)` with a negative modifier.
#[test]
fn long_frame_stream_validates() {
    std::env::set_var("SHARC_CC_FSTREAM", "only");
    std::env::set_var("SHARC_CC_CSTREAM_TRACE", "force");
    std::env::set_var("SIR_TV_STAGE", "fstream");
    let validator = sharc_cc_tv::install();
    let args: Vec<String> = ["-fvalidate", "-O2", "-ffast-math", "-fno-simd", "-S", "t.c"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let o = parse_args(&args).unwrap();
    let asm = sharc_cc::driver::to_asm(SRC, "t.c", &o).expect("validated");
    let stats = validator.stats.lock().unwrap();
    let proof = stats.passes.get("mir:fstream").expect("fstream checked");
    assert!(proof.proven > 0, "no proven frame-stream transformation");
    assert_eq!(proof.unknown + proof.unconfirmed + proof.cex, 0);
    assert!(loads_backwards(&asm), "no long stream step back in\n{asm}");
}

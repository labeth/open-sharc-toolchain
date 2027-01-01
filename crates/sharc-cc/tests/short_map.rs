// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Short float maps must respect the sequential C order even for partial overlap.

mod simrun;
use sharc_cc::driver::{parse_args, to_asm};
use sharc_isa::target::Cpu;

// TRLC-LINKS: REQ-TC-051
#[test]
fn only_independent_interleaves_skip_alias_checks() {
    let source = "void interleave(int *out, float *left, float *right) {
        int *restrict d = out;
        float *restrict a = left, *restrict b = right;
        for (int i=0; i<8; i++) { d[0]=(int)a[i]; d[1]=(int)b[i]; d+=2; }
    }";
    let marked = |s: &str| {
        let opts = parse_args(&["-O2".into()]).unwrap();
        let m = sharc_cc::driver::to_sir(s, "streams.c", &opts).unwrap();
        m.funcs
            .iter()
            .flat_map(|f| &f.blocks)
            .flat_map(|b| &b.insts)
            .any(|i| i.flags.streams)
    };
    assert!(marked(source));
    assert!(!marked(&source.replace("restrict b", "b")));
    assert!(!marked(&source.replace("i++", "i++, out[0]++")));
    assert!(!marked(&source.replace("d+=2", "d+=1")));

    let data = "int outbuf[16]; float samples[16] = {
        1.5,2.5,3.5,4.5,5.5,6.5,7.5,8.5,-9.5,-10.5,-11.5,-12.5,-13.5,-14.5,-15.5,-16.5};";
    let asm = compile(&format!("{data}{source}"), true);
    let linked = simrun::build_for(&asm, "_interleave", Cpu::Adsp2137x).unwrap();
    let (out, src) = (linked.sym("_outbuf"), linked.sym("_samples"));
    let (_, _, _, mut sim) = simrun::run(&linked, &[out, src, src + 8], 0).unwrap();
    for i in 0..8 {
        assert_eq!(simrun::read_dm32(&mut sim, out + 2 * i), Some(i + 1));
        assert_eq!(
            simrun::read_dm32(&mut sim, out + 2 * i + 1),
            Some((9 + i).wrapping_neg())
        );
    }
}

// TRLC-LINKS: REQ-TC-428, REQ-TC-053
#[test]
fn strided_scatter_rewinds_and_rounds_before_scaling() {
    let words: Vec<i32> = (0..64)
        .map(|i| (16_777_217 + 3 * i) * if i % 3 == 0 { -1 } else { 1 })
        .collect();
    let values = words
        .iter()
        .map(i32::to_string)
        .collect::<Vec<_>>()
        .join(",");
    let stores = (0..8)
        .map(|i| format!("out[{i}][s] = (float)p[{i}] * gain;"))
        .collect::<String>();
    let asm = compile(
        &format!(
            "int samples[64] = {{{values}}}; float out[8][8];
        void scatter(float gain) {{ int *p = samples;
            for (int s=0; s<8; s++) {{ {stores} p+=8; }}
        }}"
        ),
        true,
    );
    let linked = simrun::build_for(&asm, "_scatter", Cpu::Adsp2137x).unwrap();
    let (_, _, _, mut sim) = simrun::run(&linked, &[0.75f32.to_bits()], 0).unwrap();
    for (i, x) in words.into_iter().enumerate() {
        let addr = linked.sym("_out") + (8 * (i % 8) + i / 8) as u32;
        assert_eq!(
            simrun::read_dm32(&mut sim, addr),
            Some((x as f32 * 0.75).to_bits()),
            "sample {i}"
        );
    }
}

const MAP: &str = "
float arena[24] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24};
void map(float *dst, const float *src, float scale) {
    #pragma loop_count(8,8,2)
    #pragma vector_for
    for (int i = 0; i < 8; i++) dst[i] = scale * src[i];
}";

// TRLC-LINKS: REQ-TC-054
/// The `n` words of DM from `base` on.
fn words(sim: &mut sharc::Sharc, base: u32, n: u32) -> Vec<u32> {
    (base..base + n)
        .map(|a| simrun::read_dm32(sim, a).unwrap())
        .collect()
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-1280
#[test]
fn adjacent_maps_keep_both_lanes_and_their_own_gain() {
    for (gain, second) in [("a", 0.25f32), ("b", -0.5)] {
        let asm = compile(
            &format!(
                "float data[16] = {{1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}};
            float result[16];
            void pair(float a, float b) {{
                #pragma vector_for
                for (int i=0;i<8;i++) result[i]=a*data[i];
                #pragma vector_for
                for (int i=8;i<16;i++) result[i]={gain}*data[i];
            }}"
            ),
            true,
        );
        let linked = simrun::build_for(&asm, "_pair", Cpu::Adsp2137x).unwrap();
        let (_, _, _, mut sim) =
            simrun::run(&linked, &[0.25f32.to_bits(), (-0.5f32).to_bits()], 0).unwrap();
        let expected = (0..16).map(|i| (i + 1) as f32 * [0.25, second][i / 8]);
        assert_eq!(
            words(&mut sim, linked.sym("_result"), 16),
            expected.map(f32::to_bits).collect::<Vec<_>>()
        );
    }
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-091
fn compile(src: &str, internal: bool) -> String {
    let mut args = vec!["-O2".into(), "-mcpu=adsp-2137x".into()];
    if internal {
        args.push("-finternal-pointers".into());
    }
    to_asm(src, "map.c", &parse_args(&args).unwrap()).unwrap()
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-091
#[test]
fn short_map_needs_internal_memory_and_simd_permission() {
    assert!(!compile(MAP, false).contains("BIT SET MODE1"));
    let scalar = MAP.replace("vector_for", "no_vectorization");
    assert!(!compile(&scalar, true).contains("BIT SET MODE1"));
    let independent = compile(MAP, true);
    assert!(
        independent.contains("BIT SET MODE1") && !independent.contains("COMPU"),
        "{independent}"
    );
    assert!(compile(&MAP.replace("vector_for", "vector_for(2)"), true).contains("COMPU"));
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-091
#[test]
fn short_map_preserves_forward_overlap_and_operand_order() {
    let apply = |op: &str, x: f32| if op == "*" { 2.0 * x } else { 2.0 - x };
    for op in ["*", "-"] {
        let asm = compile(
            &MAP.replace("#pragma vector_for", "")
                .replace(" * src", &format!(" {op} src")),
            true,
        );
        assert_eq!(asm.matches("BIT SET MODE1").count(), 1, "{asm}");
        let linked = simrun::build_for(&asm, "_map", Cpu::Adsp2137x).unwrap();
        let base = linked.sym("_arena");
        for dst in 0..=16 {
            let mut expected: [f32; 24] = std::array::from_fn(|i| (i + 1) as f32);
            (0..8).for_each(|i| expected[dst + i] = apply(op, expected[8 + i]));
            let args = [base + dst as u32, base + 8, 2f32.to_bits()];
            let (_, _, _, mut sim) = simrun::run(&linked, &args, 0).unwrap();
            let got = words(&mut sim, base, 24);
            assert_eq!(got, expected.map(f32::to_bits), "{op} dst={dst}\n{asm}");
        }
    }
}

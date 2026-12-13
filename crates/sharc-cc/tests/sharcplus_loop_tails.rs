// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! SHARC+ loop tails (PRM 4-41): compiled loop bodies whose last instructions call a division
//! or square-root fix-up stub. For SHARC+ the compiler keeps every call out of the last five
//! instructions of a loop, and its output carries `.strict_loop_tails`, so sharc-as would
//! reject one there; the ADSP-2146x output keeps its last-three rule and has no directive.

use sharc_cc::driver::{assemble, parse_args, to_asm, Opts};
use sharc_isa::target::Cpu;

const SRC: &str = r#"
float a[64], b[64], y[64];

void div_last(int n)
{
    for (int i = 0; i < n; i++)
        y[i] = a[i] / b[i];
}

void div_two(int n)
{
    for (int i = 0; i < n; i++)
        y[i] = a[i] / b[i] + b[i] / a[i];
}

void sqrt_last(int n)
{
    for (int i = 0; i < n; i++)
        y[i] = __builtin_sqrtf(a[i]);
}

float div_acc(int n)
{
    float s = 0;
    for (int i = 0; i < n; i++)
        s += 1.0f / (a[i] + s);
    return s;
}

void nested(int n)
{
    for (int j = 0; j < n; j++)
        for (int i = 0; i < 8; i++)
            y[8 * j + i] = a[i] / b[j];
}
"#;

/// The options of `args` for `cpu`.
fn opts(args: &[&str], cpu: Cpu) -> Opts {
    let v: Vec<String> = args.iter().map(|s| s.to_string()).collect();
    Opts {
        cpu,
        ..parse_args(&v).unwrap()
    }
}

/// sharc-as findings on `asm` for `cpu` (errors, warnings).
fn findings(asm: &str, cpu: Cpu) -> (Vec<String>, Vec<String>) {
    let o = sharc_as::Options {
        cpu,
        ..Default::default()
    };
    let (_, d) = sharc_as::assemble_str("t.s", asm, &o);
    (d.errors, d.warnings)
}

// TRLC-LINKS: REQ-TC-162, REQ-TC-163
/// Fix-up calls in loop bodies compiled for SHARC+ (-O2, -Os, -ffast-math, without unrolling,
/// without modulo scheduling) stay out of the last five instructions (no sharc-as loop-tail
/// finding), and the output is marked as compiler output.
#[test]
fn sharc_plus_calls_leave_loop_tails() {
    let sets: [&[&str]; 5] = [
        &["-O2"],
        &["-Os"],
        &["-ffast-math"],
        &["-fno-unroll-loops"],
        &["-fno-modulo-sched"],
    ];
    for args in sets {
        let o = opts(args, Cpu::Adsp2156x);
        let asm = to_asm(SRC, "t.c", &o).unwrap();
        assert!(asm.starts_with("    .strict_loop_tails;\n"), "{args:?}");
        assert!(asm.contains("CALL"), "{args:?}: no fix-up call compiled");
        let (e, w) = findings(&asm, Cpu::Adsp2156x);
        let tail = |m: &String| m.contains("last five") || m.contains("IF NOT LCE");
        assert!(e.is_empty(), "{args:?}: {e:?}");
        assert!(!w.iter().any(tail), "{args:?}: {w:?}");
        assemble(&asm, "t.s", &o).unwrap();
    }
}

// TRLC-LINKS: REQ-TC-162
/// The ADSP-2146x output has no directive and no SHARC+ padding: the same code with and
/// without `-mcpu=adsp-21469` (golden_2146x guards the bytes of the benchmark kernels).
#[test]
fn adsp2146x_loop_tails_unchanged() {
    let o = opts(&["-O2"], Cpu::Adsp2146x);
    let asm = to_asm(SRC, "t.c", &o).unwrap();
    assert!(!asm.contains(".strict_loop_tails"));
    assert_eq!(asm, to_asm(SRC, "t.c", &parse_args(&[]).unwrap()).unwrap());
    let (e, _) = findings(&asm, Cpu::Adsp2146x);
    assert!(e.is_empty(), "{e:?}");
}

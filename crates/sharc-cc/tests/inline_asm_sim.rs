// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Inline assembly with operands (`asm("..." : outputs : inputs : clobbers)`, constraints
//! in `sharc_cc::isel`): C programs run in the `sharc` simulator against expected values.

mod simrun;

const SRC: &str = r#"
int out[16];
int data[8] = { 10, 20, 30, 40, 50, 60, 70, 80 };

int add(int a, int b)
{
    int r;
    asm("%0 = %1 + %2;" : "=r"(r) : "r"(a), "r"(b));
    return r;
}

float fma3(float a, float b, float c)
{
    float r;
    /* The output is written before the last input is read: never the same register. */
    asm("%F0 = %F1 * %F2;\n%F0 = %F0 + %F3;" : "=r"(r) : "r"(a), "r"(b), "r"(c));
    return r;
}

int addk(int x)
{
    asm("%0 = %0 + %1;" : "+r"(x) : "r"(5));
    return x;
}

int load_at(int *p)
{
    int r;
    asm("%0 = DM(%2, %1);" : "=r"(r) : "i"(p), "n"(3));
    return r;
}

int *step2(int *p)
{
    asm("MODIFY(%0, 2);" : "+i"(p));
    return p;
}

int keep_across_clobbers(int a, int b)
{
    int t = a * 3, u = b - 1;
    asm("R0 = 0; R1 = 0; R2 = 0; R3 = 7; R4 = 0; R8 = 0; R12 = 0;"
        : : : "R0", "R1", "R2", "R3", "R4", "R8", "R12");
    return t + u;
}

int sum_loop(int n)
{
    int s = 0;
    for (int k = 0; k < n; k++) {
        int v;
        asm("%0 = DM(0, %1);" : "=r"(v) : "i"(&data[k]));
        s += v;
    }
    return s;
}

int main(void)
{
    union { float f; int w; } u;
    out[0] = add(40, 2);
    u.f = fma3(1.5f, 4.0f, 0.25f);
    out[1] = u.w;
    out[2] = addk(37);
    out[3] = load_at(data);
    out[4] = *step2(data + 1);
    out[5] = keep_across_clobbers(11, 5);
    out[6] = sum_loop(8);
    return 0;
}
"#;

// TRLC-LINKS: REQ-TC-070
#[test]
fn inline_asm_operands_in_simulator() {
    let (_, _, s, exe) = simrun::run_c_program(&[("asm.c", SRC)]).unwrap();
    let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    let got: Vec<u32> = (0..7).map(|k| s.read_dm32(a + k).unwrap()).collect();
    let want = [42, 6.25f32.to_bits(), 42, 40, 40, 37, 360];
    assert_eq!(got, want);
}

/// Constraint errors are reported, not miscompiled.
#[test]
fn inline_asm_rejects_unsupported_operands() {
    let o = sharc_cc::driver::Opts::default();
    for (src, msg) in [
        (
            "int f(int a) { int r; asm(\"%0 = %1;\" : \"=m\"(r) : \"r\"(a)); return r; }",
            "output constraint",
        ),
        (
            "int f(int a) { int r, q; asm(\"\" : \"=r\"(r), \"=r\"(q) : \"r\"(a)); return r + q; }",
            "at most one output",
        ),
        (
            "int f(int a) { asm(\"\" : : \"r\"(a) : \"I7\"); return a; }",
            "cannot clobber",
        ),
        (
            "int f(int a) { asm(\"%0\" : : \"n\"(a)); return a; }",
            "must be a constant",
        ),
    ] {
        let e = sharc_cc::driver::to_asm(src, "e.c", &o).unwrap_err();
        assert!(e.contains(msg), "{}: {}", src, e);
    }
}

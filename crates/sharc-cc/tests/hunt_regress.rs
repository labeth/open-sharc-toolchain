// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Reduced reproducers of the random-program bug hunt (crates/sharc-bench/hunt): whole C
//! programs compiled with several option sets, linked with crt0 and libsharc-rt and run in the
//! simulator; main's result must equal the x86 build's (given per case).

mod simrun;
use sharc_cc::driver::Opts;

/// The option sets every case runs with.
fn option_sets() -> Vec<(&'static str, Opts)> {
    let plus = sharc_cc::driver::parse_args(&["-mcpu=adsp-2156x".to_string()]).unwrap();
    vec![
        ("-O2", Opts::default()),
        (
            "-Os",
            Opts {
                opt_size: true,
                ..Default::default()
            },
        ),
        ("-mcpu=adsp-2156x", plus),
    ]
}

/// Runs `src` with every option set; main must return `want`.
fn case(src: &str, want: i32) {
    for (name, o) in option_sets() {
        let (code, _, _, _) = simrun::run_c_program_opts(&[("t.c", src)], &o)
            .unwrap_or_else(|e| panic!("{}: {}", name, e));
        assert_eq!(code as i32, want, "{}", name);
    }
}

/// Signed and unsigned 64-bit left shifts by a variable amount in one file: both call the
/// one helper `__sharc_shl64`, whose declaration (made at the first call) did not fit the
/// other signedness, so legalisation produced IR that failed to verify.
// TRLC-LINKS: REQ-TC-052
#[test]
fn shl64_both_signednesses() {
    case(
        r#"
unsigned long long f(unsigned long long a, int b) { return a << b; }
long long k(long long a, int b) { return a << b; }
volatile int n = 37;
int main(void) {
    unsigned long long u = f(0x123456789ULL, n - 30);
    long long s = k(-0x12345LL, n);
    return (int)(u >> 32) ^ (int)u ^ (int)(s >> 40) ^ (int)s;
}
"#,
        1565269894,
    );
}

/// The value of an assignment, compound assignment, increment or comma expression whose
/// operand is a bit-field narrower than `int` promotes to `int` (as a read of the bit-field
/// does; GCC and Clang): `-9 <= (s.f = 0)` is 1, not an unsigned comparison.
// TRLC-LINKS: REQ-TC-052
#[test]
fn narrow_bitfield_expression_values_promote_to_int() {
    case(
        r#"
struct S { unsigned f : 30; };
struct S s;
volatile int m = -9;
int main(void) {
    int r = 0;
    r = r * 2 + (m <= (s.f = 0));
    r = r * 2 + (m <= (s.f += 0));
    r = r * 2 + (m <= s.f++);
    r = r * 2 + (m <= ++s.f);
    r = r * 2 + (m <= (0, s.f));
    r = r * 2 + (m <= (m ? s.f : s.f));
    return r;
}
"#,
        63,
    );
}

/// SHARC+ list scheduling moved an ALU operation (`acc - x`) between a compare and the
/// conditional branch after the scheduled run, so the branch tested the subtraction's flags:
/// the last flag writer of a straight-line run stays last. Reduced from a dspgen program.
// TRLC-LINKS: REQ-TC-052
#[test]
fn compare_stays_last_before_conditional_branch() {
    case(
        r#"
float fb[8] = {-8.0f, -31.0f, -16.0f, -28.0f, 5.0f, -23.0f, 12.0f, 3.0f};
__attribute__((noinline)) float kernel(float *p1, int n)
{
    float acc = 0.0f;
    for (int i = 1; i <= n; i++) {
        acc = acc - 0.0f * (p1[i + 2] * 4.0f * 0.25f * 4.0f * 0.25f) * 0.25f;
        if (p1[i] > 0.0f)
            p1[i] = 0.0f;
        else
            acc = acc + p1[i - 1] * 4.0f * 0.25f;
    }
    return acc;
}
int main(void) { return (int)kernel(fb, 4); }
"#,
        -55,
    );
}

// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Full unrolling of nested constant-trip loops (sir `full_unroll`), scalar replacement of
//! local arrays (`split_slots`) and the modulo scheduler's size cap: an 8-line FDN with a
//! fast Walsh-Hadamard butterfly (`h *= 2`, `a += 2 * h`, `j < a + h`) and per-line state.
//! The interpreter (unoptimised IR), mirsim and the `sharc` simulator agree; the butterfly
//! leaves no loop behind; the whole file compiles in bounded time.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
#define NL 8
#define B 16
static float mem[NL * 37];
static int len[NL] = {29, 31, 37, 23, 19, 17, 13, 11};
static int pos[NL];
static float damp[NL];
static float g[NL] = {0.9f, 0.89f, 0.88f, 0.87f, 0.86f, 0.85f, 0.84f, 0.83f};
float out[B * 2];
volatile float vin[B] = {1.0f, -0.5f, 0.25f, 0.0f, 0.75f, -1.0f, 0.5f, -0.25f,
                         0.125f, 0.0f, -0.75f, 1.0f, 0.3f, -0.3f, 0.6f, -0.6f};

__attribute__((noinline)) void hadamard(float *d)
{
    for (int h = 1; h < NL; h *= 2)
        for (int a = 0; a < NL; a += 2 * h)
            for (int j = a; j < a + h; j++) {
                float p = d[j], q = d[j + h];
                d[j] = p + q;
                d[j + h] = p - q;
            }
}

void fdn(float *o, int n)
{
    for (int i = 0; i < n; i++) {
        float v = vin[i & (B - 1)];
        float d[NL];
        float sum = 0.0f;
        for (int l = 0; l < NL; l++) {
            float r = mem[l * 37 + pos[l]];
            damp[l] = r + 0.3f * (damp[l] - r);
            d[l] = damp[l];
            sum += d[l];
        }
        hadamard(d);
        for (int l = 0; l < NL; l++) {
            mem[l * 37 + pos[l]] = g[l] * 0.35355339f * d[l] + v;
            int p = pos[l] + 1;
            pos[l] = p == len[l] ? 0 : p;
        }
        o[i] = v + 0.125f * sum;
    }
}

int main(void)
{
    fdn(out, 2 * B);
    return 5;
}
"#;

fn interp() -> Vec<u32> {
    let tu = cfront::parse(SRC, "fdn.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    it.read_global("_out", 2 * 16).unwrap()
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-070, REQ-TC-209
#[test]
fn unrolled_fdn_agrees() {
    let want = interp();
    let t0 = std::time::Instant::now();
    let m = sharc_cc::c_to_sir(SRC, "fdn.c", &Opts::default()).unwrap();
    {
        let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
        let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
        s.fuel = 50_000_000;
        s.call("_main", &[], &[]).unwrap();
        assert_eq!(s.read_global("_out", 32).unwrap(), want, "mirsim");
    }
    // Compile-time guard (the unrolled body once kept the modulo scheduler busy for
    // minutes): generous for a loaded machine.
    assert!(
        t0.elapsed().as_secs() < 120,
        "compile took {:?}",
        t0.elapsed()
    );
    // The butterfly is straight-line code.
    let f = m.funcs.iter().find(|f| f.name == "_hadamard").unwrap();
    assert!(
        f.blocks
            .iter()
            .all(|b| !matches!(b.term, sir::Term::CondBr(..))),
        "{}",
        f
    );
    for (name, o) in [
        ("-O2", Opts::default()),
        (
            "-Os",
            Opts {
                opt_size: true,
                ..Default::default()
            },
        ),
    ] {
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("fdn.c", SRC)], &o).unwrap();
        assert_eq!(code, 5, "{}", name);
        let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
        let got: Vec<u32> = (0..32).map(|k| s.read_dm32(a + k).unwrap()).collect();
        assert_eq!(got, want, "{}", name);
    }
}

// TRLC-LINKS: REQ-TC-204, REQ-TC-209
#[test]
fn butterfly_and_line_loops_keep_lines_in_registers() {
    // sharc-bench's fdn8.c: `d[NL]` is addressed by the two line loops and the butterfly in one
    // function. All three must unroll for `split_slots` to put `d` in registers; the butterfly
    // once took the function's growth cap and left the line loops rolled (d[] on the stack,
    // 71350 instead of 44821 cycles). Its output is checked by sharc-bench's oracles.
    let src = include_str!("../../sharc-bench/kernels/fdn8.c");
    let m = sharc_cc::c_to_sir(src, "fdn8.c", &Opts::default()).unwrap();
    let f = m.funcs.iter().find(|f| f.name == "_fdn_process").unwrap();
    assert!(
        f.blocks
            .iter()
            .flat_map(|b| &b.insts)
            .all(|i| i.op != sir::Opcode::Stack),
        "{}",
        f
    );
}

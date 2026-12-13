// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Counted loops whose bodies end in control flow: the CRC-32 table loop (body ending in an
//! if/else whose join is the latch: once miscompiled so that the else arm jumped past the
//! hardware loop's end, running it once instead of 8 times), `continue`, `break` and an
//! early `return` at the end of loop bodies. The interpreter and the `sharc` simulator agree
//! at `-O2`, `-Os` and `-ffast-math`; the loop verifier (`loopcheck`) runs on every build.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
unsigned tab[256];
int out[16];

static void crc_init(void)
{
    for (unsigned n = 0; n < 256u; n++) {
        unsigned c = n;
        for (unsigned k = 0; k < 8u; k++)
            c = (c & 1u) ? (c >> 1) ^ 0xEDB88320u : (c >> 1);
        tab[n] = c;
    }
}

volatile int vin[16] = {3, -1, 4, 1, -5, 9, 2, -6, 5, 3, -5, 8, 9, 7, 9, 3};

int with_continue(int n)
{
    int s = 0;
    for (int k = 0; k < n; k++) {
        int x = vin[k & 15];
        if (x < 0)
            continue;
        s += x * 3;
    }
    return s;
}

int with_break(int n)
{
    int s = 0;
    for (int k = 0; k < n; k++) {
        int x = vin[k & 15];
        s += x;
        if (s > 20)
            break;
    }
    return s;
}

int early_return(int n)
{
    for (int k = 0; k < n; k++) {
        if (vin[k & 15] == 9)
            return k;
    }
    return -1;
}

int nested_tail(int n)
{
    int s = 0;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < 4; j++)
            s = (s & 2) ? s * 3 + j : s + i;
    return s;
}

int main(void)
{
    crc_init();
    out[0] = with_continue(16);
    out[1] = with_break(16);
    out[2] = early_return(16);
    out[3] = early_return(5);
    out[4] = nested_tail(6);
    return 5;
}
"#;

fn interp() -> (Vec<u32>, Vec<u32>) {
    let tu = cfront::parse(SRC, "lt.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 10_000_000;
    it.call("_main", &[]).unwrap();
    (
        it.read_global("_tab", 256).unwrap(),
        it.read_global("_out", 16).unwrap(),
    )
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn loop_bodies_ending_in_branches() {
    let want = interp();
    // The standard CRC-32 table.
    assert_eq!(want.0[1], 0x7707_3096);
    assert_eq!(want.0[255], 0x2D02_EF8D);
    // mirsim (the compiled machine IR) too.
    {
        let m = sharc_cc::c_to_sir(SRC, "lt.c", &Opts::default()).unwrap();
        let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
        let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
        s.fuel = 10_000_000;
        s.call("_main", &[], &[]).unwrap();
        let got = (
            s.read_global("_tab", 256).unwrap(),
            s.read_global("_out", 16).unwrap(),
        );
        assert_eq!(got, want, "mirsim");
    }
    for (name, o) in [
        ("-O2", Opts::default()),
        (
            "-Os",
            Opts {
                opt_size: true,
                ..Default::default()
            },
        ),
        (
            "-ffast-math",
            Opts {
                fast_math: true,
                ..Default::default()
            },
        ),
    ] {
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("lt.c", SRC)], &o).unwrap();
        assert_eq!(code, 5, "{}", name);
        let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
        let rd = |n: &str, len: u32| -> Vec<u32> {
            (0..len).map(|k| s.read_dm32(sym(n) + k).unwrap()).collect()
        };
        assert_eq!((rd("_tab", 256), rd("_out", 16)), want, "{}", name);
    }
}

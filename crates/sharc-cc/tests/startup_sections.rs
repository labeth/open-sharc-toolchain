// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Startup must clear per-object BSS again without reloading the executable.

mod simrun;

// TRLC-LINKS: REQ-TC-1622
#[test]
fn compact_register_updates_keep_order_and_unmasked_bits() {
    let mut src = String::from("void setup(void) {\n");
    let mut expected = [0xa5a5a5a5u32, 0x12345678];
    for i in 0..25 {
        let addr = 0xb9700 + i % 2;
        let mask = !(15u32 << (4 * (i % 8)));
        let bits = (i % 5) << (4 * (i % 8));
        src.push_str(&format!(
            "*(volatile unsigned*){addr} = (*(volatile unsigned*){addr} & {mask}u) | {bits}u;\n"
        ));
        let x = &mut expected[(i % 2) as usize];
        *x = (*x & mask) | bits;
    }
    src.push('}');
    let opts = sharc_cc::driver::parse_args(&["-mcpu=adsp-21371".into(), "-Os".into()]).unwrap();
    let main = "extern void setup(void); int main(void) {
        volatile unsigned *p = (volatile unsigned *)0xb9700;
        p[0] = 0xa5a5a5a5; p[1] = 0x12345678; setup(); return 0; }";
    let (_, _, sim, exe) =
        simrun::run_c_program_opts(&[("init.c", &src), ("main.c", main)], &opts).unwrap();
    let setup = exe.symbols.iter().find(|s| s.name == "_setup").unwrap();
    assert!(setup.size > 0 && setup.size < 60);
    assert_eq!(sim.read_dm32(0xb9700).unwrap(), expected[0]);
    assert_eq!(sim.read_dm32(0xb9701).unwrap(), expected[1]);
}

/// Three arrays of `n` words without initial values, whose ends `main` reads and then sets.
fn bss_program(cpu: &str, n: usize, flags: &[&str]) -> sharc_obj::Object {
    let src = r#"
volatile int a[SIZE], b[SIZE], c[SIZE];
volatile int marker = 19;
int main(void) {
    int result = a[0] + a[LAST] + b[0] + b[LAST] + c[0] + c[LAST];
    a[0] = 1; a[LAST] = 2; b[0] = 3; b[LAST] = 4; c[0] = 5; c[LAST] = 6;
    return result + marker;
}
"#
    .replace("SIZE", &n.to_string())
    .replace("LAST", &(n - 1).to_string());
    let mut args = vec![format!("-mcpu={cpu}")];
    args.extend(flags.iter().map(|f| f.to_string()));
    let opts = sharc_cc::driver::parse_args(&args).unwrap();
    let asm = sharc_cc::driver::to_asm(&src, "restart.c", &opts).unwrap();
    let obj = sharc_cc::driver::assemble(&asm, "restart.s", &opts).unwrap();
    sharc_cc::driver::link(vec![("restart.o".into(), obj)], &opts)
        .unwrap()
        .exe
}

// TRLC-LINKS: REQ-TC-060, REQ-TC-058, REQ-TC-091
fn address(exe: &sharc_obj::Object, name: &str) -> u32 {
    exe.symbols.iter().find(|s| s.name == name).unwrap().value
}

// TRLC-LINKS: REQ-TC-060, REQ-TC-058, REQ-TC-091
/// Starts the program twice; each start finds the arrays poisoned and must clear them.
fn check_restart(exe: &sharc_obj::Object, n: usize, what: &str) {
    let arrays = ["_a", "_b", "_c"].map(|name| address(exe, name));
    let mut sim = simrun::load(exe).unwrap();
    for pass in 0..2 {
        // Poison every word, not just the endpoints main reads.
        for array in arrays {
            sim.write_dm32(array, &vec![0x55; n]).unwrap();
        }
        sim.core.pc = address(exe, "_start");
        sim.core.idle = false;
        let mut steps = 0;
        while !sim.core.idle && steps < 200_000 {
            sim.step(&mut sharc::NullBus).unwrap();
            steps += 1;
        }
        assert!(sim.core.idle, "{what} pass={pass}: timeout");
        let code = sim.read_dm32(address(exe, "__sharc_exit_code")).unwrap();
        assert_eq!(code, 19, "{what} pass={pass}");
        for array in arrays {
            let mut inner = array + 1..array + n as u32 - 1;
            assert!(inner.all(|a| sim.read_dm32(a).unwrap() == 0), "{what}");
        }
    }
}

// TRLC-LINKS: REQ-TC-060, REQ-TC-058, REQ-TC-091
#[test]
fn restart_clears_data_sections_in_multiple_blocks() {
    for cpu in ["adsp-21371", "adsp-21469", "adsp-2156x"] {
        // The unsplit 21371 BSS cannot fit in a single block; keep that compatibility
        // case small, while split BSS must retain its per-object distribution.
        let whole = bss_program(cpu, 8, &[]);
        check_restart(&whole, 8, &format!("{cpu} whole"));
        let split = bss_program(cpu, 3000, &["-fdata-sections"]);
        if cpu == "adsp-21371" {
            let addresses = ["_a", "_b", "_c"].map(|name| address(&split, name));
            assert!(addresses.iter().any(|&a| (0xB8000..0xBA000).contains(&a)));
            assert!(addresses.iter().any(|&a| (0xE0000..0xE1000).contains(&a)));
        }
        check_restart(&split, 3000, &format!("{cpu} split"));
    }
}

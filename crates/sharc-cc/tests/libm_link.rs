// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! libm members are lazy link inputs (sharc_ld::link_lazy): a program without math calls
//! links exactly as without libm, and a call pulls in only the member that defines it.

mod simrun;

fn objects(src: &str) -> Vec<(String, sharc_obj::Object)> {
    let o = sharc_cc::driver::Opts::default();
    let asm = sharc_cc::driver::to_asm(src, "t.c", &o).unwrap();
    vec![(
        "t.o".to_string(),
        sharc_cc::driver::assemble(&asm, "t.c", &o).unwrap(),
    )]
}

// TRLC-LINKS: REQ-TC-062
#[test]
fn program_without_math_links_as_before() {
    let src = "float g = 2.0f;\nint main(void) { return (int)(g * 3.0f); }\n";
    let o = sharc_cc::driver::Opts::default();
    let with = sharc_cc::driver::link(objects(src), &o).unwrap();
    let mut inputs: Vec<sharc_ld::Input> = sharc_cc::driver::runtime_objects(&o)
        .unwrap()
        .into_iter()
        .map(|(name, obj)| sharc_ld::Input { name, obj })
        .collect();
    inputs.extend(
        objects(src)
            .into_iter()
            .map(|(name, obj)| sharc_ld::Input { name, obj }),
    );
    let mem = sharc_ld::memory::MemoryMap::parse(sharc_cc::driver::DEFAULT_MEM).unwrap();
    let without = sharc_ld::link(&inputs, &mem, &sharc_ld::Options::default()).unwrap();
    assert_eq!(with.exe.to_bytes(), without.exe.to_bytes());
    assert!(!with.map.contains("libm/"));
}

// TRLC-LINKS: REQ-TC-062
#[test]
fn a_call_pulls_in_only_its_member() {
    let src = "float copysignf(float, float);\nvolatile float a = 3.5f, b = -1.0f;\n\
               int main(void) { return copysignf(a, b) == -3.5f ? 5 : 1; }\n";
    let o = sharc_cc::driver::Opts::default();
    let out = sharc_cc::driver::link(objects(src), &o).unwrap();
    let members: Vec<&str> = out
        .map
        .lines()
        .filter_map(|l| l.split_whitespace().last())
        .filter(|w| w.starts_with("libm/") && w.ends_with("(.text)"))
        .collect();
    assert_eq!(members, ["libm/fabsf.o(.text)"]);
    let (code, _, _, _) = simrun::run_c_program(&[("t.c", src)]).unwrap();
    assert_eq!(code, 5);
}

// TRLC-LINKS: REQ-TC-1578
#[test]
fn runtime_library_is_built_once() {
    use sharc_isa::target::Cpu;
    let of = |cpu| sharc_cc::driver::runtime_library(cpu).unwrap();
    let (base, plus) = (of(Cpu::Adsp2146x), of(Cpu::Adsp2156x));
    assert!(std::ptr::eq(base, of(Cpu::Adsp2146x)));
    assert!(std::ptr::eq(plus, of(Cpu::Adsp2156x)));
    assert_ne!(base.len(), plus.len(), "each processor has its own library");
}

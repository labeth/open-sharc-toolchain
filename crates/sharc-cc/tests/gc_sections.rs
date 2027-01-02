// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Final-link reachability, including precompiled objects and tool metadata.

use sharc_cc::driver::{assemble, link, parse_args, to_asm, Opts};
use sharc_obj::Object;

fn compile(src: &str, o: &Opts) -> Object {
    let asm = to_asm(src, "part.c", o).unwrap();
    let obj = assemble(&asm, "part.s", o).unwrap();
    Object::parse(&obj.to_bytes()).unwrap()
}

// TRLC-LINKS: REQ-TC-1644
#[test]
fn only_live_references_extract_libm() {
    let mut o = parse_args(&["-mcpu=adsp-2137x".into()]).unwrap();
    let fx = compile(
        "extern float powf(float,float); float fx(float x) { return powf(x,x); }",
        &o,
    );
    let main = compile("volatile int x; int main(void) { return 3 / x; }", &o);
    let inputs = vec![("fx.o".into(), fx), ("main.o".into(), main)];
    let normal = link(inputs.clone(), &o).unwrap();
    assert!(normal.map.contains("libm/pow.o"));
    assert!(normal.exe.symbols.iter().any(|s| s.name == "__sharc_srem"));
    o.gc_sections = true;
    let gc = link(inputs, &o).unwrap();
    assert!(!gc.map.contains("libm/"));
    for (name, live) in [
        ("__sharc_sdiv", true),
        ("__sharc_srem", false),
        ("_fx", false),
        ("_main", true),
    ] {
        let linked = gc.exe.symbols.iter().any(|s| s.name == name);
        assert_eq!(linked, live, "{name}");
    }
}

// TRLC-LINKS: REQ-TC-1644
#[test]
fn vectors_interrupts_and_data_keep_their_transitive_targets() {
    let o = parse_args(&[
        "--gc-sections".into(),
        "-nostdlib".into(),
        "-e".into(),
        "_boot".into(),
        "-fno-inline-functions".into(),
    ])
    .unwrap();
    let code = compile(
        r#"
        extern int missing(void);
        int dead(void) { return missing(); }
        int cb(void) { return 1; }
        volatile int value;
        __attribute__((noinline)) int leaf(void) { return value; }
        int vector(void) { return leaf(); }
        __attribute__((interrupt)) void irq(void) {}
        int boot(void) { return 3; }
    "#,
        &o,
    );
    let vectors = assemble(".section .ivt; JUMP _vector;", "vectors.s", &o).unwrap();
    let table = assemble(".section .data; .word _cb;", "table.s", &o).unwrap();
    let exe = link(
        vec![
            ("code.o".into(), code),
            ("vectors.o".into(), vectors),
            ("table.o".into(), table),
        ],
        &o,
    )
    .unwrap()
    .exe;
    let sym = |name: &str| exe.symbols.iter().find(|s| s.name == name).unwrap().value;
    assert_eq!(exe.entry, sym("_boot"));
    assert_eq!(
        exe.sections
            .iter()
            .find(|s| s.name == ".data")
            .unwrap()
            .data,
        [u64::from(sym("_cb"))]
    );
    for name in ["_vector", "_leaf", "_irq"] {
        sym(name);
    }
    assert!(!exe.symbols.iter().any(|s| s.name == "_dead"));
}

// TRLC-LINKS: REQ-TC-1644
#[test]
fn wcet_records_follow_their_function_without_rooting_it() {
    let o = parse_args(&[
        "--gc-sections".into(),
        "-nostdlib".into(),
        "-e".into(),
        "_live".into(),
    ])
    .unwrap();
    let mut asm = to_asm(
        "int dead(void) { return 1; } int live(void) { return 2; }",
        "part.c",
        &o,
    )
    .unwrap();
    asm.push_str(
        r#"
        .section .wcet.loops, "", nw32;
        .word _dead, 5, 1;
        .word _live, 7, 2;
        .section .wcet.guards, "", nw32;
        .word _dead, _dead+1, 1, 0;
        .word _live, _live+1, 2, 0;
        .section .data;
        .word _live;
    "#,
    );
    let obj = assemble(&asm, "part.s", &o).unwrap();
    let exe = link(vec![("part.o".into(), obj)], &o).unwrap().exe;
    let data = |name: &str| &exe.sections.iter().find(|s| s.name == name).unwrap().data;
    let live = u64::from(exe.entry);
    assert_eq!(data(".wcet.loops"), &[live, 7, 2]);
    assert_eq!(data(".wcet.guards"), &[live, live + 1, 2, 0]);
    assert_eq!(data(".data"), &[live]);
}

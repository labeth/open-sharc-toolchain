// ENGMODEL-OWNER-UNIT: FU-TC-BINUTILS
//! `sharc-build` from an assembly source to a verified boot stream.

// TRLC-LINKS: REQ-TC-030, REQ-TC-040
#[test]
fn sharc_build_one_command() {
    let dir = std::env::temp_dir().join(format!("sharc-build-test-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("app.s");
    std::fs::write(
        &src,
        ".global _start\n.section .ivt\nnop; nop; nop; nop; nop;\njump _start;\n.section .text\n_start: r0 = 1;\nl: jump l;\n.section .data\nx: .word 5\n",
    )
    .unwrap();
    let out = dir.join("app.ldr");
    let o = std::process::Command::new(env!("CARGO_BIN_EXE_sharc-build"))
        .arg("-o")
        .arg(&out)
        .arg("-g")
        .arg(&src)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let report = String::from_utf8_lossy(&o.stdout);
    assert!(
        report.contains("BLOCK0") && report.contains(".text"),
        "{report}"
    );
    let words = sharc_ldr::stream::words_from_bytes(&std::fs::read(&out).unwrap()).unwrap();
    let s = sharc_ldr::stream::walk(&words, sharc_ldr::stream::KERNEL_WORDS).unwrap();
    assert!(s.problems.is_empty());
    assert_eq!(
        s.blocks.last().unwrap().tag,
        sharc_ldr::stream::Tag::FinalInit
    );
    let elf = sharc_obj::Object::parse(&std::fs::read(dir.join("app.elf")).unwrap()).unwrap();
    assert!(elf.section_index(sharc_obj::debug::DEBUG_LINE).is_some());
    assert!(dir.join("app.map").exists());
    let _ = std::fs::remove_dir_all(&dir);
}

// TRLC-LINKS: REQ-TC-030, REQ-TC-011
/// `--strict-dag`: a same-DAG load (rule R1, PGR 9-13) is a warning by default and an error
/// with the option.
#[test]
fn sharc_build_strict_dag() {
    let dir = std::env::temp_dir().join(format!("sharc-build-dag-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("app.s");
    std::fs::write(
        &src,
        ".global _start\n.section .ivt\nnop; nop; nop; nop; nop;\njump _start;\n.section .text\n_start: i0 = x;\ni1 = dm(0, i0);\nl: jump l;\n.section .data\nx: .word 5\n",
    )
    .unwrap();
    let run = |strict: bool| {
        let mut c = std::process::Command::new(env!("CARGO_BIN_EXE_sharc-build"));
        c.arg("-o").arg(dir.join("app.ldr"));
        if strict {
            c.arg("--strict-dag");
        }
        c.arg(&src).output().unwrap()
    };
    let o = run(false);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    assert!(String::from_utf8_lossy(&o.stderr).contains("warning"));
    let o = run(true);
    assert!(!o.status.success());
    assert!(String::from_utf8_lossy(&o.stderr).contains("R1;"));
    let _ = std::fs::remove_dir_all(&dir);
}

// TRLC-LINKS: REQ-TC-372
/// Two builds of the same source (each with its own temporary directory) write the same map,
/// which names the objects without that directory.
#[test]
fn sharc_build_map_is_deterministic() {
    let dir = std::env::temp_dir().join(format!("sharc-build-map-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("app.s");
    std::fs::write(
        &src,
        ".global _start\n.section .ivt\nnop;\njump _start;\n.section .text\n_start: r0 = 1;\nl: jump l;\n",
    )
    .unwrap();
    let map = |n: &str| {
        let out = dir.join(n).join("app.ldr");
        std::fs::create_dir_all(dir.join(n)).unwrap();
        let o = std::process::Command::new(env!("CARGO_BIN_EXE_sharc-build"))
            .arg("-o")
            .arg(&out)
            .arg(&src)
            .output()
            .unwrap();
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        std::fs::read_to_string(out.with_extension("map")).unwrap()
    };
    let (a, b) = (map("a"), map("b"));
    assert_eq!(a, b);
    assert!(
        a.contains("\n    0x008c100       2 0-app.o(.text)\n"),
        "{a}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

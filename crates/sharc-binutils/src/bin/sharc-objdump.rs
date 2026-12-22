// ENGMODEL-OWNER-UNIT: FU-TC-BINUTILS
//! `sharc-objdump [-h] [-t] [-r] [-d [-l]] [-s] [-x] FILE...`
use std::process::exit;

const USAGE: &str = "usage: sharc-objdump [-h] [-t] [-r] [-d [-l]] [-s] [-x] FILE...";

// TRLC-LINKS: REQ-TC-040
/// The option letters and the files (None: `--help`).
fn args() -> Option<(String, Vec<String>)> {
    let mut flags = String::new();
    let mut files = Vec::new();
    for a in std::env::args().skip(1) {
        match a.strip_prefix('-') {
            Some("-help") => return None,
            Some(f) => flags.push_str(f),
            None => files.push(a),
        }
    }
    if flags.contains('x') {
        flags.push_str("htr");
    }
    Some((flags, files))
}

// TRLC-LINKS: REQ-TC-040
fn dump(f: &str, o: &sharc_obj::Object, flags: &str) {
    println!(
        "\n{f}:     file format elf32-sharc-open ({:?}, entry {:#x})\n",
        o.kind, o.entry
    );
    if flags.contains('h') {
        println!("Sections:\n{}", sharc_binutils::headers(o));
    }
    if flags.contains('t') {
        println!("SYMBOL TABLE:\n{}", sharc_binutils::symbols(o));
    }
    if flags.contains('r') {
        print!("{}", sharc_binutils::relocs(o));
    }
    if flags.contains('s') {
        print!("{}", sharc_binutils::contents(o));
    }
    if flags.contains('d') {
        print!(
            "{}",
            sharc_binutils::disassemble_opts(o, flags.contains('l'))
        );
    }
}

// ENGMODEL-LINKS: IF-TC-BINUTILS-CLI, FLOW-TC-INSPECT, DO-TC-LISTING
// TRLC-LINKS: REQ-TC-040
fn main() {
    if sharc_obj::version_asked("sharc-objdump") {
        return;
    }
    let Some((flags, files)) = args() else {
        println!("{USAGE}");
        return;
    };
    if flags.is_empty() || files.is_empty() {
        eprintln!("{USAGE}");
        exit(2);
    }
    for f in &files {
        let o = sharc_binutils::read_object_or_exit("sharc-objdump", f);
        dump(f, &o, &flags);
    }
}

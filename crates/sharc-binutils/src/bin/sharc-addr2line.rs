// ENGMODEL-OWNER-UNIT: FU-TC-BINUTILS
//! `sharc-addr2line -e EXE [-f] ADDR...`: source line (and with -f the symbol) of instruction
//! addresses, from the executable's `.debug_line` and symbol table.
use std::process::exit;

// TRLC-LINKS: REQ-TC-040
/// `-e EXE`, `-f` and the addresses.
fn args() -> (Option<String>, bool, Vec<String>) {
    let mut args = std::env::args().skip(1);
    let mut exe = None;
    let mut func = false;
    let mut addrs = Vec::new();
    while let Some(a) = args.next() {
        match a.as_str() {
            "-e" => exe = args.next(),
            "-f" | "--functions" => func = true,
            _ => addrs.push(a),
        }
    }
    (exe, func, addrs)
}

// TRLC-LINKS: REQ-TC-040
/// The line (and function) of a hex address, `??:0` if it is not one.
fn line_of(d: &sharc_obj::debug::DebugInfo, a: &str, func: bool) -> String {
    let t = a.trim_start_matches("0x").trim_start_matches("0X");
    match u32::from_str_radix(t, 16) {
        Ok(pc) => sharc_binutils::addr2line(d, pc, func),
        Err(_) => "??:0".to_string(),
    }
}

// ENGMODEL-LINKS: IF-TC-BINUTILS-CLI, FLOW-TC-INSPECT, DO-TC-LISTING
// TRLC-LINKS: REQ-TC-040
fn main() {
    if sharc_obj::version_asked("sharc-addr2line") {
        return;
    }
    let (exe, func, addrs) = args();
    let Some(exe) = exe else {
        eprintln!("usage: sharc-addr2line -e EXE [-f] ADDR...");
        exit(2)
    };
    let b = std::fs::read(&exe).unwrap_or_else(|e| {
        eprintln!("sharc-addr2line: {exe}: {e}");
        exit(1)
    });
    let d = sharc_obj::debug::DebugInfo::from_elf(&b).unwrap_or_else(|e| {
        eprintln!("sharc-addr2line: {exe}: {e}");
        exit(1)
    });
    for a in addrs {
        println!("{}", line_of(&d, &a, func));
    }
}

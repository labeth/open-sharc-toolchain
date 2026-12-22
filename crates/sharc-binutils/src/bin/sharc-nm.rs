// ENGMODEL-OWNER-UNIT: FU-TC-BINUTILS
//! `sharc-nm [-n] FILE...` (-n: sort by address)
use std::process::exit;

// TRLC-LINKS: REQ-TC-040
/// `-n` and the files.
fn args() -> (bool, Vec<String>) {
    let mut by_addr = false;
    let mut files = Vec::new();
    for a in std::env::args().skip(1) {
        match a.as_str() {
            "-n" | "--numeric-sort" => by_addr = true,
            _ if a.starts_with('-') => {
                eprintln!("usage: sharc-nm [-n] FILE...");
                exit(2)
            }
            _ => files.push(a),
        }
    }
    (by_addr, files)
}

// ENGMODEL-LINKS: IF-TC-BINUTILS-CLI, FLOW-TC-INSPECT, DO-TC-LISTING
// TRLC-LINKS: REQ-TC-040
fn main() {
    if sharc_obj::version_asked("sharc-nm") {
        return;
    }
    let (by_addr, files) = args();
    for f in &files {
        let o = sharc_binutils::read_object_or_exit("sharc-nm", f);
        if files.len() > 1 {
            println!("\n{f}:");
        }
        print!("{}", sharc_binutils::nm(&o, by_addr));
    }
}

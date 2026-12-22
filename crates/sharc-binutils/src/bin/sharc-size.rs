// ENGMODEL-OWNER-UNIT: FU-TC-BINUTILS
//! `sharc-size [-T mem-file] EXE...`: memory use per block/region (default: ADSP-21469 map).
use std::process::exit;

// TRLC-LINKS: REQ-TC-040
/// `-T mem-file` and the files.
fn args() -> (Option<String>, Vec<String>) {
    let mut args = std::env::args().skip(1);
    let mut mem_file = None;
    let mut files = Vec::new();
    while let Some(a) = args.next() {
        match a.as_str() {
            "-T" => mem_file = args.next(),
            _ if a.starts_with('-') => {
                eprintln!("usage: sharc-size [-T mem-file] EXE...");
                exit(2)
            }
            _ => files.push(a),
        }
    }
    (mem_file, files)
}

// TRLC-LINKS: REQ-TC-040
/// The memory map of `-T`, or the ADSP-21469 map.
fn memory_map(mem_file: Option<&str>) -> sharc_ld::memory::MemoryMap {
    let text = match mem_file {
        Some(f) => std::fs::read_to_string(f).unwrap_or_else(|e| {
            eprintln!("sharc-size: {f}: {e}");
            exit(1)
        }),
        None => sharc_ld::memory::ADSP21469.to_string(),
    };
    sharc_ld::memory::MemoryMap::parse(&text).unwrap_or_else(|e| {
        eprintln!("sharc-size: {e}");
        exit(1)
    })
}

// ENGMODEL-LINKS: IF-TC-BINUTILS-CLI, FLOW-TC-INSPECT, DO-TC-LISTING
// TRLC-LINKS: REQ-TC-040
fn main() {
    if sharc_obj::version_asked("sharc-size") {
        return;
    }
    let (mem_file, files) = args();
    let mem = memory_map(mem_file.as_deref());
    for f in &files {
        let o = sharc_binutils::read_object_or_exit("sharc-size", f);
        if files.len() > 1 {
            println!("{f}:");
        }
        print!("{}", sharc_binutils::size::size_report(&o, &mem));
    }
}

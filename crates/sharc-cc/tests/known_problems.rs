// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The programs of docs/known-problems.md, each of which v0.1.0 to v0.3.2 compiled to wrong code:
//! `result` is now what the document says at every optimisation level, on both processors.

mod simrun;

use sharc_cc::driver::parse_args;

/// The option sets of every program.
const BUILDS: [&[&str]; 8] = [
    &["-O0"],
    &["-O2"],
    &["-Os"],
    &["-O2", "-ffast-math"],
    &["-O2", "-fno-simd"],
    &["-O2", "-mcpu=adsp-2156x"],
    &["-Os", "-mcpu=adsp-2156x"],
    &["-O2", "-fno-simd", "-mcpu=adsp-2156x"],
];

/// Title, right result and source of every program in the document. A section can have several,
/// each with its right result before it.
fn programs() -> Vec<(String, u32, String)> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../docs/known-problems.md");
    let text = std::fs::read_to_string(path).unwrap();
    let sections = text.split("\n## ").skip(1);
    sections.flat_map(section_programs).collect()
}

/// The programs of one section.
fn section_programs(section: &str) -> Vec<(String, u32, String)> {
    let title = section.lines().next().unwrap();
    let mut out = Vec::new();
    let mut rest = section;
    while let Some((words, program)) = rest.split_once("```c\n") {
        let right = words.split_once("`result` is ").unwrap().1;
        let right = right.split_once('.').unwrap().0.parse().unwrap();
        let (source, after) = program.split_once("```").unwrap();
        // Memory holds 0 before the program stores it. A program that stores only a wrong
        // result leaves what was there.
        let (right, source) = match right {
            0 if source.contains("result = 1;") => (999, preset(source)),
            0 => (0, preset(source)),
            _ => (right, source.into()),
        };
        out.push((title.into(), right, source));
        rest = after;
    }
    out
}

/// `source` with 999 in `result` when it starts.
fn preset(source: &str) -> String {
    let set = source.replace("int result;", "int result = 999;");
    assert_ne!(set, source, "no `result` to set");
    set
}

/// `result` after `source`, built with `flags`, ran to its end in the simulator.
fn result(source: &str, flags: &[&str]) -> Result<u32, String> {
    let args: Vec<String> = ["-S", "x.c"]
        .iter()
        .chain(flags)
        .map(|s| s.to_string())
        .collect();
    let (_, _, s, exe) =
        simrun::run_c_program_opts(&[("x.c", source)], &parse_args(&args).unwrap())?;
    let place = exe.symbols.iter().find(|x| x.name == "_result").unwrap();
    s.read_dm32(place.value)
        .ok_or_else(|| "no such place".into())
}

// TRLC-LINKS: REQ-TC-144, REQ-TC-580
#[test]
fn every_known_problem_is_solved() {
    let programs = programs();
    assert!(programs.len() >= 40, "{} programs", programs.len());
    let mut wrong = Vec::new();
    let all = programs.iter().flat_map(|p| BUILDS.map(|flags| (p, flags)));
    for ((title, right, source), flags) in all {
        let got = result(source, flags);
        if got != Ok(*right) {
            wrong.push(format!("{title} {flags:?}: right {right}, got {got:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

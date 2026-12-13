// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The solver output readers of sir-smt (SMT-LIB2 `get-value` answers and DIMACS SAT
//! answers) on arbitrary text: a value list, an error, never a panic.
#![no_main]
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Ok(text) = std::str::from_utf8(data) {
        let n = data.first().map_or(0, |b| (*b % 8) as usize);
        let _ = sir_smt::solver::parse_values(text, n);
        let _ = sir_smt::solver::parse_dimacs(text, data.len() % 4096);
    }
});

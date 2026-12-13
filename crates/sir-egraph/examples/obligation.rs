// ENGMODEL-OWNER-UNIT: FU-TC-SIR-EGRAPH
//! Prints the SMT-LIB2 proof query of the rules whose name contains the argument.
// TRLC-LINKS: REQ-TC-052
fn main() {
    let pat = std::env::args().nth(1).unwrap_or_default();
    for r in sir_egraph::rules::all() {
        if r.name.contains(&pat) {
            println!(
                "; {}\n{}",
                r.name,
                sir_egraph::proof::obligation(&r).unwrap()
            );
        }
    }
}

// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! An in-process incremental SAT solver (CaDiCaL through the `cadical` crate) for callers
//! that build their own CNF and search with it (sharc-ksyn's exact times phase): clauses
//! are added between solves, a solve may assume literals, and each solve has a time budget.
//! Not a proof leg: translation validation keeps its two solver processes
//! ([`crate::solver`]); a model from here is checked by its caller.

use std::time::Instant;

/// The answer of one solve.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sat {
    /// A model: entry `v` is the value of variable `v` (entry 0 unused).
    Model(Vec<bool>),
    /// No model (under the assumptions).
    Unsat,
    /// The time budget ran out.
    Unknown,
}

/// Stops a solve at its deadline.
struct Deadline {
    until: Instant,
}

impl cadical::Callbacks for Deadline {
    // TRLC-LINKS: REQ-TC-895
    fn terminate(&mut self) -> bool {
        Instant::now() >= self.until
    }
}

/// An incremental solver: clauses stay between solves.
pub struct Solver {
    s: cadical::Solver<Deadline>,
}

/// Its name only: the state is large and holds references to shared data.
impl std::fmt::Debug for Solver {
    // TRLC-LINKS: REQ-TC-895
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Solver").finish_non_exhaustive()
    }
}

impl Default for Solver {
    // TRLC-LINKS: REQ-TC-895
    fn default() -> Self {
        Solver::new()
    }
}

impl Solver {
    // TRLC-LINKS: REQ-TC-895
    pub fn new() -> Solver {
        Solver {
            s: cadical::Solver::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-895
    /// Add a clause (DIMACS literals, no terminating 0).
    pub fn add_clause(&mut self, clause: &[i32]) {
        self.s.add_clause(clause.iter().copied());
    }

    // TRLC-LINKS: REQ-TC-895
    /// Solve under `assumptions` within `timeout_ms` milliseconds.
    pub fn solve(&mut self, assumptions: &[i32], timeout_ms: u64) -> Sat {
        let until = Instant::now() + std::time::Duration::from_millis(timeout_ms);
        self.s.set_callbacks(Some(Deadline { until }));
        match self.s.solve_with(assumptions.iter().copied()) {
            Some(true) => Sat::Model(self.model()),
            Some(false) => Sat::Unsat,
            None => Sat::Unknown,
        }
    }

    // TRLC-LINKS: REQ-TC-895
    /// The values of the variables after a satisfiable solve.
    fn model(&self) -> Vec<bool> {
        let n = self.s.max_variable().max(0);
        let value = |v: i32| self.s.value(v).unwrap_or(false);
        std::iter::once(false).chain((1..=n).map(value)).collect()
    }
}

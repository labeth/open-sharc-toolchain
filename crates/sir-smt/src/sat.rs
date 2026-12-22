// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! An in-process incremental SAT solver (CaDiCaL through the `cadical` crate) for callers
//! that build their own CNF and search with it (sharc-ksyn's exact times phase): clauses
//! are added between solves, a solve may assume literals, and each solve has an effort
//! budget in conflicts, so its answer depends on the clauses alone and never on the
//! machine's speed or load. A wall-clock cap stays as an outer safety net only: a solve it
//! stops answers [`Sat::Capped`], never a model or `Unknown`, so a caller can fail loudly.
//! Not a proof leg: translation validation keeps its two solver processes
//! ([`crate::solver`]); a model from here is checked by its caller.

#[cfg(not(target_family = "wasm"))]
pub use native::Solver;
#[cfg(target_family = "wasm")]
pub use none::Solver;

/// The answer of one solve.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sat {
    /// A model: entry `v` is the value of variable `v` (entry 0 unused).
    Model(Vec<bool>),
    /// No model (under the assumptions).
    Unsat,
    /// The effort budget ran out (deterministic: the same clauses and budget give it again).
    Unknown,
    /// The wall-clock safety cap stopped the solve: the answer depends on the machine, so
    /// a caller must not use it to choose between results.
    Capped,
}

/// The work one solve may do: `conflicts` (deterministic) within the safety cap `cap_ms`
/// milliseconds of wall-clock time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Effort {
    pub conflicts: u64,
    pub cap_ms: u64,
}

/// CaDiCaL behind [`Solver`].
#[cfg(not(target_family = "wasm"))]
mod native {
    use super::{Effort, Sat};
    use std::time::Instant;

    /// Counts the learned clauses of a solve (one per conflict) and stops it at the cap.
    struct Meter {
        until: Instant,
        capped: bool,
        learned: u64,
    }

    impl cadical::Callbacks for Meter {
        // TRLC-LINKS: REQ-TC-895, REQ-TC-898
        fn terminate(&mut self) -> bool {
            self.capped = self.capped || Instant::now() >= self.until;
            self.capped
        }

        // TRLC-LINKS: REQ-TC-895, REQ-TC-898
        fn max_length(&self) -> i32 {
            i32::MAX
        }

        // TRLC-LINKS: REQ-TC-895, REQ-TC-898
        fn learn(&mut self, _clause: &[i32]) {
            self.learned += 1;
        }
    }

    /// An incremental solver: clauses stay between solves.
    pub struct Solver {
        s: cadical::Solver<Meter>,
        /// The clauses learned by the last solve (its conflicts, as the budget counts them).
        learned: u64,
    }

    /// Its name only: the state is large and holds references to shared data.
    impl std::fmt::Debug for Solver {
        // TRLC-LINKS: REQ-TC-895, REQ-TC-898
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.debug_struct("Solver").finish_non_exhaustive()
        }
    }

    impl Default for Solver {
        // TRLC-LINKS: REQ-TC-895, REQ-TC-898
        fn default() -> Self {
            Solver::new()
        }
    }

    impl Solver {
        // TRLC-LINKS: REQ-TC-895, REQ-TC-898
        pub fn new() -> Solver {
            Solver {
                s: cadical::Solver::new(),
                learned: 0,
            }
        }

        // TRLC-LINKS: REQ-TC-895, REQ-TC-898
        /// Add a clause (DIMACS literals, no terminating 0).
        pub fn add_clause(&mut self, clause: &[i32]) {
            self.s.add_clause(clause.iter().copied());
        }

        // TRLC-LINKS: REQ-TC-895, REQ-TC-898
        /// Solve under `assumptions` within `effort`: at most `effort.conflicts` conflicts, and
        /// [`Sat::Capped`] when the wall-clock cap stops it first.
        pub fn solve(&mut self, assumptions: &[i32], effort: Effort) -> Sat {
            let until = Instant::now() + std::time::Duration::from_millis(effort.cap_ms);
            self.s.set_callbacks(Some(Meter {
                until,
                capped: false,
                learned: 0,
            }));
            let limit = i32::try_from(effort.conflicts).unwrap_or(i32::MAX);
            // the limit is known to CaDiCaL; it holds for the next solve only
            let _ = self.s.set_limit("conflicts", limit);
            let got = self.s.solve_with(assumptions.iter().copied());
            let meter = self.s.get_callbacks().map(|m| (m.capped, m.learned));
            let (capped, learned) = meter.unwrap_or((false, 0));
            self.learned = learned;
            match got {
                Some(true) => Sat::Model(self.model()),
                Some(false) => Sat::Unsat,
                None if capped => Sat::Capped,
                None => Sat::Unknown,
            }
        }

        // TRLC-LINKS: REQ-TC-895, REQ-TC-898
        /// The conflicts the last solve spent (the clauses it learned), for a caller that shares
        /// one budget among several solves.
        pub fn spent(&self) -> u64 {
            self.learned
        }

        // TRLC-LINKS: REQ-TC-905
        /// Whether assumption `lit` of the last solve, which answered [`Sat::Unsat`], is among
        /// those the refutation used (a caller frees what they fixed).
        pub fn failed(&self, lit: i32) -> bool {
            self.s.failed(lit)
        }

        // TRLC-LINKS: REQ-TC-895, REQ-TC-898
        /// The values of the variables after a satisfiable solve.
        fn model(&self) -> Vec<bool> {
            let n = self.s.max_variable().max(0);
            let value = |v: i32| self.s.value(v).unwrap_or(false);
            std::iter::once(false).chain((1..=n).map(value)).collect()
        }
    }
}

/// No solver: CaDiCaL is C++ and is not built for WebAssembly (docs/wasm.md).
#[cfg(target_family = "wasm")]
mod none {
    use super::{Effort, Sat};

    /// Answers [`Sat::Capped`] to every solve, which callers report as an error: a compile
    /// that needs the solver fails and never gives code other than the native compiler's.
    #[derive(Debug, Default)]
    pub struct Solver;

    impl Solver {
        // TRLC-LINKS: REQ-TC-1573
        pub fn new() -> Solver {
            Solver
        }

        // TRLC-LINKS: REQ-TC-1573
        pub fn add_clause(&mut self, _clause: &[i32]) {}

        // TRLC-LINKS: REQ-TC-1573
        pub fn solve(&mut self, _assumptions: &[i32], _effort: Effort) -> Sat {
            Sat::Capped
        }

        // TRLC-LINKS: REQ-TC-1573
        pub fn spent(&self) -> u64 {
            0
        }

        // TRLC-LINKS: REQ-TC-1573
        pub fn failed(&self, _lit: i32) -> bool {
            true
        }
    }
}

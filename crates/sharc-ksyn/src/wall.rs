// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The host's clock for the tools' own timing (traces, safety caps): `std::time::Instant`, and
//! on wasm32-unknown-unknown, whose `Instant::now` panics, a clock that stands still. No
//! output of the tools depends on it: a search is bounded by an effort count, and a wall-clock
//! cap only turns a compile that takes far too long into an error.

#[cfg(not(all(target_family = "wasm", target_os = "unknown")))]
pub use std::time::Instant;

#[cfg(all(target_family = "wasm", target_os = "unknown"))]
pub use still::Instant;

#[cfg(all(target_family = "wasm", target_os = "unknown"))]
mod still {
    use std::time::Duration;

    /// A point in time that is always the same one.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub struct Instant(Duration);

    impl Instant {
        // TRLC-LINKS: REQ-TC-1574
        pub fn now() -> Instant {
            Instant(Duration::ZERO)
        }

        // TRLC-LINKS: REQ-TC-1574
        pub fn elapsed(&self) -> Duration {
            Duration::ZERO
        }
    }

    impl std::ops::Add<Duration> for Instant {
        type Output = Instant;
        // TRLC-LINKS: REQ-TC-1574
        fn add(self, d: Duration) -> Instant {
            Instant(self.0.saturating_add(d))
        }
    }
}

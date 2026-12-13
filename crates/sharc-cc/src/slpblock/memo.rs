// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Memo of run pairings ([`super::Run::grow`]) inside one function's allocations: the SIMD
//! trials and their variants (crate::slptrial) build the same runs again and again (every
//! trial re-builds the regions already kept, run fusion asks for the lane work of each later
//! run in every round).
//!
//! A pairing depends only on what [`key`] writes down: the run's operations, the class of
//! every register they name, the words each access can touch and its gather form, the run's
//! dependences, the flag writers its successor needs, and the function's `noalias` objects
//! (the only part of the function [`crate::addrspan::Spans::apart`] reads besides the spans).
//! Equal keys give equal pairings, so the memo changes no output.

use super::{Pairing, Run};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt::Write;

/// The pairings of one scope by run key, and the key bytes held.
#[derive(Default)]
struct Memo {
    grown: BTreeMap<String, Pairing>,
    held: usize,
}

/// Most key bytes one scope holds; beyond it new pairings are not kept.
const MAX_HELD: usize = 1 << 26;

thread_local! {
    /// The memo of the current [`scope`] (`None`: outside one, nothing is kept).
    static MEMO: RefCell<Option<Memo>> = const { RefCell::new(None) };
}

// TRLC-LINKS: REQ-TC-470
/// `f` with the pairings its runs grow kept for reuse; a nested scope shares the outer one's.
pub(crate) fn scope<T>(f: impl FnOnce() -> T) -> T {
    let opened = MEMO.with(|c| {
        let mut c = c.borrow_mut();
        let open = c.is_none();
        if open {
            *c = Some(Memo::default());
        }
        open
    });
    let out = f();
    if opened {
        MEMO.with(|c| *c.borrow_mut() = None);
    }
    out
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-470, REQ-TC-471
/// The pairing of `run`: the scope's copy for an equal run, else `grow()` (kept).
pub(super) fn grown(run: &Run, grow: impl FnOnce() -> Pairing) -> Pairing {
    if MEMO.with(|c| c.borrow().is_none()) {
        return grow();
    }
    let k = key(run);
    if let Some(p) = MEMO.with(|c| c.borrow().as_ref().and_then(|m| m.grown.get(&k).cloned())) {
        return p;
    }
    let p = grow();
    MEMO.with(|c| {
        if let Some(m) = c.borrow_mut().as_mut() {
            if m.held + k.len() <= MAX_HELD {
                m.held += k.len();
                m.grown.insert(k, p.clone());
            }
        }
    });
    p
}

// TRLC-LINKS: REQ-TC-470
/// Everything [`super::Run::grow`] reads, as text.
fn key(run: &Run) -> String {
    let mut classes = Vec::new();
    for mi in run.ops {
        mi.clone().map_regs(&mut |r, _| {
            classes.push(run.mf.class_of(r));
            r
        });
    }
    let mut k = String::new();
    // Writing to a String cannot fail.
    let _ = write!(
        k,
        "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
        run.ops,
        classes,
        run.span,
        run.gather,
        run.succ,
        run.flag_last,
        run.mf.noalias,
        run.spans.private_keys()
    );
    k
}

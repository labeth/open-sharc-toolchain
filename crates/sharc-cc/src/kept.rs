// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! Answers kept by what was asked, for questions without an order of their own. They lie in
//! an ordered map by a digest of the question, and the whole question is compared: neither
//! the digest nor the order of the map can change an answer (REQ-TC-202).

use std::collections::BTreeMap;
use std::hash::{DefaultHasher, Hash, Hasher};

/// Answers `A` by question `Q`.
pub(crate) struct Kept<Q, A> {
    by_digest: BTreeMap<u64, Vec<(Q, A)>>,
    len: usize,
}

impl<Q, A> Default for Kept<Q, A> {
    // TRLC-LINKS: REQ-TC-1630
    fn default() -> Self {
        Kept {
            by_digest: BTreeMap::new(),
            len: 0,
        }
    }
}

// TRLC-LINKS: REQ-TC-1630
fn digest(q: &impl Hash) -> u64 {
    let mut h = DefaultHasher::new();
    q.hash(&mut h);
    h.finish()
}

impl<Q: Hash + Eq, A> Kept<Q, A> {
    // TRLC-LINKS: REQ-TC-1630
    /// The answer kept for a question equal to `q`.
    pub(crate) fn get(&self, q: &Q) -> Option<&A> {
        let near = self.by_digest.get(&digest(q))?;
        near.iter().find(|(k, _)| k == q).map(|(_, a)| a)
    }

    // TRLC-LINKS: REQ-TC-1630
    /// Keeps `a` for `q`, which has no answer yet.
    pub(crate) fn insert(&mut self, q: Q, a: A) {
        self.by_digest.entry(digest(&q)).or_default().push((q, a));
        self.len += 1;
    }

    // TRLC-LINKS: REQ-TC-1630
    /// How many answers are kept.
    pub(crate) fn len(&self) -> usize {
        self.len
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A question whose digest is always the same.
    #[derive(PartialEq, Eq)]
    struct Same(u8);

    impl Hash for Same {
        // TRLC-LINKS: REQ-TC-1630
        fn hash<H: Hasher>(&self, _: &mut H) {}
    }

    // TRLC-LINKS: REQ-TC-1630
    /// Questions with one digest keep their own answers.
    #[test]
    fn a_shared_digest_mixes_no_answers() {
        let mut kept = Kept::default();
        kept.insert(Same(1), "one");
        kept.insert(Same(2), "two");
        assert_eq!(kept.get(&Same(1)), Some(&"one"));
        assert_eq!(kept.get(&Same(2)), Some(&"two"));
        assert_eq!(kept.get(&Same(3)), None);
        assert_eq!(kept.len(), 2);
    }
}

// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Minimum cut of an undirected network by maximum flow: Dinic's method (E. A. Dinic, 1970),
//! shortest augmenting paths found in layers of a breadth-first search.

/// A capacity no cut pays.
pub(super) const NEVER: u64 = 1 << 61;

/// One direction of a connection: its head and what it can still carry.
struct Arc {
    to: usize,
    left: u64,
}

/// An undirected network. Arc `k ^ 1` is the other direction of arc `k`.
pub(super) struct Net {
    arcs: Vec<Arc>,
    out: Vec<Vec<usize>>,
}

impl Net {
    // TRLC-LINKS: REQ-TC-1540
    pub(super) fn new(nodes: usize) -> Self {
        Net {
            arcs: Vec::new(),
            out: vec![Vec::new(); nodes],
        }
    }

    // TRLC-LINKS: REQ-TC-1540
    /// Joins `a` and `b` with capacity `cap` in each direction.
    pub(super) fn join(&mut self, a: usize, b: usize, cap: u64) {
        for (from, to) in [(a, b), (b, a)] {
            self.out[from].push(self.arcs.len());
            self.arcs.push(Arc { to, left: cap });
        }
    }

    // TRLC-LINKS: REQ-TC-1540
    /// The nodes on `t`'s side of the minimum cut between `s` and `t` that has the fewest there;
    /// `None` if every cut pays [`NEVER`].
    pub(super) fn sink_side(mut self, s: usize, t: usize) -> Option<Vec<bool>> {
        let mut flow = 0u64;
        while let Some(level) = self.levels(s, t) {
            let mut next = vec![0; self.out.len()];
            while let Some(f) = self.augment((s, t), &level, &mut next) {
                flow = flow.saturating_add(f);
            }
            if flow >= NEVER {
                return None;
            }
        }
        Some(self.reaching(t))
    }

    // TRLC-LINKS: REQ-TC-1540
    /// The distance of each node from `s` over arcs with capacity left; `None` when `t` is out
    /// of reach.
    fn levels(&self, s: usize, t: usize) -> Option<Vec<u32>> {
        let mut level = vec![u32::MAX; self.out.len()];
        level[s] = 0;
        let mut queue = std::collections::VecDeque::from([s]);
        while let Some(n) = queue.pop_front() {
            let arcs = self.out[n].iter().map(|k| &self.arcs[*k]);
            for a in arcs.filter(|a| a.left > 0) {
                let new = level[a.to] == u32::MAX;
                level[a.to] = level[a.to].min(level[n] + 1);
                queue.extend(new.then_some(a.to));
            }
        }
        (level[t] != u32::MAX).then_some(level)
    }

    // TRLC-LINKS: REQ-TC-1540
    /// Sends flow along one path of the layers `level`; `next[n]` is the first arc of `n` not
    /// yet found useless in them.
    fn augment(
        &mut self,
        (s, t): (usize, usize),
        level: &[u32],
        next: &mut [usize],
    ) -> Option<u64> {
        let mut path: Vec<usize> = Vec::new();
        let mut at = s;
        while at != t {
            let Some(&k) = self.out[at].get(next[at]) else {
                // A dead end: back one arc, which is useless too.
                let back = self.arcs[path.pop()? ^ 1].to;
                next[back] += 1;
                at = back;
                continue;
            };
            let a = &self.arcs[k];
            if a.left > 0 && level[a.to] == level[at] + 1 {
                path.push(k);
                at = a.to;
            } else {
                next[at] += 1;
            }
        }
        let f = path.iter().map(|k| self.arcs[*k].left).min()?;
        for k in path {
            self.arcs[k].left -= f;
            self.arcs[k ^ 1].left += f;
        }
        Some(f)
    }

    // TRLC-LINKS: REQ-TC-1540
    /// The nodes that still reach `t`.
    fn reaching(&self, t: usize) -> Vec<bool> {
        let mut seen = vec![false; self.out.len()];
        seen[t] = true;
        let mut work = vec![t];
        while let Some(n) = work.pop() {
            for &k in self.out[n].iter().filter(|k| self.arcs[**k ^ 1].left > 0) {
                let from = self.arcs[k].to;
                let new = !std::mem::replace(&mut seen[from], true);
                work.extend(new.then_some(from));
            }
        }
        seen
    }
}

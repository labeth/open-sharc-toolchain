// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! Control-flow helpers: loops (strongly connected components), block order, users.

use sir::Function;

/// Tarjan's strongly connected components over block successors, marking the blocks on
/// a cycle.
struct Tarjan<'a> {
    succ: &'a [Vec<usize>],
    index: Vec<usize>,
    low: Vec<usize>,
    on: Vec<bool>,
    stack: Vec<usize>,
    out: Vec<bool>,
    next: usize,
}

impl Tarjan<'_> {
    // TRLC-LINKS: REQ-TC-120
    fn visit(&mut self, v: usize) {
        self.index[v] = self.next;
        self.low[v] = self.next;
        self.next += 1;
        self.stack.push(v);
        self.on[v] = true;
    }

    // TRLC-LINKS: REQ-TC-120
    /// Iterative depth-first search from `root`: (node, next successor).
    fn run(&mut self, root: usize) {
        let mut work = vec![(root, 0usize)];
        self.visit(root);
        while let Some(&mut (v, ref mut i)) = work.last_mut() {
            if *i < self.succ[v].len() {
                let w = self.succ[v][*i];
                *i += 1;
                self.edge(v, w, &mut work);
            } else {
                work.pop();
                self.finish(v, work.last().map(|&(u, _)| u));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn edge(&mut self, v: usize, w: usize, work: &mut Vec<(usize, usize)>) {
        if self.index[w] == usize::MAX {
            self.visit(w);
            work.push((w, 0));
        } else if self.on[w] {
            self.low[v] = self.low[v].min(self.index[w]);
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn finish(&mut self, v: usize, parent: Option<usize>) {
        if let Some(u) = parent {
            self.low[u] = self.low[u].min(self.low[v]);
        }
        if self.low[v] == self.index[v] {
            self.pop_component(v);
        }
    }

    // TRLC-LINKS: REQ-TC-120
    fn pop_component(&mut self, v: usize) {
        let mut comp = Vec::new();
        loop {
            let w = self.stack.pop().unwrap();
            self.on[w] = false;
            comp.push(w);
            if w == v {
                break;
            }
        }
        let cyc = comp.len() > 1 || self.succ[v].contains(&v);
        for w in comp {
            self.out[w] = cyc;
        }
    }
}

// TRLC-LINKS: REQ-TC-120
/// Blocks on a cycle of the control-flow graph (Tarjan's strongly connected components).
pub(super) fn blocks_in_loops(f: &Function) -> Vec<bool> {
    let n = f.blocks.len();
    let succ: Vec<Vec<usize>> = f
        .blocks
        .iter()
        .map(|b| {
            b.term
                .targets()
                .iter()
                .map(|t| t.block.0 as usize)
                .collect()
        })
        .collect();
    let mut t = Tarjan {
        succ: &succ,
        index: vec![usize::MAX; n],
        low: vec![0usize; n],
        on: vec![false; n],
        stack: Vec::new(),
        out: vec![false; n],
        next: 0,
    };
    for root in 0..n {
        if t.index[root] == usize::MAX {
            t.run(root);
        }
    }
    t.out
}

// TRLC-LINKS: REQ-TC-120
/// Adds block `bi` to a value's users (once).
fn push_user(e: &mut Vec<usize>, bi: usize) {
    if e.last() != Some(&bi) {
        e.push(bi);
    }
}

// TRLC-LINKS: REQ-TC-120
/// The blocks using each value (instruction operands, terminator operands).
pub(super) fn users_of(f: &Function) -> Vec<Vec<usize>> {
    let mut u: Vec<Vec<usize>> = vec![Vec::new(); f.values.len()];
    for (bi, b) in f.blocks.iter().enumerate() {
        let operands = b.insts.iter().flat_map(|i| i.args.iter().copied());
        for v in operands.chain(b.term.uses()) {
            push_user(&mut u[v.0 as usize], bi);
        }
    }
    u
}

// TRLC-LINKS: REQ-TC-120
/// The reverse post-order position of each block, and whether it is a loop header (the
/// target of an edge that does not go forward in that order).
pub(super) fn block_order(f: &Function) -> (Vec<usize>, Vec<bool>) {
    let nb = f.blocks.len();
    let rpo = f.rpo();
    let mut order = vec![usize::MAX; nb];
    for (i, b) in rpo.iter().enumerate() {
        order[b.0 as usize] = i;
    }
    let mut header = vec![false; nb];
    let edges = rpo.iter().flat_map(|b| {
        let from = b.0 as usize;
        f.block(*b)
            .term
            .targets()
            .into_iter()
            .map(move |t| (from, t.block.0 as usize))
    });
    for (from, to) in edges {
        if order[to] <= order[from] {
            header[to] = true;
        }
    }
    (order, header)
}

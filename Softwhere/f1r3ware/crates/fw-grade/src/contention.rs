//! Candidates, conflict components, and maximal matchings — with peek.
//!
//! Decision G3 takes `peek` (`<<-`) into scope, reversing Q6, because peek is
//! what restores `rem:plastic` under the redex frame: a clause can read a
//! belief resting on a channel without consuming it, and `dec:frame` stands as
//! written since the peeked datum joins the redex. `prop:closure` survives
//! unchanged — the redex is still a sub-multiset of the components.
//!
//! **Where the asymmetry lives.** Two peeks of one datum do not exclude each
//! other; a peek and a consume do, in one direction only. Union-find assumes
//! symmetry, so the repair splits the relation in two:
//!
//! * [`conflicts`] — **symmetric**, merges on datum sharing regardless of
//!   peek. Used for components, where over-merging is safe: a component is a
//!   unit of contention, not a claim of exclusion.
//! * [`compatible`] — carries the asymmetry. A maximal matching may contain
//!   any number of peeks of a datum plus **at most one** consume of it.
//!
//! The consume is applied last when a matching fires; that is an ordering fact
//! about firing, not about the matching, and it lives at layer three.

use crate::rate::SiteKey;

/// One pattern's assignment: which resting message, and whether the receipt
/// binding it consumes the datum or peeks at it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Datum {
    pub idx: usize,
    pub peeked: bool,
}

impl Datum {
    pub fn consumed(idx: usize) -> Datum {
        Datum { idx, peeked: false }
    }
    pub fn peeked(idx: usize) -> Datum {
        Datum { idx, peeked: true }
    }
}

/// A candidate: an injective assignment of a receipt's patterns to resting
/// messages.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cand {
    /// The receipt occurrence.
    pub recv: usize,
    /// One datum per pattern, in pattern order. Injective by construction.
    pub data: Vec<Datum>,
    /// Whether the *receipt* is consumed by firing. Independent of peek:
    /// persistence is a property of the receipt, peek of the datum, and
    /// `rem:linear` says the two are independent.
    pub linear: bool,
    /// Where `Λ` is read.
    pub site: SiteKey,
}

impl Cand {
    pub fn consumes(&self, idx: usize) -> bool {
        self.data.iter().any(|d| d.idx == idx && !d.peeked)
    }
    pub fn touches(&self, idx: usize) -> bool {
        self.data.iter().any(|d| d.idx == idx)
    }
    /// The data this candidate removes when it fires.
    pub fn consumed(&self) -> Vec<usize> {
        self.data.iter().filter(|d| !d.peeked).map(|d| d.idx).collect()
    }
}

/// Symmetric. Shares a **linear** receipt, or touches a datum in common.
///
/// "Share a receipt" gives mutual exclusion for linear receipts only; a
/// persistent receipt survives its own firing and its firings are independent.
pub fn conflicts(x: &Cand, y: &Cand) -> bool {
    if x.recv == y.recv && x.linear && y.linear {
        return true;
    }
    x.data.iter().any(|d| y.touches(d.idx))
}

/// Whether two candidates may appear in one matching. This is where peek's
/// asymmetry is confined.
pub fn compatible(x: &Cand, y: &Cand) -> bool {
    if x.recv == y.recv && x.linear && y.linear {
        return false;
    }
    // Any number of peeks of a datum coexist; two consumes of one datum do
    // not; a peek and a consume do, with the consume applied last.
    !x.data.iter().any(|d| !d.peeked && y.consumes(d.idx))
}

/// The candidate set of a term together with its conflict components.
#[derive(Clone, Debug, PartialEq)]
pub struct Contention {
    pub cands: Vec<Cand>,
    pub components: Vec<Vec<usize>>,
}

impl Contention {
    /// Partition candidates into conflict components. Components are
    /// *concurrent*: they tensor, they do not sum.
    pub fn new(cands: Vec<Cand>) -> Contention {
        let n = cands.len();
        let mut parent: Vec<usize> = (0..n).collect();
        for i in 0..n {
            for j in (i + 1)..n {
                if conflicts(&cands[i], &cands[j]) {
                    let (a, b) = (find(&mut parent, i), find(&mut parent, j));
                    if a != b {
                        parent[a] = b;
                    }
                }
            }
        }
        let mut components: Vec<(usize, Vec<usize>)> = Vec::new();
        for i in 0..n {
            let r = find(&mut parent, i);
            match components.iter_mut().find(|(k, _)| *k == r) {
                Some(e) => e.1.push(i),
                None => components.push((r, vec![i])),
            }
        }
        let components = components.into_iter().map(|(_, v)| v).collect();
        Contention { cands, components }
    }

    pub fn is_empty(&self) -> bool {
        self.cands.is_empty()
    }

    /// The maximal matchings of one component: maximal sets of pairwise
    /// [`compatible`] candidates.
    pub fn maximal_matchings(&self, component: usize) -> Vec<Vec<usize>> {
        let comp = &self.components[component];
        let mut out: Vec<Vec<usize>> = Vec::new();
        let mut cur: Vec<usize> = Vec::new();
        self.rec(comp, 0, &mut cur, &mut out);
        out.sort();
        out.dedup();
        out
    }

    fn rec(&self, comp: &[usize], i: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if i == comp.len() {
            let maximal = comp.iter().all(|&c| {
                cur.contains(&c) || cur.iter().any(|&s| !compatible(&self.cands[s], &self.cands[c]))
            });
            if maximal && !cur.is_empty() {
                out.push(cur.clone());
            }
            return;
        }
        let c = comp[i];
        if cur.iter().all(|&s| compatible(&self.cands[s], &self.cands[c])) {
            cur.push(c);
            self.rec(comp, i + 1, cur, out);
            cur.pop();
        }
        self.rec(comp, i + 1, cur, out);
    }
}

fn find(p: &mut Vec<usize>, x: usize) -> usize {
    if p[x] != x {
        let r = find(p, p[x]);
        p[x] = r;
    }
    p[x]
}

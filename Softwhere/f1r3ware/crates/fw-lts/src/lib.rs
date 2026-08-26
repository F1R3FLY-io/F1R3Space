//! `fw-lts` — candidates, conflict components, maximal matchings, and the
//! guarded communication rule.
//!
//! Realises `where-context-labels.tex` §5 (reduction).
//!
//! **Principle P3 of the development plan.** Definition 5.1 asks only for
//! candidates: per receipt, an injective assignment of its patterns to
//! resting messages. That is what `MeTTaIL-Rust`'s
//! `runtime/src/matchings.rs::enumerate_matchings` already does, one rule
//! instance at a time. Stage two needs strictly more — the fuzzyware v5
//! analysis establishes that candidates conflict when they share a datum or
//! share a **linear** receipt, that conflict components *tensor* rather
//! than sum, and that a component's alternatives are its **maximal
//! matchings**, not its individual candidates.
//!
//! So this module enumerates components and matchings from the first
//! commit, and stage one simply reads the candidate set off them
//! unweighted. Building it this way now costs very little and avoids
//! rewriting the hottest code in the checker when grading lands.

use std::collections::BTreeSet;

use fw_arena::{Arena, Comp, FormId, Name, TermId, Verdict};

// ────────────────────────────── candidates ─────────────────────────────────

/// Definition 5.1. A candidate at a receipt occurrence is an injective
/// assignment of that receipt's patterns to messages resting in the term.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Candidate {
    /// Index of the receipt component in the (revealed) term.
    pub recv: usize,
    /// Indices of the message components, one per pattern, in pattern order.
    /// Injective by construction. Injectivity is unaffected by peek: what
    /// peek drops is the *removal*, not the assignment.
    pub data: Vec<usize>,
    /// Parallel to `data`: whether that pattern peeks rather than consumes.
    /// Decision G3.
    pub peeked: Vec<bool>,
    /// The induced substitution `σ = {@S1/y1, …, @Sm/ym}`.
    pub args: Vec<Name>,
    /// Whether the receipt is linear. Persistent receipts do not conflict
    /// with each other on the receipt — Remark 3.4 says their firings are
    /// independent, and the v6 review corrects the conflict definition
    /// accordingly.
    pub linear: bool,
}

impl Candidate {
    /// The data this candidate **removes** when it fires. Peeked data are
    /// read and left in place, which is what restores `rem:plastic` under
    /// the redex frame.
    pub fn consumed(&self) -> Vec<usize> {
        self.data
            .iter()
            .zip(self.peeked.iter())
            .filter(|(_, p)| !**p)
            .map(|(d, _)| *d)
            .collect()
    }
}

/// Enumerate every candidate in a term.
///
/// The inner loop is the injective-assignment enumerator: one datum per
/// pattern, no datum reused. The outer loop ranges over receipt
/// occurrences, which is the generalisation stage two needs.
pub fn candidates(a: &Arena, t: TermId) -> Vec<Candidate> {
    let comps = a.comps(t);
    let mut out = Vec::new();
    for (ri, rc) in comps.iter().enumerate() {
        let (arrow, binds) = match rc {
            Comp::Recv { arrow, binds, .. } => (*arrow, binds.clone()),
            _ => continue,
        };
        // Per pattern, the messages whose subject is name-equivalent.
        let groups: Vec<Vec<usize>> = binds
            .iter()
            .map(|b| {
                let x = &b.subj;
                comps
                    .iter()
                    .enumerate()
                    .filter_map(|(mi, mc)| match mc {
                        Comp::Send { subj, .. } if name_equiv(subj, x) => Some(mi),
                        _ => None,
                    })
                    .collect()
            })
            .collect();
        let mut chosen: Vec<usize> = Vec::new();
        let mut used: BTreeSet<usize> = BTreeSet::new();
        enumerate_injective(&groups, 0, &mut chosen, &mut used, &mut |pick: &[usize]| {
            let args = pick
                .iter()
                .map(|&mi| match &comps[mi] {
                    Comp::Send { payload, .. } => quote_of(a, *payload),
                    _ => unreachable!(),
                })
                .collect();
            out.push(Candidate {
                recv: ri,
                data: pick.to_vec(),
                peeked: binds.iter().map(|b| b.peek).collect(),
                args,
                linear: arrow.is_linear(),
            });
        });
    }
    out
}

/// `n≡`. Terms are hash-consed in canonical form, so name equivalence is
/// identifier equality — §4's "congruence is an identifier comparison".
fn name_equiv(a: &Name, b: &Name) -> bool {
    a == b
}

/// `@S` without re-canonicalising: the payload is already canonical, and
/// `@(*x) → x` is N1's other half.
fn quote_of(a: &Arena, payload: TermId) -> Name {
    let comps = a.comps(payload);
    if comps.len() == 1 {
        if let Comp::Drop(n) = &comps[0] {
            return n.clone();
        }
    }
    Name::Quote(payload)
}

fn enumerate_injective(
    groups: &[Vec<usize>],
    i: usize,
    chosen: &mut Vec<usize>,
    used: &mut BTreeSet<usize>,
    f: &mut impl FnMut(&[usize]),
) {
    if i == groups.len() {
        f(chosen);
        return;
    }
    for &m in &groups[i] {
        if used.contains(&m) {
            continue;
        }
        used.insert(m);
        chosen.push(m);
        enumerate_injective(groups, i + 1, chosen, used, f);
        chosen.pop();
        used.remove(&m);
    }
}

// ───────────────────── conflict, components, matchings ─────────────────────

/// Two candidates conflict when they share a datum, or share a **linear**
/// receipt.
///
/// The v6 review's correction: "share a receipt" gives mutual exclusion for
/// linear receipts only; a persistent receipt survives its own firing and
/// Remark 3.4 says its firings are independent.
///
/// Terminology, per the v5 note: "conflict" here is the event-structure
/// sense — two events that cannot both occur — which is the *good* case,
/// the one the Born rule resolves. It is not the erasure case.
pub fn conflicts(x: &Candidate, y: &Candidate) -> bool {
    if x.recv == y.recv && x.linear && y.linear {
        return true;
    }
    x.data.iter().any(|d| y.data.contains(d))
}

/// Whether two candidates may appear in **one matching**.
///
/// Decision G3's asymmetry lives here and only here. Two peeks of a datum do
/// not exclude one another; a peek and a consume do, in one direction; two
/// consumes do. [`conflicts`] stays symmetric so that
/// [`conflict_components`]' union-find is unchanged — over-merging is safe
/// there, because a component is a unit of contention and not a claim of
/// exclusion.
pub fn compatible(x: &Candidate, y: &Candidate) -> bool {
    if x.recv == y.recv && x.linear && y.linear {
        return false;
    }
    !x.consumed().iter().any(|d| y.consumed().contains(d))
}

/// Partition candidates into conflict components. Components are
/// *concurrent*: both fire. They tensor; they do not sum. Summing them as
/// alternatives is the deeper of the two bugs the v5 analysis found.
pub fn conflict_components(cands: &[Candidate]) -> Vec<Vec<usize>> {
    let n = cands.len();
    let mut parent: Vec<usize> = (0..n).collect();
    fn find(p: &mut Vec<usize>, x: usize) -> usize {
        if p[x] != x {
            let r = find(p, p[x]);
            p[x] = r;
        }
        p[x]
    }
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
    let mut out: Vec<(usize, Vec<usize>)> = Vec::new();
    for i in 0..n {
        let r = find(&mut parent, i);
        if let Some(e) = out.iter_mut().find(|(k, _)| *k == r) {
            e.1.push(i);
        } else {
            out.push((r, vec![i]));
        }
    }
    out.into_iter().map(|(_, v)| v).collect()
}

/// The alternatives *within* a component are its maximal matchings — a
/// maximal set of pairwise independent candidates. This is the RSpace zip.
///
/// Stage one does not use the matchings to resolve anything; it fires one
/// candidate per step, as §6.7 requires ("`→_K` is one (comm), not its
/// reflexive transitive closure"). They are computed because stage two's
/// resolution algebra is defined over them, and because
/// `maximal_matchings(component).len()` is already the number the graded
/// clause will weight.
pub fn maximal_matchings(cands: &[Candidate], component: &[usize]) -> Vec<Vec<usize>> {
    let mut out: Vec<Vec<usize>> = Vec::new();
    let mut cur: Vec<usize> = Vec::new();
    fn rec(
        cands: &[Candidate],
        comp: &[usize],
        i: usize,
        cur: &mut Vec<usize>,
        out: &mut Vec<Vec<usize>>,
    ) {
        if i == comp.len() {
            // Maximal: nothing outside `cur` could be added. The test is
            // `compatible`, not `conflicts` — a component over-merges on
            // datum sharing, and a maximal matching may hold many peeks of
            // one datum alongside at most one consume of it.
            let maximal = comp.iter().all(|&c| {
                cur.contains(&c) || cur.iter().any(|&s| !compatible(&cands[s], &cands[c]))
            });
            if maximal && !cur.is_empty() {
                out.push(cur.clone());
            }
            return;
        }
        let c = comp[i];
        if cur.iter().all(|&s| compatible(&cands[s], &cands[c])) {
            cur.push(c);
            rec(cands, comp, i + 1, cur, out);
            cur.pop();
        }
        rec(cands, comp, i + 1, cur, out);
    }
    rec(cands, component, 0, &mut cur, &mut out);
    out.sort();
    out.dedup();
    out
}

// ──────────────────────────── redex and firing ─────────────────────────────

/// Definition 5.2. `Redex(r, σ) = x1!(S1) | … | xm!(Sm) | for(…)P'`.
///
/// Decision 5.5: the guard is evaluated here. "This is not a choice among
/// several readings; (comm) has no other term in scope."
///
/// Note that the redex contains **exactly one** receipt, whatever the arity
/// of the join. That is what collapses Definition 10.5's strata — see
/// `fw_logic::stratum`.
pub fn redex(a: &mut Arena, t: TermId, c: &Candidate) -> TermId {
    let comps = a.comps(t).to_vec();
    let mut parts: Vec<Comp> = c.data.iter().map(|&i| comps[i].clone()).collect();
    parts.push(comps[c.recv].clone());
    a.mk(parts)
}

/// The guard of a candidate's receipt, closed by the candidate's `σ`.
pub fn closed_guard(a: &mut Arena, t: TermId, c: &Candidate) -> FormId {
    let guard = match &a.comps(t)[c.recv] {
        Comp::Recv { guard, .. } => *guard,
        _ => unreachable!(),
    };
    a.inst_vars_form(guard, &c.args)
}

/// Fire one candidate. Definition 5.3's conclusion: the continuation under
/// `σ`, with the receipt reinstated when it is persistent.
pub fn fire(a: &mut Arena, t: TermId, c: &Candidate) -> TermId {
    let comps = a.comps(t).to_vec();
    let (arrow, body) = match &comps[c.recv] {
        Comp::Recv { arrow, body, .. } => (*arrow, *body),
        _ => unreachable!(),
    };
    let consumed = c.consumed();
    let mut rest: Vec<Comp> = Vec::new();
    for (i, comp) in comps.iter().enumerate() {
        if consumed.contains(&i) {
            continue; // the datum is consumed; a peeked one is not
        }
        if i == c.recv && arrow.is_linear() {
            continue; // the linear receipt is consumed
        }
        rest.push(comp.clone());
    }
    let cont = a.inst_vars(body, &c.args);
    let mut out = rest;
    out.extend(a.comps(cont).iter().cloned());
    a.mk(out)
}

// ─────────────────────── reveal, for reduction under `new` ─────────────────

/// Open every top-level binder block, so that candidate enumeration sees a
/// flat multiset of components. The atoms are returned so the residual can
/// be resealed by [`fw_arena::Arena::seal`], which re-applies N3 and N6.
pub fn reveal(a: &mut Arena, t: TermId) -> (TermId, Vec<u32>) {
    let comps = a.comps(t).to_vec();
    let mut flat: Vec<Comp> = Vec::new();
    let mut atoms: Vec<u32> = Vec::new();
    for c in comps {
        match c {
            Comp::New { count, body } => {
                let (opened, fresh) = a.open_new(count, body);
                atoms.extend(fresh);
                flat.extend(a.comps(opened).iter().cloned());
            }
            other => flat.push(other),
        }
    }
    let t2 = a.mk(flat);
    (t2, atoms)
}

// ───────────────────────── the transition relation ─────────────────────────

/// How a caller decides whether a candidate's guard holds. The evaluator
/// lives in `fw-check`, because deciding a modal guard needs satisfaction
/// and deciding satisfaction needs transitions; keeping the mutual
/// recursion on one side of this boundary is what stops the crate graph
/// from becoming a cycle.
pub trait Enabled {
    fn enabled(&mut self, a: &mut Arena, frame: TermId, guard: FormId) -> Verdict;
}

/// An `Enabled` that ignores guards entirely — every candidate fires. Used
/// by the conservativity harness (Obligation `ob:conserv`), where every
/// guard is `⊤` by construction.
pub struct AlwaysEnabled;
impl Enabled for AlwaysEnabled {
    fn enabled(&mut self, _a: &mut Arena, _frame: TermId, _g: FormId) -> Verdict {
        Verdict::TRUE
    }
}

/// One `(comm)` step, with the guard discharged at the rule.
///
/// Returns each successor paired with the verdict of its guard: `must`
/// successors are the ones an interpreter fires (Decision 5.6 — unknown
/// must not fire), `may` successors are the ones a checker must still
/// consider when computing an upper bound.
pub fn steps<E: Enabled>(a: &mut Arena, t: TermId, e: &mut E) -> Vec<(Verdict, TermId)> {
    let (flat, atoms) = reveal(a, t);
    let cands = candidates(a, flat);
    let mut out = Vec::new();
    for c in &cands {
        let frame = redex(a, flat, c);
        let g = closed_guard(a, flat, c);
        let v = e.enabled(a, frame, g);
        if !v.may {
            // A receipt guarded by ⊥ is a component that is present and
            // cannot move, which is what a dead guard means (Remark 5.4).
            continue;
        }
        let next = fire(a, flat, c);
        let sealed = a.seal(next, &atoms);
        out.push((v, sealed));
    }
    out
}

/// Every candidate of a term, with its conflict components and each
/// component's maximal matchings. Exposed for stage two and for the
/// diagnostics the binary prints.
pub struct Contention {
    pub cands: Vec<Candidate>,
    pub components: Vec<Vec<usize>>,
    pub matchings: Vec<Vec<Vec<usize>>>,
}

pub fn contention(a: &mut Arena, t: TermId) -> Contention {
    let (flat, _) = reveal(a, t);
    let cands = candidates(a, flat);
    let components = conflict_components(&cands);
    let matchings = components.iter().map(|c| maximal_matchings(&cands, c)).collect();
    Contention { cands, components, matchings }
}

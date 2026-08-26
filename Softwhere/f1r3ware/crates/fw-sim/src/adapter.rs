//! The adapter: layer three over the real F1R3Ware term machinery.
//!
//! `fw-grade` deliberately knows nothing about the arena — layer two's
//! arithmetic needs candidate *indices* and clause *values*, never terms. This
//! module is the whole of the wiring, and its size is the argument for that
//! split.
//!
//! **What the clause logic is at this stage.** The graded formula sort ψ is
//! Phase G1; until it lands, the adapter wraps the *crisp* guard, which is the
//! development plan's `ExprGuard`: a candidate's value is the site's declared
//! weight when the guard is definitely true, zero when it is definitely false,
//! and an interval when the checker returns unknown. That is enough to run
//! every obligation in this file against the real evaluator, and it is exactly
//! the shape `ob:agree` needs a graded counterpart of.

use std::collections::HashMap;

use fw_arena::{Arena, Budget, TermId};
use fw_check::Checker;
use fw_grade::{Cand, Contention, Datum, Ival, SiteKey, R};
use fw_lts::{candidates, redex, reveal, Candidate, Enabled};

use crate::run::System;

/// How a site's weight is declared. Keyed the way `Λ` is keyed, so that a
/// single table serves both the clause and the rate environment.
pub type Weights = HashMap<SiteKey, f64>;

/// A term, its revealed form, and the candidates over it.
///
/// The reveal has to be memoised: `Arena::open_new` mints fresh atoms, so
/// revealing twice gives two different flat terms and the candidate indices
/// stop corresponding. Caching by the sealed `TermId` is what keeps
/// `contention`, `weight` and `fire` talking about the same objects.
struct Revealed {
    flat: TermId,
    atoms: Vec<u32>,
    cands: Vec<Candidate>,
}

pub struct RhoSystem {
    pub arena: Arena,
    pub budget: Budget,
    /// The declared weight per site. A site absent from the table takes
    /// `default_weight`.
    pub weights: Weights,
    pub default_weight: f64,
    cache: HashMap<TermId, Revealed>,
}

impl RhoSystem {
    pub fn new(arena: Arena, budget: Budget) -> RhoSystem {
        RhoSystem {
            arena,
            budget,
            weights: Weights::new(),
            default_weight: 1.0,
            cache: HashMap::new(),
        }
    }

    pub fn weigh(mut self, site: SiteKey, w: f64) -> RhoSystem {
        self.weights.insert(site, w);
        self
    }

    /// The site of a candidate: its receipt occurrence in the revealed term.
    ///
    /// In the checker proper this is the namespace formula `@φ` satisfied by
    /// the receipt's subject; an occurrence index is the stage-one stand-in
    /// and is stable within a step, which is all resolution needs.
    fn site_of(c: &Candidate) -> SiteKey {
        SiteKey(c.recv as u64)
    }

    fn prepare(&mut self, t: TermId) -> &Revealed {
        if !self.cache.contains_key(&t) {
            let (flat, atoms) = reveal(&mut self.arena, t);
            let cands = candidates(&self.arena, flat);
            self.cache.insert(t, Revealed { flat, atoms, cands });
        }
        self.cache.get(&t).unwrap()
    }
}

/// The stage-one clause logic, wrapped so that grading has something to read.
struct Crisp<'a> {
    checker: &'a mut Checker,
}

impl<'a> Enabled for Crisp<'a> {
    fn enabled(
        &mut self,
        a: &mut Arena,
        frame: TermId,
        guard: fw_arena::FormId,
    ) -> fw_arena::Verdict {
        self.checker.check(a, frame, guard).verdict
    }
}

impl System for RhoSystem {
    type State = TermId;
    type Value = R;

    fn contention(&mut self, state: &TermId) -> Contention {
        let cands = self.prepare(*state).cands.clone();
        Contention::new(
            cands
                .iter()
                .map(|c| Cand {
                    recv: c.recv,
                    data: c
                        .data
                        .iter()
                        .zip(c.peeked.iter())
                        .map(|(&idx, &peeked)| Datum { idx, peeked })
                        .collect(),
                    linear: c.linear,
                    site: RhoSystem::site_of(c),
                })
                .collect(),
        )
    }

    fn weight(&mut self, state: &TermId, cand: &Cand) -> Ival<R> {
        let (flat, lts) = {
            let r = self.prepare(*state);
            (r.flat, r.cands.clone())
        };
        // `cand` came from `contention`, so the index is the position in the
        // same candidate vector.
        let idx = lts
            .iter()
            .position(|c| {
                c.recv == cand.recv
                    && c.data.len() == cand.data.len()
                    && c.data.iter().zip(cand.data.iter()).all(|(d, e)| *d == e.idx)
            })
            .expect("candidate not from this state's contention");
        let c = &lts[idx];
        let frame = redex(&mut self.arena, flat, c);
        let guard = fw_lts::closed_guard(&mut self.arena, flat, c);
        let mut checker = Checker::new(self.budget);
        let v = checker.check(&mut self.arena, frame, guard).verdict;
        let w = *self.weights.get(&cand.site).unwrap_or(&self.default_weight);
        // `rem:oneslot`: the gate is the support of the value. A definite
        // false is a component that is present and cannot move; an unknown is
        // Decision G2's query point.
        match (v.must, v.may) {
            (true, true) => Ival::exact(R(w)),
            (false, false) => Ival::exact(R(0.0)),
            _ => Ival { lo: R(0.0), hi: R(w) },
        }
    }

    fn fire(&mut self, state: &TermId, cand: &Cand) -> TermId {
        let (flat, atoms, lts) = {
            let r = self.prepare(*state);
            (r.flat, r.atoms.clone(), r.cands.clone())
        };
        let idx = lts
            .iter()
            .position(|c| {
                c.recv == cand.recv
                    && c.data.iter().zip(cand.data.iter()).all(|(d, e)| *d == e.idx)
            })
            .expect("candidate not from this state's contention");
        let next = fw_lts::fire(&mut self.arena, flat, &lts[idx]);
        self.arena.seal(next, &atoms)
    }
}

/// `ob:agree`'s graded counterpart, as a function rather than a comment: the
/// set of candidates carrying non-zero weight is the set the crisp transition
/// relation offers.
pub fn crisp_enabled(sys: &mut RhoSystem, state: TermId) -> Vec<usize> {
    let (flat, lts) = {
        let r = sys.prepare(state);
        (r.flat, r.cands.clone())
    };
    let mut checker = Checker::new(sys.budget);
    let mut out = Vec::new();
    for (i, c) in lts.iter().enumerate() {
        let frame = redex(&mut sys.arena, flat, c);
        let guard = fw_lts::closed_guard(&mut sys.arena, flat, c);
        let mut e = Crisp { checker: &mut checker };
        if e.enabled(&mut sys.arena, frame, guard).may {
            out.push(i);
        }
    }
    out
}

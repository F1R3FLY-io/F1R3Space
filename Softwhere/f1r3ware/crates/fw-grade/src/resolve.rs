//! Layer two: the one arithmetic.
//!
//! Principle P6 — resolution is written once. Any arithmetic over candidates,
//! components or matchings appearing in a backend is a bug; a backend consumes
//! what this module produces.
//!
//! The pipeline, in order:
//!
//! 1. scale each candidate's clause value by `Λ` at its site, if the
//!    discipline consumes rates;
//! 2. per component, build the alternatives the discipline declares;
//! 3. an alternative's weight is `⊗` over its members;
//! 4. normalise as the discipline declares;
//! 5. total, which for `Stochastic` is `a₀`.

use crate::contention::Contention;
use crate::discipline::{Alternatives, Discipline, Normalise};
use crate::ival::Ival;
use crate::rate::{RateEnv, SiteKey};
use crate::semiring::Scale;

/// One alternative within a component: a set of candidates that fire together.
/// Under `Alternatives::Candidates` every alternative is a singleton.
#[derive(Clone, Debug, PartialEq)]
pub struct Alt<V> {
    pub members: Vec<usize>,
    pub weight: Ival<V>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Component<V> {
    pub members: Vec<usize>,
    pub alts: Vec<Alt<V>>,
    pub total: Ival<V>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Resolution<V> {
    pub discipline: Discipline,
    pub components: Vec<Component<V>>,
    /// `a₀` under `Stochastic`; `1` under a normalising discipline with
    /// anything enabled.
    pub total: Ival<V>,
}

impl<V: Scale> Resolution<V> {
    pub fn is_quiescent(&self) -> bool {
        self.total.is_zero()
    }

    /// Every alternative, as `(component, alt)`.
    pub fn enumerate(&self) -> Vec<(usize, usize)> {
        let mut v = Vec::new();
        for (ci, c) in self.components.iter().enumerate() {
            for ai in 0..c.alts.len() {
                v.push((ci, ai));
            }
        }
        v
    }

    pub fn alt(&self, ci: usize, ai: usize) -> &Alt<V> {
        &self.components[ci].alts[ai]
    }

    /// Linear selection: walk the alternatives accumulating weight until `r`
    /// is passed. `r` is drawn uniformly from `[0, total)`.
    ///
    /// Because both `Stochastic` and `JumpChain` enumerate in the same order
    /// and differ only by a global scale factor, one draw selects the same
    /// alternative in both — which is what makes Obligation `ob:jump` a
    /// statement about identical sequences rather than about distributions.
    pub fn select(&self, r: f64) -> Option<(usize, usize)> {
        let mut acc = 0.0;
        let mut last = None;
        for (ci, ai) in self.enumerate() {
            let w = self.alt(ci, ai).weight.point();
            if w > 0.0 {
                last = Some((ci, ai));
                acc += w;
                if r < acc {
                    return Some((ci, ai));
                }
            }
        }
        // Floating-point shortfall at the very top of the range.
        last
    }
}

/// Steps 1–5.
pub fn resolve<V: Scale>(
    discipline: Discipline,
    lambda: &RateEnv,
    con: &Contention,
    weights: &[Ival<V>],
) -> Resolution<V> {
    assert_eq!(
        weights.len(),
        con.cands.len(),
        "one clause value per candidate"
    );

    // 1. Λ enters here and nowhere else.
    let eff: Vec<Ival<V>> = if discipline.consumes_rates() {
        con.cands
            .iter()
            .zip(weights.iter())
            .map(|(c, w)| w.scale(lambda.at(c.site)))
            .collect()
    } else {
        weights.to_vec()
    };

    // 2–3.
    let mut components: Vec<Component<V>> = Vec::new();
    for ci in 0..con.components.len() {
        let members = con.components[ci].clone();
        let sets: Vec<Vec<usize>> = match discipline.alternatives() {
            Alternatives::Candidates => members.iter().map(|&i| vec![i]).collect(),
            Alternatives::MaximalMatchings => con.maximal_matchings(ci),
        };
        let mut alts: Vec<Alt<V>> = Vec::new();
        for set in sets {
            let mut w = Ival::<V>::one();
            for &i in &set {
                w = w.mul(eff[i]);
            }
            if w.may_fire() {
                alts.push(Alt { members: set, weight: w });
            }
        }
        let total = alts.iter().fold(Ival::<V>::zero(), |a, x| a.add(x.weight));
        components.push(Component { members, alts, total });
    }

    // 4.
    let grand = components
        .iter()
        .fold(Ival::<V>::zero(), |a, c| a.add(c.total));
    match discipline.normalise() {
        Normalise::Nothing => {}
        Normalise::Global => {
            for c in components.iter_mut() {
                for a in c.alts.iter_mut() {
                    a.weight = a.weight.normalised_by(grand);
                }
                c.total = c.alts.iter().fold(Ival::<V>::zero(), |a, x| a.add(x.weight));
            }
        }
        Normalise::PerComponent => {
            for c in components.iter_mut() {
                let t = c.total;
                for a in c.alts.iter_mut() {
                    a.weight = a.weight.normalised_by(t);
                }
                c.total = c.alts.iter().fold(Ival::<V>::zero(), |a, x| a.add(x.weight));
            }
        }
    }

    // 5.
    let total = components
        .iter()
        .fold(Ival::<V>::zero(), |a, c| a.add(c.total));
    Resolution { discipline, components, total }
}

// ─────────────────────────── G2: halt and ask ──────────────────────────────

/// Why the elaborator stopped at a site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// The guard's value is a fixed point of the operator it gates — not a
    /// budget failure, it converges to unknown and stays there.
    Ungrounded,
    /// The budget was exhausted before the clause reached a definite value.
    Budget,
}

/// Where the questioner is asked. Decision G2 halts and names the site rather
/// than silently emitting a substochastic kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QueryPoint {
    pub cand: usize,
    pub site: SiteKey,
    pub reason: Reason,
}

/// What to do about an indefinite propensity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProceedPolicy {
    /// Decision G2's default: stop and ask.
    Ask,
    /// The questioner chose interval semantics; widths propagate and the
    /// deficit is unresolved mass.
    Interval,
    /// No proceed branch. Forced for `Born`, since `C` has no order.
    Refuse,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Elaboration<V> {
    Ready(Resolution<V>),
    Query(Vec<QueryPoint>),
    Refused(Vec<QueryPoint>),
}

/// Principle P8: groundedness is a syntactic property of the term under
/// `dec:frame`, so this fires **once per `(P, Λ)`** at elaboration and never
/// inside a trajectory. Without that, a sweep of ten thousand lives would stop
/// to ask ten thousand times.
pub fn elaborate<V: Scale>(
    discipline: Discipline,
    lambda: &RateEnv,
    con: &Contention,
    weights: &[Ival<V>],
    policy: ProceedPolicy,
) -> Elaboration<V> {
    let mut bad: Vec<QueryPoint> = Vec::new();
    for (i, w) in weights.iter().enumerate() {
        if !w.is_definite() {
            bad.push(QueryPoint {
                cand: i,
                site: con.cands[i].site,
                reason: if w.hi.to_f64().is_finite() {
                    Reason::Budget
                } else {
                    Reason::Ungrounded
                },
            });
        }
    }
    if !bad.is_empty() {
        match policy {
            ProceedPolicy::Ask => return Elaboration::Query(bad),
            ProceedPolicy::Refuse => return Elaboration::Refused(bad),
            ProceedPolicy::Interval => {}
        }
    }
    Elaboration::Ready(resolve(discipline, lambda, con, weights))
}

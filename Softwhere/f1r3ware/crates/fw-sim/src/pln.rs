//! Decision G1. A PLN truth value is **not** a two-dimensional value.
//!
//! It is a one-dimensional value — the power `s·c`, which is what resolution
//! consumes — together with the *metric* at that point, which is the Fisher
//! information and which is the evidence count in disguise. Grading resolves;
//! the metric learns.
//!
//! So PLN is not a fourth discipline at layer two. It is `Stochastic`,
//! verbatim, plus this module at layer three. Four backends, three
//! disciplines, and the PLN backend inherits the SSA stepper rather than
//! duplicating it.
//!
//! Two consequences that fall out rather than being engineered:
//!
//! * **Revision is a natural-gradient step**, with unit step size and the
//!   Fisher information evaluated at the *posterior* count. Verified to
//!   floating-point in `ob_natgrad`.
//! * **The step is implicit** (proximal / backward Euler), hence
//!   unconditionally stable: it is a convex combination, so it cannot leave
//!   `[0,1]` for any observation. Explicit ascent on the same objective can,
//!   and does.

use fw_grade::SiteKey;
use std::collections::BTreeMap;

/// A PLN truth value plus its evidence count.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Belief {
    pub s: f64,
    /// Observations seen. The *effective* count adds the prior `k`.
    pub n: f64,
    /// The personality parameter: prior evidence, hence the step-size
    /// schedule `η_j = 1/(j+k)`.
    ///
    /// Every `k > 0` satisfies the Robbins–Monro conditions, so `k` is a
    /// *transient* parameter, not a convergence parameter — an immortal
    /// learner is indifferent to it, and only mortality can price it.
    pub k: f64,
}

impl Belief {
    pub fn new(s: f64, k: f64) -> Belief {
        assert!(k > 0.0, "a zero prior count is the bootstrap trap");
        Belief { s, n: 0.0, k }
    }

    /// Effective evidence, prior included.
    pub fn evidence(&self) -> f64 {
        self.n + self.k
    }

    /// `c = m/(m+k)` on the effective count.
    pub fn confidence(&self) -> f64 {
        let m = self.evidence();
        m / (m + self.k)
    }

    /// What resolution consumes: one number.
    pub fn power(&self) -> f64 {
        self.s * self.confidence()
    }

    /// The implicit step size at the current point, `1/(m+1)`.
    pub fn step_size(&self) -> f64 {
        1.0 / (self.evidence() + 1.0)
    }

    /// Revision. `s' = (s·m + x)/(m+1)`, a convex combination of `s` and `x`.
    pub fn revise(&mut self, x: f64) {
        let m = self.evidence();
        self.s = (self.s * m + x) / (m + 1.0);
        self.n += 1.0;
    }

    /// The naive step, for the negative control: ascent on the Bernoulli
    /// log-likelihood without the metric. Provided so that `ob_natgrad`'s
    /// claim is not vacuous.
    pub fn naive_delta(&self, x: f64) -> f64 {
        (x - self.s) / (self.s * (1.0 - self.s))
    }

    /// Natural-gradient ascent with the Fisher information evaluated at
    /// `at_count`. `I(s) = m/(s(1-s))`, so the step is `(x-s)/m`.
    pub fn natgrad_delta(&self, x: f64, at_count: f64) -> f64 {
        let fisher = at_count / (self.s * (1.0 - self.s));
        self.naive_delta(x) / fisher
    }
}

/// The learner's fibre: one belief per site.
///
/// A belief is a message on a channel in the calculus proper, which is why
/// `rem:plastic` needs no update function — and, under Decision G3, why it can
/// be read by a peek without being consumed.
#[derive(Clone, Debug, Default)]
pub struct Beliefs {
    map: BTreeMap<SiteKey, Belief>,
    /// Per-parameter running total: the eligibility trace. Nothing here
    /// requires a backward pass over the reduction graph, and nothing
    /// requires the graph to be retained.
    pub trace: BTreeMap<SiteKey, f64>,
}

impl Beliefs {
    pub fn new() -> Beliefs {
        Beliefs::default()
    }

    pub fn install(&mut self, site: SiteKey, b: Belief) {
        self.map.insert(site, b);
    }

    pub fn get(&self, site: SiteKey) -> Option<&Belief> {
        self.map.get(&site)
    }

    /// The propensity contributed by a site's belief: dimensionless, because
    /// Decision G6 puts the rate in `Λ` and `prin:metric` wants the clause to
    /// stay a power.
    pub fn power(&self, site: SiteKey) -> f64 {
        self.map.get(&site).map(|b| b.power()).unwrap_or(0.0)
    }

    /// One observation, and the trace entry it leaves behind.
    pub fn observe(&mut self, site: SiteKey, x: f64) {
        if let Some(b) = self.map.get_mut(&site) {
            let before = b.s;
            b.revise(x);
            *self.trace.entry(site).or_insert(0.0) += b.s - before;
        }
    }
}

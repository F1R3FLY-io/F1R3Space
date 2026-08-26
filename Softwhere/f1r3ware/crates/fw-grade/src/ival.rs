//! The interval carrier, generalised from `Bool` to any [`Ordered`] `V`.
//!
//! Stage one's `Verdict { must, may }` is `Ival<B>`. Stage two keeps the same
//! shape because the checker's whole discipline is that a value is known *at a
//! budget*: `lo` is what is guaranteed, `hi` is what has not been excluded, and
//! `lo == hi` is a definite answer.
//!
//! The graded papers all assume a clause evaluates to a definite value. It does
//! not here, and that gap is what Decision G2 is about: an indefinite
//! propensity is not something to sample from, so the elaborator halts and
//! asks. This type is the "proceed with interval semantics" branch.
//!
//! **No negation.** Stage one's swap-and-complement is absent because the
//! graded sort has no negation to interpret.

use crate::semiring::{Ordered, Scale};

/// `⟨lo, hi⟩` with `lo ≤ hi` in the algebra's order.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Ival<V> {
    pub lo: V,
    pub hi: V,
}

impl<V: Ordered> Ival<V> {
    /// A definite value.
    pub fn exact(v: V) -> Ival<V> {
        Ival { lo: v, hi: v }
    }

    /// The bottom of the information order — what the iteration starts from,
    /// and where an ungrounded guard stably sits.
    pub fn unknown() -> Ival<V> {
        Ival { lo: V::ZERO, hi: V::TOP }
    }

    pub fn zero() -> Ival<V> {
        Ival::exact(V::ZERO)
    }

    pub fn one() -> Ival<V> {
        Ival::exact(V::ONE)
    }

    pub fn is_definite(self) -> bool {
        self.lo == self.hi
    }

    /// The value, when there is one.
    pub fn value(self) -> Option<V> {
        if self.is_definite() {
            Some(self.lo)
        } else {
            None
        }
    }

    /// Definitely offers no transition.
    pub fn is_zero(self) -> bool {
        self.hi.is_zero()
    }

    /// Might offer a transition — the checker's upper bound.
    pub fn may_fire(self) -> bool {
        !self.hi.is_zero()
    }

    /// Definitely offers a transition — what an interpreter fires on, per
    /// `dec:charge`. Unknown never fires.
    pub fn must_fire(self) -> bool {
        !self.lo.is_zero()
    }

    /// Both operations are monotone in each argument, so componentwise is
    /// sound.
    pub fn add(self, o: Ival<V>) -> Ival<V> {
        Ival { lo: self.lo.add(o.lo), hi: self.hi.add(o.hi) }
    }

    pub fn mul(self, o: Ival<V>) -> Ival<V> {
        Ival { lo: self.lo.mul(o.lo), hi: self.hi.mul(o.hi) }
    }

    /// Information order: `self` is at least as informative as `other`.
    /// Obligation `ob:mono` is monotonicity of `⊨` in this order.
    pub fn refines(self, other: Ival<V>) -> bool {
        other.lo.le(self.lo) && self.hi.le(other.hi)
    }

    /// Well-formedness: the bounds are the right way round.
    pub fn is_wellformed(self) -> bool {
        self.lo.le(self.hi)
    }
}

impl<V: Scale> Ival<V> {
    pub fn scale(self, by: f64) -> Ival<V> {
        Ival { lo: self.lo.scale(by), hi: self.hi.scale(by) }
    }

    /// Divide by a positive interval, conservatively: the smallest quotient
    /// divides by the largest denominator and vice versa.
    ///
    /// Under `ProceedPolicy::Ask` every weight reaching normalisation is
    /// definite and this degenerates to ordinary division; under
    /// `ProceedPolicy::Interval` the widening is real and is reported.
    pub fn normalised_by(self, denom: Ival<V>) -> Ival<V> {
        let dlo = denom.lo.to_f64();
        let dhi = denom.hi.to_f64();
        if dhi <= 0.0 {
            // Nothing enabled in the component; leave the zero alone.
            return self;
        }
        let lo = if dhi.is_finite() && dhi > 0.0 {
            self.lo.scale(1.0 / dhi)
        } else {
            V::ZERO
        };
        let hi = if dlo > 0.0 {
            self.hi.scale(1.0 / dlo)
        } else {
            V::TOP
        };
        Ival { lo, hi }
    }

    /// The point value used for sampling. Equals the value when definite;
    /// under interval semantics this is the pessimistic (substochastic)
    /// reading, which is the one that cannot invent mass.
    pub fn point(self) -> f64 {
        self.lo.to_f64()
    }
}

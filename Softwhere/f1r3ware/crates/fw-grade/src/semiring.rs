//! The resolution algebra.
//!
//! Definition `def:algebra` of the graded where-clause papers: a commutative
//! semiring `(V, ⊕, ⊗, 0, 1)`. Conjunction of graded formulae is `⊗`;
//! disjunction is `⊕`.
//!
//! **Negation is absent, deliberately.** The graded sort has no negation and
//! no fixed-point operator, which is why `Verdict::not`'s swap-and-complement
//! has no counterpart here and why Obligation `ob:dual` retires at stage two
//! rather than generalising.
//!
//! Three traits, in increasing strength, and the boundary between them is
//! load-bearing:
//!
//! * [`Semiring`] — what resolution needs to *combine* values.
//! * [`Ordered`] — what the interval carrier needs. Decision G2's "proceed
//!   with interval semantics" branch is available exactly for `V: Ordered`.
//! * [`Scale`] — what a rate environment and normalisation need.
//!
//! [`Cx`] implements `Semiring` and **not** `Ordered`. That is not an
//! oversight: `C` has no order, so `Ival<Cx>` does not typecheck, so the
//! `Born` discipline has no proceed branch and refusal is its only behaviour
//! on an ungrounded guard. The design note derived that; here it is a fact
//! about the trait graph rather than a runtime check.

use core::fmt::Debug;

/// A commutative semiring. `⊕` is [`add`](Semiring::add), `⊗` is
/// [`mul`](Semiring::mul).
pub trait Semiring: Copy + PartialEq + Debug {
    const ZERO: Self;
    const ONE: Self;
    fn add(self, other: Self) -> Self;
    fn mul(self, other: Self) -> Self;
    /// A clause value of `0` offers no transition — `rem:oneslot`'s support
    /// reading of the gate.
    fn is_zero(self) -> bool {
        self == Self::ZERO
    }
}

/// A semiring whose order makes intervals meaningful.
///
/// The contract is stronger than the signature can state: both `⊕` and `⊗`
/// must be **monotone in each argument** with respect to [`le`](Ordered::le).
/// That is what makes componentwise interval arithmetic sound, and it holds
/// for `B` and for `ℝ≥0`.
pub trait Ordered: Semiring {
    /// The top of the order, used as the upper bound of an unknown. For
    /// `ℝ≥0` this is `+∞`, which is the honest answer: an ungrounded guard
    /// bounds no propensity at all, and that is why G2 asks rather than
    /// proceeding silently.
    const TOP: Self;
    fn le(self, other: Self) -> bool;
}

/// A semiring that a rate environment can multiply into and that
/// normalisation can divide by.
pub trait Scale: Ordered {
    fn scale(self, by: f64) -> Self;
    fn to_f64(self) -> f64;
}

// ───────────────────────────── B, stage one ────────────────────────────────

/// The Boolean semiring. `Ival<B>` is stage one's `Verdict`, with `lo` the
/// `must` bound and `hi` the `may` bound, and Obligation `ob:unit` says the
/// graded machinery over `B` reproduces the crisp checker exactly.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct B(pub bool);

impl Semiring for B {
    const ZERO: B = B(false);
    const ONE: B = B(true);
    fn add(self, other: B) -> B {
        B(self.0 || other.0)
    }
    fn mul(self, other: B) -> B {
        B(self.0 && other.0)
    }
}

impl Ordered for B {
    const TOP: B = B(true);
    fn le(self, other: B) -> bool {
        !self.0 || other.0
    }
}

impl Scale for B {
    /// The `Crisp` discipline does not consume rates, so this is never
    /// reached in a well-formed resolution; identity is the only reading
    /// under which a stray call would be harmless.
    fn scale(self, _by: f64) -> B {
        self
    }
    fn to_f64(self) -> f64 {
        if self.0 {
            1.0
        } else {
            0.0
        }
    }
}

// ──────────────────────────── R≥0, the rates ───────────────────────────────

/// The non-negative reals. Decision G4: values here are **rates, with time
/// units**, not a dimensionless jump-chain weight.
#[derive(Clone, Copy, Debug, PartialEq, PartialOrd)]
pub struct R(pub f64);

impl R {
    /// Refuses negatives, NaN, and (for values, as opposed to `TOP`)
    /// infinities.
    pub fn new(v: f64) -> Option<R> {
        if v.is_finite() && v >= 0.0 {
            Some(R(v))
        } else {
            None
        }
    }
}

impl Semiring for R {
    const ZERO: R = R(0.0);
    const ONE: R = R(1.0);
    fn add(self, other: R) -> R {
        R(self.0 + other.0)
    }
    fn mul(self, other: R) -> R {
        R(self.0 * other.0)
    }
    fn is_zero(self) -> bool {
        self.0 == 0.0
    }
}

impl Ordered for R {
    const TOP: R = R(f64::INFINITY);
    fn le(self, other: R) -> bool {
        self.0 <= other.0
    }
}

impl Scale for R {
    fn scale(self, by: f64) -> R {
        R(self.0 * by)
    }
    fn to_f64(self) -> f64 {
        self.0
    }
}

// ────────────────────────── C, and what it lacks ───────────────────────────

/// The complex numbers. A commutative semiring, and **not** [`Ordered`].
///
/// `Cx` has additive inverses, which is what interference is
/// (`prin:or`: a false disjunction with true disjuncts) and which is why
/// support adequacy fails here while it is exact over `ℝ≥0`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Cx {
    pub re: f64,
    pub im: f64,
}

impl Cx {
    pub fn new(re: f64, im: f64) -> Cx {
        Cx { re, im }
    }
    /// `|z|²` — the interpretation map `λ(z)`, per the weighted-GSLT note.
    pub fn born(self) -> f64 {
        self.re * self.re + self.im * self.im
    }
}

impl Semiring for Cx {
    const ZERO: Cx = Cx { re: 0.0, im: 0.0 };
    const ONE: Cx = Cx { re: 1.0, im: 0.0 };
    fn add(self, o: Cx) -> Cx {
        Cx { re: self.re + o.re, im: self.im + o.im }
    }
    fn mul(self, o: Cx) -> Cx {
        Cx {
            re: self.re * o.re - self.im * o.im,
            im: self.re * o.im + self.im * o.re,
        }
    }
}

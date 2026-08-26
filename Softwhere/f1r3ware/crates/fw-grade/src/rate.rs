//! Decision G6. The base rate is a parameter to `⊨`, not a component of the
//! program and not a component of the budget:
//!
//! ```text
//!     P ⊨_{β; Λ} φ  ⇒  v
//! ```
//!
//! β bounds a resource and can be exhausted; `Λ` is a physical constant and
//! cannot. Folding `Λ` into β would put a rate into `CutReason`, which means
//! nothing.
//!
//! **Why a map and not a scalar.** A uniform `λ₀` multiplying every propensity
//! scales `a₀` by `λ₀`, leaves every ratio `aᵢ/a₀` fixed, and scales `Δt` by
//! `1/λ₀`. So a uniform `λ₀` is *exactly a choice of time unit and has no other
//! content* — Obligation `ob:clock`. Constant `Λ` is unit choice; non-constant
//! `Λ` is kinetics, and only the latter is worth sweeping.
//!
//! `Λ` is total (there is a default) and definite (validated on construction).
//! Totality and definiteness together keep Decision G2's query attributable
//! solely to guard groundedness: one source of interval width, not two.

use std::collections::BTreeMap;

/// The key a rate is filed under: in the checker proper, the namespace formula
/// `@φ` satisfied by the site's channel. Keeping it opaque here is what lets
/// layer two stay independent of the arena.
///
/// It is the keying `rho-weighted`'s `RateMap` already uses, which is why that
/// type ports across even as its `Partition` is deleted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SiteKey(pub u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RateError {
    /// Not finite, or not strictly positive. A zero rate is not a slow site;
    /// it is a site that does not exist, and that belongs in the clause.
    NotPositive,
}

/// `Λ`: a total map from sites to strictly positive rates.
#[derive(Clone, Debug, PartialEq)]
pub struct RateEnv {
    default: f64,
    overrides: BTreeMap<SiteKey, f64>,
}

impl RateEnv {
    /// The uniform environment — a choice of time unit, by `ob:clock`.
    pub fn uniform(lambda0: f64) -> Result<RateEnv, RateError> {
        check(lambda0)?;
        Ok(RateEnv { default: lambda0, overrides: BTreeMap::new() })
    }

    /// Kinetics: one site departs from the default.
    pub fn with(mut self, k: SiteKey, rate: f64) -> Result<RateEnv, RateError> {
        check(rate)?;
        self.overrides.insert(k, rate);
        Ok(self)
    }

    pub fn at(&self, k: SiteKey) -> f64 {
        *self.overrides.get(&k).unwrap_or(&self.default)
    }

    pub fn default_rate(&self) -> f64 {
        self.default
    }

    /// True when `Λ` carries no kinetics — every site at the default, so the
    /// environment is a time unit and nothing more.
    pub fn is_uniform(&self) -> bool {
        self.overrides.values().all(|v| *v == self.default)
    }

    /// Multiply every rate by `factor`. The hypothesis of `ob:clock`.
    pub fn scaled(&self, factor: f64) -> Result<RateEnv, RateError> {
        check(self.default * factor)?;
        let mut out = RateEnv { default: self.default * factor, overrides: BTreeMap::new() };
        for (k, v) in &self.overrides {
            check(v * factor)?;
            out.overrides.insert(*k, v * factor);
        }
        Ok(out)
    }
}

impl Default for RateEnv {
    /// Unit rate. Since a uniform `Λ` is a choice of time unit, the default is
    /// the statement "times are reported in units of the base rate".
    fn default() -> RateEnv {
        RateEnv { default: 1.0, overrides: BTreeMap::new() }
    }
}

fn check(v: f64) -> Result<(), RateError> {
    if v.is_finite() && v > 0.0 {
        Ok(())
    } else {
        Err(RateError::NotPositive)
    }
}

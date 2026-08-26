//! Decision G5. Resolution is **one** implementation, parameterised by a
//! sealed enum of named disciplines.
//!
//! The three dials below are not independent, and every illegal combination is
//! a bug with a name:
//!
//! * *maximal progress over candidates* is the interleaving inflation that
//!   `prop:causal` was strengthened to rule out — firing a maximal set of
//!   candidates without first bundling them into matchings double-counts
//!   histories;
//! * *normalisation together with rate-with-units* destroys the absolute `a₀`
//!   that sets `Δt ~ Exp(a₀)`, which is what Decision G4 bought;
//! * *candidates with normalisation* is the jump chain, which is a legitimate
//!   third thing and not the same object as Gillespie.
//!
//! So the dials are not public constructors. The enum is, and the table is
//! read off it.
//!
//! **Correction to the development plan.** Version 4's table gave `JumpChain`
//! per-component normalisation. That is wrong: the embedded jump chain of a
//! CTMC normalises **globally**, `P(i→j) = q_ij / a₀`. Per-component
//! normalisation is the Born condition — unitarity within a contention set —
//! and giving it to `JumpChain` would weight every component equally
//! regardless of mass, which falsifies Obligation `ob:jump`. Fixed here and
//! pinned by `ob_jump`.

/// Which set within a conflict component are the alternatives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Alternatives {
    /// One candidate at a time. The interleaved reading.
    Candidates,
    /// A maximal set of pairwise compatible candidates — the RSpace zip.
    MaximalMatchings,
}

/// Whether, and over what, weights are normalised.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Normalise {
    /// Weights are absolute. Required by rate-with-units.
    Nothing,
    /// `q_ij / a₀` over every enabled alternative — the CTMC jump chain.
    Global,
    /// Within each conflict component — the completion condition.
    PerComponent,
}

/// Whether components interleave or all fire.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Progress {
    Interleave,
    Maximal,
}

/// The sealed set of resolution disciplines.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Discipline {
    /// Stage one, unweighted. `ob:unit` says this reproduces the crisp
    /// checker exactly.
    Crisp,
    /// `ℝ≥0` with rates and a clock. Gillespie.
    Stochastic,
    /// `ℝ≥0` normalised, no clock. What `rem:gillespie` says the graded
    /// semantics actually defines, retained as the differential oracle for
    /// `Stochastic`.
    JumpChain,
    /// `C`. Maximal matchings, per-component completion, maximal progress.
    /// Not implemented in this crate; see Phase G6.
    Born,
}

impl Discipline {
    pub fn alternatives(self) -> Alternatives {
        match self {
            Discipline::Born => Alternatives::MaximalMatchings,
            _ => Alternatives::Candidates,
        }
    }

    pub fn normalise(self) -> Normalise {
        match self {
            Discipline::Crisp => Normalise::Nothing,
            Discipline::Stochastic => Normalise::Nothing,
            Discipline::JumpChain => Normalise::Global,
            Discipline::Born => Normalise::PerComponent,
        }
    }

    pub fn progress(self) -> Progress {
        match self {
            Discipline::Born => Progress::Maximal,
            _ => Progress::Interleave,
        }
    }

    /// Only `Stochastic` reads the rate environment. `Crisp` has no clock,
    /// `Born`'s weights are amplitudes, and `JumpChain` normalises so a
    /// uniform `λ₀` cancels.
    ///
    /// Three of four rows ignoring the parameter is evidence that Decision G6
    /// put it in the right place.
    pub fn consumes_rates(self) -> bool {
        matches!(self, Discipline::Stochastic)
    }

    /// Whether a trajectory in this discipline carries physical time.
    pub fn has_clock(self) -> bool {
        matches!(self, Discipline::Stochastic)
    }

    /// Whether `V` must be [`crate::semiring::Ordered`], hence whether
    /// Decision G2's "proceed with interval semantics" branch exists at all.
    /// `Born` answers `false`, and the trait graph enforces it.
    pub fn has_proceed_branch(self) -> bool {
        !matches!(self, Discipline::Born)
    }
}

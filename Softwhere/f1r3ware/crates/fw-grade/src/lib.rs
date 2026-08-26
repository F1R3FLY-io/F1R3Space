//! `fw-grade` — layer two of F1R3Ware stage two: weighting and resolution.
//!
//! Realises `where-context-labels.tex` §15 under the six stage-two decisions
//! recorded in `f1r3ware-dev-plan-v4.md`.
//!
//! Three layers, and this crate is the middle one:
//!
//! | | layer | algebra-dependent? |
//! |---|---|---|
//! | L1 | enumeration: term to candidates and components | no (`fw-lts`) |
//! | L2 | weighting and resolution | **parameterised**, one impl (here) |
//! | L3 | trajectory: time and side-state | yes, one per backend (`fw-sim`) |
//!
//! The crate is `std`-only and depends on nothing, including nothing in the
//! F1R3Ware workspace: layer two's arithmetic needs candidate *indices* and
//! clause *values*, never the arena. A thin adapter over `fw_lts::Contention`
//! supplies both.

pub mod contention;
pub mod discipline;
pub mod ival;
pub mod rate;
pub mod resolve;
pub mod semiring;

pub use contention::{compatible, conflicts, Cand, Contention, Datum};
pub use discipline::{Alternatives, Discipline, Normalise, Progress};
pub use ival::Ival;
pub use rate::{RateEnv, RateError, SiteKey};
pub use resolve::{
    elaborate, resolve, Alt, Component, Elaboration, ProceedPolicy, QueryPoint, Reason, Resolution,
};
pub use semiring::{Ordered, Scale, Semiring, B, Cx, R};

//! `fw-sim` — layer three of F1R3Ware stage two: trajectories.
//!
//! Three of the four backends are here. `Born` is not: it steps a vector over
//! configurations rather than a term, so it shares layers one and two and
//! nothing else, and it is Phase G6.

pub mod adapter;
pub mod pln;
pub mod rng;
pub mod run;

pub use adapter::{crisp_enabled, RhoSystem};
pub use pln::{Belief, Beliefs};
pub use rng::Rng;
pub use run::{successors, Halt, Run, Sim, Step, System};

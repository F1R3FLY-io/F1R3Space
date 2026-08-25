//! F1R3Space — a model checker for the rho calculus against a hybrid logic
//! combining Caires' spatial-behavioural connectives with namespace logic.
//!
//! The implementation follows `rho-slmc-semantics` (draft 0.1) section by
//! section; every module names the sections it realises.

pub mod score;
pub mod term;
pub mod lts;
pub mod logic;
pub mod check;
pub mod parse;

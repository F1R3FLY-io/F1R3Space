//! `fw-arena` — one arena for terms and formulae.
//!
//! Realises `where-context-labels.tex` §3 (the term language) and §4
//! (congruence and canonicalisation), including the three deltas that
//! section names: N1 recurses into guards, N3's binder-sharing graph gains
//! edges from guards, and N5's order extends to formulae.

pub mod arena;
pub mod syntax;
pub mod verdict;
pub mod walk;

pub use arena::{Arena, Budget, FormData, NsData, TermData};
pub use verdict::Verdict;
pub use syntax::{Arrow, Bind, Cmp, Comp, Form, FormId, Name, Ns, NsId, Score, TermId};

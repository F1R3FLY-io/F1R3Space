//! Syntax of terms, names, formulae and namespaces.
//!
//! Realises `where-context-labels.tex` §3 (the term language) and §7
//! (the logic), with the two binding disciplines kept in separate
//! namespaces so they do not interfere:
//!
//! * `new` binds via [`Name::Bound`], a de Bruijn *level pair* — `depth`
//!   counts enclosing `new` binders outward, `idx` picks one out of that
//!   binder's block.
//! * a receipt binds its pattern variables via [`Name::Var`], a flat de
//!   Bruijn index over receipt-bound variables only.
//!
//! Keeping them separate is what makes alpha-equivalence free for receipt
//! binders, leaving only the *permutation* of a `new`'s binder block as
//! real work — which is N6, and which is where `perms` and
//! [`crate::arena::Arena::is_exact`] come in.

pub type TermId = u32;
pub type FormId = u32;
pub type NsId = u32;

/// Names. §3, Definition 3.1: quote, unforgeable atom, variable.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Name {
    /// `@P`
    Quote(TermId),
    /// A free unforgeable atom.
    Atom(u32),
    /// Bound by the `depth`-th enclosing `new`, position `idx` in its block.
    Bound { depth: u32, idx: u32 },
    /// A receipt pattern variable, de Bruijn index.
    Var(u32),
}

impl Name {
    /// §5, Remark 5.4 / draft 0.1: an atom is never syntactically `@Q`.
    pub fn is_unforgeable(&self) -> bool {
        matches!(self, Name::Atom(_) | Name::Bound { .. })
    }
}

/// The receipt arrow. §3: linear `<-` and persistent `<=`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Arrow {
    Linear,
    Persistent,
}

impl Arrow {
    pub fn is_linear(self) -> bool {
        matches!(self, Arrow::Linear)
    }
}

/// A component of a term. A term is a multiset of these (N2).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Comp {
    /// `x!(P)` — asynchronous output.
    Send { subj: Name, payload: TermId },
    /// `for( y1 a x1 & ... & ym a xm where c )P`.
    ///
    /// Binds `subjs.len()` pattern variables in **both** `guard` and
    /// `body` — Definition 3.2, the note's only new binding structure.
    Recv {
        arrow: Arrow,
        subjs: Vec<Name>,
        guard: FormId,
        body: TermId,
    },
    /// `*x`
    Drop(Name),
    /// `new u1..uk in P`, binder block of size `count`.
    New { count: u32, body: TermId },
}

/// Comparison in `# ⋈ k`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Cmp {
    Eq,
    Ne,
    Le,
    Lt,
    Ge,
    Gt,
}

impl Cmp {
    pub fn test(self, a: u64, b: u64) -> bool {
        match self {
            Cmp::Eq => a == b,
            Cmp::Ne => a != b,
            Cmp::Le => a <= b,
            Cmp::Lt => a < b,
            Cmp::Ge => a >= b,
            Cmp::Gt => a > b,
        }
    }
}

/// Process formulae. §7, Definition 7.1, restricted to the fragment this
/// revision implements; see `docs/COVERAGE.md` for what is deferred and to
/// which phase.
///
/// `[0]φ` and `□φ` are **not** constructors: `dec:prims` takes the
/// diamonds primitive and the boxes as negation duals, so the parser emits
/// `¬⟨0⟩¬φ`. That is what makes Obligation `ob:dual` a test of the
/// implementation rather than of a definition.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Form {
    True,
    False,
    Not(FormId),
    And(FormId, FormId),
    Or(FormId, FormId),
    Imp(FormId, FormId),
    /// `0`
    Zero,
    /// `φ | ψ`
    Par(FormId, FormId),
    /// `# ⋈ k`
    Count(Cmp, u64),
    /// `x : η`
    NameAt(Name, NsId),
    /// `*η`
    StarNs(NsId),
    /// A process nominal — a closed term standing in formula position
    /// (Convention 2.2).
    Nominal(TermId),
    /// `⟨0⟩φ` — the identity-context modality, E1.
    MayTau(FormId),
    /// `◇φ`
    Ev(FormId),
    /// `free(a)`
    FreeAtom(Name),
}

/// Name formulae (namespaces). §7, Definition 7.1.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Ns {
    TopN,
    BotN,
    NotN(NsId),
    AndN(NsId, NsId),
    OrN(NsId, NsId),
    /// `@φ` — the quotation namespace.
    QuoteNs(FormId),
    /// A name-term nominal (Convention 2.2, Remark 2.3): the singleton.
    NameNom(Name),
}

/// A structural score, compared lexicographically. Mirrors the node's
/// `ScoreTree` in purpose: a total order on terms that does not depend on
/// arena insertion order, so canonical form is stable across runs and
/// across differently-built-but-congruent terms (Obligation `ob:stable`).
pub type Score = Vec<i64>;

pub(crate) const S_END: i64 = -1;
pub(crate) const S_QUOTE: i64 = 0;
pub(crate) const S_ATOM: i64 = 1;
pub(crate) const S_BOUND: i64 = 2;
pub(crate) const S_VAR: i64 = 3;
pub(crate) const S_SEND: i64 = 10;
pub(crate) const S_RECV: i64 = 11;
pub(crate) const S_DROP: i64 = 12;
pub(crate) const S_NEW: i64 = 13;
pub(crate) const S_TERM: i64 = 20;

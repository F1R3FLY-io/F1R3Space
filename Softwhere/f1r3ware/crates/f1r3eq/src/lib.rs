//! `f1r3eq` — the equational engine port.
//!
//! Principle P2 of the development plan, following the house pattern from
//! f1r3node's `feature/cost-accounting-transpiler`: one trait, one
//! construction site, adapters behind it, and the conformance laws written
//! as free functions over the trait so they run against **every** adapter —
//! exactly what `cost_accounting/oslf.rs` does with `law_sound` and
//! `law_reject_underfunded`.
//!
//! Q3 settled the default: **egglog**. Q10 settled the location: this is a
//! standalone crate, because F1R3Ware's `≡` and a MeTTaIL `Theory`'s
//! `equations` block are the same object compiled twice.
//!
//! Two adapters ship here:
//!
//! * [`Canon`] — the canonicalising engine, std-only, the differential
//!   oracle. It compiles everywhere and is what the checker runs on today.
//! * [`egglog_theory`] — the rho theory *as an egglog program*. The engine
//!   itself needs a newer toolchain than the `Canon` baseline, so this
//!   crate emits the theory as data rather than linking the engine. The
//!   encoding is therefore reviewable now and the adapter is a link step
//!   later. "A theory is data" is the property that made egglog the choice.

use fw_arena::{Arena, Budget, Comp, Name, TermId, Verdict};

// ─────────────────────────────── the port ──────────────────────────────────

/// An equivalence class. For a canonicalising engine this is the canonical
/// representative; for an e-graph it is the e-class id.
pub type Class = u32;

/// Why two terms are equal. `Canon` cannot produce a derivation, which is
/// the concrete form of the argument for moving to an e-graph: with proof
/// reconstruction, Obligation `ob:sound` stops being a property test that
/// can pass by luck and becomes a checked artefact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Proof {
    /// The two terms interned to the same canonical form. Sound, but it
    /// exhibits no sequence of congruence-axiom instances.
    SameCanonicalForm,
    /// A derivation: the axioms applied, in order.
    Derivation(Vec<&'static str>),
}

pub trait EquationalEngine {
    fn name(&self) -> &'static str;

    /// Place a term in the engine and return its class.
    fn intern(&mut self, a: &mut Arena, t: TermId) -> Class;

    /// Decide `P ≡ Q` at a budget.
    ///
    /// The return type is an **interval**, not a Boolean, and that is not
    /// defensive: a canonicalising engine whose N6 permutation search was
    /// cut short cannot distinguish "not congruent" from "not congruent as
    /// far as I looked", and an e-graph run to a bounded schedule is in the
    /// same position. Neither may quietly return "not equal" for "not
    /// yet".
    fn equal(&mut self, a: &mut Arena, x: TermId, y: TermId, b: Budget) -> Verdict;

    fn representative(&mut self, a: &mut Arena, c: Class) -> TermId;

    fn certificate(&mut self, a: &mut Arena, x: TermId, y: TermId) -> Option<Proof>;
}

/// The single construction site — Protected Variations. Swapping the engine
/// touches only here.
pub fn engine() -> Canon {
    Canon::default()
}

// ────────────────────────────── the Canon adapter ──────────────────────────

/// The canonicalising engine: terms are hash-consed in canonical form, so
/// `P ≡ Q` is `TermId` equality.
#[derive(Default)]
pub struct Canon;

impl EquationalEngine for Canon {
    fn name(&self) -> &'static str {
        "canon"
    }

    fn intern(&mut self, a: &mut Arena, t: TermId) -> Class {
        // Already interned in canonical form by construction; re-running
        // `mk` is idempotent and is what `law_idempotent` checks.
        let comps = a.comps(t).to_vec();
        a.mk(comps)
    }

    fn equal(&mut self, a: &mut Arena, x: TermId, y: TermId, b: Budget) -> Verdict {
        a.perms = b.perms;
        if x == y {
            // Identical canonical forms are congruent whether or not the
            // permutation search was complete: sameness is not an artefact
            // of a cut-short search.
            return Verdict::TRUE;
        }
        if a.is_exact(x) && a.is_exact(y) {
            Verdict::FALSE
        } else {
            // Pseudo-canonical on at least one side: N6's permutation
            // search was bounded, so inequality of representatives is not
            // evidence of non-congruence. Reported, never silent.
            Verdict::UNKNOWN
        }
    }

    fn representative(&mut self, _a: &mut Arena, c: Class) -> TermId {
        c
    }

    fn certificate(&mut self, _a: &mut Arena, x: TermId, y: TermId) -> Option<Proof> {
        if x == y {
            Some(Proof::SameCanonicalForm)
        } else {
            None
        }
    }
}

// ─────────────────────── conformance laws, shared ──────────────────────────
//
// The contract any equational engine must satisfy. Reusable so the same
// laws run against `Canon`, against an egglog adapter, and against a future
// MeTTaIL adapter — the `oslf.rs` pattern.

/// Reflexivity.
pub fn law_refl<E: EquationalEngine>(e: &mut E, a: &mut Arena, t: TermId, b: Budget) -> bool {
    e.equal(a, t, t, b).must
}

/// Symmetry, as intervals: the two directions must agree on *both* bounds,
/// not merely on their definite parts.
pub fn law_sym<E: EquationalEngine>(
    e: &mut E,
    a: &mut Arena,
    x: TermId,
    y: TermId,
    b: Budget,
) -> bool {
    e.equal(a, x, y, b) == e.equal(a, y, x, b)
}

/// Transitivity on the definite part.
pub fn law_trans<E: EquationalEngine>(
    e: &mut E,
    a: &mut Arena,
    x: TermId,
    y: TermId,
    z: TermId,
    b: Budget,
) -> bool {
    if e.equal(a, x, y, b).must && e.equal(a, y, z, b).must {
        e.equal(a, x, z, b).must
    } else {
        true
    }
}

/// Interning is idempotent: `Nf(Nf(P)) = Nf(P)`.
///
/// N1 must be applied inside guards or `Nf` is not idempotent — a guard is
/// a formula, a formula contains names, a name contains a process (§4).
/// This law is what would catch a normaliser that stops at the term
/// boundary.
pub fn law_idempotent<E: EquationalEngine>(e: &mut E, a: &mut Arena, t: TermId) -> bool {
    let c1 = e.intern(a, t);
    let c2 = e.intern(a, c1);
    c1 == c2
}

/// Obligation `ob:sound`, in the form an engine can be held to: the
/// canonical form is congruent to the input.
pub fn law_sound<E: EquationalEngine>(e: &mut E, a: &mut Arena, t: TermId, b: Budget) -> bool {
    let c = e.intern(a, t);
    let rep = e.representative(a, c);
    e.equal(a, rep, t, b).must
}

/// Obligation `ob:stable`, metamorphic: a congruence-preserving
/// perturbation must not change the class.
///
/// The perturbations the obligation names are commuting a composition,
/// alpha-renaming a binder **including inside a guard**, inserting `*@Q`,
/// and splitting or merging a restriction.
pub fn law_stable<E: EquationalEngine>(
    e: &mut E,
    a: &mut Arena,
    t: TermId,
    b: Budget,
) -> bool {
    let perturbed = perturb(a, t);
    e.equal(a, t, perturbed, b).must
}

/// `*@Q` inserted and the components reversed: both are congruence
/// -preserving, and N1 plus N5 must absorb them.
pub fn perturb(a: &mut Arena, t: TermId) -> TermId {
    let mut comps = a.comps(t).to_vec();
    comps.reverse();
    // Insert `*@0`, which N1 erases.
    let zero = a.zero();
    let q = Name::Quote(zero);
    comps.push(Comp::Drop(q));
    a.mk(comps)
}

// ───────────────────────── the egglog theory, as data ──────────────────────

/// The rho structural congruence as an egglog program.
///
/// Three things about this encoding are load-bearing, and each answers a
/// requirement the development plan names:
///
/// * **R-b.** Parallel composition is a `MultiSet`, not a binary operator
///   with associativity and commutativity as rewrite rules. Encoding `|`
///   the naive way is a Catalan-times-factorial explosion and is the
///   classic way an e-graph project fails. `runtime/src/hashbag.rs` in
///   MeTTaIL-Rust already fixes the same carrier for `HashBag(Proc)`.
/// * **R-a.** `Proc`, `Name` and `Form` are three mutually recursive
///   datatypes. This is native in egglog and is the requirement that
///   costs a tagging discipline in any single-sort engine.
/// * **R-c.** N1 is stated as two equations, and reflection is what makes
///   the sorts mutually recursive in the first place.
///
/// What this program deliberately does **not** contain is the reflexivity
/// and per-constructor congruence rules that `MeTTaIL-Rust`'s
/// `macros/src/logic/equations.rs` and `congruence.rs` generate. Those are
/// the e-graph's invariant rather than its input, and not writing them is
/// the whole of the Q3 argument.
pub fn egglog_theory() -> String {
    let mut s = String::new();
    s.push_str(";; rho structural congruence, for F1R3Ware's `≡`.\n");
    s.push_str(";; Generated by f1r3eq::egglog_theory. See where-context-labels.tex §4.\n\n");

    s.push_str(";; --- sorts (R-a: three mutually recursive sorts) ---\n");
    s.push_str("(datatype Proc\n");
    s.push_str("  (Par ProcBag)          ; R-b: the AC monoid is a container, not two rules\n");
    s.push_str("  (Send Name Proc)\n");
    s.push_str("  (Recv Arrow NameVec Form Proc)\n");
    s.push_str("  (Drop Name)\n");
    s.push_str("  (New i64 Proc))\n\n");
    s.push_str("(datatype Name\n");
    s.push_str("  (Quote Proc)\n");
    s.push_str("  (Atom i64)\n");
    s.push_str("  (Bound i64 i64)\n");
    s.push_str("  (Var i64))\n\n");
    s.push_str("(datatype Arrow (Linear) (Persistent))\n\n");
    s.push_str(";; Guards are formulae, and formulae are interned in the same\n");
    s.push_str(";; e-graph as terms -- P1, and the §4 N5 delta.\n");
    s.push_str("(datatype Form\n");
    s.push_str("  (FTrue) (FFalse)\n");
    s.push_str("  (FNot Form) (FAnd Form Form) (FOr Form Form) (FImp Form Form)\n");
    s.push_str("  (FZero) (FPar Form Form) (FCount i64 i64)\n");
    s.push_str("  (FNameAt Name Ns) (FStarNs Ns) (FNominal Proc)\n");
    s.push_str("  (FMayTau Form) (FEv Form) (FFreeAtom Name))\n\n");
    s.push_str("(datatype Ns\n");
    s.push_str("  (TopN) (BotN) (NotN Ns) (AndN Ns Ns) (OrN Ns Ns)\n");
    s.push_str("  (QuoteNs Form) (NameNom Name))\n\n");
    s.push_str("(sort ProcBag (MultiSet Proc))\n");
    s.push_str("(sort NameVec (Vec Name))\n\n");

    s.push_str(";; --- N1, reflection (R-c) ---\n");
    s.push_str(";; *@P = P\n");
    s.push_str("(rewrite (Drop (Quote p)) p)\n");
    s.push_str(";; @*x = x\n");
    s.push_str("(rewrite (Quote (Drop x)) x)\n\n");

    s.push_str(";; --- N2, the unit of the monoid ---\n");
    s.push_str(";; The multiset carrier supplies associativity and commutativity;\n");
    s.push_str(";; only the unit law needs stating.\n");
    s.push_str("(rewrite (Par (multiset-insert bag (Par (multiset-empty))))\n");
    s.push_str("         (Par bag))\n\n");

    s.push_str(";; --- degenerate binder blocks ---\n");
    s.push_str("(rewrite (New 0 p) p)\n\n");

    s.push_str(";; --- what is NOT here, and why ---\n");
    s.push_str(";; No reflexivity rules and no per-constructor congruence rules.\n");
    s.push_str(";; In a Datalog encoding those must be generated for every\n");
    s.push_str(";; category and every argument position; in an e-graph they are\n");
    s.push_str(";; the union-find plus the hashcons, restored by rebuilding.\n");
    s.push_str(";;\n");
    s.push_str(";; N3 (scope minimisation and splitting) and N6 (binder\n");
    s.push_str(";; permutation) are NOT expressible here as rewrites. They are\n");
    s.push_str(";; the binder requirements the plan calls R-d and R-e, and they\n");
    s.push_str(";; are what Phase 1's encoding spike settles: nominal via the\n");
    s.push_str(";; `moniker` discipline MeTTaIL-Rust already uses, or slots as\n");
    s.push_str(";; an egglog container plus an e-class analysis carrying the\n");
    s.push_str(";; slot set. Emitting the theory without them is the honest\n");
    s.push_str(";; statement of where the spike starts.\n");
    s
}

//! `fw-logic` — guard fragments, stratification, and the derived boxes.
//!
//! Realises `where-context-labels.tex` §10 (guard fragments, and when
//! satisfaction is well defined).

use fw_arena::{Arena, Comp, Form, FormId, Name, Ns, NsId, TermId, Verdict};

// ─────────────────────────── the two fragments ─────────────────────────────

/// N-guards, Definition 10.1: a Boolean combination of name assertions.
///
/// `P ⊨ y : η` iff `y ⊨ η`, so an N-guard consults no transition and its
/// value at `σ` does not depend on the term it is evaluated in. This is the
/// *frame-independent* fragment, and Definition 6.4 requires it in labels —
/// a label whose guard could read the ambient term would not be a label.
///
/// It is not weak: `y : @φ` says the received payload satisfies `φ`, for
/// arbitrary `φ`, which is everything a payload specification needs.
pub fn is_nguard(a: &Arena, f: FormId) -> bool {
    match a.form_of(f).clone() {
        Form::True | Form::False => true,
        Form::Not(x) => is_nguard(a, x),
        Form::And(x, y) | Form::Or(x, y) => is_nguard(a, x) && is_nguard(a, y),
        Form::NameAt(_, _) => true,
        _ => false,
    }
}

/// Whether a formula consults the transition relation **of the frame it is
/// evaluated in**.
///
/// The descent stops at two places, and both stops are principled:
///
/// * `Nominal(Q)` is decided by `Nf(P) = Nf(Q)` — normal forms, no
///   transitions.
/// * `@φ` under a namespace is evaluated at the *quoted process*, which is
///   a different frame; whatever transitions it consults are not the ones
///   this guard gates.
///
/// So this predicate is exactly "would evaluating this guard require a step
/// of the redex it sits in".
pub fn consults_frame_transition(a: &Arena, f: FormId) -> bool {
    match a.form_of(f).clone() {
        Form::MayTau(_) | Form::Ev(_) => true,
        Form::True | Form::False | Form::Zero | Form::Count(_, _) => false,
        Form::Not(x) => consults_frame_transition(a, x),
        Form::And(x, y) | Form::Or(x, y) | Form::Imp(x, y) | Form::Par(x, y) => {
            consults_frame_transition(a, x) || consults_frame_transition(a, y)
        }
        // The namespace side reaches names, never the frame's steps.
        Form::NameAt(_, _) | Form::StarNs(_) | Form::FreeAtom(_) => false,
        Form::Nominal(_) => false,
    }
}

// ─────────────────────────────── strata ────────────────────────────────────

/// Definition 10.5 assigns a guard stratum `k+1` when its modalities are
/// interpreted over the transition relation in which receipts of stratum
/// `≥ k+1` are inert.
///
/// **Finding from the implementation.** Under Decision 5.5 the frame is the
/// redex, and a redex — Definition 5.2 — is `x1!(S1) | … | xm!(Sm) |
/// for(ȳ α x̄ where c)P'`. It contains *exactly one* receipt, whatever the
/// arity of the join. So there is never a receipt of lower stratum in the
/// frame for a stratum-`k+1` guard to be interpreted over, and Definition
/// 10.5's ladder collapses to two rungs:
///
/// * stratum `0` — the guard consults no transition of the frame;
/// * no stratum — the guard's modalities would consult the very transition
///   they gate, which is Proposition 10.3's self-reference.
///
/// This is not a limitation of the implementation; it is a consequence of
/// `dec:frame`. An ambient frame would populate the intermediate strata,
/// and would also cost Proposition 5.7. Recorded against Open item
/// `op:plasticity`, which is the other thing `dec:frame` buys and costs.
pub fn stratum(a: &Arena, guard: FormId) -> Option<u32> {
    if consults_frame_transition(a, guard) {
        None
    } else {
        Some(0)
    }
}

/// A term is stratified when every guard in it has a stratum. Definition
/// 10.6. This is a checkable sufficient condition, not a restriction on the
/// semantics, and therefore **not** a budget component: an unstratified
/// guard does not exhaust a budget, it converges to unknown.
pub fn is_stratified(a: &Arena, t: TermId) -> bool {
    a.comps(t).iter().all(|c| comp_stratified(a, c))
}

fn comp_stratified(a: &Arena, c: &Comp) -> bool {
    match c {
        Comp::Send { subj, payload } => name_stratified(a, subj) && is_stratified(a, *payload),
        Comp::Recv { binds, guard, body, .. } => {
            binds.iter().all(|b| name_stratified(a, &b.subj))
                && stratum(a, *guard).is_some()
                && is_stratified(a, *body)
        }
        Comp::Drop(n) => name_stratified(a, n),
        Comp::New { body, .. } => is_stratified(a, *body),
    }
}

fn name_stratified(a: &Arena, n: &Name) -> bool {
    match n {
        Name::Quote(t) => is_stratified(a, *t),
        _ => true,
    }
}

// ───────────────────────── derived forms (E13, E14) ────────────────────────

/// `[0]φ ≡ ¬⟨0⟩¬φ`. Decision 8.5 takes the diamonds primitive, so the box
/// is built here and Obligation `ob:dual` tests the implementation rather
/// than a definition.
pub fn must_tau(a: &mut Arena, f: FormId) -> FormId {
    let nf = a.form(Form::Not(f));
    let m = a.form(Form::MayTau(nf));
    a.form(Form::Not(m))
}

/// `□φ ≡ ¬◇¬φ`.
pub fn always(a: &mut Arena, f: FormId) -> FormId {
    let nf = a.form(Form::Not(f));
    let e = a.form(Form::Ev(nf));
    a.form(Form::Not(e))
}

/// `@⊤` — the quoted names. One of the two namespaces neither source logic
/// could write (§7.1).
pub fn quoted_names(a: &mut Arena) -> NsId {
    let t = a.form(Form::True);
    a.ns(Ns::QuoteNs(t))
}

/// `topN ∧ ¬@⊤` — the unforgeable names, the capabilities that cannot be
/// manufactured. Remark 2.3 is what makes this expressible.
pub fn unforgeable_names(a: &mut Arena) -> NsId {
    let q = quoted_names(a);
    let nq = a.ns(Ns::NotN(q));
    let top = a.ns(Ns::TopN);
    a.ns(Ns::AndN(top, nq))
}

// ────────────────────── the clause-logic interface (P4) ────────────────────

/// §13's "clause logic interface": satisfaction, normal form, witness
/// extraction, stratum, and cost should be an interface that a clause logic
/// implements, not five functions written against this note's grammar.
///
/// Stage one fixes `Value` to the interval lattice over Bool. That lattice
/// is already a bounded distributive lattice, so the semiring interface is
/// honest from the start rather than retrofitted, and Decision 5.6's "fires
/// when definitely true" becomes "fires when the value is not 0" — the
/// graded papers' condition. Stage two replaces `Verdict` with a
/// commutative semiring and nothing above this line moves.
pub trait ClauseLogic {
    /// §13's warning, made a declaration rather than an assumption: a
    /// linear clause wants evaluation to *consume* what it inspects, which
    /// breaks the purity invariant the graded papers rely on. Purity is
    /// therefore a property an instance declares.
    fn is_pure(&self) -> bool;

    /// Evaluate the clause at a frame, under the candidate's substitution.
    fn satisfy(
        &mut self,
        a: &mut Arena,
        frame: TermId,
        clause: FormId,
        args: &[Name],
    ) -> Verdict;

    fn normal_form(&mut self, _a: &mut Arena, clause: FormId) -> FormId {
        // Decision 4.4, ratified by Q4: guards compare syntactically, and
        // the arena has already normalised them at intern time. So the
        // normal form of an interned clause is itself.
        clause
    }

    /// Phase 5 — the constraint store and `wit(@ψ, β)`. Stage one has no
    /// output labels, so nothing calls this yet; the slot exists so that
    /// Phase 5 is an implementation rather than an interface change.
    fn witnesses(&mut self, _a: &mut Arena, _clause: FormId) -> Vec<Name> {
        Vec::new()
    }

    fn stratum(&self, a: &Arena, clause: FormId) -> Option<u32> {
        stratum(a, clause)
    }

    /// Decision 5.6: evaluating a clause at a candidate that does not go on
    /// to fire consumes budget and changes nothing else.
    fn cost(&self, a: &Arena, clause: FormId) -> u64 {
        form_size(a, clause)
    }
}

/// Syntactic size, used as the default clause cost.
pub fn form_size(a: &Arena, f: FormId) -> u64 {
    1 + match a.form_of(f).clone() {
        Form::True | Form::False | Form::Zero | Form::Count(_, _) => 0,
        Form::Not(x) | Form::MayTau(x) | Form::Ev(x) => form_size(a, x),
        Form::And(x, y) | Form::Or(x, y) | Form::Imp(x, y) | Form::Par(x, y) => {
            form_size(a, x) + form_size(a, y)
        }
        Form::NameAt(_, _) | Form::StarNs(_) | Form::FreeAtom(_) | Form::Nominal(_) => 1,
    }
}

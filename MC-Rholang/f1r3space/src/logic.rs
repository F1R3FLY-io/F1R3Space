//! The hybrid logic of Section 8 of the semantics note.
//!
//! Two sorts. [`Form`] is the process sort — Caires' spatial-behavioural
//! connectives; [`NForm`] is the name sort — namespace logic's contribution.
//!
//! Only three modality families are primitive, `MayOut`/`MayIn`/`MayTau` and
//! their duals, because transition labels are typed by name formulae. The
//! sixteen SLMC modality constructors and namespace logic's `Elevation` and
//! `Activity` are the derived forms D1-D9 built by the constructors at the
//! bottom of this file. The `Direct*` variants exist only so that conformance
//! obligation C6 can compare a derived form against a primitive one.

use crate::term::Name;

/// A name occurring in a formula: either a concrete name or a bound variable
/// introduced by an input modality, a quantifier, or the freshness quantifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NameExpr {
    Var(String),
    Lit(Name),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CountOp {
    Eq,
    Lt,
    Gt,
}

/// Name formulae: namespaces.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NForm {
    /// Every name, unforgeable ones included. Primitive, not `@true` — see
    /// Convention 8.2 of the note; D3 depends on it.
    Top,
    Bot,
    Not(Box<NForm>),
    And(Box<NForm>, Box<NForm>),
    Or(Box<NForm>, Box<NForm>),
    /// `@phi`: the namespace of names quoting processes satisfying `phi`.
    Quotation(Box<Form>),
    /// `{x}`: the singleton namespace.
    Sing(NameExpr),
}

impl NForm {
    /// The namespace of quoted names.
    pub fn quoted() -> NForm {
        NForm::Quotation(Box::new(Form::True))
    }
    /// The namespace of unforgeable names: `topN /\ ~@true`. Neither source
    /// logic could write this.
    pub fn unforgeable() -> NForm {
        NForm::And(
            Box::new(NForm::Top),
            Box::new(NForm::Not(Box::new(NForm::quoted()))),
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Form {
    True,
    False,
    Not(Box<Form>),
    And(Box<Form>, Box<Form>),
    Or(Box<Form>, Box<Form>),
    Implies(Box<Form>, Box<Form>),
    Iff(Box<Form>, Box<Form>),

    // spatial
    Zero,
    Comp(Box<Form>, Box<Form>),
    Guarantee { ns: NForm, lhs: Box<Form>, rhs: Box<Form> },
    NumComps(CountOp, u32),

    // reflective
    NameSat(NameExpr, NForm),
    Descent(NForm),

    // restriction
    Reveal { name: NameExpr, body: Box<Form> },
    Hide { name: NameExpr, body: Box<Form> },
    FreeName(NameExpr),
    Fresh { var: String, ns: NForm, body: Box<Form> },

    // modalities (primitive)
    MayOut(NForm, NForm, Box<Form>),
    AllOut(NForm, NForm, Box<Form>),
    MayIn(NForm, String, Box<Form>),
    AllIn(NForm, String, Box<Form>),
    MayTau(Box<Form>),
    AllTau(Box<Form>),

    // quantifiers and temporal
    Exists { var: String, ns: NForm, body: Box<Form> },
    Forall { var: String, ns: NForm, body: Box<Form> },
    Eventually(Box<Form>),
    Always(Box<Form>),

    // fixpoints
    MaxFix { var: String, params: Vec<String>, body: Box<Form> },
    MinFix { var: String, params: Vec<String>, body: Box<Form> },
    PropVar(String, Vec<NameExpr>),

    // ---- direct implementations, for obligation C6 only ----
    DirectMayOutN(NameExpr, Box<Form>),
    DirectMayOut(Box<Form>),
    DirectElevation(NForm, Box<Form>),
    DirectActivity(NForm, NameExpr, Box<Form>),
}

/// A variable name the parser cannot produce, so the derived forms below never
/// capture a user variable.
pub const HYGIENIC: &str = "%u";

// ---------------------------------------------------------------- derived forms

/// D1. `MayOutN(a, phi)` = `<{a} ! topN> phi`.
pub fn may_out_n(a: NameExpr, phi: Form) -> Form {
    Form::MayOut(NForm::Sing(a), NForm::Top, Box::new(phi))
}

/// D2. `MayInpN(a, phi)` = `<{a} ? u> phi`, `u` not free in `phi`.
pub fn may_inp_n(a: NameExpr, phi: Form) -> Form {
    Form::MayIn(NForm::Sing(a), HYGIENIC.to_string(), Box::new(phi))
}

/// D3. `MayOut(phi)` = `<topN ! topN> phi`.
pub fn may_out(phi: Form) -> Form {
    Form::MayOut(NForm::Top, NForm::Top, Box::new(phi))
}

/// D3'. `MayInp(phi)` = `<topN ? u> phi`.
pub fn may_inp(phi: Form) -> Form {
    Form::MayIn(NForm::Top, HYGIENIC.to_string(), Box::new(phi))
}

/// D4. `MayLab(a!<b>, phi)` = `<{a} ! {b}> phi`.
pub fn may_lab_out(a: NameExpr, b: NameExpr, phi: Form) -> Form {
    Form::MayOut(NForm::Sing(a), NForm::Sing(b), Box::new(phi))
}

/// D5. `MayLab(a?<b>, phi)` = `<{a} ? u>(u : {b} /\ phi)`.
pub fn may_lab_in(a: NameExpr, b: NameExpr, phi: Form) -> Form {
    Form::MayIn(
        NForm::Sing(a),
        HYGIENIC.to_string(),
        Box::new(Form::And(
            Box::new(Form::NameSat(
                NameExpr::Var(HYGIENIC.to_string()),
                NForm::Sing(b),
            )),
            Box::new(phi),
        )),
    )
}

/// D6. `MayN(a, phi)` = `<{a}!topN> phi \/ <{a}?u> phi`.
pub fn may_n(a: NameExpr, phi: Form) -> Form {
    Form::Or(
        Box::new(may_out_n(a.clone(), phi.clone())),
        Box::new(may_inp_n(a, phi)),
    )
}

/// D7. `May(phi)` = `<topN!topN> phi \/ <topN?u> phi \/ <tau> phi`.
pub fn may(phi: Form) -> Form {
    Form::Or(
        Box::new(may_out(phi.clone())),
        Box::new(Form::Or(
            Box::new(may_inp(phi.clone())),
            Box::new(Form::MayTau(Box::new(phi))),
        )),
    )
}

/// D8. `Elevation(eta, phi)` = `<eta ! @phi> 0`.
///
/// "P is exactly one message on a subject in `eta` carrying a `phi`-process."
pub fn elevation(ns: NForm, phi: Form) -> Form {
    Form::MayOut(
        ns,
        NForm::Quotation(Box::new(phi)),
        Box::new(Form::Zero),
    )
}

/// D9. `Activity(eta ? a, phi)` = `<eta ? u>(u : {a} /\ phi)`.
pub fn activity(ns: NForm, a: NameExpr, phi: Form) -> Form {
    Form::MayIn(
        ns,
        HYGIENIC.to_string(),
        Box::new(Form::And(
            Box::new(Form::NameSat(
                NameExpr::Var(HYGIENIC.to_string()),
                NForm::Sing(a),
            )),
            Box::new(phi),
        )),
    )
}

// duals

pub fn all_out_n(a: NameExpr, phi: Form) -> Form {
    Form::AllOut(NForm::Sing(a), NForm::Top, Box::new(phi))
}
pub fn all_out(phi: Form) -> Form {
    Form::AllOut(NForm::Top, NForm::Top, Box::new(phi))
}
pub fn all_inp_n(a: NameExpr, phi: Form) -> Form {
    Form::AllIn(NForm::Sing(a), HYGIENIC.to_string(), Box::new(phi))
}

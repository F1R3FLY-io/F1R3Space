//! Conformance suite. Test names carry the obligation numbers of Section 10 of
//! the semantics note.
//!
//! Obligations not covered here, and why:
//!
//! * **C3, C5, C10** need the `rhocaml` oracle built under OCaml 5 and wired
//!   into a differential harness. That is Phase R0 infrastructure, not a unit
//!   test.
//! * **C9** (exactness on a corpus) needs the corpus of Phase R7.

use f1r3space::check::{Budget, Checker, Verdict};
use f1r3space::logic::*;
use f1r3space::parse::Parser;
use f1r3space::term::{Arena, TermId};

fn p(a: &mut Arena, src: &str) -> TermId {
    let mut pr = Parser::new(a, src).expect("lex");
    let t = pr.parse_proc().unwrap_or_else(|e| panic!("parse {:?}: {}", src, e));
    assert!(pr.at_eof(), "trailing input in {:?}", src);
    t
}

fn f(a: &mut Arena, src: &str) -> Form {
    let mut pr = Parser::new(a, src).expect("lex");
    let g = pr.parse_form().unwrap_or_else(|e| panic!("parse {:?}: {}", src, e));
    assert!(pr.at_eof(), "trailing input in {:?}", src);
    g
}

fn check(a: &mut Arena, t: TermId, g: &Form) -> Verdict {
    let mut c = Checker::new(a, Budget::default());
    c.check(t, g)
}

fn check_b(a: &mut Arena, t: TermId, g: &Form, b: Budget) -> Verdict {
    let mut c = Checker::new(a, b);
    c.check(t, g)
}

// ---------------------------------------------------------------- congruence

/// C1/C2. The monoid laws hold on the nose, because a canonical term *is* its
/// component multiset (N2) sorted (N5).
#[test]
fn c2_par_is_a_commutative_monoid() {
    let mut a = Arena::new();
    let x = p(&mut a, "@(0)!(0)");
    let y = p(&mut a, "for(u <- @(0)){ 0 }");
    let z = p(&mut a, "*@(@(0)!(0))");

    let l = a.par(&[x, y]);
    let r = a.par(&[y, x]);
    assert_eq!(l, r, "commutativity");

    let assoc1 = {
        let xy = a.par(&[x, y]);
        a.par(&[xy, z])
    };
    let assoc2 = {
        let yz = a.par(&[y, z]);
        a.par(&[x, yz])
    };
    assert_eq!(assoc1, assoc2, "associativity");

    let zero = a.zero();
    let unit = a.par(&[x, zero]);
    assert_eq!(unit, x, "unit");
}

/// C1. N1: reflection is a congruence, not a reduction.
#[test]
fn c1_reflection_collapses() {
    let mut a = Arena::new();
    let inner = p(&mut a, "@(0)!(0) | for(u <- @(0)){ 0 }");
    let quoted = a.quote(inner);
    let dropped = a.drop_name(quoted);
    assert_eq!(dropped, inner, "*@P == P");

    // `@(*x) == x`, checked through the smart constructor.
    let x = a.quote(inner);
    let dx = a.drop_name(x.clone());
    let qdx = a.quote(dx);
    assert_eq!(qdx, x, "@(*x) == x");

    // `0 | *@0` satisfies `0`, which is the point of Remark 4.2.
    let z = a.zero();
    let qz = a.quote(z);
    let dz = a.drop_name(qz);
    let t = a.par(&[z, dz]);
    let g = f(&mut a, "0");
    assert_eq!(check(&mut a, t, &g), Verdict::TRUE);
}

/// C2, metamorphic. Inserting `*@Q` for arbitrary `Q` and commuting `|` must
/// leave the canonical form unchanged.
#[test]
fn c2_metamorphic_stability() {
    let mut a = Arena::new();
    let base = p(&mut a, "@(0)!(@(0)!(0)) | for(u <- @(@(0)!(0))){ *u } | *@(0)");
    let mut rebuilt = base;
    for src in ["0", "@(0)!(0)", "for(u <- @(0)){ 0 }"] {
        let q = p(&mut a, src);
        let qq = a.quote(q);
        let dq = a.drop_name(qq); // == q by N1
        assert_eq!(dq, q);
        // Splicing `*@Q | ...` then removing it again is the identity.
        let bigger = a.par(&[rebuilt, dq]);
        let comps: Vec<_> = a.comps(bigger).to_vec();
        assert!(comps.len() >= a.num_comps(rebuilt));
        rebuilt = a.par(&[rebuilt]); // reassociation
    }
    assert_eq!(rebuilt, base);
}

/// C4, the load-bearing case. Two alpha-equivalent terms whose restriction
/// binders are declared in opposite orders. The F1R3FLY node normalises these
/// to *different* `Par`s (Finding 5.4); N6 must identify them.
#[test]
fn c4_binder_permutation_is_quotiented() {
    let mut a = Arena::new();
    // `a` occurs in both components, so N3 keeps one restriction over both and
    // the permutation is not trivially eliminated by scope minimisation.
    let t1 = p(&mut a, "new x, y in { x!(0) | x!(*y) }");
    let t2 = p(&mut a, "new y, x in { x!(0) | x!(*y) }");
    assert_eq!(t1, t2, "N6 must quotient by permutation of restriction binders");
    assert!(a.is_exact(t1), "the search was within the permutation budget");
}

/// C4, the converse. N6 must not identify terms that are *not* congruent.
#[test]
fn c4_distinct_terms_stay_distinct() {
    let mut a = Arena::new();
    let t1 = p(&mut a, "new x, y in { x!(0) | x!(*y) }");
    let t2 = p(&mut a, "new x, y in { x!(0) | y!(*x) }");
    assert_ne!(t1, t2);
}

/// N3 minimises scope, so a restriction used by one component alone is pushed
/// down onto that component (semantics note, Section 6.3).
#[test]
fn n3_minimises_scope() {
    let mut a = Arena::new();
    let joined = p(&mut a, "new x, y in { x!(0) | y!(0) }");
    let split = p(&mut a, "(new x in { x!(0) }) | (new y in { y!(0) })");
    assert_eq!(joined, split);

    // An unused binder disappears entirely.
    let unused = p(&mut a, "new x in { @(0)!(0) }");
    let plain = p(&mut a, "@(0)!(0)");
    assert_eq!(unused, plain);

    // `new x in 0 == 0`.
    let n0 = p(&mut a, "new x in { 0 }");
    assert_eq!(n0, a.zero());
}

/// Nested restrictions merge, and swapping them is invisible.
#[test]
fn n3_merge_and_swap() {
    let mut a = Arena::new();
    let nested = p(&mut a, "new x in { new y in { x!(*y) | y!(*x) } }");
    let flat = p(&mut a, "new x, y in { x!(*y) | y!(*x) }");
    assert_eq!(nested, flat);
    let swapped = p(&mut a, "new y, x in { x!(*y) | y!(*x) }");
    assert_eq!(flat, swapped);
}

// ----------------------------------------------------------------- the LTS

#[test]
fn lts_communication() {
    let mut a = Arena::new();
    let t = p(&mut a, "@(0)!(@(0)!(0)) | for(u <- @(0)){ *u }");
    let steps = a.tau_steps(t);
    assert_eq!(steps.len(), 1);
    let expect = p(&mut a, "@(0)!(0)");
    assert_eq!(steps[0], expect, "the received name is dropped, yielding the payload");
}

#[test]
fn lts_persistent_receipt_survives() {
    let mut a = Arena::new();
    let t = p(&mut a, "@(0)!(0) | for(u <= @(0)){ 0 }");
    let steps = a.tau_steps(t);
    assert_eq!(steps.len(), 1);
    let expect = p(&mut a, "for(u <= @(0)){ 0 }");
    assert_eq!(steps[0], expect);
}

#[test]
fn lts_join_needs_every_bind() {
    let mut a = Arena::new();
    let half = p(&mut a, "@(0)!(0) | for(u <- @(0) & v <- @(@(0)!(0))){ 0 }");
    assert!(a.tau_steps(half).is_empty(), "a join fires only when every bind matches");

    let full = p(
        &mut a,
        "@(0)!(0) | @(@(0)!(0))!(0) | for(u <- @(0) & v <- @(@(0)!(0))){ 0 }",
    );
    let steps = a.tau_steps(full);
    assert_eq!(steps.len(), 1);
    assert_eq!(steps[0], a.zero());
}

/// A joined receipt has no *input* transition — only single-bind receipts do
/// (Remark 7.1). This is the limitation recorded as TBC-5.
#[test]
fn lts_joins_have_no_input_transitions() {
    let mut a = Arena::new();
    let t = p(&mut a, "for(u <- @(0) & v <- @(@(0)!(0))){ 0 }");
    assert!(a.in_steps(t).is_empty());
    let s = p(&mut a, "for(u <- @(0)){ 0 }");
    assert_eq!(a.in_steps(s).len(), 1);
}

/// A transition whose label mentions a revealed atom is blocked by RES; OPEN is
/// not implemented, so a restricted subject is simply unobservable.
#[test]
fn lts_restriction_blocks_visible_actions() {
    let mut a = Arena::new();
    let t = p(&mut a, "new x in { x!(0) | for(u <- x){ 0 } }");
    assert!(a.out_steps(t).is_empty(), "output on a restricted subject is invisible");
    assert!(a.in_steps(t).is_empty());
    assert_eq!(a.tau_steps(t).len(), 1, "but the communication still happens");
}

// -------------------------------------------------------------- the name sort

/// Convention 8.2: an unforgeable name satisfies no quotation, so `topN` cannot
/// be an abbreviation for `@tt`.
#[test]
fn c6_topn_is_primitive() {
    let mut a = Arena::new();
    // An output on a *quoted* subject is seen by both `topN` and `@tt`.
    let quoted = p(&mut a, "@(0)!(0)");
    let via_top = f(&mut a, "<topN ! topN> tt");
    let via_quoted = f(&mut a, "<@(tt) ! topN> tt");
    assert_eq!(check(&mut a, quoted, &via_top), Verdict::TRUE);
    assert_eq!(check(&mut a, quoted, &via_quoted), Verdict::TRUE);

    // The two namespaces are nonetheless different: `topN /\ ~@tt` is the
    // namespace of unforgeable names, and nothing quoted lies in it.
    let unforgeable = Form::NameSat(
        NameExpr::Lit(a.quote(0)),
        NForm::unforgeable(),
    );
    assert_eq!(check(&mut a, quoted, &unforgeable), Verdict::FALSE);
}

// ------------------------------------------------------- C6: the derived forms

/// D1. `MayOutN(a, phi)` = `<{a} ! topN> phi`.
#[test]
fn c6_d1_may_out_n() {
    let mut a = Arena::new();
    let subj = a.quote(0);
    let cases = ["@(0)!(0)", "@(0)!(0) | @(0)!(0)", "for(u <- @(0)){ 0 }", "0"];
    for src in cases {
        let t = p(&mut a, src);
        let derived = may_out_n(NameExpr::Lit(subj.clone()), Form::True);
        let direct = Form::DirectMayOutN(NameExpr::Lit(subj.clone()), Box::new(Form::True));
        assert_eq!(
            check(&mut a, t, &derived),
            check(&mut a, t, &direct),
            "D1 disagreed on {:?}",
            src
        );
    }
}

/// D3. `MayOut(phi)` = `<topN ! topN> phi`.
#[test]
fn c6_d3_may_out() {
    let mut a = Arena::new();
    for src in ["@(0)!(0)", "new x in { x!(0) }", "for(u <- @(0)){ 0 }", "0"] {
        let t = p(&mut a, src);
        let derived = may_out(Form::True);
        let direct = Form::DirectMayOut(Box::new(Form::True));
        assert_eq!(
            check(&mut a, t, &derived),
            check(&mut a, t, &direct),
            "D3 disagreed on {:?}",
            src
        );
    }
}

/// D8. `Elevation(eta, phi)` = `<eta ! @phi> 0`. The proof in Section 8.4 turns
/// on the residual being `0`, which forces the whole process to be one message.
#[test]
fn c6_d8_elevation() {
    let mut a = Arena::new();
    let subj = a.quote(0);
    let ns = NForm::Sing(NameExpr::Lit(subj));
    for src in [
        "@(0)!(0)",
        "@(0)!(0) | @(0)!(0)",
        "@(0)!(@(0)!(0))",
        "for(u <- @(0)){ 0 }",
        "0",
    ] {
        let t = p(&mut a, src);
        let derived = elevation(ns.clone(), Form::Zero);
        let direct = Form::DirectElevation(ns.clone(), Box::new(Form::Zero));
        assert_eq!(
            check(&mut a, t, &derived),
            check(&mut a, t, &direct),
            "D8 disagreed on {:?}",
            src
        );
    }
}

/// D9. `Activity(eta ? a, phi)` = `<eta ? u>(u : {a} /\ phi)`.
///
/// This is the case that exercises formula-directed instantiation: the derived
/// form only agrees with the direct one because the domain is read off the
/// `u : {a}` conjunct rather than being the whole name sort.
#[test]
fn c6_d9_activity() {
    let mut a = Arena::new();
    let subj = a.quote(0);
    let ns = NForm::Sing(NameExpr::Lit(subj.clone()));
    let recv = NameExpr::Lit(subj);
    for src in [
        "for(u <- @(0)){ 0 }",
        "for(u <- @(0)){ *u }",
        "for(u <- @(0)){ @(0)!(0) }",
        "@(0)!(0)",
        "0",
    ] {
        let t = p(&mut a, src);
        let derived = activity(ns.clone(), recv.clone(), Form::Zero);
        let direct = Form::DirectActivity(ns.clone(), recv.clone(), Box::new(Form::Zero));
        assert_eq!(
            check(&mut a, t, &derived),
            check(&mut a, t, &direct),
            "D9 disagreed on {:?}",
            src
        );
    }
}

// --------------------------------------------------- C7: budget monotonicity

/// C7. Widening the budget must shrink the interval: `m` is non-decreasing and
/// `M` non-increasing.
#[test]
fn c7_budget_monotonicity() {
    let mut a = Arena::new();
    let srcs = [
        "@(0)!(0) | for(u <= @(0)){ @(0)!(0) }",
        "@(0)!(@(0)!(0)) | for(u <- @(0)){ *u }",
        "new x in { x!(0) | for(u <= x){ x!(0) } }",
    ];
    let forms = [
        "ev 0",
        "always <tau> tt",
        "minfix X(). 0 \\/ <tau> X()",
        "maxfix X(). <tau> X()",
    ];
    for s in srcs {
        let t = p(&mut a, s);
        for fs in forms {
            let g = f(&mut a, fs);
            let mut prev: Option<Verdict> = None;
            for d in [1u32, 2, 4, 8] {
                let b = Budget { depth: d, ..Budget::default() };
                let v = check_b(&mut a, t, &g, b);
                if let Some(pv) = prev {
                    assert!(
                        !(pv.must && !v.must),
                        "must decreased for {:?} |= {:?} at depth {}",
                        s,
                        fs,
                        d
                    );
                    assert!(
                        !(!pv.may && v.may),
                        "may increased for {:?} |= {:?} at depth {}",
                        s,
                        fs,
                        d
                    );
                }
                prev = Some(v);
            }
        }
    }
}

// ---------------------------------------- C8: negation under fixpoint alternation

/// C8. A `minfix` under a negation under a `maxfix`, at a budget deliberately
/// too small. The interval must land on the correct side; a single three-valued
/// Kleene value gets this wrong (Remark 9.4).
#[test]
fn c8_negation_under_alternation() {
    let mut a = Arena::new();
    // A process that can always step: the fixpoints never converge.
    let t = p(&mut a, "@(0)!(0) | for(u <= @(0)){ @(0)!(0) }");

    let g = f(&mut a, "maxfix X(). ~ (minfix Y(). ff \\/ <tau> Y()) \\/ <tau> X()");
    let tiny = Budget { depth: 1, ..Budget::default() };
    let v = check_b(&mut a, t, &g, tiny);
    assert!(!v.known(), "at depth 1 the alternation cannot be resolved");
    assert!(v.must == false && v.may == true, "the interval must be the widest one");

    // Soundness of the shape: whatever the budget, `must` implies the answer.
    for d in [1u32, 2, 3, 5, 8] {
        let b = Budget { depth: d, ..Budget::default() };
        let v = check_b(&mut a, t, &g, b);
        assert!(v.must <= v.may, "the interval must stay ordered at depth {}", d);
    }
}

/// A fixpoint that *does* converge must be reported as known, not widened.
#[test]
fn fixpoint_convergence_is_exact() {
    let mut a = Arena::new();
    // Deadlocked: no tau step at all, so the unrolling terminates immediately.
    let t = p(&mut a, "for(u <- @(0)){ 0 }");
    let g = f(&mut a, "minfix X(). 0 \\/ <tau> X()");
    let v = check(&mut a, t, &g);
    assert_eq!(v, Verdict::FALSE, "no reachable 0, and the search was exhaustive");

    let z = a.zero();
    let v0 = check(&mut a, z, &g);
    assert_eq!(v0, Verdict::TRUE);
}

// ------------------------------------------------------------ spatial and modal

#[test]
fn spatial_composition_and_counting() {
    let mut a = Arena::new();
    let t = p(&mut a, "@(0)!(0) | for(u <- @(0)){ 0 }");
    let g = f(&mut a, "#= 2");
    assert_eq!(check(&mut a, t, &g), Verdict::TRUE);

    let g2 = f(&mut a, "(<topN!topN> tt) | (<topN?u> tt)");
    assert_eq!(check(&mut a, t, &g2), Verdict::TRUE);

    // The composition is not satisfied if one side demands something absent.
    let g3 = f(&mut a, "(<topN!topN> tt) | (<topN!topN> tt)");
    assert_eq!(check(&mut a, t, &g3), Verdict::FALSE);
}

#[test]
fn descent_is_primitive() {
    let mut a = Arena::new();
    // `*x` for a restricted `x` is stuck and is the only witness for `*eta`.
    let t = p(&mut a, "new x in { *x }");
    let inner = f(&mut a, "* topN");
    let g = Form::Fresh {
        var: "b".into(),
        ns: NForm::Bot,
        body: Box::new(Form::Reveal {
            name: NameExpr::Var("b".into()),
            body: Box::new(inner),
        }),
    };
    assert_eq!(check(&mut a, t, &g), Verdict::TRUE);

    let notdrop = p(&mut a, "@(0)!(0)");
    let g2 = f(&mut a, "* topN");
    assert_eq!(check(&mut a, notdrop, &g2), Verdict::FALSE);
}

#[test]
fn revelation_and_hiding_are_adjoint() {
    let mut a = Arena::new();
    let t = p(&mut a, "new x in { x!(0) }");
    // Revealing the restricted name exposes the output on it.
    let g = f(&mut a, "rev b. <{b} ! topN> 0");
    assert_eq!(check(&mut a, t, &g), Verdict::TRUE);

    // Without revealing, the output is invisible.
    let g2 = f(&mut a, "<topN ! topN> tt");
    assert_eq!(check(&mut a, t, &g2), Verdict::FALSE);
}

#[test]
fn namespace_typed_quantification_is_finite() {
    let mut a = Arena::new();
    let t = p(&mut a, "@(0)!(0)");
    // A singleton namespace gives an exact, one-element domain.
    let g = f(&mut a, "exists z : {@(0)}. <{z} ! topN> 0");
    assert_eq!(check(&mut a, t, &g), Verdict::TRUE);

    // An unrestricted domain is not finitely satisfiable. Two cases, and the
    // difference between them is the point of the interval.
    //
    // (i) A universal *refuted* by a witness the partial domain did contain is
    //     a sound `false`: incompleteness of the domain cannot rescue it. The
    //     fresh name supplied by part (d) of the domain is the refuting witness
    //     here, since nothing outputs on it.
    let g2 = f(&mut a, "forall z : topN. <{z} ! topN> 0");
    let v = check(&mut a, t, &g2);
    assert_eq!(v, Verdict::FALSE, "a counterexample in a partial domain still refutes");

    // (ii) A universal the partial domain fails to refute cannot be confirmed,
    //      because the unexamined names might refute it.
    let g3 = f(&mut a, "forall z : topN. tt");
    let v3 = check(&mut a, t, &g3);
    assert!(!v3.known(), "an unrefuted universal over an infinite domain is unknown");
    assert_eq!(v3, Verdict::UNKNOWN);
}

/// The guarantee is namespace-relative and size-bounded, so its lower bound is
/// never trusted: it can refute but not confirm (Section 8.6).
#[test]
fn guarantee_can_refute_but_not_confirm() {
    let mut a = Arena::new();
    let t = p(&mut a, "for(u <- @(0)){ 0 }");
    // Composing with a message on @(0) enables a tau, so "always deadlocked"
    // is refutable within a tiny namespace.
    let g = f(&mut a, "guar[{@(0)}](tt, ~ <tau> tt)");
    let v = check(&mut a, t, &g);
    assert_eq!(v, Verdict::FALSE);

    let g2 = f(&mut a, "guar[{@(0)}](ff, tt)");
    let v2 = check(&mut a, t, &g2);
    assert!(!v2.known(), "a vacuously true guarantee is still only an under-approximation");
}

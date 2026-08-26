//! The layer-two obligations, tracked against the development plan's §7.

use fw_grade::*;

fn c(recv: usize, data: Vec<Datum>, linear: bool, site: u64) -> Cand {
    Cand { recv, data, linear, site: SiteKey(site) }
}

fn r(v: f64) -> Ival<R> {
    Ival::exact(R(v))
}

// ─────────────────────────────── ob:peek ───────────────────────────────────

#[test]
fn ob_peek_two_peeks_of_one_datum_are_compatible() {
    let a = c(0, vec![Datum::peeked(0)], true, 1);
    let b = c(1, vec![Datum::peeked(0)], true, 1);
    // They touch a common datum, so they land in one component...
    assert!(conflicts(&a, &b));
    // ...but nothing stops them firing together.
    assert!(compatible(&a, &b));
}

#[test]
fn ob_peek_a_peek_and_a_consume_are_compatible() {
    let peeker = c(0, vec![Datum::peeked(0)], true, 1);
    let eater = c(1, vec![Datum::consumed(0)], true, 1);
    assert!(compatible(&peeker, &eater));
    assert!(compatible(&eater, &peeker), "compatibility is symmetric as a relation");
}

#[test]
fn ob_peek_two_consumes_of_one_datum_are_not() {
    let x = c(0, vec![Datum::consumed(0)], true, 1);
    let y = c(1, vec![Datum::consumed(0)], true, 1);
    assert!(!compatible(&x, &y));
}

#[test]
fn ob_peek_a_shared_linear_receipt_still_excludes() {
    let x = c(0, vec![Datum::peeked(0)], true, 1);
    let y = c(0, vec![Datum::peeked(1)], true, 1);
    assert!(!compatible(&x, &y), "one linear receipt fires once, peek or not");
    let px = c(0, vec![Datum::peeked(0)], false, 1);
    let py = c(0, vec![Datum::peeked(1)], false, 1);
    assert!(compatible(&px, &py), "a persistent receipt's firings are independent");
}

#[test]
fn ob_peek_the_matching_admits_many_peeks_and_one_consume() {
    // Three receipts on one datum: two peek, one consumes.
    let con = Contention::new(vec![
        c(0, vec![Datum::peeked(0)], true, 1),
        c(1, vec![Datum::peeked(0)], true, 1),
        c(2, vec![Datum::consumed(0)], true, 1),
    ]);
    assert_eq!(con.components.len(), 1, "datum sharing merges them");
    let m = con.maximal_matchings(0);
    assert_eq!(m, vec![vec![0, 1, 2]], "all three fire together");
}

#[test]
fn ob_peek_components_stay_symmetric() {
    // The union-find is unchanged: over-merging on datum sharing is safe
    // because a component is a unit of contention, not a claim of exclusion.
    let con = Contention::new(vec![
        c(0, vec![Datum::peeked(0)], true, 1),
        c(1, vec![Datum::consumed(0)], true, 1),
        c(2, vec![Datum::consumed(1)], true, 1),
    ]);
    assert_eq!(con.components.len(), 2);
}

// ─────────────────────────── the v5 fixtures ───────────────────────────────

#[test]
fn the_four_contention_fixtures() {
    // eq:race — one receipt, two data: two candidates, one component, two
    // maximal matchings (each a singleton, since they share the receipt).
    let race = Contention::new(vec![
        c(0, vec![Datum::consumed(0)], true, 1),
        c(0, vec![Datum::consumed(1)], true, 1),
    ]);
    assert_eq!(race.components.len(), 1);
    assert_eq!(race.maximal_matchings(0).len(), 2);

    // Review Fatal 3 — two receipts, one datum: two candidates, one
    // component, two maximal matchings.
    let fatal3 = Contention::new(vec![
        c(0, vec![Datum::consumed(0)], true, 1),
        c(1, vec![Datum::consumed(0)], true, 1),
    ]);
    assert_eq!(fatal3.components.len(), 1);
    assert_eq!(fatal3.maximal_matchings(0).len(), 2);

    // Two independent races: two components, one matching each. Components
    // tensor; they do not sum.
    let indep = Contention::new(vec![
        c(0, vec![Datum::consumed(0)], true, 1),
        c(1, vec![Datum::consumed(1)], true, 2),
    ]);
    assert_eq!(indep.components.len(), 2);
    assert_eq!(indep.maximal_matchings(0).len(), 1);
    assert_eq!(indep.maximal_matchings(1).len(), 1);
}

// ────────────────────────────── ob:discipline ──────────────────────────────

#[test]
fn ob_discipline_each_consumes_the_level_it_declares() {
    // One receipt, two data, plus a second independent receipt on the same
    // two data: enough that candidates and matchings differ in number.
    let con = Contention::new(vec![
        c(0, vec![Datum::consumed(0)], true, 1),
        c(0, vec![Datum::consumed(1)], true, 1),
        c(1, vec![Datum::consumed(0)], false, 1),
    ]);
    let w = vec![r(1.0), r(1.0), r(1.0)];
    let l = RateEnv::default();

    let cands = resolve(Discipline::Stochastic, &l, &con, &w);
    let n_alts: usize = cands.components.iter().map(|c| c.alts.len()).sum();
    assert_eq!(n_alts, 3, "Candidates: one alternative per candidate");

    let matchings = resolve(Discipline::Born, &l, &con, &w);
    let n_m: usize = matchings.components.iter().map(|c| c.alts.len()).sum();
    assert!(n_m < 3, "MaximalMatchings bundles concurrent firings");
    assert!(matchings.components.iter().all(|c| c.alts.iter().all(|a| !a.members.is_empty())));
}

#[test]
fn ob_discipline_the_table_is_what_the_plan_says() {
    use fw_grade::discipline::{Alternatives, Normalise, Progress};
    assert_eq!(Discipline::Crisp.alternatives(), Alternatives::Candidates);
    assert_eq!(Discipline::Crisp.normalise(), Normalise::Nothing);
    assert_eq!(Discipline::Stochastic.alternatives(), Alternatives::Candidates);
    assert_eq!(Discipline::Stochastic.normalise(), Normalise::Nothing);
    // The correction: the jump chain normalises GLOBALLY.
    assert_eq!(Discipline::JumpChain.normalise(), Normalise::Global);
    assert_eq!(Discipline::Born.alternatives(), Alternatives::MaximalMatchings);
    assert_eq!(Discipline::Born.normalise(), Normalise::PerComponent);
    assert_eq!(Discipline::Born.progress(), Progress::Maximal);

    // Only Stochastic reads Λ.
    assert!(Discipline::Stochastic.consumes_rates());
    for d in [Discipline::Crisp, Discipline::JumpChain, Discipline::Born] {
        assert!(!d.consumes_rates());
    }
    // Born has no proceed branch, because C has no order.
    assert!(!Discipline::Born.has_proceed_branch());
}

// ───────────────────────────── ob:unit, ob:support ─────────────────────────

#[test]
fn ob_unit_a_boolean_clause_reproduces_stage_one() {
    let con = Contention::new(vec![
        c(0, vec![Datum::consumed(0)], true, 1),
        c(1, vec![Datum::consumed(1)], true, 2),
    ]);
    // Verdict semantics: lo = must, hi = may.
    let w = vec![Ival::exact(B(true)), Ival::exact(B(false))];
    let res = resolve(Discipline::Crisp, &RateEnv::default(), &con, &w);
    let enabled: Vec<usize> = res
        .components
        .iter()
        .flat_map(|c| c.alts.iter())
        .flat_map(|a| a.members.clone())
        .collect();
    assert_eq!(enabled, vec![0], "a false guard is present and cannot move");

    // Unknown may fire but must not.
    let u = Ival::<B>::unknown();
    assert!(u.may_fire());
    assert!(!u.must_fire());
    assert!(!u.is_definite());
}

#[test]
fn ob_support_graded_support_is_the_crisp_enabled_set() {
    // The conservativity statement: a clause is enabled exactly when its
    // value is non-zero, so the classical interpreter sees nothing of the
    // value except whether it vanishes.
    let con = Contention::new(vec![
        c(0, vec![Datum::consumed(0)], true, 1),
        c(1, vec![Datum::consumed(1)], true, 2),
        c(2, vec![Datum::consumed(2)], true, 3),
    ]);
    let graded = vec![r(0.25), r(0.0), r(7.5)];
    let crisp: Vec<Ival<B>> = graded
        .iter()
        .map(|v| Ival::exact(B(!v.is_zero())))
        .collect();

    let g = resolve(Discipline::Stochastic, &RateEnv::default(), &con, &graded);
    let b = resolve(Discipline::Crisp, &RateEnv::default(), &con, &crisp);

    fn members<V: Scale>(res: &Resolution<V>) -> Vec<usize> {
        let mut v: Vec<usize> = res
            .components
            .iter()
            .flat_map(|c| c.alts.iter())
            .flat_map(|a| a.members.clone())
            .collect();
        v.sort();
        v
    }
    assert_eq!(members(&g), members(&b));
    assert_eq!(members(&g), vec![0, 2]);
}

// ──────────────────────────────── ob:clock ─────────────────────────────────

#[test]
fn ob_clock_a_uniform_lambda_is_a_choice_of_time_unit() {
    let con = Contention::new(vec![
        c(0, vec![Datum::consumed(0)], true, 1),
        c(1, vec![Datum::consumed(1)], true, 2),
        c(2, vec![Datum::consumed(2)], true, 3),
    ]);
    let w = vec![r(0.4), r(1.6), r(3.0)];
    let l1 = RateEnv::uniform(1.0).unwrap();
    let l7 = l1.scaled(7.0).unwrap();

    let a = resolve(Discipline::Stochastic, &l1, &con, &w);
    let b = resolve(Discipline::Stochastic, &l7, &con, &w);

    // a0 scales exactly.
    assert!((b.total.point() - 7.0 * a.total.point()).abs() < 1e-12);
    // Every ratio is fixed, so the selection is unchanged for every draw.
    for (ci, ai) in a.enumerate() {
        let ra = a.alt(ci, ai).weight.point() / a.total.point();
        let rb = b.alt(ci, ai).weight.point() / b.total.point();
        assert!((ra - rb).abs() < 1e-12);
    }
}

#[test]
fn ob_clock_non_uniform_lambda_is_kinetics_and_does_change_ratios() {
    // The negative control: without it, ob_clock would be vacuous.
    let con = Contention::new(vec![
        c(0, vec![Datum::consumed(0)], true, 1),
        c(1, vec![Datum::consumed(1)], true, 2),
    ]);
    let w = vec![r(1.0), r(1.0)];
    let flat = RateEnv::uniform(1.0).unwrap();
    let kinetic = RateEnv::uniform(1.0).unwrap().with(SiteKey(2), 5.0).unwrap();
    assert!(flat.is_uniform() && !kinetic.is_uniform());

    let a = resolve(Discipline::Stochastic, &flat, &con, &w);
    let b = resolve(Discipline::Stochastic, &kinetic, &con, &w);
    let ra = a.alt(0, 0).weight.point() / a.total.point();
    let rb = b.alt(0, 0).weight.point() / b.total.point();
    assert!((ra - rb).abs() > 0.1);
}

#[test]
fn a_rate_must_be_finite_and_strictly_positive() {
    assert!(RateEnv::uniform(0.0).is_err());
    assert!(RateEnv::uniform(-1.0).is_err());
    assert!(RateEnv::uniform(f64::INFINITY).is_err());
    assert!(RateEnv::uniform(f64::NAN).is_err());
    assert!(RateEnv::uniform(1e-9).is_ok());
}

// ──────────────────── normalisation, per discipline ────────────────────────

#[test]
fn jumpchain_normalises_globally_and_stochastic_does_not() {
    let con = Contention::new(vec![
        c(0, vec![Datum::consumed(0)], true, 1),
        c(1, vec![Datum::consumed(1)], true, 2),
    ]);
    let w = vec![r(3.0), r(1.0)];
    let l = RateEnv::uniform(2.0).unwrap();

    let s = resolve(Discipline::Stochastic, &l, &con, &w);
    assert!((s.total.point() - 8.0).abs() < 1e-12, "a0 = 2*(3+1)");

    let j = resolve(Discipline::JumpChain, &l, &con, &w);
    assert!((j.total.point() - 1.0).abs() < 1e-12);
    assert!((j.alt(0, 0).weight.point() - 0.75).abs() < 1e-12);
    assert!((j.alt(1, 0).weight.point() - 0.25).abs() < 1e-12);

    // Λ cancels under the jump chain, which is why it does not read Λ.
    let j2 = resolve(Discipline::JumpChain, &RateEnv::uniform(9.0).unwrap(), &con, &w);
    assert_eq!(j.alt(0, 0).weight, j2.alt(0, 0).weight);
}

#[test]
fn born_completion_is_per_component() {
    // Two components; each normalises to one, so the total is the number of
    // components. Components tensor rather than summing, and the Born
    // backend is what tensors them.
    let con = Contention::new(vec![
        c(0, vec![Datum::consumed(0)], true, 1),
        c(0, vec![Datum::consumed(1)], true, 1),
        c(1, vec![Datum::consumed(2)], true, 2),
    ]);
    let w = vec![r(1.0), r(3.0), r(5.0)];
    let res = resolve(Discipline::Born, &RateEnv::default(), &con, &w);
    assert_eq!(res.components.len(), 2);
    for comp in &res.components {
        assert!((comp.total.point() - 1.0).abs() < 1e-12);
    }
}

// ───────────────────────────── G2 and intervals ────────────────────────────

#[test]
fn g2_halts_and_names_the_site() {
    let con = Contention::new(vec![
        c(0, vec![Datum::consumed(0)], true, 11),
        c(1, vec![Datum::consumed(1)], true, 22),
    ]);
    let w = vec![r(1.0), Ival::<R>::unknown()];
    let l = RateEnv::default();

    match elaborate(Discipline::Stochastic, &l, &con, &w, ProceedPolicy::Ask) {
        Elaboration::Query(q) => {
            assert_eq!(q.len(), 1);
            assert_eq!(q[0].cand, 1);
            assert_eq!(q[0].site, SiteKey(22));
            // No finite upper bound: an ungrounded guard bounds no
            // propensity at all.
            assert_eq!(q[0].reason, Reason::Ungrounded);
        }
        other => panic!("expected a query, got {:?}", other),
    }

    assert!(matches!(
        elaborate(Discipline::Stochastic, &l, &con, &w, ProceedPolicy::Refuse),
        Elaboration::Refused(_)
    ));
    assert!(matches!(
        elaborate(Discipline::Stochastic, &l, &con, &w, ProceedPolicy::Interval),
        Elaboration::Ready(_)
    ));
}

#[test]
fn g2_a_definite_elaboration_never_asks() {
    let con = Contention::new(vec![c(0, vec![Datum::consumed(0)], true, 1)]);
    let w = vec![r(2.0)];
    assert!(matches!(
        elaborate(
            Discipline::Stochastic,
            &RateEnv::default(),
            &con,
            &w,
            ProceedPolicy::Ask
        ),
        Elaboration::Ready(_)
    ));
}

#[test]
fn ob_mono_intervals_shrink_with_budget() {
    // A ladder of refinements: each is at least as informative as the last,
    // and the definite value is the most informative of all.
    let ladder = [
        Ival::<R>::unknown(),
        Ival { lo: R(0.0), hi: R(4.0) },
        Ival { lo: R(1.0), hi: R(3.0) },
        Ival::exact(R(2.0)),
    ];
    for w in ladder.windows(2) {
        assert!(w[1].refines(w[0]), "{:?} should refine {:?}", w[1], w[0]);
        assert!(!w[0].refines(w[1]));
        assert!(w[0].is_wellformed() && w[1].is_wellformed());
    }
}

#[test]
fn interval_semantics_widens_rather_than_inventing_mass() {
    let con = Contention::new(vec![
        c(0, vec![Datum::consumed(0)], true, 1),
        c(1, vec![Datum::consumed(1)], true, 2),
    ]);
    let w = vec![r(1.0), Ival { lo: R(0.0), hi: R(4.0) }];
    let res = resolve(Discipline::JumpChain, &RateEnv::default(), &con, &w);
    // The definite branch's share is between 1/5 and 1/1.
    let a = res.alt(0, 0).weight;
    assert!((a.lo.0 - 0.2).abs() < 1e-12, "lo = 1/(1+4)");
    assert!((a.hi.0 - 1.0).abs() < 1e-12, "hi = 1/(1+0)");
    // Sampling takes the lower bound, so mass is never invented.
    assert!((a.point() - 0.2).abs() < 1e-12);
}

// ─────────────────────────── the algebra itself ────────────────────────────

#[test]
fn the_semiring_laws_hold_on_both_instances() {
    let vs = [R(0.0), R(1.0), R(0.5), R(3.25), R(7.0)];
    for &a in &vs {
        assert_eq!(a.add(R::ZERO), a);
        assert_eq!(a.mul(R::ONE), a);
        assert_eq!(a.mul(R::ZERO), R::ZERO);
        for &b in &vs {
            assert_eq!(a.add(b), b.add(a));
            assert_eq!(a.mul(b), b.mul(a));
            for &c in &vs {
                assert_eq!(a.add(b).add(c), a.add(b.add(c)));
                assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
                assert_eq!(a.mul(b.add(c)), a.mul(b).add(a.mul(c)));
            }
        }
    }
    for &a in &[B(false), B(true)] {
        assert_eq!(a.add(B::ZERO), a);
        assert_eq!(a.mul(B::ONE), a);
        assert_eq!(a.mul(B::ZERO), B::ZERO);
    }
}

#[test]
fn interference_needs_additive_inverses_and_only_c_has_them() {
    // prin:or — a false disjunction with true disjuncts. Over R≥0 this
    // cannot happen, which is support adequacy; over C it is the point.
    let z = Cx::new(1.0, 0.0);
    let minus_z = Cx::new(-1.0, 0.0);
    assert!(!z.born().eq(&0.0) && !minus_z.born().eq(&0.0));
    assert_eq!(z.add(minus_z), Cx::ZERO);

    for i in 1..50 {
        for j in 1..50 {
            let a = R(i as f64 / 10.0);
            let b = R(j as f64 / 10.0);
            assert!(!a.add(b).is_zero(), "no cancellation over the reals");
        }
    }
}

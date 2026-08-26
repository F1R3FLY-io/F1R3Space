//! The conformance obligations of `where-context-labels.tex` §14, one test
//! per obligation, named after it.
//!
//! Obligations this revision does not reach are listed in `COVERAGE.md`
//! with the phase that owes them; nothing here is a silent gap.

use f1r3eq::{
    engine, law_idempotent, law_refl, law_sound, law_stable, law_sym, law_trans, perturb,
    EquationalEngine,
};
use fw_arena::{Arena, Arrow, Budget, Comp, Form, Name, Ns, Verdict};
use fw_check::{interpreter_steps, Checker};
use fw_conform::{budget_ladder, scope_witness, ungrounded_pair, Gen};
use fw_logic::{is_nguard, is_stratified, must_tau, stratum};
use fw_lts::{
    candidates, conflict_components, maximal_matchings, reveal, AlwaysEnabled,
};
use fw_parse::parse_term;

const CORPUS: usize = 200;

// ── ob:sound — canonicalisation is sound, guards included ──────────────────

#[test]
fn ob_sound() {
    let mut a = Arena::new();
    let mut g = Gen::new(0xF1_3F_17, &mut a, 4);
    let mut e = engine();
    let b = Budget::default();
    for _ in 0..CORPUS {
        let t = g.gen_term(&mut a, 3, 0);
        assert!(law_sound(&mut e, &mut a, t, b), "Nf(P) must be congruent to P");
        assert!(law_idempotent(&mut e, &mut a, t), "Nf must be idempotent");
        assert!(law_refl(&mut e, &mut a, t, b));
    }
}

// ── ob:stable — canonicalisation is stable under perturbation ──────────────

#[test]
fn ob_stable() {
    let mut a = Arena::new();
    let mut g = Gen::new(7, &mut a, 4);
    let mut e = engine();
    let b = Budget::default();
    for _ in 0..CORPUS {
        let t = g.gen_term(&mut a, 3, 0);
        // Commuting the composition and inserting `*@0` are both
        // congruence-preserving; N1 and N5 must absorb them.
        assert!(law_stable(&mut e, &mut a, t, b));
        let p = perturb(&mut a, t);
        assert_eq!(t, p, "the perturbation must not change the canonical form");
        let q = perturb(&mut a, p);
        assert!(law_sym(&mut e, &mut a, t, q, b));
        assert!(law_trans(&mut e, &mut a, t, p, q, b));
    }
}

// ── ob:scope — scope minimisation respects guard occurrences ───────────────

#[test]
fn ob_scope() {
    let mut a = Arena::new();
    let (t, _k) = scope_witness(&mut a);

    // N3 hoists the message out: it uses no binder.
    let comps = a.comps(t).to_vec();
    assert_eq!(comps.len(), 2, "the message must escape the restriction");
    let news: Vec<_> = comps.iter().filter(|c| matches!(c, Comp::New { .. })).collect();

    // ...and the restriction must SURVIVE, because `k` occurs inside the
    // guard. This is the whole obligation: with an occurrence function
    // computed over terms, `k` looks unused and the `new` is dropped.
    assert_eq!(news.len(), 1, "the restriction must not be dropped: `k` occurs in the guard");
    if let Comp::New { count, body } = news[0] {
        assert_eq!(*count, 1);
        assert_eq!(a.num_comps(*body), 1, "only the receipt is in scope");
        assert!(matches!(a.comps(*body)[0], Comp::Recv { .. }));
    }

    // And the bound atom is genuinely bound: it is not free in the result.
    assert!(a.free_atoms(t).is_empty() || !a.free_atoms(t).contains(&_k));
}

// ── ob:closure — composition closure ───────────────────────────────────────

#[test]
fn ob_closure() {
    // Proposition 5.7 makes this free: the premise of (comm) mentions only
    // Redex(r, σ), which is unchanged by composition with R. It fails
    // immediately if an implementation gives the guard an ambient frame,
    // which is the tempting optimisation once guards read resting data.
    let mut a = Arena::new();
    let mut g = Gen::new(11, &mut a, 3);
    for _ in 0..CORPUS {
        let p = g.gen_term(&mut a, 3, 0);
        let r = g.gen_term(&mut a, 2, 0);
        let before: Vec<_> = fw_lts::steps(&mut a, p, &mut AlwaysEnabled)
            .into_iter()
            .map(|(_, t)| t)
            .collect();
        if before.is_empty() {
            continue;
        }
        let pr = a.par(&[p, r]);
        let after: Vec<_> = fw_lts::steps(&mut a, pr, &mut AlwaysEnabled)
            .into_iter()
            .map(|(_, t)| t)
            .collect();
        for p2 in before {
            let want = a.par(&[p2, r]);
            assert!(
                after.contains(&want),
                "P -> P' must give P|R -> P'|R (Proposition 5.7)"
            );
        }
    }
}

// ── ob:ground — stratified guards converge; the others sit at unknown ──────

#[test]
fn ob_ground() {
    let mut a = Arena::new();
    let (p, q) = ungrounded_pair(&mut a);
    let live = {
        let t = a.form(Form::True);
        a.form(Form::MayTau(t))
    };
    assert!(!is_stratified(&a, p));
    assert!(!is_stratified(&a, q));

    for b in budget_ladder() {
        let mut chk = Checker::new(b);
        // The point is as much that these TERMINATE as that they are
        // unknown: `v <=> v` has both truth values as fixed points, and
        // `v <=> ~v` has none.
        let ans_p = chk.check(&mut a, p, live);
        let ans_q = chk.check(&mut a, q, live);
        assert!(ans_p.verdict.is_unknown(), "ungrounded guard must sit at unknown");
        assert!(ans_q.verdict.is_unknown(), "ungrounded guard must sit at unknown");
    }
}

#[test]
fn stratified_guards_are_grounded() {
    let mut a = Arena::new();
    let mut g = Gen::new(23, &mut a, 3);
    for _ in 0..CORPUS {
        let t = g.gen_term(&mut a, 3, 0);
        if !is_stratified(&a, t) {
            continue;
        }
        let live = {
            let tt = a.form(Form::True);
            a.form(Form::MayTau(tt))
        };
        let mut chk = Checker::new(Budget::default());
        let ans = chk.check(&mut a, t, live);
        assert!(
            ans.verdict.is_definite(),
            "a stratified term must reach a definite value for ⟨0⟩true"
        );
    }
}

// ── ob:mono — budget monotonicity ──────────────────────────────────────────

#[test]
fn ob_mono() {
    let mut a = Arena::new();
    let mut g = Gen::new(31, &mut a, 3);
    let ladder = budget_ladder();
    for _ in 0..CORPUS {
        let t = g.gen_term(&mut a, 3, 0);
        let f = {
            let tt = a.form(Form::True);
            let m = a.form(Form::MayTau(tt));
            a.form(Form::Ev(m))
        };
        let mut prev: Option<Verdict> = None;
        for b in &ladder {
            let mut chk = Checker::new(*b);
            let v = chk.check(&mut a, t, f).verdict;
            if let Some(p) = prev {
                // m_β ≤ m_β' ≤ M_β' ≤ M_β
                assert!(
                    v.refines(p),
                    "a larger budget must refine, never contradict: {:?} then {:?}",
                    p,
                    v
                );
            }
            prev = Some(v);
        }
    }
}

// ── ob:dual — duality as intervals, at budgets too small ───────────────────

#[test]
fn ob_dual() {
    let mut a = Arena::new();
    let mut g = Gen::new(47, &mut a, 3);
    for _ in 0..CORPUS {
        let t = g.gen_term(&mut a, 3, 0);
        let phi = a.form(Form::Zero);

        // `[0]φ` is built as `¬⟨0⟩¬φ`, so this checks the implementation of
        // swap-and-complement, not the definition.
        let boxed = must_tau(&mut a, phi);
        let nn = {
            let np = a.form(Form::Not(phi));
            let m = a.form(Form::MayTau(np));
            a.form(Form::Not(m))
        };
        for b in budget_ladder() {
            let mut c1 = Checker::new(b);
            let mut c2 = Checker::new(b);
            let v1 = c1.check(&mut a, t, boxed).verdict;
            let v2 = c2.check(&mut a, t, nn).verdict;
            assert_eq!(
                v1, v2,
                "equality of the unbounded answers is not enough; the approximation \
                 must be on the same side"
            );
        }
    }
}

// ── ob:agree — interpreter and checker agree; unknown never fires ──────────

#[test]
fn ob_agree() {
    let mut a = Arena::new();
    let mut g = Gen::new(53, &mut a, 3);
    let b = Budget::default();
    for _ in 0..CORPUS {
        let t = g.gen_term(&mut a, 3, 0);
        let fired = interpreter_steps(&mut a, t, b);

        let (flat, atoms) = reveal(&mut a, t);
        let cands = candidates(&a, flat);
        let mut chk = Checker::new(b);
        for c in &cands {
            let frame = fw_lts::redex(&mut a, flat, c);
            let guard = fw_lts::closed_guard(&mut a, flat, c);
            let v = chk.sat(&mut a, frame, guard, b.depth);
            let next = fw_lts::fire(&mut a, flat, c);
            let sealed = a.seal(next, &atoms);
            if v.must {
                assert!(fired.contains(&sealed), "m = 1 must fire");
            }
            if v.is_unknown() {
                // Decision 5.6, and the reason guards are safe for
                // consensus: an interpreter fires only when the guard is
                // definitely true.
                assert!(
                    !fired.contains(&sealed) || cands.iter().any(|o| o != c),
                    "unknown must not fire"
                );
            }
        }
    }
}

// ── the contention structure (P3, and the v6 review's correction) ──────────

#[test]
fn conflict_is_shared_datum_or_shared_linear_receipt() {
    let mut a = Arena::new();

    // Two data, one linear receipt: two candidates, one component, two
    // maximal matchings. The alternatives within a component are its
    // maximal matchings, not its individual candidates.
    let t = parse_term(&mut a, "c!(0) | c!(*d) | for( y <- c ){ 0 }").unwrap();
    let (flat, _) = reveal(&mut a, t);
    let cs = candidates(&a, flat);
    assert_eq!(cs.len(), 2);
    let comps = conflict_components(&cs);
    assert_eq!(comps.len(), 1, "they share a receipt, so they contend");
    assert_eq!(maximal_matchings(&cs, &comps[0]).len(), 2);

    // Two receipts, one datum — the review's Fatal 3 shape. They share the
    // datum, so again one component.
    let t = parse_term(&mut a, "c!(0) | for( y <- c ){ 0 } | for( z <- c ){ *z }").unwrap();
    let (flat, _) = reveal(&mut a, t);
    let cs = candidates(&a, flat);
    assert_eq!(cs.len(), 2);
    assert_eq!(conflict_components(&cs).len(), 1);

    // Two independent races: two components. Components TENSOR — both
    // fire — they are not alternatives.
    let t =
        parse_term(&mut a, "c!(0) | for( y <- c ){ 0 } | d!(0) | for( z <- d ){ 0 }").unwrap();
    let (flat, _) = reveal(&mut a, t);
    let cs = candidates(&a, flat);
    assert_eq!(conflict_components(&cs).len(), 2);
}

#[test]
fn persistent_receipts_do_not_conflict_on_the_receipt() {
    // The v6 review's correction: "share a receipt" gives mutual exclusion
    // for LINEAR receipts only. A persistent receipt survives, and Remark
    // 3.4 says its firings are independent.
    let mut a = Arena::new();
    let t = parse_term(&mut a, "c!(0) | c!(*d) | for( y <= c ){ 0 }").unwrap();
    let (flat, _) = reveal(&mut a, t);
    let cs = candidates(&a, flat);
    assert_eq!(cs.len(), 2);
    assert_eq!(
        conflict_components(&cs).len(),
        2,
        "two firings of a persistent receipt on distinct data are concurrent"
    );
}

// ── N6, the perms budget, and pseudo-canonical honesty ─────────────────────

#[test]
fn n6_reports_rather_than_guesses() {
    // A restriction over a binder block wide enough that k! exceeds a small
    // `perms`. The engine must return UNKNOWN for a comparison it could not
    // complete, never FALSE.
    let mut a = Arena::new();
    a.perms = 2;
    let atoms: Vec<u32> = (0..5).map(|_| a.fresh_atom()).collect();
    // The binders must SHARE a component, or N3 splits the block into five
    // singletons and there is nothing left to permute. That N3 usually does
    // exactly that is why `k` is small in practice — and why the residual
    // cases are the interesting ones.
    let mut body = a.zero();
    for &x in atoms.iter().rev() {
        body = a.send(Name::Atom(x), body);
    }
    let t = a.new_scope(&atoms, body);
    assert_eq!(a.num_comps(t), 1, "one component, so N3 cannot split the block");
    assert!(!a.is_exact(t), "5! exceeds perms = 2, so the term is pseudo-canonical");

    let other = a.zero();
    let mut e = engine();
    let b = Budget { perms: 2, ..Budget::default() };
    assert_eq!(
        e.equal(&mut a, t, other, b),
        Verdict::UNKNOWN,
        "a cut-short permutation search must not be reported as inequality"
    );
    assert_eq!(e.equal(&mut a, t, t, b), Verdict::TRUE, "sameness is not an artefact");
}

// ── the guard fragments ────────────────────────────────────────────────────

#[test]
fn nguards_are_frame_independent_and_stratum_zero() {
    let mut a = Arena::new();
    let k = a.fresh_atom();
    let e = a.ns(Ns::NameNom(Name::Atom(k)));
    let g = a.form(Form::NameAt(Name::Var(0), e));
    assert!(is_nguard(&a, g));
    assert_eq!(stratum(&a, g), Some(0));

    // `y : @φ` is still an N-guard for arbitrary φ — it says the received
    // payload satisfies φ, which is everything a payload specification
    // needs. The fragment is not weak.
    let inner = a.form(Form::Zero);
    let qns = a.ns(Ns::QuoteNs(inner));
    let g2 = a.form(Form::NameAt(Name::Var(0), qns));
    assert!(is_nguard(&a, g2));

    // A modality is not an N-guard and has no stratum, because the redex
    // contains exactly one receipt — see `fw_logic::stratum`.
    let tt = a.form(Form::True);
    let m = a.form(Form::MayTau(tt));
    assert!(!is_nguard(&a, m));
    assert_eq!(stratum(&a, m), None);
}

// ── a dead guard is present and cannot move (Remark 5.4) ───────────────────

#[test]
fn dead_guard_is_inert_not_absent() {
    let mut a = Arena::new();
    let t = parse_term(&mut a, "c!(0) | for( y <- c where false ){ 0 }").unwrap();
    let b = Budget::default();

    // It does not move...
    assert!(interpreter_steps(&mut a, t, b).is_empty());

    // ...but it is still there. The alternative reading — stating the
    // clause at the top of satisfaction — makes a ⊥-guarded receipt satisfy
    // NO formula at all, not ⊤, not #=2, not the negation of 0, so the term
    // falls out of the model rather than becoming inert.
    let mut chk = Checker::new(b);
    let two = a.form(Form::Count(fw_arena::Cmp::Eq, 2));
    assert!(chk.check(&mut a, t, two).verdict.must);
    let top = a.form(Form::True);
    assert!(chk.check(&mut a, t, top).verdict.must);
    let zero = a.form(Form::Zero);
    let nz = a.form(Form::Not(zero));
    assert!(chk.check(&mut a, t, nz).verdict.must);
}

// ── the arrow discipline ───────────────────────────────────────────────────

#[test]
fn persistent_receipt_survives_its_firing() {
    let mut a = Arena::new();
    let t = parse_term(&mut a, "c!(0) | for( y <= c ){ 0 }").unwrap();
    let b = Budget::default();
    let next = interpreter_steps(&mut a, t, b);
    assert_eq!(next.len(), 1);
    let has_recv = a.comps(next[0]).iter().any(|c| {
        matches!(c, Comp::Recv { arrow, .. } if *arrow == Arrow::Persistent)
    });
    assert!(has_recv, "a persistent receipt is reinstated (Definition 5.3)");
}

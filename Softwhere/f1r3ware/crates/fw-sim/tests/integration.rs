//! The graded machinery against the real F1R3Ware front end: parse a term
//! carrying `where` clauses, elaborate it under a declared rate environment,
//! and run a trajectory.

use fw_arena::{Arena, Budget};
use fw_grade::{Discipline, ProceedPolicy, RateEnv, SiteKey};
use fw_parse::{parse_term, print_term};
use fw_sim::{crisp_enabled, Halt, RhoSystem, Sim, System};

fn sys(src: &str) -> (RhoSystem, fw_arena::TermId) {
    let mut a = Arena::new();
    let b = Budget::default();
    a.perms = b.perms;
    let t = parse_term(&mut a, src).expect("parse");
    (RhoSystem::new(a, b), t)
}

// ────────────────────────── peek, end to end ───────────────────────────────

#[test]
fn the_parser_now_takes_a_peek_and_the_printer_gives_it_back() {
    let (s, t) = sys("c!(0) | for( y <<- c ){ 0 }");
    let shown = print_term(&s.arena, t);
    assert!(shown.contains("<<-"), "printed as {}", shown);
}

#[test]
fn a_peeked_datum_survives_the_step_in_the_real_lts() {
    // The differential that matters: the same term with `<-` and with `<<-`,
    // one step each. Peek leaves the belief resting where it was, which is
    // the whole of what restores rem:plastic under `dec:frame` — and it is
    // why op:plasticity and Q6 close together.
    let run_one = |src: &str| {
        let (s, t) = sys(src);
        let mut sim = Sim::new(s, Discipline::Stochastic, RateEnv::uniform(1.0).unwrap(), 7);
        let run = sim.run(t, 1);
        assert_eq!(run.len(), 1);
        let end = *run.states.last().unwrap();
        (sim.sys.arena.num_comps(end), print_term(&sim.sys.arena, end))
    };
    let (n_eat, shown_eat) = run_one("b!(0) | for( y <- b ){ d!(0) }");
    let (n_peek, shown_peek) = run_one("b!(0) | for( y <<- b ){ d!(0) }");
    assert_eq!(n_eat, 1, "the consumer ate the datum: {}", shown_eat);
    assert_eq!(n_peek, 2, "the peeker left it: {}", shown_peek);
}

#[test]
fn a_consuming_receipt_still_consumes() {
    let (_s, _t) = sys("b!(0) | for( y <- b ){ d!(0) }");
    let (s2, t2) = sys("b!(0) | for( y <- b ){ d!(0) }");
    let mut sim = Sim::new(s2, Discipline::Stochastic, RateEnv::uniform(1.0).unwrap(), 7);
    let run = sim.run(t2, 4);
    assert_eq!(run.len(), 1, "one datum, one firing");
    assert_eq!(run.halt, Halt::Quiescent);
}

// ─────────────────────────────── ob:support ────────────────────────────────

#[test]
fn ob_support_against_the_real_checker() {
    // Three receipts on one channel, one of them dead. The graded support
    // must be the crisp enabled set, computed independently through
    // `fw_check::Checker`.
    let (mut s, t) = sys(
        "c!(0) | for( y <- c ){ 0 } | for( y <- c where false ){ 0 } \
         | for( y <- c where true ){ 0 }",
    );
    let crisp = crisp_enabled(&mut s, t);

    let con = s.contention(&t);
    let mut graded = Vec::new();
    for (i, cand) in con.cands.iter().enumerate() {
        if s.weight(&t, cand).may_fire() {
            graded.push(i);
        }
    }
    assert_eq!(graded, crisp);
    assert_eq!(graded.len(), 2, "the dead guard is present and cannot move");
}

// ─────────────────────────────── ob:clock ──────────────────────────────────

#[test]
fn ob_clock_on_a_parsed_term() {
    let src = "c!(0) | c!(0) | c!(0) | for( y <= c ){ d!(0) } | d!(0) | for( z <= d ){ c!(0) }";
    let (s1, t1) = sys(src);
    let (s2, t2) = sys(src);
    let mut a = Sim::new(s1, Discipline::Stochastic, RateEnv::uniform(1.0).unwrap(), 4242);
    let mut b = Sim::new(s2, Discipline::Stochastic, RateEnv::uniform(5.0).unwrap(), 4242);
    let ra = a.run(t1, 60);
    let rb = b.run(t2, 60);

    let ca: Vec<usize> = ra.steps.iter().map(|x| x.cand).collect();
    let cb: Vec<usize> = rb.steps.iter().map(|x| x.cand).collect();
    assert_eq!(ca, cb, "λ₀ does not touch the state sequence");
    let mut worst: f64 = 0.0;
    for (x, y) in ra.holding_times().iter().zip(rb.holding_times().iter()) {
        worst = worst.max((y - x / 5.0).abs());
    }
    assert!(worst < 1e-12, "worst {:e}", worst);
}

#[test]
fn ob_jump_on_a_parsed_term() {
    let src = "c!(0) | c!(0) | for( y <= c ){ d!(0) } | d!(0) | for( z <= d ){ c!(0) }";
    let (s1, t1) = sys(src);
    let (s2, t2) = sys(src);
    let mut a = Sim::new(s1, Discipline::Stochastic, RateEnv::uniform(2.0).unwrap(), 31337);
    let mut b = Sim::new(s2, Discipline::JumpChain, RateEnv::uniform(2.0).unwrap(), 31337);
    let ra = a.run(t1, 40);
    let rb = b.run(t2, 40);
    let ca: Vec<usize> = ra.steps.iter().map(|x| x.cand).collect();
    let cb: Vec<usize> = rb.steps.iter().map(|x| x.cand).collect();
    assert_eq!(ca, cb);
    assert!(rb.holding_times().iter().all(|d| *d == 1.0));
}

// ───────────────────────── G2 against a real guard ─────────────────────────

#[test]
fn g2_an_ungrounded_guard_halts_the_run_and_names_the_site() {
    // Proposition 10.3's term: the guard's value is a fixed point of the
    // operator it gates, so it sits stably at unknown. Stage one reports it
    // as an interval; stage two will not sample from one without being told
    // to.
    let (s, t) = sys("c!(0) | for( y <- c where <0>true ){ 0 }");
    let mut sim = Sim::new(s, Discipline::Stochastic, RateEnv::uniform(1.0).unwrap(), 1);
    let run = sim.run(t, 5);
    match &run.halt {
        Halt::Queried(q) => assert_eq!(q.len(), 1),
        other => panic!("expected a query, got {:?}", other),
    }
}

#[test]
fn g2_the_questioner_may_choose_to_proceed() {
    let (s, t) = sys("c!(0) | for( y <- c where <0>true ){ 0 }");
    let mut sim = Sim::new(s, Discipline::Stochastic, RateEnv::uniform(1.0).unwrap(), 1)
        .with_policy(ProceedPolicy::Interval);
    let run = sim.run(t, 5);
    // Sampling takes the lower bound, so an ungrounded branch contributes no
    // mass and the term is quiescent rather than fabricated into motion.
    assert_eq!(run.halt, Halt::Quiescent);
    assert_eq!(run.len(), 0);
}

// ──────────────────────────── the rate environment ─────────────────────────

#[test]
fn kinetics_change_the_ratios_that_a_time_unit_does_not() {
    let src = "c!(0) | for( y <= c ){ c!(0) } | for( z <= c ){ c!(0) }";
    let (s1, t1) = sys(src);
    let (s2, t2) = sys(src);
    // Site keys are receipt occurrences at this stage; both receipts exist,
    // so weighting one of them is kinetics rather than a change of unit.
    let flat = RateEnv::uniform(1.0).unwrap();
    let kinetic = RateEnv::uniform(1.0).unwrap().with(SiteKey(2), 50.0).unwrap();
    let mut a = Sim::new(s1, Discipline::Stochastic, flat, 8);
    let mut b = Sim::new(s2, Discipline::Stochastic, kinetic, 8);
    let ra = a.run(t1, 80);
    let rb = b.run(t2, 80);
    let ca: Vec<usize> = ra.steps.iter().map(|x| x.cand).collect();
    let cb: Vec<usize> = rb.steps.iter().map(|x| x.cand).collect();
    assert_ne!(ca, cb, "non-uniform Λ is kinetics, and kinetics is visible");
}

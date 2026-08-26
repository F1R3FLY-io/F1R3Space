//! The layer-three obligations.
//!
//! The model below is deliberately small: a multiset of resting messages on
//! integer channels, and a list of receipts. It is `fw-lts` with the arena
//! removed, which is enough to exercise every claim the disciplines make and
//! not enough to hide a bug in term machinery.

use fw_grade::{Cand, Contention, Datum, Discipline, Ival, ProceedPolicy, RateEnv, SiteKey, R};
use fw_sim::{successors, Belief, Halt, Sim, System};

// ────────────────────────────── the model ──────────────────────────────────

#[derive(Clone, Debug, PartialEq)]
struct Bag(Vec<u32>);

#[derive(Clone, Debug)]
struct Rec {
    chan: u32,
    peek: bool,
    persistent: bool,
    produces: Vec<u32>,
    w: f64,
    site: SiteKey,
}

#[derive(Clone, Debug)]
struct Model {
    recs: Vec<Rec>,
    /// A weight the model refuses to pin down, to exercise Decision G2.
    ungrounded: Option<usize>,
}

impl Model {
    fn new(recs: Vec<Rec>) -> Model {
        Model { recs, ungrounded: None }
    }
}

impl System for Model {
    type State = Bag;
    type Value = R;

    fn contention(&mut self, s: &Bag) -> Contention {
        let mut cands = Vec::new();
        for (ri, rec) in self.recs.iter().enumerate() {
            for (i, ch) in s.0.iter().enumerate() {
                if *ch == rec.chan {
                    cands.push(Cand {
                        recv: ri,
                        data: vec![Datum { idx: i, peeked: rec.peek }],
                        linear: !rec.persistent,
                        site: rec.site,
                    });
                }
            }
        }
        Contention::new(cands)
    }

    fn weight(&mut self, _s: &Bag, c: &Cand) -> Ival<R> {
        if self.ungrounded == Some(c.recv) {
            return Ival::unknown();
        }
        Ival::exact(R(self.recs[c.recv].w))
    }

    fn fire(&mut self, s: &Bag, c: &Cand) -> Bag {
        let mut out = s.0.clone();
        // Peeked data are not removed. Consumed data are removed last, which
        // is what keeps indices valid for a matching; here there is one.
        let mut drop: Vec<usize> = c.consumed();
        drop.sort_unstable_by(|a, b| b.cmp(a));
        for i in drop {
            out.remove(i);
        }
        out.extend(self.recs[c.recv].produces.iter().copied());
        Bag(out)
    }
}

fn rec(chan: u32, produces: Vec<u32>, w: f64, site: u64) -> Rec {
    Rec { chan, peek: false, persistent: false, produces, w, site: SiteKey(site) }
}

// ────────────────────────────── ob:clock ───────────────────────────────────

#[test]
fn ob_clock_lambda_moves_the_clock_and_nothing_else() {
    let recs = vec![
        rec(0, vec![1], 1.0, 1),
        rec(1, vec![0], 2.5, 2),
        rec(0, vec![0, 1], 0.75, 3),
    ];
    let init = Bag(vec![0, 0, 1]);

    let mut a = Sim::new(
        Model::new(recs.clone()),
        Discipline::Stochastic,
        RateEnv::uniform(1.0).unwrap(),
        20260825,
    );
    let mut b = Sim::new(
        Model::new(recs),
        Discipline::Stochastic,
        RateEnv::uniform(3.0).unwrap(),
        20260825,
    );
    let ra = a.run(init.clone(), 200);
    let rb = b.run(init, 200);

    assert_eq!(ra.len(), 200);
    assert_eq!(ra.states, rb.states, "the state sequence is invariant under λ₀");
    let ca: Vec<usize> = ra.steps.iter().map(|s| s.cand).collect();
    let cb: Vec<usize> = rb.steps.iter().map(|s| s.cand).collect();
    assert_eq!(ca, cb);

    let mut worst: f64 = 0.0;
    for (x, y) in ra.holding_times().iter().zip(rb.holding_times().iter()) {
        worst = worst.max((y - x / 3.0).abs());
    }
    assert!(worst < 1e-12, "holding times scale as 1/λ₀; worst {:e}", worst);
    assert!((rb.time() - ra.time() / 3.0).abs() < 1e-12);
}

// ─────────────────────────────── ob:jump ───────────────────────────────────

#[test]
fn ob_jump_stochastic_and_the_jump_chain_agree_on_states() {
    let recs = vec![
        rec(0, vec![1], 1.0, 1),
        rec(1, vec![0], 2.5, 2),
        rec(0, vec![0, 1], 0.75, 3),
    ];
    let init = Bag(vec![0, 0, 1]);

    let mut s = Sim::new(
        Model::new(recs.clone()),
        Discipline::Stochastic,
        RateEnv::uniform(1.7).unwrap(),
        99,
    );
    let mut j = Sim::new(Model::new(recs), Discipline::JumpChain, RateEnv::uniform(1.7).unwrap(), 99);
    let rs = s.run(init.clone(), 150);
    let rj = j.run(init, 150);

    assert_eq!(rs.states, rj.states, "same embedded chain");
    let cs: Vec<usize> = rs.steps.iter().map(|x| x.cand).collect();
    let cj: Vec<usize> = rj.steps.iter().map(|x| x.cand).collect();
    assert_eq!(cs, cj);

    // They differ in exactly one thing: the clock.
    assert!(rj.holding_times().iter().all(|d| *d == 1.0), "no physical time");
    assert!(rs.holding_times().iter().any(|d| (*d - 1.0).abs() > 1e-9));
    assert!(rj.steps.iter().all(|x| (x.a0 - 1.0).abs() < 1e-12), "normalised");
}

// ─────────────────────────────── ob:peek ───────────────────────────────────

#[test]
fn ob_peek_a_peeked_datum_survives_its_own_firing() {
    // A belief resting on channel 9, read but not consumed. This is
    // rem:plastic restored under the redex frame.
    let mut recs = vec![rec(9, vec![7], 1.0, 1)];
    recs[0].peek = true;
    recs[0].persistent = true;
    let mut sim = Sim::new(
        Model::new(recs),
        Discipline::Stochastic,
        RateEnv::uniform(1.0).unwrap(),
        5,
    );
    let run = sim.run(Bag(vec![9]), 4);
    assert_eq!(run.len(), 4, "a peek does not exhaust its datum");
    for st in &run.states {
        assert!(st.0.contains(&9), "the belief is still there: {:?}", st);
    }
    assert_eq!(run.states.last().unwrap().0.iter().filter(|c| **c == 7).count(), 4);
}

#[test]
fn ob_peek_a_consume_of_the_same_channel_still_terminates() {
    // Peek and consume side by side: the consumer eventually removes the
    // datum and the peeker goes quiet with it.
    let recs = vec![
        Rec { chan: 9, peek: true, persistent: true, produces: vec![7], w: 1.0, site: SiteKey(1) },
        rec(9, vec![8], 4.0, 2),
    ];
    let mut sim = Sim::new(
        Model::new(recs),
        Discipline::Stochastic,
        RateEnv::uniform(1.0).unwrap(),
        11,
    );
    let run = sim.run(Bag(vec![9]), 50);
    assert_eq!(run.halt, Halt::Quiescent);
    assert!(run.states.last().unwrap().0.contains(&8));
    assert!(!run.states.last().unwrap().0.contains(&9));
}

// ──────────────────────────── G2 at runtime ────────────────────────────────

#[test]
fn g2_the_run_halts_and_names_the_site_rather_than_sampling() {
    let mut m = Model::new(vec![rec(0, vec![1], 1.0, 42), rec(0, vec![2], 1.0, 43)]);
    m.ungrounded = Some(1);
    let mut sim = Sim::new(m, Discipline::Stochastic, RateEnv::uniform(1.0).unwrap(), 3);
    let run = sim.run(Bag(vec![0]), 10);
    match &run.halt {
        Halt::Queried(q) => {
            assert_eq!(q.len(), 1);
            assert_eq!(q[0].site, SiteKey(43));
        }
        other => panic!("expected a query, got {:?}", other),
    }
    assert_eq!(run.len(), 0, "nothing was sampled");
}

#[test]
fn g2_interval_semantics_proceeds_when_the_questioner_says_so() {
    let mut m = Model::new(vec![rec(0, vec![1], 1.0, 42), rec(0, vec![2], 1.0, 43)]);
    m.ungrounded = Some(1);
    let mut sim = Sim::new(m, Discipline::Stochastic, RateEnv::uniform(1.0).unwrap(), 3)
        .with_policy(ProceedPolicy::Interval);
    let run = sim.run(Bag(vec![0]), 10);
    assert!(run.len() > 0);
    // Sampling took the lower bound, so the unknown branch contributed no
    // mass: only the definite receipt ever fired.
    assert!(run.states.iter().all(|s| !s.0.contains(&2)));
}

// ──────────────────────────── quiescence ───────────────────────────────────

#[test]
fn a_zero_clause_is_present_and_cannot_move() {
    // Remark 5.4, at stage two: a dead guard is inert, not absent.
    let mut sim = Sim::new(
        Model::new(vec![rec(0, vec![1], 0.0, 1)]),
        Discipline::Stochastic,
        RateEnv::uniform(1.0).unwrap(),
        1,
    );
    let run = sim.run(Bag(vec![0]), 10);
    assert_eq!(run.halt, Halt::Quiescent);
    assert_eq!(run.states, vec![Bag(vec![0])]);
}

#[test]
fn crisp_enumerates_successors_without_a_clock() {
    let mut m = Model::new(vec![rec(0, vec![1], 1.0, 1), rec(0, vec![2], 0.0, 2)]);
    let succ = successors(&mut m, &Bag(vec![0, 0]));
    // Two data times one live receipt; the zero-weighted one contributes
    // nothing, which is ob:support again from the other side.
    assert_eq!(succ.len(), 2);
    assert!(succ.iter().all(|(s, _)| s.0.contains(&1)));
}

// ─────────────────────── the PLN learning rule ─────────────────────────────

fn lcg(state: &mut u64) -> f64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*state >> 11) as f64) / 9007199254740992.0
}

#[test]
fn ob_natgrad_revision_is_a_natural_gradient_step() {
    // The headline of the PLN paper, as a test: revising with one
    // observation equals natural-gradient ascent on the Bernoulli
    // log-likelihood, unit step size, Fisher information evaluated at the
    // POSTERIOR count.
    let mut seed = 20260825u64;
    let mut worst_post: f64 = 0.0;
    let mut worst_prior: f64 = 0.0;
    for _ in 0..20_000 {
        let s = 0.02 + 0.96 * lcg(&mut seed);
        let n = (lcg(&mut seed) * 60.0).floor();
        let x = if lcg(&mut seed) < 0.5 { 0.0 } else { 1.0 };
        let mut b = Belief { s, n, k: 1.0 };
        let before = b.s;
        let m = b.evidence();
        let d_post = b.natgrad_delta(x, m + 1.0);
        let d_prior = b.natgrad_delta(x, m);
        b.revise(x);
        let actual = b.s - before;
        worst_post = worst_post.max((actual - d_post).abs());
        worst_prior = worst_prior.max((actual - d_prior).abs());
    }
    assert!(worst_post < 1e-12, "posterior count: worst {:e}", worst_post);
    // The negative control: with the metric at the prior count the
    // identification is not merely worse, it is wrong by O(1).
    assert!(worst_prior > 0.1, "prior count: worst {:e}", worst_prior);
}

#[test]
fn ob_stable_the_implicit_step_cannot_leave_the_interval() {
    // cor:implicit — revision is proximal / backward Euler, hence
    // unconditionally stable. Explicit ascent on the same objective is not.
    let mut seed = 7u64;
    let mut b = Belief::new(0.5, 1.0);
    let mut escapes = 0;
    for _ in 0..200_000 {
        let x = if lcg(&mut seed) < 0.3 { 0.0 } else { 1.0 };
        b.revise(x);
        if !(0.0..=1.0).contains(&b.s) {
            escapes += 1;
        }
    }
    assert_eq!(escapes, 0);

    let mut c = Belief::new(0.5, 1.0);
    let mut naive_escapes = 0;
    let mut seed2 = 7u64;
    for _ in 0..200_000 {
        let x = if lcg(&mut seed2) < 0.3 { 0.0 } else { 1.0 };
        let step = c.naive_delta(x);
        c.s += step;
        if !(0.0..=1.0).contains(&c.s) {
            naive_escapes += 1;
            c.s = 0.5;
        }
    }
    assert!(naive_escapes > 0, "the control must actually escape");
}

#[test]
fn ob_rm_every_k_converges_so_k_is_a_transient_parameter() {
    // prop:rm — for every k the schedule diverges in sum and converges in
    // sum of squares. So no purely statistical criterion selects one, and
    // only a learner that can die can price it.
    for k in [1.0, 4.0, 9.0, 64.0, 512.0] {
        let (mut sum, mut sq) = (0.0f64, 0.0f64);
        for j in 1..200_000u32 {
            let eta = 1.0 / (j as f64 + k);
            sum += eta;
            sq += eta * eta;
        }
        assert!(sum > 5.0, "k={} sum={}", k, sum);
        assert!(sq < 1.0, "k={} sq={}", k, sq);
    }
}

#[test]
fn confidence_cancels_at_resolution_but_not_in_the_step() {
    // rem:cancel. Against the complement of the same belief, normalisation
    // gives s·c/(s·c + (1-s)·c) = s exactly, so the metric is invisible to
    // the race — but the two learners still step differently.
    let a = Belief { s: 0.7, n: 3.0, k: 1.0 };
    let b = Belief { s: 0.7, n: 300.0, k: 1.0 };
    for x in [a, b] {
        let p = x.power();
        let q = (1.0 - x.s) * x.confidence();
        assert!((p / (p + q) - x.s).abs() < 1e-12);
    }
    assert!(a.step_size() > 10.0 * b.step_size(), "the step still sees it");
}

#[test]
fn the_bootstrap_trap_is_a_vanishing_gradient() {
    // prop:zero — zero is absorbing. A belief at strength zero has zero
    // power, so its receipt is continuously enabled and never fires, and
    // no observation can ever revise it upward because it never acts.
    let mut b = Belief::new(0.0, 1.0);
    assert_eq!(b.power(), 0.0);
    let mut sim = Sim::new(
        Model::new(vec![rec(0, vec![1], b.power(), 1)]),
        Discipline::Stochastic,
        RateEnv::uniform(1.0).unwrap(),
        2,
    );
    assert_eq!(sim.run(Bag(vec![0]), 20).halt, Halt::Quiescent);

    // The repair is written in the clause language, not in the runtime: an
    // exploration disjunct, ψ ⊕ ε.
    let eps = 0.02;
    let mut sim2 = Sim::new(
        Model::new(vec![rec(0, vec![0], b.power() + eps, 1)]),
        Discipline::Stochastic,
        RateEnv::uniform(1.0).unwrap(),
        2,
    );
    assert_eq!(sim2.run(Bag(vec![0]), 20).len(), 20);

    // And a positive prior count is the other repair.
    b.revise(1.0);
    assert!(b.power() > 0.0);
}

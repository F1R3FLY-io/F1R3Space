//! Layer three: trajectories.
//!
//! The backends do not merely resolve at different granularities; they step
//! different carriers and own different side-state. That is why layer three is
//! one implementation per backend rather than a parameter — and why `Born`,
//! which steps a vector over configurations rather than a term, is not here.
//!
//! | backend | steps | side-state |
//! |---|---|---|
//! | `Crisp` | one term | none |
//! | `Stochastic` | one term | clock; propensity cache |
//! | PLN | one term | clock; the learner's `(s,n)` fibre |
//! | `Born` | a vector in `⊕_C H_reg(C)` | the register — Phase G6 |
//!
//! Principle P6 is enforced by construction: nothing in this module does
//! arithmetic over candidates, components or matchings. It asks `fw-grade` and
//! samples the answer.

use fw_grade::{
    elaborate, Cand, Contention, Discipline, Elaboration, Ival, ProceedPolicy, QueryPoint, RateEnv,
    Resolution, Scale, R,
};

use crate::rng::Rng;

/// What a backend needs from the object being simulated.
///
/// The F1R3Ware adapter implements this over `fw_arena::Arena` +
/// `fw_lts::contention`; a study model implements it over whatever it likes.
/// Keeping the trait here rather than in `fw-grade` is what lets layer two
/// stay free of the arena.
pub trait System {
    type State: Clone;
    type Value: Scale;

    /// L1: candidates and conflict components.
    fn contention(&mut self, state: &Self::State) -> Contention;

    /// The clause value at a candidate. `Decision 5.6`: evaluating a clause
    /// at a candidate that does not go on to fire costs budget and changes
    /// nothing else, which is what lets a learner compare its options
    /// without altering them.
    fn weight(&mut self, state: &Self::State, cand: &Cand) -> Ival<Self::Value>;

    /// Fire one candidate. Peeked data are **not** removed.
    fn fire(&mut self, state: &Self::State, cand: &Cand) -> Self::State;

    /// Called once per accepted step, after firing. The hook the PLN backend
    /// hangs its revision on; the default does nothing, which is what makes
    /// PLN "`Stochastic` plus a learning rule" rather than a fourth
    /// discipline.
    fn observe(&mut self, _state: &Self::State, _cand: &Cand) {}
}

/// Why a run stopped.
#[derive(Clone, Debug, PartialEq)]
pub enum Halt {
    /// Nothing enabled. `a₀ = 0` is a stop, not a deadlock.
    Quiescent,
    /// The step budget ran out.
    StepsExhausted,
    /// Decision G2. Under `ProceedPolicy::Ask` the elaborator halted and
    /// named the sites rather than sampling from an interval.
    Queried(Vec<QueryPoint>),
}

#[derive(Clone, Debug)]
pub struct Step {
    /// Physical time after the step. Under a clockless discipline this is the
    /// step index.
    pub time: f64,
    pub dt: f64,
    /// Which candidate fired, as an index into that step's contention.
    pub cand: usize,
    /// `a₀` at the moment of the draw.
    pub a0: f64,
}

#[derive(Clone, Debug)]
pub struct Run<S> {
    pub states: Vec<S>,
    pub steps: Vec<Step>,
    pub halt: Halt,
}

impl<S> Run<S> {
    pub fn len(&self) -> usize {
        self.steps.len()
    }
    pub fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }
    pub fn time(&self) -> f64 {
        self.steps.last().map(|s| s.time).unwrap_or(0.0)
    }
    pub fn holding_times(&self) -> Vec<f64> {
        self.steps.iter().map(|s| s.dt).collect()
    }
}

/// The simulator. One struct for the three term-stepping disciplines; which
/// one it is is a field, per Decision G5.
pub struct Sim<Y: System<Value = R>> {
    pub sys: Y,
    pub lambda: RateEnv,
    pub discipline: Discipline,
    pub policy: ProceedPolicy,
    pub rng: Rng,
}

impl<Y: System<Value = R>> Sim<Y> {
    pub fn new(sys: Y, discipline: Discipline, lambda: RateEnv, seed: u64) -> Sim<Y> {
        Sim { sys, lambda, discipline, policy: ProceedPolicy::Ask, rng: Rng::new(seed) }
    }

    pub fn with_policy(mut self, p: ProceedPolicy) -> Sim<Y> {
        self.policy = p;
        self
    }

    /// One step of the SSA.
    ///
    /// Two draws are taken in a fixed order — the holding time first, the
    /// selection second — **whether or not the discipline has a clock**. A
    /// clockless discipline discards the first. That is what keeps the draw
    /// sequences of `Stochastic` and `JumpChain` aligned and makes `ob:jump`
    /// a comparison of identical trajectories.
    fn step(&mut self, state: &Y::State, now: f64) -> Result<(Y::State, Step), Halt> {
        let con = self.sys.contention(state);
        let weights: Vec<Ival<R>> = con.cands.iter().map(|c| self.sys.weight(state, c)).collect();

        let res: Resolution<R> =
            match elaborate(self.discipline, &self.lambda, &con, &weights, self.policy) {
                Elaboration::Ready(r) => r,
                Elaboration::Query(q) | Elaboration::Refused(q) => return Err(Halt::Queried(q)),
            };

        let a0 = res.total.point();
        let u_time = self.rng.unit();
        let u_pick = self.rng.unit();
        if !(a0 > 0.0) {
            return Err(Halt::Quiescent);
        }

        // Decision G4: the clause value is a rate, so the holding time is
        // available rather than being a further piece of structure.
        let dt = if self.discipline.has_clock() {
            -u_time.ln() / a0
        } else {
            1.0
        };

        let (ci, ai) = res.select(u_pick * a0).ok_or(Halt::Quiescent)?;
        let members = &res.alt(ci, ai).members;
        // Under `Alternatives::Candidates` an alternative is a singleton.
        // A matching-valued alternative belongs to `Born`, which does not
        // step a term and is not run from here.
        assert_eq!(
            members.len(),
            1,
            "this runner steps terms, so it takes candidate-granular disciplines only"
        );
        let idx = members[0];
        let cand = con.cands[idx].clone();
        let next = self.sys.fire(state, &cand);
        self.sys.observe(state, &cand);
        Ok((next, Step { time: now + dt, dt, cand: idx, a0 }))
    }

    pub fn run(&mut self, init: Y::State, max_steps: usize) -> Run<Y::State> {
        let mut states = vec![init.clone()];
        let mut steps: Vec<Step> = Vec::new();
        let mut cur = init;
        let mut now = 0.0;
        for _ in 0..max_steps {
            match self.step(&cur, now) {
                Ok((next, st)) => {
                    now = st.time;
                    steps.push(st);
                    states.push(next.clone());
                    cur = next;
                }
                Err(h) => return Run { states, steps, halt: h },
            }
        }
        Run { states, steps, halt: Halt::StepsExhausted }
    }
}

/// The `Crisp` backend: every successor whose guard may fire.
///
/// No clock, no sampling, no rates — which is the whole of what
/// `Discipline::Crisp` declares, so this is three lines rather than a
/// simulator.
pub fn successors<Y>(sys: &mut Y, state: &Y::State) -> Vec<(Y::State, usize)>
where
    Y: System,
{
    let con = sys.contention(state);
    let mut out = Vec::new();
    for (i, c) in con.cands.iter().enumerate() {
        if sys.weight(state, c).may_fire() {
            out.push((sys.fire(state, c), i));
        }
    }
    out
}

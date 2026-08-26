//! `fw-check` — the bounded interval checker.
//!
//! Realises `where-context-labels.tex` §7.2 (satisfaction at the process
//! sort), §10 (Decision 10.4's least fixed point in the information order),
//! and §12 (bounded evaluation).
//!
//! Deciding a modal formula needs a transition; a transition needs a guard
//! decided; and the guard is not a subformula of anything. That is
//! Proposition 10.2 — satisfaction is *not* inductive on P-guards — and it
//! is why this crate owns both directions of the recursion rather than
//! splitting them across the crate graph.

use std::collections::{HashMap, HashSet};

use fw_arena::{Arena, Budget, Cmp, Comp, Form, FormId, Name, Ns, NsId, TermId, Verdict};
use fw_logic::ClauseLogic;
use fw_lts::{steps, Enabled};

/// Which quantifier was cut short, and why.
///
/// §12 warns that this is "the one place where implementations will be
/// tempted to collapse them", and that collapsing makes a cut-short in the
/// cheap quantifier indistinguishable from one in the expensive one when
/// reporting why an answer is unknown. Principle P5.
///
/// Stage one has only `⟨0⟩` and `◇`, whose environment quantifier ranges
/// over the single instance of the identity context, so only `sys` is ever
/// populated here. The field exists so that Phase 4's context labels are an
/// implementation rather than a signature change.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Cut {
    pub env: Option<CutReason>,
    pub sys: Option<CutReason>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CutReason {
    /// `steps` exhausted — Decision 5.6, guard evaluation is charged.
    Steps,
    /// `depth` exhausted — the temporal modality did not converge.
    Depth,
    /// `size` exhausted — a spatial split was not fully enumerated.
    Size,
    /// The guard's value is a fixed point of the operator it gates, and the
    /// operator is not monotone in the truth order (Proposition 10.3). Not
    /// a budget failure: it converges to unknown and *stays* there.
    Ungrounded,
}

/// The result of a check: the interval, plus which quantifier was cut.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Answer {
    pub verdict: Verdict,
    pub cut: Cut,
}

pub struct Checker {
    pub budget: Budget,
    pub steps_spent: u64,
    pub cut: Cut,
    memo: HashMap<(TermId, FormId), Verdict>,
    in_progress: HashSet<(TermId, FormId)>,
}

impl Checker {
    pub fn new(budget: Budget) -> Checker {
        Checker {
            budget,
            steps_spent: 0,
            cut: Cut::default(),
            memo: HashMap::new(),
            in_progress: HashSet::new(),
        }
    }

    pub fn reset(&mut self) {
        self.steps_spent = 0;
        self.cut = Cut::default();
        self.memo.clear();
        self.in_progress.clear();
    }

    /// `P ⊨_β φ ⇒ ⟨m, M⟩`.
    pub fn check(&mut self, a: &mut Arena, t: TermId, f: FormId) -> Answer {
        self.reset();
        let verdict = self.sat(a, t, f, self.budget.depth);
        Answer { verdict, cut: self.cut }
    }

    // ── satisfaction at the process sort ───────────────────────────────────

    pub fn sat(&mut self, a: &mut Arena, t: TermId, f: FormId, depth: u32) -> Verdict {
        let key = (t, f);
        if let Some(&v) = self.memo.get(&key) {
            return v;
        }
        // Decision 10.4: the iteration starts from all-unknown, and a value
        // still being computed *is* unknown. Grounded guards reach a
        // definite value; ungrounded ones sit stably here.
        if self.in_progress.contains(&key) {
            self.cut.sys.get_or_insert(CutReason::Ungrounded);
            return Verdict::UNKNOWN;
        }
        self.in_progress.insert(key);
        let v = self.sat_inner(a, t, f, depth);
        self.in_progress.remove(&key);
        // A definite answer is stable under any refinement of the unknowns
        // it was computed from — the clauses are monotone in the
        // information order — so it is safe to keep. Provisional unknowns
        // are not cached.
        if v.is_definite() {
            self.memo.insert(key, v);
        }
        v
    }

    fn sat_inner(&mut self, a: &mut Arena, t: TermId, f: FormId, depth: u32) -> Verdict {
        match a.form_of(f).clone() {
            Form::True => Verdict::TRUE,
            Form::False => Verdict::FALSE,
            Form::Not(x) => self.sat(a, t, x, depth).not(),
            Form::And(x, y) => {
                let vx = self.sat(a, t, x, depth);
                let vy = self.sat(a, t, y, depth);
                vx.and(vy)
            }
            Form::Or(x, y) => {
                let vx = self.sat(a, t, x, depth);
                let vy = self.sat(a, t, y, depth);
                vx.or(vy)
            }
            Form::Imp(x, y) => {
                let vx = self.sat(a, t, x, depth);
                let vy = self.sat(a, t, y, depth);
                vx.imp(vy)
            }

            // Spatial and propositional connectives see the guard as inert
            // syntax — Remark 5.4. That is exactly what `0`, `φ|ψ` and
            // `#⋈k` should do.
            Form::Zero => Verdict::of(a.is_zero(t)),
            Form::Nominal(q) => Verdict::of(t == q),
            Form::Count(c, k) => Verdict::of(c.test(a.num_comps(t) as u64, k)),
            Form::Par(x, y) => self.sat_par(a, t, x, y, depth),

            Form::NameAt(n, e) => self.name_sat(a, &n, e, depth),
            Form::StarNs(e) => {
                let comps = a.comps(t).to_vec();
                if comps.len() == 1 {
                    if let Comp::Drop(n) = &comps[0] {
                        return self.name_sat(a, &n.clone(), e, depth);
                    }
                }
                Verdict::FALSE
            }
            Form::FreeAtom(n) => match n {
                Name::Atom(x) => Verdict::of(a.free_atoms(t).contains(&x)),
                _ => Verdict::FALSE,
            },

            Form::MayTau(x) => self.sat_maytau(a, t, x, depth),
            Form::Ev(x) => self.sat_ev(a, t, x, depth),
        }
    }

    /// `P ⊨ φ | ψ` iff `P ≡ P1 | P2` with `P1 ⊨ φ` and `P2 ⊨ ψ`.
    ///
    /// Enumerated over subsets of the component multiset, bounded by
    /// `size`. A cut-short widens the upper bound and is reported.
    fn sat_par(
        &mut self,
        a: &mut Arena,
        t: TermId,
        x: FormId,
        y: FormId,
        depth: u32,
    ) -> Verdict {
        let comps = a.comps(t).to_vec();
        let n = comps.len();
        if n as u32 > self.budget.size {
            self.cut.sys.get_or_insert(CutReason::Size);
            return Verdict::UNKNOWN;
        }
        let mut must = false;
        let mut may = false;
        for mask in 0u32..(1u32 << n) {
            let mut left = Vec::new();
            let mut right = Vec::new();
            for (i, c) in comps.iter().enumerate() {
                if mask & (1 << i) != 0 {
                    left.push(c.clone())
                } else {
                    right.push(c.clone())
                }
            }
            let l = a.mk(left);
            let r = a.mk(right);
            let vl = self.sat(a, l, x, depth);
            let vr = self.sat(a, r, y, depth);
            must |= vl.must && vr.must;
            may |= vl.may && vr.may;
            if must {
                break;
            }
        }
        Verdict { must, may: may || must }
    }

    /// `⟨0⟩φ` — E1, the identity context. The environment contributes
    /// nothing, so this is the internal action.
    fn sat_maytau(&mut self, a: &mut Arena, t: TermId, x: FormId, depth: u32) -> Verdict {
        let succ = self.transitions(a, t);
        let mut must = false;
        let mut may = false;
        for (g, t2) in succ {
            let v = self.sat(a, t2, x, depth);
            must |= g.must && v.must;
            may |= g.may && v.may;
        }
        Verdict { must, may: may || must }
    }

    /// `◇φ`, bounded by `depth`. Exhausting the bound without a witness
    /// widens the upper bound to unknown and records the cut.
    fn sat_ev(&mut self, a: &mut Arena, t: TermId, x: FormId, depth: u32) -> Verdict {
        let here = self.sat(a, t, x, depth);
        if here.must {
            return Verdict::TRUE;
        }
        if depth == 0 {
            self.cut.sys.get_or_insert(CutReason::Depth);
            return Verdict { must: false, may: true };
        }
        let succ = self.transitions(a, t);
        let mut must = here.must;
        let mut may = here.may;
        for (g, t2) in succ {
            let v = self.sat_ev(a, t2, x, depth - 1);
            must |= g.must && v.must;
            may |= g.may && v.may;
        }
        Verdict { must, may: may || must }
    }

    /// One `(comm)`, with guards discharged at the rule.
    fn transitions(&mut self, a: &mut Arena, t: TermId) -> Vec<(Verdict, TermId)> {
        let mut bridge = GuardBridge { chk: self };
        steps(a, t, &mut bridge)
    }

    // ── satisfaction at the name sort ──────────────────────────────────────

    pub fn name_sat(&mut self, a: &mut Arena, n: &Name, e: NsId, depth: u32) -> Verdict {
        match a.ns_of(e).clone() {
            Ns::TopN => Verdict::TRUE,
            Ns::BotN => Verdict::FALSE,
            Ns::NotN(x) => self.name_sat(a, n, x, depth).not(),
            Ns::AndN(x, y) => {
                let vx = self.name_sat(a, n, x, depth);
                let vy = self.name_sat(a, n, y, depth);
                vx.and(vy)
            }
            Ns::OrN(x, y) => {
                let vx = self.name_sat(a, n, x, depth);
                let vy = self.name_sat(a, n, y, depth);
                vx.or(vy)
            }
            // `x ⊨ y` iff `x n≡ y`. Terms are canonical, so this is
            // identifier equality.
            Ns::NameNom(m) => Verdict::of(*n == m),
            // `x ⊨ @φ` iff `Nf(x) = @Q` and `Q ⊨ φ`. Well defined because
            // after canonicalisation every name is unambiguously either a
            // quote or an atom — and false at every atom, which is what
            // makes `topN ∧ ¬@⊤` name the unforgeable capabilities
            // (Remark 2.3).
            Ns::QuoteNs(fm) => match n {
                Name::Quote(q) => self.sat(a, *q, fm, depth),
                _ => Verdict::FALSE,
            },
        }
    }

    // ── guard evaluation ───────────────────────────────────────────────────

    /// Decision 5.6: evaluating `cσ` at a candidate that does not go on to
    /// fire consumes budget and changes nothing else.
    fn eval_guard(&mut self, a: &mut Arena, frame: TermId, guard: FormId) -> Verdict {
        if self.steps_spent >= self.budget.steps {
            self.cut.sys.get_or_insert(CutReason::Steps);
            return Verdict::UNKNOWN;
        }
        self.steps_spent += 1;
        self.sat(a, frame, guard, self.budget.depth)
    }
}

/// Bridges `fw-lts`'s guard-agnostic transition machinery to the checker.
struct GuardBridge<'c> {
    chk: &'c mut Checker,
}

impl<'c> Enabled for GuardBridge<'c> {
    fn enabled(&mut self, a: &mut Arena, frame: TermId, guard: FormId) -> Verdict {
        self.chk.eval_guard(a, frame, guard)
    }
}

/// The checker is the stage-one instance of the clause-logic interface.
impl ClauseLogic for Checker {
    /// Evaluating a clause on a candidate that does not fire costs budget
    /// and changes nothing else — which is what lets a learner compare its
    /// options without altering them. §13's warning is about the instances
    /// that break this; this one does not.
    fn is_pure(&self) -> bool {
        true
    }

    fn satisfy(
        &mut self,
        a: &mut Arena,
        frame: TermId,
        clause: FormId,
        args: &[Name],
    ) -> Verdict {
        let closed = a.inst_vars_form(clause, args);
        self.eval_guard(a, frame, closed)
    }
}

/// An interpreter's view: fire only when the guard's value is definitely
/// true. Obligation `ob:agree` is that this agrees with the checker's
/// `m = 1`, and that unknown never fires. Decision 5.6.
pub fn interpreter_steps(a: &mut Arena, t: TermId, budget: Budget) -> Vec<TermId> {
    let mut chk = Checker::new(budget);
    let mut bridge = GuardBridge { chk: &mut chk };
    steps(a, t, &mut bridge)
        .into_iter()
        .filter(|(v, _)| v.must)
        .map(|(_, t)| t)
        .collect()
}

/// Convenience: `#⋈k` builder used by the parser and the tests.
pub fn count(a: &mut Arena, c: Cmp, k: u64) -> FormId {
    a.form(Form::Count(c, k))
}

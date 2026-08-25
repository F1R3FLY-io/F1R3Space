//! The bounded checker of Sections 8 and 9 of the semantics note.
//!
//! Every judgement returns a [`Verdict`] — a pair of Booleans, not a
//! three-valued Kleene value. `must` is a sound lower bound and `may` a sound
//! upper bound; `must < may` is *unknown at this budget*. Negation is
//! swap-and-complement, which is what keeps alternating fixpoints on the
//! correct side (note, Remark 9.4).

use crate::logic::{CountOp, Form, NForm, NameExpr};
use crate::term::{Arena, Comp, Name, TermId};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Verdict {
    pub must: bool,
    pub may: bool,
}

impl Verdict {
    pub const TRUE: Verdict = Verdict { must: true, may: true };
    pub const FALSE: Verdict = Verdict { must: false, may: false };
    pub const UNKNOWN: Verdict = Verdict { must: false, may: true };

    pub fn of(b: bool) -> Verdict {
        Verdict { must: b, may: b }
    }
    pub fn known(&self) -> bool {
        self.must == self.may
    }
    pub fn not(self) -> Verdict {
        Verdict { must: !self.may, may: !self.must }
    }
    pub fn and(self, o: Verdict) -> Verdict {
        Verdict { must: self.must && o.must, may: self.may && o.may }
    }
    pub fn or(self, o: Verdict) -> Verdict {
        Verdict { must: self.must || o.must, may: self.may || o.may }
    }
    /// Widen an existential whose enumeration was cut short.
    pub fn cut_exists(self) -> Verdict {
        Verdict { must: self.must, may: true }
    }
    /// Widen a universal whose enumeration was cut short.
    pub fn cut_forall(self) -> Verdict {
        Verdict { must: false, may: self.may }
    }
}

impl std::fmt::Display for Verdict {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match (self.must, self.may) {
            (true, true) => write!(f, "true"),
            (false, false) => write!(f, "false"),
            _ => write!(f, "unknown"),
        }
    }
}

/// Section 9.1.
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    pub steps: u64,
    pub depth: u32,
    pub size: u32,
    pub qdepth: u32,
    pub perms: u64,
}

impl Default for Budget {
    fn default() -> Self {
        Budget { steps: 200_000, depth: 12, size: 2, qdepth: 3, perms: 5040 }
    }
}

#[derive(Clone)]
struct FixDef {
    kind: FixKind,
    params: Vec<String>,
    body: Form,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FixKind {
    Max,
    Min,
}

type Env = HashMap<String, Name>;

pub struct Checker<'a> {
    pub arena: &'a mut Arena,
    pub budget: Budget,
    steps: u64,
    /// Set whenever a fixpoint unrolling reached the depth bound, so the
    /// enclosing fixpoint knows to widen.
    bottomed: bool,
    fixes: Vec<(String, FixDef)>,
    memo: HashMap<(TermId, String, Vec<Name>, u32), Verdict>,
}

impl<'a> Checker<'a> {
    pub fn new(arena: &'a mut Arena, budget: Budget) -> Checker<'a> {
        arena.perm_budget = budget.perms;
        Checker {
            arena,
            budget,
            steps: 0,
            bottomed: false,
            fixes: Vec::new(),
            memo: HashMap::new(),
        }
    }

    fn tick(&mut self) -> bool {
        self.steps += 1;
        self.steps <= self.budget.steps
    }

    pub fn check(&mut self, t: TermId, f: &Form) -> Verdict {
        let env = Env::new();
        self.eval(t, f, &env, self.budget.depth)
    }

    // ---------------------------------------------------------------- names

    fn resolve(&self, e: &NameExpr, env: &Env) -> Option<Name> {
        match e {
            NameExpr::Lit(n) => Some(n.clone()),
            NameExpr::Var(v) => env.get(v).cloned(),
        }
    }

    /// Satisfaction at the name sort (Section 8.2).
    pub fn name_sat(&mut self, x: &Name, ns: &NForm, env: &Env, d: u32) -> Verdict {
        match ns {
            NForm::Top => Verdict::TRUE,
            NForm::Bot => Verdict::FALSE,
            NForm::Not(a) => self.name_sat(x, a, env, d).not(),
            NForm::And(a, b) => {
                let va = self.name_sat(x, a, env, d);
                if va == Verdict::FALSE {
                    return va;
                }
                va.and(self.name_sat(x, b, env, d))
            }
            NForm::Or(a, b) => {
                let va = self.name_sat(x, a, env, d);
                if va == Verdict::TRUE {
                    return va;
                }
                va.or(self.name_sat(x, b, env, d))
            }
            NForm::Sing(e) => match self.resolve(e, env) {
                Some(y) => Verdict::of(self.arena.name_eq(x, &y)),
                None => Verdict::UNKNOWN,
            },
            // An unforgeable name quotes nothing: Convention 8.2.
            NForm::Quotation(phi) => match x {
                Name::Quote(t) => {
                    let t = *t;
                    self.eval(t, phi, env, d)
                }
                _ => Verdict::FALSE,
            },
        }
    }

    /// Witness enumeration for a namespace (Section 8.6). `None` means the
    /// namespace is not finitely satisfiable at this budget.
    pub fn witnesses(&mut self, ns: &NForm, env: &Env, d: u32) -> Option<Vec<Name>> {
        match ns {
            NForm::Bot => Some(Vec::new()),
            NForm::Top | NForm::Not(_) => None,
            NForm::Sing(e) => self.resolve(e, env).map(|n| vec![n]),
            NForm::Or(a, b) => {
                let mut wa = self.witnesses(a, env, d)?;
                let wb = self.witnesses(b, env, d)?;
                for w in wb {
                    if !wa.contains(&w) {
                        wa.push(w);
                    }
                }
                Some(wa)
            }
            NForm::And(a, b) => {
                // Finite if *either* side is finite: filter one by the other.
                if let Some(wa) = self.witnesses(a, env, d) {
                    let mut out = Vec::new();
                    for w in wa {
                        if self.name_sat(&w, b, env, d).must {
                            out.push(w);
                        }
                    }
                    return Some(out);
                }
                let wb = self.witnesses(b, env, d)?;
                let mut out = Vec::new();
                for w in wb {
                    if self.name_sat(&w, a, env, d).must {
                        out.push(w);
                    }
                }
                Some(out)
            }
            NForm::Quotation(phi) => {
                let ts = self.finite_models(phi, env, d)?;
                Some(ts.into_iter().map(|t| self.arena.quote(t)).collect())
            }
        }
    }

    /// The finite-model fragment of Section 8.6: formulae pinning a process
    /// down to finitely many canonical forms.
    fn finite_models(&mut self, f: &Form, env: &Env, d: u32) -> Option<Vec<TermId>> {
        match f {
            Form::Zero => Some(vec![self.arena.zero()]),
            Form::False => Some(Vec::new()),
            Form::And(a, b) => {
                if let Some(ma) = self.finite_models(a, env, d) {
                    let mut out = Vec::new();
                    for t in ma {
                        if self.eval(t, b, env, d).must {
                            out.push(t);
                        }
                    }
                    return Some(out);
                }
                let mb = self.finite_models(b, env, d)?;
                let mut out = Vec::new();
                for t in mb {
                    if self.eval(t, a, env, d).must {
                        out.push(t);
                    }
                }
                Some(out)
            }
            Form::Or(a, b) => {
                let mut ma = self.finite_models(a, env, d)?;
                for t in self.finite_models(b, env, d)? {
                    if !ma.contains(&t) {
                        ma.push(t);
                    }
                }
                Some(ma)
            }
            Form::Descent(ns) => {
                let ws = self.witnesses(ns, env, d)?;
                Some(ws.into_iter().map(|n| self.arena.drop_name(n)).collect())
            }
            Form::Comp(a, b) => {
                let ma = self.finite_models(a, env, d)?;
                let mb = self.finite_models(b, env, d)?;
                let mut out = Vec::new();
                for &x in &ma {
                    for &y in &mb {
                        let p = self.arena.par(&[x, y]);
                        if !out.contains(&p) {
                            out.push(p);
                        }
                    }
                }
                Some(out)
            }
            // Elevation-shaped: `<eta ! @psi> 0`, i.e. a single message.
            Form::MayOut(subj_ns, obj_ns, cont) if **cont == Form::Zero => {
                let subs = self.witnesses(subj_ns, env, d)?;
                let objs = self.witnesses(obj_ns, env, d)?;
                let mut out = Vec::new();
                for s in &subs {
                    for o in &objs {
                        // The payload is the process the object name quotes.
                        if let Name::Quote(p) = o {
                            let t = self.arena.send(s.clone(), *p);
                            if !out.contains(&t) {
                                out.push(t);
                            }
                        }
                    }
                }
                Some(out)
            }
            _ => None,
        }
    }

    /// The instantiation domain of Section 7.4.
    fn instantiation_domain(&mut self, t: TermId, ns: &NForm, env: &Env, d: u32) -> (Vec<Name>, bool) {
        let mut out: Vec<Name> = Vec::new();
        let push = |v: &mut Vec<Name>, n: Name| {
            if !v.contains(&n) {
                v.push(n);
            }
        };

        // (c) formula-supplied witnesses. When these exist they are complete,
        // so the domain is exact and nothing else need be added.
        if let Some(ws) = self.witnesses(ns, env, d) {
            for w in ws {
                push(&mut out, w);
            }
            return (out, false);
        }

        // (a) names present in the process, filtered by the namespace.
        let univ = self.arena.name_universe(t);
        for n in univ {
            if self.name_sat(&n, ns, env, d).may {
                push(&mut out, n);
            }
        }
        // (b) subjects of outputs are already in (a); kept explicit for clarity
        // when a future revision narrows (a).

        // (d) one fresh unforgeable name.
        let a = self.arena.fresh_atom();
        let fresh = Name::Atom(a);
        if self.name_sat(&fresh, ns, env, d).may {
            push(&mut out, fresh);
        }
        // The domain is an under-approximation of an infinite one.
        (out, true)
    }

    /// Environments for the guarantee (Section 8.6). v0.1 generator: multisets
    /// of at most `size` components drawn from `x!(0)`, `for(u <- x)0` and
    /// `*x`, for `x` ranging over the namespace's witnesses.
    fn environments(&mut self, ns: &NForm, env: &Env, d: u32) -> Option<Vec<TermId>> {
        let ws = self.witnesses(ns, env, d)?;
        let zero = self.arena.zero();
        let mut atoms: Vec<Comp> = Vec::new();
        for w in &ws {
            atoms.push(Comp::Send { subj: w.clone(), payload: zero });
            atoms.push(Comp::Recv {
                persistent: false,
                subjs: vec![w.clone()],
                body: zero,
            });
            atoms.push(Comp::Drop(w.clone()));
        }
        let mut out = vec![zero];
        let mut frontier: Vec<Vec<Comp>> = vec![Vec::new()];
        for _ in 0..self.budget.size {
            let mut next = Vec::new();
            for base in &frontier {
                for a in &atoms {
                    let mut c = base.clone();
                    c.push(a.clone());
                    let t = self.arena.mk(c.clone());
                    if !out.contains(&t) {
                        out.push(t);
                    }
                    next.push(c);
                }
            }
            frontier = next;
            if out.len() > 4096 {
                break;
            }
        }
        Some(out)
    }

    // ------------------------------------------------------------ the checker

    pub fn eval(&mut self, t: TermId, f: &Form, env: &Env, d: u32) -> Verdict {
        if !self.tick() {
            return Verdict::UNKNOWN;
        }
        match f {
            Form::True => Verdict::TRUE,
            Form::False => Verdict::FALSE,
            Form::Not(a) => self.eval(t, a, env, d).not(),
            Form::And(a, b) => {
                let va = self.eval(t, a, env, d);
                if va == Verdict::FALSE {
                    return va;
                }
                va.and(self.eval(t, b, env, d))
            }
            Form::Or(a, b) => {
                let va = self.eval(t, a, env, d);
                if va == Verdict::TRUE {
                    return va;
                }
                va.or(self.eval(t, b, env, d))
            }
            Form::Implies(a, b) => {
                let va = self.eval(t, a, env, d).not();
                va.or(self.eval(t, b, env, d))
            }
            Form::Iff(a, b) => {
                let va = self.eval(t, a, env, d);
                let vb = self.eval(t, b, env, d);
                va.and(vb).or(va.not().and(vb.not()))
            }

            Form::Zero => Verdict::of(self.arena.is_zero(t)),

            Form::NumComps(op, k) => {
                let n = self.arena.num_comps(t) as u32;
                Verdict::of(match op {
                    CountOp::Eq => n == *k,
                    CountOp::Lt => n < *k,
                    CountOp::Gt => n > *k,
                })
            }

            Form::Comp(a, b) => {
                let splits = self.arena.splits(t);
                if splits.is_empty() && self.arena.num_comps(t) > 20 {
                    return Verdict::UNKNOWN;
                }
                let mut acc = Verdict::FALSE;
                for (l, r) in splits {
                    let vl = self.eval(l, a, env, d);
                    if vl == Verdict::FALSE {
                        continue;
                    }
                    let v = vl.and(self.eval(r, b, env, d));
                    acc = acc.or(v);
                    if acc == Verdict::TRUE {
                        break;
                    }
                }
                acc
            }

            Form::Guarantee { ns, lhs, rhs } => {
                let envs = match self.environments(ns, env, d) {
                    Some(e) => e,
                    None => return Verdict::UNKNOWN,
                };
                let mut acc = Verdict::TRUE;
                for r in envs {
                    let vl = self.eval(r, lhs, env, d);
                    if vl == Verdict::FALSE {
                        continue;
                    }
                    let both = self.arena.par(&[t, r]);
                    let vr = self.eval(both, rhs, env, d);
                    acc = acc.and(vl.not().or(vr));
                    if acc == Verdict::FALSE {
                        break;
                    }
                }
                // The size bound makes this an under-approximation of the
                // universal, so the lower bound cannot be trusted.
                acc.cut_forall()
            }

            Form::NameSat(e, ns) => match self.resolve(e, env) {
                Some(x) => self.name_sat(&x, ns, env, d),
                None => Verdict::UNKNOWN,
            },

            Form::Descent(ns) => {
                let cs = self.arena.comps(t).to_vec();
                if cs.len() != 1 {
                    return Verdict::FALSE;
                }
                match &cs[0] {
                    Comp::Drop(n) => {
                        let n = n.clone();
                        self.name_sat(&n, ns, env, d)
                    }
                    _ => Verdict::FALSE,
                }
            }

            Form::Reveal { name, body } => {
                let a = match self.resolve(name, env) {
                    Some(Name::Atom(a)) => a,
                    Some(_) => return Verdict::FALSE, // only unforgeable names are revealed
                    None => return Verdict::UNKNOWN,
                };
                let ws = self.arena.reveals(t, a);
                let mut acc = Verdict::FALSE;
                for w in ws {
                    acc = acc.or(self.eval(w, body, env, d));
                    if acc == Verdict::TRUE {
                        break;
                    }
                }
                acc
            }

            Form::Hide { name, body } => {
                let a = match self.resolve(name, env) {
                    Some(Name::Atom(a)) => a,
                    Some(_) => return Verdict::FALSE,
                    None => return Verdict::UNKNOWN,
                };
                let sealed = self.arena.seal(t, &[a]);
                self.eval(sealed, body, env, d)
            }

            Form::FreeName(e) => {
                let n = match self.resolve(e, env) {
                    Some(n) => n,
                    None => return Verdict::UNKNOWN,
                };
                match n {
                    Name::Atom(a) => {
                        let mut occ = HashSet::new();
                        self.arena.atoms_of(t, &mut occ);
                        Verdict::of(occ.contains(&a))
                    }
                    _ => Verdict::FALSE,
                }
            }

            Form::Fresh { var, ns, body } => {
                // Pick an atom not occurring in `t` and not in `ns`. By
                // equivariance any such choice gives the same answer.
                let mut tries = 0;
                loop {
                    let a = self.arena.fresh_atom();
                    let n = Name::Atom(a);
                    let mut occ = HashSet::new();
                    self.arena.atoms_of(t, &mut occ);
                    if !occ.contains(&a) && !self.name_sat(&n, ns, env, d).may {
                        let mut e2 = env.clone();
                        e2.insert(var.clone(), n);
                        return self.eval(t, body, &e2, d);
                    }
                    tries += 1;
                    if tries > 64 {
                        return Verdict::UNKNOWN;
                    }
                }
            }

            Form::MayOut(sns, ons, cont) | Form::AllOut(sns, ons, cont) => {
                let universal = matches!(f, Form::AllOut(..));
                let steps = self.arena.out_steps(t);
                let mut acc = if universal { Verdict::TRUE } else { Verdict::FALSE };
                for (subj, payload, next) in steps {
                    let vs = self.name_sat(&subj, sns, env, d);
                    if vs == Verdict::FALSE {
                        continue;
                    }
                    let obj = self.arena.quote(payload);
                    let vo = self.name_sat(&obj, ons, env, d);
                    if vo == Verdict::FALSE {
                        continue;
                    }
                    let vc = self.eval(next, cont, env, d);
                    let v = vs.and(vo).and(vc);
                    if universal {
                        acc = acc.and(v);
                        if acc == Verdict::FALSE {
                            break;
                        }
                    } else {
                        acc = acc.or(v);
                        if acc == Verdict::TRUE {
                            break;
                        }
                    }
                }
                acc
            }

            Form::MayIn(sns, var, cont) | Form::AllIn(sns, var, cont) => {
                let universal = matches!(f, Form::AllIn(..));
                let pendings = self.arena.in_steps(t);
                let mut acc = if universal { Verdict::TRUE } else { Verdict::FALSE };
                let mut cut = false;
                for p in pendings {
                    let vs = self.name_sat(&p.subj, sns, env, d);
                    if vs == Verdict::FALSE {
                        continue;
                    }
                    // Formula-directed instantiation (Section 7.4): the domain
                    // is read off the continuation's demand on the received
                    // name, not fixed in advance. This is what makes D5 and D9
                    // exact rather than merely sound.
                    let demand = demanded_ns(cont, var).unwrap_or(NForm::Top);
                    let (dom, partial) = self.instantiation_domain(t, &demand, env, d);
                    cut |= partial;
                    for z in dom {
                        let next = match self.arena.instantiate_in(&p, &z) {
                            Some(n) => n,
                            None => continue,
                        };
                        let mut e2 = env.clone();
                        e2.insert(var.clone(), z.clone());
                        let v = vs.and(self.eval(next, cont, &e2, d));
                        if universal {
                            acc = acc.and(v);
                        } else {
                            acc = acc.or(v);
                        }
                    }
                }
                if cut {
                    if universal {
                        acc.cut_forall()
                    } else {
                        acc.cut_exists()
                    }
                } else {
                    acc
                }
            }

            Form::MayTau(cont) => {
                let steps = self.arena.tau_steps(t);
                let mut acc = Verdict::FALSE;
                for n in steps {
                    acc = acc.or(self.eval(n, cont, env, d));
                    if acc == Verdict::TRUE {
                        break;
                    }
                }
                acc
            }

            Form::AllTau(cont) => {
                let steps = self.arena.tau_steps(t);
                let mut acc = Verdict::TRUE;
                for n in steps {
                    acc = acc.and(self.eval(n, cont, env, d));
                    if acc == Verdict::FALSE {
                        break;
                    }
                }
                acc
            }

            Form::Eventually(cont) | Form::Always(cont) => {
                let universal = matches!(f, Form::Always(_));
                let (states, cut) =
                    self.arena.tau_closure(t, self.budget.depth, 4096);
                let mut acc = if universal { Verdict::TRUE } else { Verdict::FALSE };
                for s in states {
                    let v = self.eval(s, cont, env, d);
                    if universal {
                        acc = acc.and(v);
                        if acc == Verdict::FALSE {
                            break;
                        }
                    } else {
                        acc = acc.or(v);
                        if acc == Verdict::TRUE {
                            break;
                        }
                    }
                }
                if cut {
                    if universal {
                        acc.cut_forall()
                    } else {
                        acc.cut_exists()
                    }
                } else {
                    acc
                }
            }

            Form::Exists { var, ns, body } | Form::Forall { var, ns, body } => {
                let universal = matches!(f, Form::Forall { .. });
                let (dom, cut) = self.instantiation_domain(t, ns, env, d);
                let mut acc = if universal { Verdict::TRUE } else { Verdict::FALSE };
                for x in dom {
                    let mut e2 = env.clone();
                    e2.insert(var.clone(), x);
                    let v = self.eval(t, body, &e2, d);
                    if universal {
                        acc = acc.and(v);
                        if acc == Verdict::FALSE {
                            break;
                        }
                    } else {
                        acc = acc.or(v);
                        if acc == Verdict::TRUE {
                            break;
                        }
                    }
                }
                if cut {
                    if universal {
                        acc.cut_forall()
                    } else {
                        acc.cut_exists()
                    }
                } else {
                    acc
                }
            }

            Form::MaxFix { var, params, body } | Form::MinFix { var, params, body } => {
                let kind = if matches!(f, Form::MaxFix { .. }) { FixKind::Max } else { FixKind::Min };
                self.fixes.push((
                    var.clone(),
                    FixDef { kind, params: params.clone(), body: (**body).clone() },
                ));
                let saved = self.bottomed;
                self.bottomed = false;
                let v = self.eval(t, body, env, d);
                let hit = self.bottomed;
                self.bottomed = saved || hit;
                self.fixes.pop();
                if hit {
                    // Only the side we seeded from is sound.
                    match kind {
                        FixKind::Min => Verdict { must: v.must, may: true },
                        FixKind::Max => Verdict { must: false, may: v.may },
                    }
                } else {
                    v
                }
            }

            Form::PropVar(name, args) => {
                let def = match self.fixes.iter().rev().find(|(n, _)| n == name) {
                    Some((_, def)) => def.clone(),
                    None => return Verdict::UNKNOWN,
                };
                let mut actual = Vec::new();
                for a in args {
                    match self.resolve(a, env) {
                        Some(n) => actual.push(n),
                        None => return Verdict::UNKNOWN,
                    }
                }
                if d == 0 {
                    self.bottomed = true;
                    return match def.kind {
                        FixKind::Min => Verdict::FALSE,
                        FixKind::Max => Verdict::TRUE,
                    };
                }
                let key = (t, name.clone(), actual.clone(), d);
                if let Some(v) = self.memo.get(&key) {
                    return *v;
                }
                // Provisional entry guards against re-entering the same state
                // at the same depth.
                self.memo.insert(key.clone(), match def.kind {
                    FixKind::Min => Verdict::FALSE,
                    FixKind::Max => Verdict::TRUE,
                });
                let mut e2 = env.clone();
                for (p, a) in def.params.iter().zip(actual.iter()) {
                    e2.insert(p.clone(), a.clone());
                }
                let v = self.eval(t, &def.body, &e2, d - 1);
                self.memo.insert(key, v);
                v
            }

            // ---- direct implementations, obligation C6 ----
            Form::DirectMayOutN(a, cont) => {
                let subj = match self.resolve(a, env) {
                    Some(n) => n,
                    None => return Verdict::UNKNOWN,
                };
                let steps = self.arena.out_steps(t);
                let mut acc = Verdict::FALSE;
                for (s, _payload, next) in steps {
                    if !self.arena.name_eq(&s, &subj) {
                        continue;
                    }
                    acc = acc.or(self.eval(next, cont, env, d));
                    if acc == Verdict::TRUE {
                        break;
                    }
                }
                acc
            }
            Form::DirectMayOut(cont) => {
                let steps = self.arena.out_steps(t);
                let mut acc = Verdict::FALSE;
                for (_s, _p, next) in steps {
                    acc = acc.or(self.eval(next, cont, env, d));
                    if acc == Verdict::TRUE {
                        break;
                    }
                }
                acc
            }
            Form::DirectElevation(ns, phi) => {
                // "P is exactly one message on a subject in ns with a
                // phi-payload", read off the term rather than the transitions.
                let cs = self.arena.comps(t).to_vec();
                if cs.len() != 1 {
                    return Verdict::FALSE;
                }
                match &cs[0] {
                    Comp::Send { subj, payload } => {
                        let subj = subj.clone();
                        let payload = *payload;
                        let vs = self.name_sat(&subj, ns, env, d);
                        if vs == Verdict::FALSE {
                            return vs;
                        }
                        vs.and(self.eval(payload, phi, env, d))
                    }
                    _ => Verdict::FALSE,
                }
            }
            Form::DirectActivity(ns, a, phi) => {
                let want = match self.resolve(a, env) {
                    Some(n) => n,
                    None => return Verdict::UNKNOWN,
                };
                let pendings = self.arena.in_steps(t);
                let mut acc = Verdict::FALSE;
                for p in pendings {
                    let vs = self.name_sat(&p.subj, ns, env, d);
                    if vs == Verdict::FALSE {
                        continue;
                    }
                    let next = match self.arena.instantiate_in(&p, &want) {
                        Some(n) => n,
                        None => continue,
                    };
                    acc = acc.or(vs.and(self.eval(next, phi, env, d)));
                    if acc == Verdict::TRUE {
                        break;
                    }
                }
                acc
            }
        }
    }
}

/// Extract the constraint a continuation places on a freshly received name.
///
/// This realises part (c) of the instantiation domain in Section 7.4: when the
/// continuation contains a conjunct `u : eta`, the received name must lie in
/// `eta`, so `eta`'s witnesses are a complete domain. Only conjunctions are
/// traversed — a disjunction or a negation places no obligation.
fn demanded_ns(f: &Form, var: &str) -> Option<NForm> {
    match f {
        Form::NameSat(NameExpr::Var(v), ns) if v == var => Some(ns.clone()),
        Form::And(a, b) => match (demanded_ns(a, var), demanded_ns(b, var)) {
            (Some(x), Some(y)) => Some(NForm::And(Box::new(x), Box::new(y))),
            (Some(x), None) => Some(x),
            (None, y) => y,
        },
        _ => None,
    }
}

//! `fw-conform` — the twelve conformance obligations, as a reusable suite.
//!
//! §14: "These are the specification's teeth." The suite is a library
//! rather than a test module so that it can be run against a second
//! implementation — the draft-0.1 `f1r3space` binary for `ob:conserv`, and
//! f1r3node's reduction for `ob:agree`.

use fw_arena::{Arena, Arrow, Bind, Budget, Comp, Form, FormId, Name, Ns, TermId};

/// A deterministic generator, so a failing case is reproducible from its
/// seed. Obligation `ob:sound` requires the generator to produce "terms
/// whose guards contain quotes and restricted names", which is what
/// `gen_guard` is for.
pub struct Gen {
    state: u64,
    /// Atoms available as free names.
    pub atoms: Vec<u32>,
}

impl Gen {
    pub fn new(seed: u64, a: &mut Arena, natoms: usize) -> Gen {
        let atoms = (0..natoms).map(|_| a.fresh_atom()).collect();
        Gen { state: seed.wrapping_mul(6364136223846793005).wrapping_add(1), atoms }
    }

    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.state >> 11
    }
    fn pick(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn any_atom(&mut self) -> u32 {
        let n = self.atoms.len();
        let i = self.pick(n);
        self.atoms[i]
    }

    pub fn gen_name(&mut self, a: &mut Arena, depth: u32, vars: u32) -> Name {
        match self.pick(if vars > 0 { 4 } else { 3 }) {
            0 => Name::Atom(self.any_atom()),
            1 if depth > 0 => {
                let t = self.gen_term(a, depth - 1, vars);
                a.quote(t)
            }
            2 => Name::Atom(self.any_atom()),
            3 => Name::Var(self.pick(vars as usize) as u32),
            _ => Name::Atom(self.any_atom()),
        }
    }

    /// A guard containing quotes and restricted names, per `ob:sound`.
    pub fn gen_guard(&mut self, a: &mut Arena, depth: u32, vars: u32) -> FormId {
        match self.pick(6) {
            0 => a.form(Form::True),
            1 => a.form(Form::False),
            2 => {
                let n = self.gen_name(a, depth, vars);
                let e = a.ns(Ns::NameNom(n.clone()));
                a.form(Form::NameAt(n, e))
            }
            3 => {
                let n = self.gen_name(a, depth, vars);
                let inner = self.gen_guard(a, depth.saturating_sub(1), vars);
                let e = a.ns(Ns::QuoteNs(inner));
                a.form(Form::NameAt(n, e))
            }
            4 => {
                let x = self.gen_guard(a, depth.saturating_sub(1), vars);
                let y = self.gen_guard(a, depth.saturating_sub(1), vars);
                a.form(Form::And(x, y))
            }
            _ => {
                let x = self.gen_guard(a, depth.saturating_sub(1), vars);
                a.form(Form::Not(x))
            }
        }
    }

    pub fn gen_term(&mut self, a: &mut Arena, depth: u32, vars: u32) -> TermId {
        if depth == 0 {
            return a.zero();
        }
        let n = 1 + self.pick(3);
        let mut comps = Vec::new();
        for _ in 0..n {
            match self.pick(5) {
                0 => {}
                1 => {
                    let subj = self.gen_name(a, depth - 1, vars);
                    let payload = self.gen_term(a, depth - 1, vars);
                    comps.push(Comp::Send { subj, payload });
                }
                2 => {
                    let nm = self.gen_name(a, depth - 1, vars);
                    comps.push(Comp::Drop(nm));
                }
                3 => {
                    let k = 1 + self.pick(2) as u32;
                    let binds: Vec<Bind> = (0..k)
                        .map(|_| Bind {
                            subj: self.gen_name(a, depth - 1, vars),
                            // The generator emits peeks too, so every
                            // canonicalisation obligation is exercised on
                            // guards that read without consuming.
                            peek: self.pick(4) == 0,
                        })
                        .collect();
                    let guard = self.gen_guard(a, depth - 1, vars + k);
                    let body = self.gen_term(a, depth - 1, vars + k);
                    let arrow =
                        if self.pick(2) == 0 { Arrow::Linear } else { Arrow::Persistent };
                    comps.push(Comp::Recv { arrow, binds, guard, body });
                }
                _ => {
                    let k = 1 + self.pick(3);
                    let fresh: Vec<u32> = (0..k).map(|_| a.fresh_atom()).collect();
                    let saved = self.atoms.clone();
                    self.atoms.extend(fresh.iter().cloned());
                    let body = self.gen_term(a, depth - 1, vars);
                    self.atoms = saved;
                    let scoped = a.new_scope(&fresh, body);
                    comps.extend(a.comps(scoped).iter().cloned());
                }
            }
        }
        a.mk(comps)
    }
}

/// The `ob:scope` witness, built directly:
/// `new k in ( for(y <- c where y : k)0 | d!(0) )`.
///
/// After N3 the message escapes the restriction — it uses no binder — but
/// the receipt must not, because `k` occurs inside its guard. An occurrence
/// function computed over terms alone drops the restriction entirely.
pub fn scope_witness(a: &mut Arena) -> (TermId, u32) {
    let k = a.fresh_atom();
    let c = a.fresh_atom();
    let d = a.fresh_atom();
    let e = a.ns(Ns::NameNom(Name::Atom(k)));
    let guard = a.form(Form::NameAt(Name::Var(0), e));
    let zero = a.zero();
    let recv = Comp::Recv {
        arrow: Arrow::Linear,
        binds: vec![Bind::consume(Name::Atom(c))],
        guard,
        body: zero,
    };
    let send = Comp::Send { subj: Name::Atom(d), payload: zero };
    let body = a.mk(vec![recv, send]);
    (a.new_scope(&[k], body), k)
}

/// The two terms of Proposition 10.3.
pub fn ungrounded_pair(a: &mut Arena) -> (TermId, TermId) {
    let c = a.fresh_atom();
    let t = a.form(Form::True);
    let m = a.form(Form::MayTau(t));
    let nm = a.form(Form::Not(m));
    let zero = a.zero();
    let mk = |a: &mut Arena, g: FormId| {
        let send = Comp::Send { subj: Name::Atom(c), payload: zero };
        let recv = Comp::Recv {
            arrow: Arrow::Linear,
            binds: vec![Bind::consume(Name::Atom(c))],
            guard: g,
            body: zero,
        };
        a.mk(vec![send, recv])
    };
    let p = mk(a, m);
    let q = mk(a, nm);
    (p, q)
}

/// Budgets used by `ob:mono`, ordered componentwise.
pub fn budget_ladder() -> Vec<Budget> {
    vec![
        Budget { steps: 1, depth: 0, size: 1, qdepth: 1, perms: 1 },
        Budget { steps: 4, depth: 1, size: 3, qdepth: 2, perms: 2 },
        Budget { steps: 32, depth: 3, size: 6, qdepth: 4, perms: 24 },
        Budget { steps: 256, depth: 6, size: 8, qdepth: 8, perms: 720 },
    ]
}

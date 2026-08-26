//! One arena for terms **and** formulae.
//!
//! Principle P1 of the development plan, and §4's N5 delta: "Formulae are
//! interned in the same arena as terms, so guard equality is an identifier
//! comparison, exactly as congruence is." That is not an optimisation — it
//! is what makes Decision 4.4 (guards compare syntactically) cheap, and
//! Decision 4.4 is what Q4 ratified.
//!
//! Everything is hash-consed in canonical form, so `P ≡ Q` is `TermId`
//! equality and `c ≡ c'` is `FormId` equality.

use std::collections::{BTreeSet, HashMap};

use crate::syntax::*;

// ─────────────────────────────── stored data ───────────────────────────────

#[derive(Clone, Debug)]
pub struct TermData {
    pub comps: Vec<Comp>,
    pub score: Score,
    /// False when N6's binder permutation was cut short by the `perms`
    /// budget: the term is *pseudo-canonical*, congruence below it is a
    /// sound approximation rather than exact. Reported, never silent.
    pub exact: bool,
    pub free_atoms: BTreeSet<u32>,
}

#[derive(Clone, Debug)]
pub struct FormData {
    pub form: Form,
    pub score: Score,
}

#[derive(Clone, Debug)]
pub struct NsData {
    pub ns: Ns,
    pub score: Score,
}

/// The budget. §12: `β = (steps, depth, size, qdepth, perms)`. No component
/// is added by this note.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Budget {
    pub steps: u64,
    pub depth: u32,
    pub size: u32,
    pub qdepth: u32,
    pub perms: u64,
}

impl Default for Budget {
    fn default() -> Self {
        Budget { steps: 256, depth: 8, size: 8, qdepth: 8, perms: 720 }
    }
}

impl Budget {
    /// Componentwise `β ≤ β'` — the hypothesis of Obligation `ob:mono`.
    pub fn le(&self, other: &Budget) -> bool {
        self.steps <= other.steps
            && self.depth <= other.depth
            && self.size <= other.size
            && self.qdepth <= other.qdepth
            && self.perms <= other.perms
    }
}

// ─────────────────────────────── the arena ─────────────────────────────────

pub struct Arena {
    terms: Vec<TermData>,
    tmap: HashMap<Vec<Comp>, TermId>,
    forms: Vec<FormData>,
    fmap: HashMap<Form, FormId>,
    nss: Vec<NsData>,
    nmap: HashMap<Ns, NsId>,
    next_atom: u32,
    /// N6's permutation bound. Terms whose binder block exceeds it are
    /// flagged pseudo-canonical rather than answered wrong.
    pub perms: u64,
    /// Count of terms that went pseudo-canonical, for reporting.
    pub inexact_count: u64,
}

impl Default for Arena {
    fn default() -> Self {
        Arena::new()
    }
}

impl Arena {
    pub fn new() -> Arena {
        let mut a = Arena {
            terms: Vec::new(),
            tmap: HashMap::new(),
            forms: Vec::new(),
            fmap: HashMap::new(),
            nss: Vec::new(),
            nmap: HashMap::new(),
            next_atom: 0,
            perms: Budget::default().perms,
            inexact_count: 0,
        };
        // TermId 0 is always `0`, the null process.
        let z = a.intern_term(Vec::new(), true);
        debug_assert_eq!(z, 0);
        a
    }

    // ── accessors ──────────────────────────────────────────────────────────

    pub fn zero(&self) -> TermId {
        0
    }
    pub fn get(&self, t: TermId) -> &TermData {
        &self.terms[t as usize]
    }
    pub fn comps(&self, t: TermId) -> &[Comp] {
        &self.terms[t as usize].comps
    }
    pub fn is_zero(&self, t: TermId) -> bool {
        self.terms[t as usize].comps.is_empty()
    }
    pub fn num_comps(&self, t: TermId) -> usize {
        self.terms[t as usize].comps.len()
    }
    pub fn is_exact(&self, t: TermId) -> bool {
        self.terms[t as usize].exact
    }
    pub fn free_atoms(&self, t: TermId) -> &BTreeSet<u32> {
        &self.terms[t as usize].free_atoms
    }
    pub fn form_of(&self, f: FormId) -> &Form {
        &self.forms[f as usize].form
    }
    pub fn ns_of(&self, n: NsId) -> &Ns {
        &self.nss[n as usize].ns
    }
    pub fn fresh_atom(&mut self) -> u32 {
        let a = self.next_atom;
        self.next_atom += 1;
        a
    }

    // ── interning ──────────────────────────────────────────────────────────

    fn intern_term(&mut self, comps: Vec<Comp>, exact: bool) -> TermId {
        if let Some(&id) = self.tmap.get(&comps) {
            // An existing entry may have been created exactly; a later
            // inexact construction of the same canonical form does not make
            // the stored form less canonical.
            if !exact {
                self.terms[id as usize].exact = false;
            }
            return id;
        }
        let score = self.score_term(&comps);
        let mut free = BTreeSet::new();
        for c in &comps {
            self.comp_free_atoms(c, &mut free);
        }
        if !exact {
            self.inexact_count += 1;
        }
        let id = self.terms.len() as TermId;
        self.terms.push(TermData { comps: comps.clone(), score, exact, free_atoms: free });
        self.tmap.insert(comps, id);
        id
    }

    pub fn form(&mut self, f: Form) -> FormId {
        if let Some(&id) = self.fmap.get(&f) {
            return id;
        }
        let score = self.score_form(&f);
        let id = self.forms.len() as FormId;
        self.forms.push(FormData { form: f.clone(), score });
        self.fmap.insert(f, id);
        id
    }

    pub fn ns(&mut self, n: Ns) -> NsId {
        if let Some(&id) = self.nmap.get(&n) {
            return id;
        }
        let score = self.score_ns(&n);
        let id = self.nss.len() as NsId;
        self.nss.push(NsData { ns: n.clone(), score });
        self.nmap.insert(n, id);
        id
    }

    // ── construction, with N1-N5 applied ───────────────────────────────────

    /// Build a term from raw components. Applies N1 (reflection), the
    /// degenerate-`new` cases, N2 (the component multiset) and N5 (the
    /// order). N3 and N6 are applied by [`Arena::new_scope`], which is the
    /// only place a binder block is introduced.
    pub fn mk(&mut self, raw: Vec<Comp>) -> TermId {
        let mut out: Vec<Comp> = Vec::new();
        let mut exact = true;
        let mut work = raw;
        while let Some(c) = work.pop() {
            match c {
                // N1: `*@P → P`. The drop of a quoted process is that
                // process, so its components splice in.
                Comp::Drop(Name::Quote(t)) => {
                    exact &= self.terms[t as usize].exact;
                    work.extend(self.terms[t as usize].comps.iter().cloned());
                }
                // An empty binder block binds nothing.
                Comp::New { count: 0, body } => {
                    exact &= self.terms[body as usize].exact;
                    work.extend(self.terms[body as usize].comps.iter().cloned());
                }
                // `new u in 0` is `0`.
                Comp::New { body, .. } if self.is_zero(body) => {}
                other => out.push(other),
            }
        }
        for c in &out {
            exact &= self.comp_exact(c);
        }
        // N5: total order on components; N2 keeps multiplicity.
        out.sort_by(|a, b| self.score_comp(a).cmp(&self.score_comp(b)));
        self.intern_term(out, exact)
    }

    fn comp_exact(&self, c: &Comp) -> bool {
        match c {
            Comp::Send { subj, payload } => self.name_exact(subj) && self.is_exact(*payload),
            Comp::Recv { binds, body, .. } => {
                binds.iter().all(|b| self.name_exact(&b.subj)) && self.is_exact(*body)
            }
            Comp::Drop(n) => self.name_exact(n),
            Comp::New { body, .. } => self.is_exact(*body),
        }
    }

    fn name_exact(&self, n: &Name) -> bool {
        match n {
            Name::Quote(t) => self.is_exact(*t),
            _ => true,
        }
    }

    /// As [`Arena::mk`], but the result is flagged pseudo-canonical.
    /// Used by N6 when the `perms` budget is exhausted.
    pub(crate) fn mk_inexact(&mut self, raw: Vec<Comp>) -> TermId {
        let id = self.mk(raw);
        self.terms[id as usize].exact = false;
        self.inexact_count += 1;
        id
    }

    pub fn par(&mut self, parts: &[TermId]) -> TermId {
        let mut comps = Vec::new();
        for &p in parts {
            comps.extend(self.comps(p).iter().cloned());
        }
        self.mk(comps)
    }

    /// N1's other half: `@(*x) → x`.
    pub fn quote(&mut self, t: TermId) -> Name {
        let comps = self.comps(t);
        if comps.len() == 1 {
            if let Comp::Drop(n) = &comps[0] {
                return n.clone();
            }
        }
        Name::Quote(t)
    }

    pub fn send(&mut self, subj: Name, payload: TermId) -> TermId {
        self.mk(vec![Comp::Send { subj, payload }])
    }

    pub fn drop_name(&mut self, n: Name) -> TermId {
        self.mk(vec![Comp::Drop(n)])
    }

    pub fn recv(&mut self, arrow: Arrow, binds: Vec<Bind>, guard: FormId, body: TermId) -> TermId {
        self.mk(vec![Comp::Recv { arrow, binds, guard, body }])
    }

    // ── scoring ────────────────────────────────────────────────────────────

    pub fn score_term(&self, comps: &[Comp]) -> Score {
        let mut s = vec![S_TERM, comps.len() as i64];
        for c in comps {
            s.extend(self.score_comp(c));
        }
        s.push(S_END);
        s
    }

    pub fn term_score(&self, t: TermId) -> &Score {
        &self.terms[t as usize].score
    }

    fn score_comp(&self, c: &Comp) -> Score {
        match c {
            Comp::Send { subj, payload } => {
                let mut s = vec![S_SEND];
                s.extend(self.score_name(subj));
                s.extend(self.terms[*payload as usize].score.iter().cloned());
                s.push(S_END);
                s
            }
            Comp::Recv { arrow, binds, guard, body } => {
                let mut s =
                    vec![S_RECV, if arrow.is_linear() { 0 } else { 1 }, binds.len() as i64];
                for b in binds {
                    // The peek flag scores before the subject, so a peek and
                    // a consume on one channel are never congruent.
                    s.push(if b.peek { 1 } else { 0 });
                    s.extend(self.score_name(&b.subj));
                }
                s.extend(self.forms[*guard as usize].score.iter().cloned());
                s.extend(self.terms[*body as usize].score.iter().cloned());
                s.push(S_END);
                s
            }
            Comp::Drop(n) => {
                let mut s = vec![S_DROP];
                s.extend(self.score_name(n));
                s.push(S_END);
                s
            }
            Comp::New { count, body } => {
                let mut s = vec![S_NEW, *count as i64];
                s.extend(self.terms[*body as usize].score.iter().cloned());
                s.push(S_END);
                s
            }
        }
    }

    fn score_name(&self, n: &Name) -> Score {
        match n {
            Name::Quote(t) => {
                let mut s = vec![S_QUOTE];
                s.extend(self.terms[*t as usize].score.iter().cloned());
                s.push(S_END);
                s
            }
            Name::Atom(a) => vec![S_ATOM, *a as i64, S_END],
            Name::Bound { depth, idx } => vec![S_BOUND, *depth as i64, *idx as i64, S_END],
            Name::Var(i) => vec![S_VAR, *i as i64, S_END],
        }
    }

    fn score_form(&self, f: &Form) -> Score {
        let mut s = Vec::new();
        let tag = |k: i64| 30 + k;
        match f {
            Form::True => s.push(tag(0)),
            Form::False => s.push(tag(1)),
            Form::Not(a) => {
                s.push(tag(2));
                s.extend(self.forms[*a as usize].score.iter().cloned());
            }
            Form::And(a, b) => {
                s.push(tag(3));
                s.extend(self.forms[*a as usize].score.iter().cloned());
                s.extend(self.forms[*b as usize].score.iter().cloned());
            }
            Form::Or(a, b) => {
                s.push(tag(4));
                s.extend(self.forms[*a as usize].score.iter().cloned());
                s.extend(self.forms[*b as usize].score.iter().cloned());
            }
            Form::Imp(a, b) => {
                s.push(tag(5));
                s.extend(self.forms[*a as usize].score.iter().cloned());
                s.extend(self.forms[*b as usize].score.iter().cloned());
            }
            Form::Zero => s.push(tag(6)),
            Form::Par(a, b) => {
                s.push(tag(7));
                s.extend(self.forms[*a as usize].score.iter().cloned());
                s.extend(self.forms[*b as usize].score.iter().cloned());
            }
            Form::Count(c, k) => {
                s.push(tag(8));
                s.push(*c as i64);
                s.push(*k as i64);
            }
            Form::NameAt(n, e) => {
                s.push(tag(9));
                s.extend(self.score_name(n));
                s.extend(self.nss[*e as usize].score.iter().cloned());
            }
            Form::StarNs(e) => {
                s.push(tag(10));
                s.extend(self.nss[*e as usize].score.iter().cloned());
            }
            Form::Nominal(t) => {
                s.push(tag(11));
                s.extend(self.terms[*t as usize].score.iter().cloned());
            }
            Form::MayTau(a) => {
                s.push(tag(12));
                s.extend(self.forms[*a as usize].score.iter().cloned());
            }
            Form::Ev(a) => {
                s.push(tag(13));
                s.extend(self.forms[*a as usize].score.iter().cloned());
            }
            Form::FreeAtom(n) => {
                s.push(tag(14));
                s.extend(self.score_name(n));
            }
        }
        s.push(S_END);
        s
    }

    fn score_ns(&self, n: &Ns) -> Score {
        let mut s = Vec::new();
        let tag = |k: i64| 60 + k;
        match n {
            Ns::TopN => s.push(tag(0)),
            Ns::BotN => s.push(tag(1)),
            Ns::NotN(a) => {
                s.push(tag(2));
                s.extend(self.nss[*a as usize].score.iter().cloned());
            }
            Ns::AndN(a, b) => {
                s.push(tag(3));
                s.extend(self.nss[*a as usize].score.iter().cloned());
                s.extend(self.nss[*b as usize].score.iter().cloned());
            }
            Ns::OrN(a, b) => {
                s.push(tag(4));
                s.extend(self.nss[*a as usize].score.iter().cloned());
                s.extend(self.nss[*b as usize].score.iter().cloned());
            }
            Ns::QuoteNs(f) => {
                s.push(tag(5));
                s.extend(self.forms[*f as usize].score.iter().cloned());
            }
            Ns::NameNom(nm) => {
                s.push(tag(6));
                s.extend(self.score_name(nm));
            }
        }
        s.push(S_END);
        s
    }

    // ── free atoms, recursing into guards (the §4 N3 delta) ────────────────

    fn comp_free_atoms(&self, c: &Comp, out: &mut BTreeSet<u32>) {
        match c {
            Comp::Send { subj, payload } => {
                self.name_free_atoms(subj, out);
                out.extend(self.terms[*payload as usize].free_atoms.iter().cloned());
            }
            Comp::Recv { binds, guard, body, .. } => {
                for b in binds {
                    self.name_free_atoms(&b.subj, out);
                }
                // A name occurring only inside a guard is a real
                // occurrence — Obligation `ob:scope`. The naive occurrence
                // function is computed over terms, and a guard is not a
                // term; this is the line that makes it one.
                self.form_free_atoms(*guard, out);
                out.extend(self.terms[*body as usize].free_atoms.iter().cloned());
            }
            Comp::Drop(n) => self.name_free_atoms(n, out),
            Comp::New { body, .. } => {
                out.extend(self.terms[*body as usize].free_atoms.iter().cloned())
            }
        }
    }

    fn name_free_atoms(&self, n: &Name, out: &mut BTreeSet<u32>) {
        match n {
            Name::Atom(a) => {
                out.insert(*a);
            }
            Name::Quote(t) => out.extend(self.terms[*t as usize].free_atoms.iter().cloned()),
            _ => {}
        }
    }

    pub fn form_free_atoms(&self, f: FormId, out: &mut BTreeSet<u32>) {
        match self.form_of(f).clone() {
            Form::True | Form::False | Form::Zero | Form::Count(_, _) => {}
            Form::Not(a) | Form::MayTau(a) | Form::Ev(a) => self.form_free_atoms(a, out),
            Form::And(a, b) | Form::Or(a, b) | Form::Imp(a, b) | Form::Par(a, b) => {
                self.form_free_atoms(a, out);
                self.form_free_atoms(b, out);
            }
            Form::NameAt(n, e) => {
                self.name_free_atoms(&n, out);
                self.ns_free_atoms(e, out);
            }
            Form::StarNs(e) => self.ns_free_atoms(e, out),
            Form::Nominal(t) => out.extend(self.terms[t as usize].free_atoms.iter().cloned()),
            Form::FreeAtom(n) => self.name_free_atoms(&n, out),
        }
    }

    pub fn ns_free_atoms(&self, e: NsId, out: &mut BTreeSet<u32>) {
        match self.ns_of(e).clone() {
            Ns::TopN | Ns::BotN => {}
            Ns::NotN(a) => self.ns_free_atoms(a, out),
            Ns::AndN(a, b) | Ns::OrN(a, b) => {
                self.ns_free_atoms(a, out);
                self.ns_free_atoms(b, out);
            }
            Ns::QuoteNs(f) => self.form_free_atoms(f, out),
            Ns::NameNom(n) => self.name_free_atoms(&n, out),
        }
    }
}

//! Walkers over the two binding structures, and the construction of a
//! `new` scope.
//!
//! One generic name-mapping walker serves abstraction, N6's binder
//! permutation, scope opening and receipt instantiation. Every walker
//! descends into **guards and namespaces** as well as terms; that is the
//! §4 N3 delta, and forgetting it is the bug Obligation `ob:scope` pins.

use std::collections::BTreeSet;

use crate::arena::Arena;
use crate::syntax::*;

/// A rewriting of names, aware of how many binders of each kind the walk
/// has crossed. Returning `None` means "no change; keep descending".
pub trait NameMap {
    fn map(&mut self, n: &Name, dnew: u32, dvar: u32) -> Option<Name>;
}

struct AbstractAtoms<'a> {
    atoms: &'a [u32],
}
impl<'a> NameMap for AbstractAtoms<'a> {
    fn map(&mut self, n: &Name, dnew: u32, _dvar: u32) -> Option<Name> {
        if let Name::Atom(a) = n {
            if let Some(i) = self.atoms.iter().position(|x| x == a) {
                return Some(Name::Bound { depth: dnew, idx: i as u32 });
            }
        }
        None
    }
}

struct PermuteBound {
    perm: Vec<u32>,
}
impl NameMap for PermuteBound {
    fn map(&mut self, n: &Name, dnew: u32, _dvar: u32) -> Option<Name> {
        if let Name::Bound { depth, idx } = n {
            if *depth == dnew {
                return Some(Name::Bound { depth: *depth, idx: self.perm[*idx as usize] });
            }
        }
        None
    }
}

struct OpenNew {
    fresh: Vec<u32>,
}
impl NameMap for OpenNew {
    fn map(&mut self, n: &Name, dnew: u32, _dvar: u32) -> Option<Name> {
        if let Name::Bound { depth, idx } = n {
            if *depth == dnew {
                return Some(Name::Atom(self.fresh[*idx as usize]));
            }
        }
        None
    }
}

struct InstVars {
    args: Vec<Name>,
}
impl NameMap for InstVars {
    fn map(&mut self, n: &Name, _dnew: u32, dvar: u32) -> Option<Name> {
        if let Name::Var(i) = n {
            let k = self.args.len() as u32;
            if *i >= dvar && *i < dvar + k {
                return Some(self.args[(*i - dvar) as usize].clone());
            }
            if *i >= dvar + k {
                return Some(Name::Var(*i - k));
            }
        }
        None
    }
}

impl Arena {
    // ── the generic mapping walker ─────────────────────────────────────────

    fn map_name<M: NameMap>(&mut self, n: &Name, m: &mut M, dnew: u32, dvar: u32) -> Name {
        if let Some(n2) = m.map(n, dnew, dvar) {
            return n2;
        }
        match n {
            Name::Quote(t) => {
                let t2 = self.map_term(*t, m, dnew, dvar);
                self.quote(t2)
            }
            other => other.clone(),
        }
    }

    fn map_term<M: NameMap>(&mut self, t: TermId, m: &mut M, dnew: u32, dvar: u32) -> TermId {
        let comps = self.comps(t).to_vec();
        let mut out = Vec::with_capacity(comps.len());
        for c in comps {
            out.push(match c {
                Comp::Send { subj, payload } => Comp::Send {
                    subj: self.map_name(&subj, m, dnew, dvar),
                    payload: self.map_term(payload, m, dnew, dvar),
                },
                Comp::Recv { arrow, binds, guard, body } => {
                    // Subjects are *not* in the binder's scope (Definition
                    // 3.2); the guard and the body both are.
                    let binds2: Vec<Bind> = binds
                        .iter()
                        .map(|b| Bind { subj: self.map_name(&b.subj, m, dnew, dvar), peek: b.peek })
                        .collect();
                    let k = binds.len() as u32;
                    let guard2 = self.map_form(guard, m, dnew, dvar + k);
                    let body2 = self.map_term(body, m, dnew, dvar + k);
                    Comp::Recv { arrow, binds: binds2, guard: guard2, body: body2 }
                }
                Comp::Drop(n) => Comp::Drop(self.map_name(&n, m, dnew, dvar)),
                Comp::New { count, body } => {
                    Comp::New { count, body: self.map_term(body, m, dnew + 1, dvar) }
                }
            });
        }
        self.mk(out)
    }

    fn map_form<M: NameMap>(&mut self, f: FormId, m: &mut M, dnew: u32, dvar: u32) -> FormId {
        let form = self.form_of(f).clone();
        let out = match form {
            Form::True | Form::False | Form::Zero | Form::Count(_, _) => return f,
            Form::Not(a) => Form::Not(self.map_form(a, m, dnew, dvar)),
            Form::MayTau(a) => Form::MayTau(self.map_form(a, m, dnew, dvar)),
            Form::Ev(a) => Form::Ev(self.map_form(a, m, dnew, dvar)),
            Form::And(a, b) => Form::And(
                self.map_form(a, m, dnew, dvar),
                self.map_form(b, m, dnew, dvar),
            ),
            Form::Or(a, b) => {
                Form::Or(self.map_form(a, m, dnew, dvar), self.map_form(b, m, dnew, dvar))
            }
            Form::Imp(a, b) => {
                Form::Imp(self.map_form(a, m, dnew, dvar), self.map_form(b, m, dnew, dvar))
            }
            Form::Par(a, b) => {
                Form::Par(self.map_form(a, m, dnew, dvar), self.map_form(b, m, dnew, dvar))
            }
            Form::NameAt(n, e) => Form::NameAt(
                self.map_name(&n, m, dnew, dvar),
                self.map_ns(e, m, dnew, dvar),
            ),
            Form::StarNs(e) => Form::StarNs(self.map_ns(e, m, dnew, dvar)),
            Form::Nominal(t) => Form::Nominal(self.map_term(t, m, dnew, dvar)),
            Form::FreeAtom(n) => Form::FreeAtom(self.map_name(&n, m, dnew, dvar)),
        };
        self.form(out)
    }

    fn map_ns<M: NameMap>(&mut self, e: NsId, m: &mut M, dnew: u32, dvar: u32) -> NsId {
        let ns = self.ns_of(e).clone();
        let out = match ns {
            Ns::TopN | Ns::BotN => return e,
            Ns::NotN(a) => Ns::NotN(self.map_ns(a, m, dnew, dvar)),
            Ns::AndN(a, b) => {
                Ns::AndN(self.map_ns(a, m, dnew, dvar), self.map_ns(b, m, dnew, dvar))
            }
            Ns::OrN(a, b) => {
                Ns::OrN(self.map_ns(a, m, dnew, dvar), self.map_ns(b, m, dnew, dvar))
            }
            Ns::QuoteNs(f) => Ns::QuoteNs(self.map_form(f, m, dnew, dvar)),
            Ns::NameNom(n) => Ns::NameNom(self.map_name(&n, m, dnew, dvar)),
        };
        self.ns(out)
    }

    // ── occurrence of a binder block, guards included ──────────────────────

    /// Which positions of the `dnew`-th enclosing binder block occur in
    /// `t`. Descends into guards: `new a in ( for(y <- x where y : a)P | R )`
    /// must not have the restriction pushed inside `R`.
    pub fn uses_bound(&self, t: TermId, dnew: u32, out: &mut BTreeSet<u32>) {
        for c in self.comps(t) {
            self.comp_uses_bound(c, dnew, out);
        }
    }

    fn comp_uses_bound(&self, c: &Comp, dnew: u32, out: &mut BTreeSet<u32>) {
        match c {
            Comp::Send { subj, payload } => {
                self.name_uses_bound(subj, dnew, out);
                self.uses_bound(*payload, dnew, out);
            }
            Comp::Recv { binds, guard, body, .. } => {
                for b in binds {
                    self.name_uses_bound(&b.subj, dnew, out);
                }
                self.form_uses_bound(*guard, dnew, out);
                self.uses_bound(*body, dnew, out);
            }
            Comp::Drop(n) => self.name_uses_bound(n, dnew, out),
            Comp::New { body, .. } => self.uses_bound(*body, dnew + 1, out),
        }
    }

    fn name_uses_bound(&self, n: &Name, dnew: u32, out: &mut BTreeSet<u32>) {
        match n {
            Name::Bound { depth, idx } if *depth == dnew => {
                out.insert(*idx);
            }
            Name::Quote(t) => self.uses_bound(*t, dnew, out),
            _ => {}
        }
    }

    fn form_uses_bound(&self, f: FormId, dnew: u32, out: &mut BTreeSet<u32>) {
        match self.form_of(f).clone() {
            Form::True | Form::False | Form::Zero | Form::Count(_, _) => {}
            Form::Not(a) | Form::MayTau(a) | Form::Ev(a) => self.form_uses_bound(a, dnew, out),
            Form::And(a, b) | Form::Or(a, b) | Form::Imp(a, b) | Form::Par(a, b) => {
                self.form_uses_bound(a, dnew, out);
                self.form_uses_bound(b, dnew, out);
            }
            Form::NameAt(n, e) => {
                self.name_uses_bound(&n, dnew, out);
                self.ns_uses_bound(e, dnew, out);
            }
            Form::StarNs(e) => self.ns_uses_bound(e, dnew, out),
            Form::Nominal(t) => self.uses_bound(t, dnew, out),
            Form::FreeAtom(n) => self.name_uses_bound(&n, dnew, out),
        }
    }

    fn ns_uses_bound(&self, e: NsId, dnew: u32, out: &mut BTreeSet<u32>) {
        match self.ns_of(e).clone() {
            Ns::TopN | Ns::BotN => {}
            Ns::NotN(a) => self.ns_uses_bound(a, dnew, out),
            Ns::AndN(a, b) | Ns::OrN(a, b) => {
                self.ns_uses_bound(a, dnew, out);
                self.ns_uses_bound(b, dnew, out);
            }
            Ns::QuoteNs(f) => self.form_uses_bound(f, dnew, out),
            Ns::NameNom(n) => self.name_uses_bound(&n, dnew, out),
        }
    }

    // ── N3 + N6: building a `new` scope ────────────────────────────────────

    /// `new a1..ak in body`, where the `ai` are currently free atoms of
    /// `body`. Applies N3 (scope minimisation, including splitting the
    /// restriction across the connected components of the binder-sharing
    /// graph) and N6 (canonical permutation of each surviving block).
    pub fn new_scope(&mut self, atoms: &[u32], body: TermId) -> TermId {
        if atoms.is_empty() {
            return body;
        }
        let abstracted = {
            let mut m = AbstractAtoms { atoms };
            self.map_term(body, &mut m, 0, 0)
        };

        // Which binders does each top-level component use?
        let comps = self.comps(abstracted).to_vec();
        let uses: Vec<BTreeSet<u32>> = comps
            .iter()
            .map(|c| {
                let mut s = BTreeSet::new();
                self.comp_uses_bound(c, 0, &mut s);
                s
            })
            .collect();

        // N3: connected components of the binder-sharing graph. A
        // component using no binder escapes the restriction entirely; a
        // binder used by nothing is dropped.
        let groups = connected_groups(&uses);

        let mut outside: Vec<Comp> = Vec::new();
        for (i, c) in comps.iter().enumerate() {
            if uses[i].is_empty() {
                outside.push(c.clone());
            }
        }

        let mut result: Vec<Comp> = outside;
        for group in groups {
            let mut used: BTreeSet<u32> = BTreeSet::new();
            for &i in &group {
                used.extend(uses[i].iter().cloned());
            }
            let used: Vec<u32> = used.into_iter().collect();
            let k = used.len() as u32;

            // Renumber the surviving binders densely, 0..k.
            let mut dense = vec![0u32; atoms.len()];
            for (newi, &old) in used.iter().enumerate() {
                dense[old as usize] = newi as u32;
            }
            let group_body = {
                let cs: Vec<Comp> = group.iter().map(|&i| comps[i].clone()).collect();
                self.mk(cs)
            };
            let renumbered = {
                let mut m = PermuteBound { perm: dense };
                self.map_term(group_body, &mut m, 0, 0)
            };

            let (chosen, exact) = self.canonicalise_binders(renumbered, k);
            let _ = exact; // recorded on the interned term below
            result.push(Comp::New { count: k, body: chosen });
        }
        self.mk(result)
    }

    /// N6. The node's normaliser assigns de Bruijn levels in *declaration*
    /// order, so its normal form is strictly finer than structural
    /// congruence — by exactly permutation of restriction binders. This
    /// closes that gap by choosing the least-scoring permutation.
    ///
    /// When `k!` exceeds the `perms` budget the term is flagged
    /// *pseudo-canonical* rather than silently answered wrong. This is the
    /// standing incompleteness the development plan proposes to remove by
    /// moving to a binder-aware equational engine.
    fn canonicalise_binders(&mut self, body: TermId, k: u32) -> (TermId, bool) {
        if k <= 1 {
            return (body, true);
        }
        let fact: u64 = (1..=k as u64).product();
        if fact > self.perms {
            // Budget exceeded: keep the term as built and mark it.
            let comps = self.comps(body).to_vec();
            let id = self.mk_inexact(comps);
            return (id, false);
        }
        let mut perm: Vec<u32> = (0..k).collect();
        let mut best = body;
        let mut best_score = self.term_score(body).clone();
        while next_permutation(&mut perm) {
            let cand = {
                let mut m = PermuteBound { perm: perm.clone() };
                self.map_term(body, &mut m, 0, 0)
            };
            let s = self.term_score(cand).clone();
            if s < best_score {
                best_score = s;
                best = cand;
            }
        }
        (best, true)
    }

    // ── reduction-side substitutions ───────────────────────────────────────

    /// Open the outermost binder block of a `new` component, replacing its
    /// bound names by fresh atoms. Returns the opened body and the atoms.
    pub fn open_new(&mut self, count: u32, body: TermId) -> (TermId, Vec<u32>) {
        let fresh: Vec<u32> = (0..count).map(|_| self.fresh_atom()).collect();
        let opened = {
            let mut m = OpenNew { fresh: fresh.clone() };
            self.map_term(body, &mut m, 0, 0)
        };
        (opened, fresh)
    }

    /// Re-abstract a set of atoms into a `new`, used when a reduction under
    /// a restriction is lifted back out.
    pub fn seal(&mut self, t: TermId, atoms: &[u32]) -> TermId {
        self.new_scope(atoms, t)
    }

    /// Instantiate a receipt's pattern variables with the received names.
    /// `args[i]` replaces `Var(i)`; deeper variables shift down.
    pub fn inst_vars(&mut self, t: TermId, args: &[Name]) -> TermId {
        if args.is_empty() {
            return t;
        }
        let mut m = InstVars { args: args.to_vec() };
        self.map_term(t, &mut m, 0, 0)
    }

    /// The same instantiation, applied to a guard. §5, Definition 5.3: the
    /// premise of (comm) is `Redex(r, σ) ⊨ cσ`, so the guard is closed by
    /// the very substitution the communication performs.
    pub fn inst_vars_form(&mut self, f: FormId, args: &[Name]) -> FormId {
        if args.is_empty() {
            return f;
        }
        let mut m = InstVars { args: args.to_vec() };
        self.map_form(f, &mut m, 0, 0)
    }
}

// ─────────────────────────────── helpers ───────────────────────────────────

/// Connected components of the binder-sharing graph over component indices.
fn connected_groups(uses: &[BTreeSet<u32>]) -> Vec<Vec<usize>> {
    let n = uses.len();
    let mut parent: Vec<usize> = (0..n).collect();
    fn find(p: &mut Vec<usize>, x: usize) -> usize {
        if p[x] != x {
            let r = find(p, p[x]);
            p[x] = r;
        }
        p[x]
    }
    for i in 0..n {
        if uses[i].is_empty() {
            continue;
        }
        for j in (i + 1)..n {
            if uses[j].is_empty() {
                continue;
            }
            if uses[i].intersection(&uses[j]).next().is_some() {
                let (a, b) = (find(&mut parent, i), find(&mut parent, j));
                if a != b {
                    parent[a] = b;
                }
            }
        }
    }
    let mut out: Vec<(usize, Vec<usize>)> = Vec::new();
    for i in 0..n {
        if uses[i].is_empty() {
            continue;
        }
        let r = find(&mut parent, i);
        if let Some(e) = out.iter_mut().find(|(k, _)| *k == r) {
            e.1.push(i);
        } else {
            out.push((r, vec![i]));
        }
    }
    out.into_iter().map(|(_, v)| v).collect()
}

/// Next permutation in lexicographic order; false when the last is reached.
fn next_permutation(a: &mut [u32]) -> bool {
    if a.len() < 2 {
        return false;
    }
    let mut i = a.len() - 1;
    while i > 0 && a[i - 1] >= a[i] {
        i -= 1;
    }
    if i == 0 {
        return false;
    }
    let mut j = a.len() - 1;
    while a[j] <= a[i - 1] {
        j -= 1;
    }
    a.swap(i - 1, j);
    a[i..].reverse();
    true
}

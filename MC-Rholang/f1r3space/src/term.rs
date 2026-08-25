//! Term representation and canonicalisation.
//!
//! Implements Sections 2-6 of the semantics note. Terms are hash-consed in an
//! [`Arena`]; every interned term is canonical, so structural congruence is
//! `TermId` equality (Theorem 6.1) whenever canonicalisation was exact.
//!
//! Binders use two independent de Bruijn schemes:
//!
//! * `Name::Var(i)` — receipt-bound name variables. Inside a receipt binding
//!   `k` names, `Var(0..k)` are its own binders and `Var(k+j)` reaches outward.
//! * `Name::Nu(i)` — restriction-bound names. Inside `New { count, body }`,
//!   `Nu(0..count)` are its binders and `Nu(count+j)` reaches outward.
//!
//! `Name::Atom(id)` is a *revealed* unforgeable name: globally unique and free.
//! Atoms are produced by [`Arena::reveal`] and consumed by [`Arena::seal`].
//!
//! A quoted process sits at the *same* binder depth as its context: `@P` may
//! mention names bound outside it. Every traversal below respects that.

use crate::score::{score, ScoreTree};
use std::collections::{HashMap, HashSet};

pub type TermId = u32;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Name {
    /// Quoted process. Never wraps a bare `*x` — N1 removes that.
    Quote(TermId),
    /// Receipt-bound name variable (de Bruijn index).
    Var(u32),
    /// Restriction-bound name (de Bruijn index).
    Nu(u32),
    /// Revealed unforgeable name.
    Atom(u32),
}

impl Name {
    pub fn is_unforgeable(&self) -> bool {
        matches!(self, Name::Atom(_) | Name::Nu(_))
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Comp {
    Send {
        subj: Name,
        payload: TermId,
    },
    /// `for(Var(0) <- subjs[0] & ... )body`. Persistence is a property of the
    /// whole receipt (semantics note, Section 2.1).
    Recv {
        persistent: bool,
        subjs: Vec<Name>,
        body: TermId,
    },
    Drop(Name),
    New {
        count: u32,
        body: TermId,
    },
}

#[derive(Clone, Debug)]
pub struct TermData {
    pub comps: Vec<Comp>,
    pub score: ScoreTree,
    /// False when some `New` exceeded the permutation budget in N6, so the
    /// term is only *pseudo*-canonical and `TermId` equality under-approximates
    /// congruence. Semantics note, Section 6.2.
    pub exact: bool,
}

/// Operations on restriction indices, applied by one shared traversal.
enum NuOp {
    Shift { delta: i32, cutoff: u32 },
    Remap { count: u32, map: Vec<Option<u32>>, newcount: u32 },
    Perm { count: u32, perm: Vec<u32> },
    ToAtom { count: u32, atoms: Vec<u32> },
}

/// Operations on receipt-bound variable indices.
enum VarOp {
    Subst { count: u32, args: Vec<Name> },
}

pub struct Arena {
    data: Vec<TermData>,
    map: HashMap<Vec<Comp>, TermId>,
    next_atom: u32,
    /// N6 permutation budget: a `New` binding `k` names is canonicalised
    /// exactly when `k! <= perm_budget`.
    pub perm_budget: u64,
}

impl Default for Arena {
    fn default() -> Self {
        Arena::new()
    }
}

impl Arena {
    pub fn new() -> Arena {
        let mut a = Arena {
            data: Vec::new(),
            map: HashMap::new(),
            next_atom: 0,
            perm_budget: 5040,
        };
        // Term 0 is always the null process.
        let z = a.intern(Vec::new(), true);
        debug_assert_eq!(z, 0);
        a
    }

    pub fn zero(&self) -> TermId {
        0
    }

    pub fn get(&self, t: TermId) -> &TermData {
        &self.data[t as usize]
    }

    pub fn comps(&self, t: TermId) -> &[Comp] {
        &self.data[t as usize].comps
    }

    pub fn is_zero(&self, t: TermId) -> bool {
        self.data[t as usize].comps.is_empty()
    }

    pub fn num_comps(&self, t: TermId) -> usize {
        self.data[t as usize].comps.len()
    }

    pub fn is_exact(&self, t: TermId) -> bool {
        self.data[t as usize].exact
    }

    pub fn fresh_atom(&mut self) -> u32 {
        let a = self.next_atom;
        self.next_atom += 1;
        a
    }

    // ---------------------------------------------------------------- scoring

    fn name_score(&self, n: &Name) -> ScoreTree {
        match n {
            Name::Atom(i) => ScoreTree::tagged(score::PRIVATE, vec![ScoreTree::leaf(*i as i64)]),
            Name::Var(i) => ScoreTree::tagged(score::BOUND_VAR, vec![ScoreTree::leaf(*i as i64)]),
            Name::Nu(i) => ScoreTree::tagged(score::NU_VAR, vec![ScoreTree::leaf(*i as i64)]),
            Name::Quote(t) => {
                ScoreTree::tagged(score::QUOTE, vec![self.data[*t as usize].score.clone()])
            }
        }
    }

    fn comp_score(&self, c: &Comp) -> ScoreTree {
        match c {
            Comp::Send { subj, payload } => ScoreTree::tagged(
                score::SEND,
                vec![self.name_score(subj), self.data[*payload as usize].score.clone()],
            ),
            Comp::Recv { persistent, subjs, body } => {
                let mut ch = vec![ScoreTree::leaf(if *persistent { 1 } else { 0 })];
                for s in subjs {
                    ch.push(self.name_score(s));
                }
                ch.push(self.data[*body as usize].score.clone());
                ScoreTree::tagged(score::RECEIVE, ch)
            }
            Comp::Drop(n) => ScoreTree::tagged(score::DROP, vec![self.name_score(n)]),
            Comp::New { count, body } => ScoreTree::tagged(
                score::NEW,
                vec![
                    ScoreTree::leaf(*count as i64),
                    self.data[*body as usize].score.clone(),
                ],
            ),
        }
    }

    fn intern(&mut self, comps: Vec<Comp>, exact: bool) -> TermId {
        if let Some(&id) = self.map.get(&comps) {
            // An existing entry may have been created exactly; keep the
            // conservative (false) reading if either construction was inexact.
            if !exact {
                self.data[id as usize].exact = false;
            }
            return id;
        }
        let score = ScoreTree::tagged(
            score::PAR,
            comps.iter().map(|c| self.comp_score(c)).collect(),
        );
        let id = self.data.len() as TermId;
        self.data.push(TermData { comps: comps.clone(), score, exact });
        self.map.insert(comps, id);
        id
    }

    // ------------------------------------------------------- smart constructors

    /// N1 for names: `@(*x)` collapses to `x`.
    pub fn quote(&mut self, t: TermId) -> Name {
        let cs = self.comps(t);
        if cs.len() == 1 {
            if let Comp::Drop(n) = &cs[0] {
                return n.clone();
            }
        }
        Name::Quote(t)
    }

    /// The canonical term for a list of components. Runs N1 (splicing), N3
    /// (restriction normalisation, including N6 per `New`), N5 (sorting) and
    /// interning. N2 is structural: a term *is* its component multiset.
    pub fn mk(&mut self, raw: Vec<Comp>) -> TermId {
        // N1: splice `*@P` and flatten.
        let mut work: Vec<Comp> = Vec::with_capacity(raw.len());
        let mut queue: Vec<Comp> = raw;
        queue.reverse();
        while let Some(c) = queue.pop() {
            match c {
                Comp::Drop(Name::Quote(t)) => {
                    for inner in self.comps(t).to_vec() {
                        queue.push(inner);
                    }
                }
                other => work.push(other),
            }
        }

        // N3: restriction normalisation, which may lift components outward.
        let mut exact = true;
        let mut out: Vec<Comp> = Vec::with_capacity(work.len());
        let mut pending: Vec<Comp> = work;
        while let Some(c) = pending.pop() {
            match c {
                Comp::New { count, body } => {
                    let (kept, lifted, ok) = self.normalize_new(count, body);
                    exact &= ok;
                    for l in lifted {
                        pending.push(l);
                    }
                    for k in kept {
                        out.push(k);
                    }
                }
                other => out.push(other),
            }
        }

        // Inexactness is inherited from subterms.
        for c in &out {
            for t in comp_children(c) {
                exact &= self.data[t as usize].exact;
            }
        }

        // N5: sort.
        let mut scored: Vec<(ScoreTree, Comp)> =
            out.into_iter().map(|c| (self.comp_score(&c), c)).collect();
        scored.sort_by(|a, b| ScoreTree::cmp_tree(&a.0, &b.0));
        let comps: Vec<Comp> = scored.into_iter().map(|p| p.1).collect();

        self.intern(comps, exact)
    }

    pub fn par(&mut self, parts: &[TermId]) -> TermId {
        let mut cs = Vec::new();
        for &p in parts {
            cs.extend_from_slice(self.comps(p));
        }
        self.mk(cs)
    }

    pub fn send(&mut self, subj: Name, payload: TermId) -> TermId {
        self.mk(vec![Comp::Send { subj, payload }])
    }

    pub fn recv(&mut self, persistent: bool, subjs: Vec<Name>, body: TermId) -> TermId {
        assert!(!subjs.is_empty(), "a receipt must bind at least one name");
        self.mk(vec![Comp::Recv { persistent, subjs, body }])
    }

    pub fn drop_name(&mut self, n: Name) -> TermId {
        self.mk(vec![Comp::Drop(n)])
    }

    /// `new x_1..x_count in body`.
    pub fn new_scope(&mut self, count: u32, body: TermId) -> TermId {
        if count == 0 {
            return body;
        }
        self.mk(vec![Comp::New { count, body }])
    }

    // ---------------------------------------------------------------- N3 + N6

    /// Normalise one `New` node. Returns the components to keep at this level
    /// (zero or more `New` comps, after splitting by binder-sharing), the
    /// components lifted out of the restriction, and whether N6 was exact.
    fn normalize_new(&mut self, count: u32, body: TermId) -> (Vec<Comp>, Vec<Comp>, bool) {
        // Merge a directly nested restriction: New{n, [New{m,b}]} => New{n+m, b}.
        // Inner binders keep indices 0..m and the outer ones sit at m..m+n,
        // which is exactly the merged numbering.
        let mut count = count;
        let mut body = body;
        loop {
            let cs = self.comps(body);
            if cs.len() == 1 {
                if let Comp::New { count: m, body: b } = cs[0].clone() {
                    count += m;
                    body = b;
                    continue;
                }
            }
            break;
        }

        let body_comps = self.comps(body).to_vec();
        if body_comps.is_empty() {
            return (vec![], vec![], true); // new x in 0 == 0
        }

        // Which binders does each component use?
        let uses: Vec<HashSet<u32>> = body_comps
            .iter()
            .map(|c| {
                let mut s = HashSet::new();
                self.comp_nu_uses(c, 0, count, &mut s);
                s
            })
            .collect();

        // Components using no binder are lifted out (scope minimisation).
        let mut lifted_idx = Vec::new();
        let mut inside_idx = Vec::new();
        for (i, u) in uses.iter().enumerate() {
            if u.is_empty() {
                lifted_idx.push(i);
            } else {
                inside_idx.push(i);
            }
        }

        let mut lifted = Vec::new();
        for &i in &lifted_idx {
            let c = self.apply_nu_comp(&body_comps[i], 0, &NuOp::Shift { delta: -(count as i32), cutoff: count });
            lifted.push(c);
        }

        if inside_idx.is_empty() {
            return (vec![], lifted, true);
        }

        // Split the remainder into connected components of the
        // "shares a binder" graph, so each restriction binds only what it must.
        let groups = connected_groups(&inside_idx, &uses);

        let mut kept = Vec::new();
        let mut exact = true;
        for g in groups {
            let mut binders: Vec<u32> = g
                .iter()
                .flat_map(|&i| uses[i].iter().copied())
                .collect::<HashSet<u32>>()
                .into_iter()
                .collect();
            binders.sort_unstable();
            let newcount = binders.len() as u32;

            // Remap the used binders down to 0..newcount, preserving order.
            let mut map: Vec<Option<u32>> = vec![None; count as usize];
            for (j, &b) in binders.iter().enumerate() {
                map[b as usize] = Some(j as u32);
            }
            let op = NuOp::Remap { count, map, newcount };
            let group_comps: Vec<Comp> = g
                .iter()
                .map(|&i| self.apply_nu_comp(&body_comps[i], 0, &op))
                .collect();
            let sub = self.mk(group_comps);

            let (sub, ok) = self.canonicalise_binders(newcount, sub);
            exact &= ok;
            kept.push(Comp::New { count: newcount, body: sub });
        }
        (kept, lifted, exact)
    }

    /// N6. Choose the permutation of `0..count` whose body is least in the
    /// score order. Exact when `count! <= perm_budget`; otherwise the identity
    /// is kept and the result is flagged pseudo-canonical.
    fn canonicalise_binders(&mut self, count: u32, body: TermId) -> (TermId, bool) {
        if count <= 1 {
            return (body, true);
        }
        let fact: u64 = (1..=count as u64).product();
        if fact > self.perm_budget {
            return (body, false);
        }
        let mut best = body;
        let mut best_score = self.data[body as usize].score.clone();
        let mut perm: Vec<u32> = (0..count).collect();
        while next_permutation(&mut perm) {
            let cand = self.apply_nu(body, 0, &NuOp::Perm { count, perm: perm.clone() });
            let s = self.data[cand as usize].score.clone();
            if ScoreTree::cmp_tree(&s, &best_score) == std::cmp::Ordering::Less {
                best = cand;
                best_score = s;
            }
        }
        (best, true)
    }

    fn comp_nu_uses(&self, c: &Comp, depth: u32, count: u32, out: &mut HashSet<u32>) {
        match c {
            Comp::Send { subj, payload } => {
                self.name_nu_uses(subj, depth, count, out);
                self.nu_uses(*payload, depth, count, out);
            }
            Comp::Recv { subjs, body, .. } => {
                for s in subjs {
                    self.name_nu_uses(s, depth, count, out);
                }
                self.nu_uses(*body, depth, count, out);
            }
            Comp::Drop(n) => self.name_nu_uses(n, depth, count, out),
            Comp::New { count: k, body } => self.nu_uses(*body, depth + k, count, out),
        }
    }

    fn name_nu_uses(&self, n: &Name, depth: u32, count: u32, out: &mut HashSet<u32>) {
        match n {
            Name::Nu(i) => {
                if *i >= depth && *i - depth < count {
                    out.insert(*i - depth);
                }
            }
            Name::Quote(t) => self.nu_uses(*t, depth, count, out),
            _ => {}
        }
    }

    fn nu_uses(&self, t: TermId, depth: u32, count: u32, out: &mut HashSet<u32>) {
        for c in self.comps(t).to_vec() {
            self.comp_nu_uses(&c, depth, count, out);
        }
    }

    // ------------------------------------------------------- traversals (Nu)

    fn apply_nu(&mut self, t: TermId, depth: u32, op: &NuOp) -> TermId {
        let cs = self.comps(t).to_vec();
        let out: Vec<Comp> = cs.iter().map(|c| self.apply_nu_comp(c, depth, op)).collect();
        self.mk(out)
    }

    fn apply_nu_comp(&mut self, c: &Comp, depth: u32, op: &NuOp) -> Comp {
        match c {
            Comp::Send { subj, payload } => Comp::Send {
                subj: self.apply_nu_name(subj, depth, op),
                payload: self.apply_nu(*payload, depth, op),
            },
            Comp::Recv { persistent, subjs, body } => Comp::Recv {
                persistent: *persistent,
                subjs: subjs.iter().map(|s| self.apply_nu_name(s, depth, op)).collect(),
                body: self.apply_nu(*body, depth, op),
            },
            Comp::Drop(n) => Comp::Drop(self.apply_nu_name(n, depth, op)),
            Comp::New { count, body } => Comp::New {
                count: *count,
                body: self.apply_nu(*body, depth + count, op),
            },
        }
    }

    fn apply_nu_name(&mut self, n: &Name, depth: u32, op: &NuOp) -> Name {
        match n {
            Name::Quote(t) => {
                let t2 = self.apply_nu(*t, depth, op);
                self.quote(t2)
            }
            Name::Nu(i) => {
                let i = *i;
                match op {
                    NuOp::Shift { delta, cutoff } => {
                        if i >= depth + cutoff {
                            Name::Nu((i as i32 + delta) as u32)
                        } else {
                            Name::Nu(i)
                        }
                    }
                    NuOp::Remap { count, map, newcount } => {
                        if i < depth {
                            Name::Nu(i)
                        } else if i - depth < *count {
                            match map[(i - depth) as usize] {
                                Some(j) => Name::Nu(depth + j),
                                None => Name::Nu(i), // unreachable for used binders
                            }
                        } else {
                            Name::Nu(i - count + newcount)
                        }
                    }
                    NuOp::Perm { count, perm } => {
                        if i >= depth && i - depth < *count {
                            Name::Nu(depth + perm[(i - depth) as usize])
                        } else {
                            Name::Nu(i)
                        }
                    }
                    NuOp::ToAtom { count, atoms } => {
                        if i >= depth && i - depth < *count {
                            Name::Atom(atoms[(i - depth) as usize])
                        } else if i >= depth + count {
                            Name::Nu(i - count)
                        } else {
                            Name::Nu(i)
                        }
                    }
                }
            }
            other => other.clone(),
        }
    }

    // ------------------------------------------------------ traversals (Var)

    fn apply_var(&mut self, t: TermId, depth: u32, op: &VarOp) -> TermId {
        let cs = self.comps(t).to_vec();
        let out: Vec<Comp> = cs.iter().map(|c| self.apply_var_comp(c, depth, op)).collect();
        self.mk(out)
    }

    fn apply_var_comp(&mut self, c: &Comp, depth: u32, op: &VarOp) -> Comp {
        match c {
            Comp::Send { subj, payload } => Comp::Send {
                subj: self.apply_var_name(subj, depth, op),
                payload: self.apply_var(*payload, depth, op),
            },
            Comp::Recv { persistent, subjs, body } => {
                let k = subjs.len() as u32;
                Comp::Recv {
                    persistent: *persistent,
                    subjs: subjs.iter().map(|s| self.apply_var_name(s, depth, op)).collect(),
                    body: self.apply_var(*body, depth + k, op),
                }
            }
            Comp::Drop(n) => Comp::Drop(self.apply_var_name(n, depth, op)),
            Comp::New { count, body } => Comp::New {
                count: *count,
                body: self.apply_var(*body, depth, op),
            },
        }
    }

    fn apply_var_name(&mut self, n: &Name, depth: u32, op: &VarOp) -> Name {
        match n {
            Name::Quote(t) => {
                let t2 = self.apply_var(*t, depth, op);
                self.quote(t2)
            }
            Name::Var(i) => {
                let i = *i;
                match op {
                    VarOp::Subst { count, args } => {
                        if i < depth {
                            Name::Var(i)
                        } else if i - depth < *count {
                            // Arguments are closed at the substitution site.
                            args[(i - depth) as usize].clone()
                        } else {
                            Name::Var(i - count)
                        }
                    }
                }
            }
            other => other.clone(),
        }
    }

    /// Substitute `args` for the `args.len()` outermost receipt binders.
    /// `P{args[0]/Var(0)}...`. Drops are discharged by N1 during rebuilding,
    /// which is the semantics note's separation of substitution from reflection.
    pub fn subst(&mut self, t: TermId, args: &[Name]) -> TermId {
        self.apply_var(
            t,
            0,
            &VarOp::Subst { count: args.len() as u32, args: args.to_vec() },
        )
    }

    // ------------------------------------------------------- reveal and seal

    /// Replace the binders of a `New` block by fresh atoms, returning the body
    /// and the atoms introduced.
    pub fn reveal(&mut self, count: u32, body: TermId) -> (TermId, Vec<u32>) {
        let atoms: Vec<u32> = (0..count).map(|_| self.fresh_atom()).collect();
        let t = self.apply_nu(body, 0, &NuOp::ToAtom { count, atoms: atoms.clone() });
        (t, atoms)
    }

    /// The inverse: bind the given atoms as a restriction. Atoms not occurring
    /// in `t` are dropped, and N3/N6 then re-minimise and re-canonicalise.
    pub fn seal(&mut self, t: TermId, atoms: &[u32]) -> TermId {
        let present: Vec<u32> = {
            let mut occ = HashSet::new();
            self.atoms_of(t, &mut occ);
            atoms.iter().copied().filter(|a| occ.contains(a)).collect()
        };
        if present.is_empty() {
            return t;
        }
        let idx: HashMap<u32, u32> =
            present.iter().enumerate().map(|(i, &a)| (a, i as u32)).collect();
        let body = self.atoms_to_nu(t, 0, &idx);
        self.new_scope(present.len() as u32, body)
    }

    fn atoms_to_nu(&mut self, t: TermId, depth: u32, idx: &HashMap<u32, u32>) -> TermId {
        let cs = self.comps(t).to_vec();
        let out: Vec<Comp> = cs.iter().map(|c| self.atoms_to_nu_comp(c, depth, idx)).collect();
        self.mk(out)
    }

    fn atoms_to_nu_comp(&mut self, c: &Comp, depth: u32, idx: &HashMap<u32, u32>) -> Comp {
        match c {
            Comp::Send { subj, payload } => Comp::Send {
                subj: self.atoms_to_nu_name(subj, depth, idx),
                payload: self.atoms_to_nu(*payload, depth, idx),
            },
            Comp::Recv { persistent, subjs, body } => Comp::Recv {
                persistent: *persistent,
                subjs: subjs.iter().map(|s| self.atoms_to_nu_name(s, depth, idx)).collect(),
                body: self.atoms_to_nu(*body, depth, idx),
            },
            Comp::Drop(n) => Comp::Drop(self.atoms_to_nu_name(n, depth, idx)),
            Comp::New { count, body } => Comp::New {
                count: *count,
                body: self.atoms_to_nu(*body, depth + count, idx),
            },
        }
    }

    fn atoms_to_nu_name(&mut self, n: &Name, depth: u32, idx: &HashMap<u32, u32>) -> Name {
        match n {
            Name::Quote(t) => {
                let t2 = self.atoms_to_nu(*t, depth, idx);
                self.quote(t2)
            }
            Name::Atom(a) => match idx.get(a) {
                Some(j) => Name::Nu(depth + j),
                None => Name::Atom(*a),
            },
            Name::Nu(i) => Name::Nu(if *i >= depth { *i + idx.len() as u32 } else { *i }),
            other => other.clone(),
        }
    }

    // ------------------------------------------------------------ name utils

    pub fn atoms_of(&self, t: TermId, out: &mut HashSet<u32>) {
        for c in self.comps(t) {
            match c {
                Comp::Send { subj, payload } => {
                    self.atoms_of_name(subj, out);
                    self.atoms_of(*payload, out);
                }
                Comp::Recv { subjs, body, .. } => {
                    for s in subjs {
                        self.atoms_of_name(s, out);
                    }
                    self.atoms_of(*body, out);
                }
                Comp::Drop(n) => self.atoms_of_name(n, out),
                Comp::New { body, .. } => self.atoms_of(*body, out),
            }
        }
    }

    fn atoms_of_name(&self, n: &Name, out: &mut HashSet<u32>) {
        match n {
            Name::Atom(a) => {
                out.insert(*a);
            }
            Name::Quote(t) => self.atoms_of(*t, out),
            _ => {}
        }
    }

    /// The name universe `n(P)` of the semantics note, Definition 3.3, on a
    /// closed term: every name occurring anywhere, with binders excluded.
    pub fn name_universe(&self, t: TermId) -> Vec<Name> {
        let mut out = Vec::new();
        let mut seen = HashSet::new();
        self.name_universe_go(t, &mut out, &mut seen);
        out
    }

    fn name_universe_go(&self, t: TermId, out: &mut Vec<Name>, seen: &mut HashSet<Name>) {
        for c in self.comps(t) {
            match c {
                Comp::Send { subj, payload } => {
                    push_name(subj, out, seen);
                    self.name_universe_go(*payload, out, seen);
                }
                Comp::Recv { subjs, body, .. } => {
                    for s in subjs {
                        push_name(s, out, seen);
                    }
                    self.name_universe_go(*body, out, seen);
                }
                Comp::Drop(n) => push_name(n, out, seen),
                Comp::New { body, .. } => self.name_universe_go(*body, out, seen),
            }
        }
    }

    /// Name equivalence. On canonical forms this is the structural recursion of
    /// the semantics note, Section 3.2: `@P =N @Q` iff `N(P) = N(Q)`, atoms and
    /// restriction indices compare by identity, and the two kinds are disjoint.
    pub fn name_eq(&self, a: &Name, b: &Name) -> bool {
        a == b
    }

    /// Quote depth, Section 6.4.
    pub fn quote_depth(&self, t: TermId) -> u32 {
        let mut d = 0;
        for c in self.comps(t) {
            let x = match c {
                Comp::Send { subj, payload } => {
                    self.name_quote_depth(subj).max(self.quote_depth(*payload))
                }
                Comp::Recv { subjs, body, .. } => subjs
                    .iter()
                    .map(|s| self.name_quote_depth(s))
                    .max()
                    .unwrap_or(0)
                    .max(self.quote_depth(*body)),
                Comp::Drop(n) => self.name_quote_depth(n),
                Comp::New { body, .. } => self.quote_depth(*body),
            };
            d = d.max(x);
        }
        d
    }

    fn name_quote_depth(&self, n: &Name) -> u32 {
        match n {
            Name::Quote(t) => 1 + self.quote_depth(*t),
            _ => 0,
        }
    }
}

fn push_name(n: &Name, out: &mut Vec<Name>, seen: &mut HashSet<Name>) {
    if matches!(n, Name::Var(_) | Name::Nu(_)) {
        return; // a binder occurrence, not a name of the closed term
    }
    if seen.insert(n.clone()) {
        out.push(n.clone());
    }
}

fn comp_children(c: &Comp) -> Vec<TermId> {
    match c {
        Comp::Send { subj, payload } => {
            let mut v = vec![*payload];
            if let Name::Quote(t) = subj {
                v.push(*t);
            }
            v
        }
        Comp::Recv { subjs, body, .. } => {
            let mut v = vec![*body];
            for s in subjs {
                if let Name::Quote(t) = s {
                    v.push(*t);
                }
            }
            v
        }
        Comp::Drop(Name::Quote(t)) => vec![*t],
        Comp::Drop(_) => vec![],
        Comp::New { body, .. } => vec![*body],
    }
}

/// Connected components of the "shares a restriction binder" graph.
fn connected_groups(idx: &[usize], uses: &[HashSet<u32>]) -> Vec<Vec<usize>> {
    let n = idx.len();
    let mut parent: Vec<usize> = (0..n).collect();
    fn find(p: &mut Vec<usize>, x: usize) -> usize {
        if p[x] != x {
            let r = find(p, p[x]);
            p[x] = r;
        }
        p[x]
    }
    for i in 0..n {
        for j in (i + 1)..n {
            if !uses[idx[i]].is_disjoint(&uses[idx[j]]) {
                let (a, b) = (find(&mut parent, i), find(&mut parent, j));
                if a != b {
                    parent[a] = b;
                }
            }
        }
    }
    let mut groups: HashMap<usize, Vec<usize>> = HashMap::new();
    for i in 0..n {
        let r = find(&mut parent, i);
        groups.entry(r).or_default().push(idx[i]);
    }
    let mut out: Vec<Vec<usize>> = groups.into_values().collect();
    out.sort();
    out
}

/// Next permutation in lexicographic order; false when the sequence is the last.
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

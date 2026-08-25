//! The labelled transition system of Section 7 of the semantics note.
//!
//! Transitions are computed by *reveal, step, seal*: top-level restrictions are
//! opened into fresh atoms, the step is taken on the resulting flat component
//! multiset, and the residual is re-sealed. Sealing runs N3 and N6 again, so
//! every state reachable from a canonical term is itself canonical, which is
//! what makes `TermId` a sound memo key for the fixpoint engine.
//!
//! Per the rule `RES`, a transition whose label mentions a revealed atom is
//! suppressed. `OPEN` — bound output — is therefore not observed by the output
//! modality, which matches the note's decision that the modality ranges over
//! free outputs only and that extrusion is observed through revelation.

use crate::term::{Arena, Comp, Name, TermId};
use std::collections::HashSet;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Label {
    Tau,
    Out { subj: Name, payload: TermId },
    In { subj: Name, recv: Name },
}

/// A pending input: the receipt has been located but the received name has not
/// been chosen. Instantiation is deferred to the caller, which supplies the
/// domain from the namespace in the modality (note, Section 7.4).
#[derive(Clone, Debug)]
pub struct PendingIn {
    pub subj: Name,
    /// Receipt body, with `Var(0)` free.
    pub body: TermId,
    /// Everything else at this level, already flattened.
    pub rest: Vec<Comp>,
    pub persistent: bool,
    /// The receipt component itself, needed to re-add it when persistent.
    pub receipt: Comp,
    /// Atoms revealed while opening; used to seal the residual.
    pub atoms: Vec<u32>,
}

impl Arena {
    /// Open every top-level restriction, returning the flattened components and
    /// the atoms introduced.
    pub fn open_top(&mut self, t: TermId) -> (Vec<Comp>, Vec<u32>) {
        let mut comps = self.comps(t).to_vec();
        let mut atoms = Vec::new();
        loop {
            let mut next = Vec::with_capacity(comps.len());
            let mut opened = false;
            for c in comps.into_iter() {
                match c {
                    Comp::New { count, body } => {
                        let (b, a) = self.reveal(count, body);
                        atoms.extend(a);
                        next.extend_from_slice(self.comps(b));
                        opened = true;
                    }
                    other => next.push(other),
                }
            }
            comps = next;
            if !opened {
                break;
            }
        }
        (comps, atoms)
    }

    fn label_touches_atoms(&self, l: &Label, atoms: &HashSet<u32>) -> bool {
        if atoms.is_empty() {
            return false;
        }
        let mut occ = HashSet::new();
        match l {
            Label::Tau => return false,
            Label::Out { subj, payload } => {
                self.atoms_of_name_pub(subj, &mut occ);
                self.atoms_of(*payload, &mut occ);
            }
            Label::In { subj, recv } => {
                self.atoms_of_name_pub(subj, &mut occ);
                self.atoms_of_name_pub(recv, &mut occ);
            }
        }
        occ.iter().any(|a| atoms.contains(a))
    }

    pub fn atoms_of_name_pub(&self, n: &Name, out: &mut HashSet<u32>) {
        match n {
            Name::Atom(a) => {
                out.insert(*a);
            }
            Name::Quote(t) => self.atoms_of(*t, out),
            _ => {}
        }
    }

    /// Free output transitions: `(subject, payload, residual)`.
    pub fn out_steps(&mut self, t: TermId) -> Vec<(Name, TermId, TermId)> {
        let (comps, atoms) = self.open_top(t);
        let aset: HashSet<u32> = atoms.iter().copied().collect();
        let mut out = Vec::new();
        for i in 0..comps.len() {
            if let Comp::Send { subj, payload } = comps[i].clone() {
                let label = Label::Out { subj: subj.clone(), payload };
                if self.label_touches_atoms(&label, &aset) {
                    continue; // blocked by RES; OPEN is not implemented (v0.1)
                }
                let rest: Vec<Comp> = comps
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, c)| c.clone())
                    .collect();
                let r = self.mk(rest);
                let r = self.seal(r, &atoms);
                out.push((subj, payload, r));
            }
        }
        out.sort_by_key(|x| (x.1, x.2));
        out.dedup();
        out
    }

    /// Pending single-bind input transitions. Joined receipts have no input
    /// transitions (note, Section 7.2, Remark 7.1).
    pub fn in_steps(&mut self, t: TermId) -> Vec<PendingIn> {
        let (comps, atoms) = self.open_top(t);
        let aset: HashSet<u32> = atoms.iter().copied().collect();
        let mut out = Vec::new();
        for i in 0..comps.len() {
            if let Comp::Recv { persistent, subjs, body } = comps[i].clone() {
                if subjs.len() != 1 {
                    continue;
                }
                let subj = subjs[0].clone();
                let mut occ = HashSet::new();
                self.atoms_of_name_pub(&subj, &mut occ);
                if occ.iter().any(|a| aset.contains(a)) {
                    continue;
                }
                let rest: Vec<Comp> = comps
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, c)| c.clone())
                    .collect();
                out.push(PendingIn {
                    subj,
                    body,
                    rest,
                    persistent,
                    receipt: comps[i].clone(),
                    atoms: atoms.clone(),
                });
            }
        }
        out
    }

    /// Complete a pending input by supplying the received name.
    pub fn instantiate_in(&mut self, p: &PendingIn, recv: &Name) -> Option<TermId> {
        let aset: HashSet<u32> = p.atoms.iter().copied().collect();
        let label = Label::In { subj: p.subj.clone(), recv: recv.clone() };
        if self.label_touches_atoms(&label, &aset) {
            return None;
        }
        let cont = self.subst(p.body, &[recv.clone()]);
        let mut cs = p.rest.clone();
        if p.persistent {
            cs.push(p.receipt.clone());
        }
        cs.extend_from_slice(self.comps(cont));
        let r = self.mk(cs);
        Some(self.seal(r, &p.atoms))
    }

    /// Internal transitions. Covers `COMM` and `COMM-P`, including joins.
    pub fn tau_steps(&mut self, t: TermId) -> Vec<TermId> {
        let (comps, atoms) = self.open_top(t);
        let mut out: Vec<TermId> = Vec::new();

        // Index the sends once.
        let sends: Vec<(usize, Name, TermId)> = comps
            .iter()
            .enumerate()
            .filter_map(|(i, c)| match c {
                Comp::Send { subj, payload } => Some((i, subj.clone(), *payload)),
                _ => None,
            })
            .collect();

        for i in 0..comps.len() {
            let (persistent, subjs, body) = match &comps[i] {
                Comp::Recv { persistent, subjs, body } => (*persistent, subjs.clone(), *body),
                _ => continue,
            };
            let mut chosen: Vec<usize> = Vec::new();
            let mut used: HashSet<usize> = HashSet::new();
            self.match_binds(
                &comps, &sends, &subjs, 0, &mut chosen, &mut used, persistent, body, i, &atoms,
                &mut out,
            );
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn match_binds(
        &mut self,
        comps: &[Comp],
        sends: &[(usize, Name, TermId)],
        subjs: &[Name],
        k: usize,
        chosen: &mut Vec<usize>,
        used: &mut HashSet<usize>,
        persistent: bool,
        body: TermId,
        recv_idx: usize,
        atoms: &[u32],
        out: &mut Vec<TermId>,
    ) {
        if k == subjs.len() {
            // Fire.
            let args: Vec<Name> = chosen
                .iter()
                .map(|&si| {
                    let payload = sends[si].2;
                    self.quote(payload)
                })
                .collect();
            let cont = self.subst(body, &args);
            let consumed: HashSet<usize> = chosen.iter().map(|&si| sends[si].0).collect();
            let mut cs: Vec<Comp> = Vec::new();
            for (j, c) in comps.iter().enumerate() {
                if consumed.contains(&j) {
                    continue;
                }
                if j == recv_idx && !persistent {
                    continue;
                }
                cs.push(c.clone());
            }
            cs.extend_from_slice(self.comps(cont));
            let r = self.mk(cs);
            let r = self.seal(r, atoms);
            out.push(r);
            return;
        }
        for si in 0..sends.len() {
            if used.contains(&si) {
                continue;
            }
            if !self.name_eq(&subjs[k], &sends[si].1) {
                continue;
            }
            used.insert(si);
            chosen.push(si);
            self.match_binds(
                comps, sends, subjs, k + 1, chosen, used, persistent, body, recv_idx, atoms, out,
            );
            chosen.pop();
            used.remove(&si);
        }
    }

    /// The reflexive-transitive tau closure, bounded by `depth` and by a total
    /// state cap. Returns the states reached and whether the search was cut off.
    pub fn tau_closure(&mut self, t: TermId, depth: u32, cap: usize) -> (Vec<TermId>, bool) {
        let mut seen: HashSet<TermId> = HashSet::new();
        let mut frontier = vec![t];
        seen.insert(t);
        let mut cut = false;
        for _ in 0..depth {
            let mut next = Vec::new();
            for s in frontier.drain(..) {
                for n in self.tau_steps(s) {
                    if seen.insert(n) {
                        if seen.len() > cap {
                            cut = true;
                            break;
                        }
                        next.push(n);
                    }
                }
                if cut {
                    break;
                }
            }
            if cut || next.is_empty() {
                if next.is_empty() && !cut {
                    // Fixed point reached before the depth bound: exact.
                    return (seen.into_iter().collect(), false);
                }
                break;
            }
            frontier = next;
        }
        if !frontier.is_empty() {
            cut = true;
        }
        (seen.into_iter().collect(), cut)
    }

    /// Splits `P == P1 | P2` over the top-level multiset. Restrictions are not
    /// split: a `New` component is atomic here, which is sound because N3 has
    /// already minimised every scope.
    pub fn splits(&mut self, t: TermId) -> Vec<(TermId, TermId)> {
        let comps = self.comps(t).to_vec();
        let n = comps.len();
        if n > 20 {
            // 2^n enumeration; the checker's budget guards this, but keep a
            // hard ceiling so a pathological term cannot hang the process.
            return Vec::new();
        }
        let mut out = Vec::new();
        for mask in 0u32..(1u32 << n) {
            let mut l = Vec::new();
            let mut r = Vec::new();
            for (i, c) in comps.iter().enumerate() {
                if mask >> i & 1 == 1 {
                    l.push(c.clone());
                } else {
                    r.push(c.clone());
                }
            }
            let lt = self.mk(l);
            let rt = self.mk(r);
            out.push((lt, rt));
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Witnesses for `P == new b in P'`, i.e. the revelation connective. Each
    /// result is the body with the revealed atom substituted for the binder.
    pub fn reveals(&mut self, t: TermId, as_atom: u32) -> Vec<TermId> {
        let comps = self.comps(t).to_vec();
        let mut out = Vec::new();
        for (i, c) in comps.iter().enumerate() {
            if let Comp::New { count, body } = c {
                for pick in 0..*count {
                    // Reveal binder `pick` as `as_atom`, keeping the rest bound.
                    let (opened, atoms) = self.reveal(*count, *body);
                    let target = atoms[pick as usize];
                    let renamed = self.rename_atom(opened, target, as_atom);
                    let others: Vec<u32> =
                        atoms.iter().copied().filter(|a| *a != target).collect();
                    let sealed = self.seal(renamed, &others);
                    let mut cs: Vec<Comp> = comps
                        .iter()
                        .enumerate()
                        .filter(|(j, _)| *j != i)
                        .map(|(_, c)| c.clone())
                        .collect();
                    cs.extend_from_slice(self.comps(sealed));
                    let r = self.mk(cs);
                    out.push(r);
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    pub fn rename_atom(&mut self, t: TermId, from: u32, to: u32) -> TermId {
        let cs = self.comps(t).to_vec();
        let out: Vec<Comp> = cs.iter().map(|c| self.rename_atom_comp(c, from, to)).collect();
        self.mk(out)
    }

    fn rename_atom_comp(&mut self, c: &Comp, from: u32, to: u32) -> Comp {
        match c {
            Comp::Send { subj, payload } => Comp::Send {
                subj: self.rename_atom_name(subj, from, to),
                payload: self.rename_atom(*payload, from, to),
            },
            Comp::Recv { persistent, subjs, body } => Comp::Recv {
                persistent: *persistent,
                subjs: subjs.iter().map(|s| self.rename_atom_name(s, from, to)).collect(),
                body: self.rename_atom(*body, from, to),
            },
            Comp::Drop(n) => Comp::Drop(self.rename_atom_name(n, from, to)),
            Comp::New { count, body } => Comp::New {
                count: *count,
                body: self.rename_atom(*body, from, to),
            },
        }
    }

    fn rename_atom_name(&mut self, n: &Name, from: u32, to: u32) -> Name {
        match n {
            Name::Atom(a) if *a == from => Name::Atom(to),
            Name::Quote(t) => {
                let t2 = self.rename_atom(*t, from, to);
                self.quote(t2)
            }
            other => other.clone(),
        }
    }
}

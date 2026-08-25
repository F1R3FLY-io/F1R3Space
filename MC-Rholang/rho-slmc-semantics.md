# F1R3Space — semantics of the rho model checker

Status: **draft for review**. This is the R0 deliverable of `RHO-PORTING.md`.

Its purpose is to be buildable-from. A reader who has never opened the SLMC
OCaml sources should be able to implement a conforming checker from this
document, the two cited papers, and nothing else. Where that bar is not yet met,
the gap is marked **[TBC]** with the reading this document would adopt, and §11
lists every one of them.

**Licensing.** This note is F1R3FLY-original, written from Caires (FoSSaCS'04),
Meredith–Radestock (TGC'05), `leithaus/rhocaml`, and `F1R3FLY-io/f1r3node-rust`.
It contains no material derived from the SLMC sources, which are GPL-2.0 and
vendored separately under `OCaml/`. It is intended to be licensed permissively,
so that an implementation built from it alone carries no inherited obligation.
Contributors to this file should not consult the SLMC sources while writing it.

**Reference implementation cited.** `f1r3node-rust` at commit `4a25cf48`
(2026-08-25). Section 5 depends on details of that tree and cites paths.

---

## 1. Notation and conventions

The calculus is the **rho calculus** — reflective higher-order — never written
with the Greek letter. Quotation is `@P`; dereference (drop, unquote) is `*x`.

| Metavariable | Ranges over |
|---|---|
| `P, Q, R` | processes |
| `x, y, z` | names (either sort) |
| `a, b, c` | unforgeable names specifically |
| `u, v, w` | name *variables* (binding occurrences) |
| `φ, ψ` | process formulae |
| `η` | name formulae (namespaces) |
| `X, Y` | propositional variables |
| `β` | resource budget (§9) |

`≡` is structural congruence on processes, `≡_N` on names, `𝒩(−)` the
canonicaliser of §6, `n(P)` the name universe of `P` (§3.3), `𝒟(−)` an
instantiation domain (§7.4). Substitution `P{x/u}` replaces the name variable
`u` by the name `x`.

Judgements are written `P ⊨ φ` at the process sort and `x ⊨ η` at the name
sort. Their bounded counterparts are `P ⊨_β φ ⇒ ⟨m, M⟩` (§9).

---

## 2. Term language

### 2.1 Grammar

```
P, Q  ::=  0                                            null
        |  P | Q                                        parallel composition
        |  x!(P)                                        send  (asynchronous)
        |  for( u₁ ← x₁ & … & u_k ← x_k ) P             linear receive,  k ≥ 1
        |  for( u₁ ⇐ x₁ & … & u_k ⇐ x_k ) P             persistent receive, k ≥ 1
        |  *x                                           drop
        |  new u₁, …, u_n in P                          restriction, n ≥ 1

x, y  ::=  @P                                           quoted process
        |  a                                            unforgeable name
        |  u                                            name variable
```

Sends are asynchronous and have no continuation: `x!(P)` is a message, not a
prefix. This follows Meredith–Radestock and `rhocaml`'s `Lift`.

Persistence is a property of the **whole receipt**, not of individual binds.
`for(u ⇐ x & v ⇐ y)P` persists as a unit while consuming one message from each
of `x` and `y` per firing. This matches the rholang implementation
(`Receive.persistent` is a single boolean over `binds`) and is the reading the
knot-encoding work depends on.

`&` joins binds within a receipt. The `;` group separator of rholang 1.4 is
**[TBC-1]** and is out of scope for v1; see §11.

Deliberately out of scope for v1, each additively re-introducible: `match`,
ground data and the built-in expression language, `bundle`, `contract` sugar,
`select`, and the `where` clause itself. The `where` clause is the checker's
*caller*, not its input; see `RHO-PORTING.md` §8.

### 2.2 Binding, and the two name kinds

`new u₁,…,u_n in P` binds `u₁..u_n` in `P`. A receipt `for(u₁ ← x₁ & …)P` binds
`u₁..u_k` in `P` and **not** in any `x_i`. Alpha-conversion of bound name
variables is admitted (§4).

`new` is retained as a primitive even though it is derivable in the rho
calculus. The justification is not convenience. A `new`-introduced name is
**unforgeable**: opaque, comparable only by identity, and not obtainable by
construction. A quoted name `@P` is **unguessable but constructible**: anyone
who can write `P` can write `@P`. That single difference is the entire subject
matter of the revelation, hiding and freshness connectives (§8.3); without
primitive `new` those connectives have nothing to range over. It is also the
difference that stops being cosmetic the moment name minting is priced.

A process is **closed** when it has no free name variables. The checker's input
is always closed. In a closed process every name is either an unforgeable `a`
or a quote `@P` for a closed `P`.

### 2.3 Consequence: rho has no free names in the π sense

In the π-calculus, `fn(P)` is a set of atoms and is the domain over which name
quantification ranges. In rho there are no atoms. `n(P)`, defined in §3.3, is
the set of names *occurring* in `P`, which is finite and computable — but it is
not closed under anything, and it is not the range of quantification, because
`@Q` is a name for every `Q` whatsoever.

Every place where SLMC would quantify over `fn(P) ∪ {fresh}` must therefore be
re-specified. §8.5 does this with namespace-typed quantification. This is the
single largest semantic difference between the two checkers, and it is the
reason §9 exists.

---

## 3. Names

### 3.1 Name equivalence, defined once

```
x ≡_N y    ⟺    *x ≡ *y
```

That is the whole definition. Everything usually stated as a separate axiom
follows from it together with the congruence axiom `*@P ≡ P` of §4:

| Consequence | Derivation |
|---|---|
| `@P ≡_N @Q  ⟺  P ≡ Q` | `*@P ≡ P`, `*@Q ≡ Q` |
| `@(*x) ≡_N x` | `*@(*x) ≡ *x` |
| `a ≡_N b  ⟺  a = b` | `*a` is a normal form; `≡` on normal forms of this shape is identity |
| `@P ≡_N a  ⟺  P ≡ *a` | direct |

Note the last row: a quoted name *can* be equivalent to an unforgeable one, but
only in the one degenerate case `@(*a)`, which §6 normalises away. On canonical
forms the two kinds are disjoint, which is what §8.2 relies on.

### 3.2 Well-foundedness

`≡` and `≡_N` are mutually recursive: `≡` compares subjects with `≡_N`, and
`≡_N` unfolds to `≡`. The recursion is well-founded by induction on term size,
provided the axiom `*@P ≡ P` is discharged first — which is what stage N1 of the
canonicaliser does. **On canonical forms** the recursion is a straightforward
structural one:

```
𝒩(@P) ≡_N 𝒩(@Q)   ⟺   𝒩(P) = 𝒩(Q)          strictly smaller
a ≡_N b            ⟺   a = b                 base case
𝒩(@P) ≡_N a        ⟺   false                 disjoint on canonical forms
```

Implementations must canonicalise before comparing. Comparing raw terms with a
naive mutual recursion does not terminate on all inputs.

### 3.3 The name universe

`n(P)` is the set of names occurring in `P`, defined structurally:

```
n(0)                       = ∅
n(P | Q)                   = n(P) ∪ n(Q)
n(x!(P))                   = {x} ∪ n(P)
n(for(ū ← x̄)P)             = {x̄} ∪ (n(P) ∖ {ū})
n(*x)                      = {x}
n(new ū in P)              = n(P) ∖ {ū}
```

`n(P)` is finite, computable in one pass, and closed under neither `@` nor `*`.
It is used for: scope-extrusion side conditions (§4), freshness (§8.3), and as
the *seed* — never the whole — of instantiation domains (§7.4).

---

## 4. Structural congruence

`≡` is the least congruence on processes satisfying:

**Monoid laws for `|`**
```
(P | Q) | R  ≡  P | (Q | R)        P | Q  ≡  Q | P        P | 0  ≡  P
```

**Reflection**
```
*@P  ≡  P                                                          (E-DROP)
```

**Restriction**
```
new u in 0                ≡  0                                     (E-NEW-NIL)
new u in new v in P       ≡  new v in new u in P                   (E-NEW-SWAP)
new u in (P | Q)          ≡  (new u in P) | Q      if u ∉ n(Q)      (E-EXTRUDE)
new u in P                ≡  P                    if u ∉ n(P)      (E-NEW-DROP)
```

**Alpha-conversion** of `new`-bound and receipt-bound name variables.

**Congruence closure**, with subject and object positions compared by `≡_N`:
```
x ≡_N y,  P ≡ Q   ⟹   x!(P) ≡ y!(Q)
x_i ≡_N y_i (all i),  P ≡ Q   ⟹   for(ū ← x̄)P ≡ for(ū ← ȳ)Q
x ≡_N y   ⟹   *x ≡ *y
```

Note what is **not** here. There is no replication axiom — persistent receipts
carry that weight. There is no reduction-derived law; `E-DROP` is a congruence,
not a reduction step. That choice is discussed in §4.1.

### 4.1 Why `*@P ≡ P` is congruence and not reduction

If `E-DROP` were a reduction, then `0 | *@0` would not satisfy the formula `0`,
`#(0 | *@0) = 2` rather than `1`, and every spatial connective would carry a
normalisation obligation discharged separately in each case of the checker.
Taking it as congruence puts the obligation in exactly one place, `𝒩`, where it
can be tested once. This follows Meredith–Radestock and `rhocaml`'s
`nameEquivalent`, and it agrees with the rholang implementation, which collapses
`*@P` at normalisation time (see the `p_eval_should_collapse_a_simple_quote`
test in `rholang/src/rust/interpreter/compiler/normalizer/processes/p_eval_normalizer.rs`).

Consequence: `*x` is a normal form exactly when `x` is unforgeable. A dropped
unforgeable name is stuck and stays stuck, since nothing can ever substitute a
quote for it.

### 4.2 Scope direction

`E-EXTRUDE` is stated left-to-right as written, but §6 applies it **right to
left** — restrictions are pushed *inward*, minimising scope. §6.3 argues for
that direction.

---

## 5. What the rholang implementation already provides

This section records findings from `f1r3node-rust@4a25cf48`. It matters because
F1R3Space should reuse this machinery rather than reimplement it, and because
one of the findings is a discrepancy that the checker must not inherit.

### 5.1 `Par` is already a sorted multiset record

`models/src/main/protobuf/RhoTypes.proto` defines `Par` as a record of repeated
fields — `sends`, `receives`, `news`, `exprs`, `matches`, `bundles`,
`connectives`, `unforgeables`, `conditionals`. Parallel composition is therefore
**structural**: associativity, commutativity and `0`-unit hold by construction,
not by an axiom that must be searched over. Stage N2 of §6 is already done.

### 5.2 Bound variables are de Bruijn levels

`normalize_name` in
`rholang/src/rust/interpreter/compiler/normalizer/name_normalize_matcher.rs`
emits `BoundVar(level)`. Alpha-conversion is therefore also structural. Stage
N-alpha is already done.

### 5.3 A total order on terms exists and is battle-tested

`models/src/rust/rholang/sorter/` implements a score-tree order:
`score_tree.rs` defines `Score` (a constant per term kind — `SEND = 300`,
`RECEIVE = 301`, `NEW = 303`, `QUOTE = 203`, `PRIVATE = 5`, `PAR = 999`, and so
on), `Tree<ScoreAtom>` with lexicographic node comparison, and
`ScoredTerm::sort_vec`. `par_sort_matcher.rs` sorts each field of a `Par` and
concatenates the field scores.

**F1R3Space should reuse `Score` and `ScoredTerm` verbatim** rather than invent
an order. The order is consensus-critical in the node, so it is well tested, and
sharing it means a canonical form the node and the checker agree on.

### 5.4 The discrepancy: rholang's normal form is finer than `≡`

`RhoTypes.proto`'s comment on `New` states that in normal form "the first use
should be level+0, next use level+1 up to level+count for the last used
variable" — a first-use renumbering that would canonicalise binder order.

`normalize_p_new` in
`rholang/src/rust/interpreter/compiler/normalizer/processes/p_new_normalizer.rs`
does not implement it. It sorts declarations by URI (`None` first, then URIs
lexicographically) and assigns levels in **declaration order**. There is no
first-use renumbering.

Consequently the two α-equivalent terms

```
new a, b in ( a!(0) | b!(1) )        ↦   BoundVar(0)!(0) | BoundVar(1)!(1)
new b, a in ( b!(1) | a!(0) )        ↦   BoundVar(0)!(1) | BoundVar(1)!(0)
```

normalise to different `Par`s. Nested `new`s separated by a `|` are likewise not
merged or reordered.

This is **correct for the node** — consensus needs a deterministic canonical
serialisation, not a quotient by `≡` — and **wrong for the checker**, which
needs the quotient. The precise statement:

> rholang's normal form is strictly finer than structural congruence, and the
> difference is exactly permutation of `new`-bound (equivalently, of
> unforgeable) names.

That difference is the residue §6.4 has to handle, and it is not incidental: it
is the graph-isomorphism-hard core of the whole problem, isolated.

At runtime the same gap appears one level down. `new` is eliminated by
substituting `GPrivate` unforgeable names, sorted by their id bytes
(`unforgeable_sort_matcher.rs`), so two runtime terms differing by a permutation
of `GPrivate`s are congruent but not equal.

---

## 6. Canonicalisation

`𝒩` maps a closed process to a canonical form. Applied in stages, each to a
fixed point, in order.

### N1 — Reflection

```
*@P   →   P
@(*x) →   x
```

Terminating: each rewrite strictly decreases term size. Locally confluent by
inspection of the two critical pairs (`*@(*x)` reduces to `*x` either way;
`@(*@P)` reduces to `@P` either way). Terminating + locally confluent ⟹
confluent, so N1 has unique normal forms.

**Post-condition:** no subterm of the form `*@P` or `@(*x)`. Hence every name is
either unforgeable or `@P` with `P` not of the form `*x`, and §3.2's disjointness
holds.

### N2 — Parallel multiset

Flatten nested `|`, delete `0` components, and represent the result as a
multiset of components. Free if the `Par` representation of §5.1 is reused.

### N3 — Restriction normalisation

Applied to fixpoint:

```
new ū in 0                →  0
new ū in (new v̄ in P)     →  new ū, v̄ in P                  (merge)
new u, ū in P             →  new ū in P            if u ∉ n(P)
new u, ū in (P | Q)       →  (new u, ū in P) | Q   if u ∉ n(Q), ū ∩ n(Q) = ∅
```

The last rule is `E-EXTRUDE` applied right-to-left, splitting a restriction
across a parallel composition whenever the restricted names do not occur on both
sides. Iterating it drives each restriction down to the smallest component set
that mentions it.

**Post-condition:** for every `new ū in P` in the result, every `u ∈ ū` occurs
in at least two components of `P`, or `P` is a single component.

### N4 — Recursion

Canonicalise every proper subterm (send payloads, receipt subjects and bodies,
quoted processes inside names) by the same procedure.

### N5 — Sorting

Sort each multiset by the §5.3 score order. Reuse `ScoredTerm::sort_vec`.

### N6 — Binder canonicalisation

This is the stage §5.4 identifies as missing from the node, and it is the only
stage that is not cheap.

For each maximal `new ū in P` with `|ū| = k`, choose the permutation of `ū`
whose resulting sorted body is least in the score order. Exactly:

1. **Refine.** Compute a per-binder invariant: the multiset of (component index
   after N5, occurrence path, occurrence kind ∈ {subject, object, dropped}) for
   each `u ∈ ū`. Partition `ū` into classes by equal invariant. Iterate the
   refinement — recompute each binder's invariant using the current partition as
   the label — until stable. This is 1-dimensional Weisfeiler–Leman colour
   refinement and is exact as a *pruning* step: binders in different classes can
   never be exchanged by an automorphism.
2. **Search.** Enumerate permutations *within* classes only, re-running N5 for
   each, and keep the least. Cost `∏ᵢ |classᵢ|!` rather than `k!`.
3. **Bound.** If `∏ᵢ |classᵢ|!` exceeds a configured limit `K` (suggested
   default 5040), stop and emit the first-use-in-sorted-order numbering instead,
   marking the resulting term **pseudo-canonical**.

**Post-condition:** the result is *exactly canonical* unless some `new` was
marked pseudo-canonical.

### 6.1 The canonicity theorem

> **Theorem (canonicity).** For closed `P`, `Q` whose canonical forms are both
> exactly canonical: `P ≡ Q` if and only if `𝒩(P) = 𝒩(Q)` syntactically.

Proof obligation, to be discharged in the note's companion proof appendix:
soundness of each stage (each rewrite is an instance of an axiom of §4, so
`𝒩(P) ≡ P`) and completeness of N6 (the least-permutation choice is a section of
the quotient by the only remaining axiom, `E-NEW-SWAP` combined with alpha).
Stages N1–N5 are complete for the axioms other than `E-NEW-SWAP`/alpha because
each is a confluent terminating rewrite system on the corresponding axiom set.

### 6.2 Congruence when canonicity fails

For pseudo-canonical terms, `P ≡ Q` is decided by backtracking search over
binder correspondences, with the §6-N6 refinement used to bucket candidates
first. Bucket by an invariant hash (component count, sorted subject-name
multiset, binder count, quote-depth profile) before search.

An implementation must expose which path was taken, because the two have very
different cost and a silent fallback is how a checker becomes mysteriously slow.

### 6.3 Why scope is minimised rather than maximised

The opposite convention — pulling all restrictions to the top — is also a
normal form and is more common in the literature. Minimising is chosen for three
reasons, all of them about the checker rather than about elegance:

1. **`Comp` enumerates over the top-level multiset.** Maximising scope collapses
   the multiset to a single `new`-headed component, so the split enumerator has
   to descend through the restriction on every call. Minimising exposes the
   splits directly.
2. **The `E-EXTRUDE` search disappears.** With scope maximised, deciding
   `P ≡ P₁ | P₂` requires searching over which restrictions to push where.
   Minimised forms have already made that choice.
3. **N6 becomes local.** With scope maximised, one `new` binds names spread
   across the whole term and the permutation search is global. Minimised, each
   `new` binds names confined to its own component group, so the searches are
   independent and small — and the `∏|classᵢ|!` bound of N6 is over a much
   smaller `k`.

### 6.4 Quote depth

`rhocaml`'s `processQuoteDepth` is retained as a cheap invariant:
`qd(0) = 0`, `qd(*x) = qd_N(x)`, `qd(x!(P)) = max(qd_N(x), qd(P))`,
`qd(for(ū ← x̄)P) = max(max_i qd_N(x_i), qd(P))`, `qd(P|Q) = max`,
`qd(new ū in P) = qd(P)`, and `qd_N(@P) = 1 + qd(P)`, `qd_N(a) = 0`. It is one
component of the invariant hash and one of the budget dimensions (§9.1).

---

## 7. The labelled transition system

### 7.1 Labels

```
α  ::=  τ                    internal
     |  x!(@P)               free output
     |  (b̄) x!(@P)           bound output, b̄ ⊆ n(P) restricted, b̄ ≠ ∅
     |  x?(z)                input of the name z on subject x
```

`n(α)` is the set of names occurring in `α`; `bn(α) = b̄` for bound output and
`∅` otherwise.

### 7.2 Rules

```
                                                                    (OUT)
              ────────────────────────────
                 x!(P)  --x!(@P)-->  0


                                                                    (IN)
        ───────────────────────────────────────────
          for(u ← x)P  --x?(z)-->  P{z/u}                for any name z


  x₁ ≡_N y₁   …   x_k ≡_N y_k                                       (COMM)
  ────────────────────────────────────────────────────────────────────────
   ( ∏ᵢ yᵢ!(Qᵢ) ) | for(u₁ ← x₁ & … & u_k ← x_k)P
        --τ-->  P{@Q₁/u₁}…{@Q_k/u_k}


  x₁ ≡_N y₁   …   x_k ≡_N y_k                                       (COMM-P)
  ────────────────────────────────────────────────────────────────────────
   ( ∏ᵢ yᵢ!(Qᵢ) ) | for(u₁ ⇐ x₁ & … & u_k ⇐ x_k)P
        --τ-->  P{@Q₁/u₁}…{@Q_k/u_k} | for(u₁ ⇐ x₁ & … & u_k ⇐ x_k)P


   P --α--> P'          bn(α) ∩ n(Q) = ∅                            (PAR)
  ──────────────────────────────────────────
              P | Q  --α-->  P' | Q


   P --α--> P'          a ∉ n(α)                                    (RES)
  ─────────────────────────────────────────────
      new a in P  --α-->  new a in P'


   P --(b̄) x!(@Q)--> P'      a ∈ n(Q) ∖ b̄      a ≢_N x             (OPEN)
  ────────────────────────────────────────────────────────────────
      new a in P  --(b̄, a) x!(@Q)-->  P'


   P ≡ P₁   P₁ --α--> P₁'   P₁' ≡ P'                                (STRUCT)
  ───────────────────────────────────────────
                   P --α--> P'
```

Three things to note.

**Only single-bind receipts have `(IN)` transitions.** A joined receipt commits
atomically or not at all, and there is no meaningful intermediate state to label.
`(COMM)` and `(COMM-P)` therefore handle joins directly. The consequence for the
logic is that `⟨η ? u⟩φ` observes only single-bind receipts; see §11 [TBC-1].

**Substitution discharges drops via canonicalisation, not fused into
substitution itself.** `P{@Q/u}` is defined purely syntactically; the resulting
`*@Q` subterms are removed by N1. `rhocaml`'s `semanticSubstitution` fuses the
two; separating them is cleaner and makes the substitution lemma trivial.

**Reduction is `--τ-->` closed under `≡`,** so this LTS is conservative over
`rhocaml`'s `reduce`. That is a conformance obligation (§10).

### 7.3 The problem with `(IN)`

`(IN)` quantifies over *every* name `z`. In π this is finite after the standard
restriction to `fn(P) ∪ {fresh}`. In rho it is not finite and there is no
corresponding restriction, because `@Q` is a name for every process `Q`.

An implementation must never enumerate `(IN)` directly. Two mechanisms replace
it.

### 7.4 Symbolic input and instantiation domains

**Symbolic form.** `(IN)` is implemented as a single transition to an
*abstraction* `⟨u⟩P`, with the instantiation deferred. Concretely
`for(u ← x)P --x?(•)--> ⟨u⟩P`, and `⟨u⟩P` is instantiated only when a consumer
demands it.

**Instantiation domain.** When a consumer does demand it, the domain is computed
from the demand, not fixed in advance. Write `𝒟(P, η, β)` for the set of
candidate names, given the process `P`, the name formula `η` from the modality
that is driving the instantiation, and the budget `β`:

```
𝒟(P, η, β)  =  { x ∈ n(P) : x ⊨_β η }                     (a) names present
            ∪  { x ∈ subj(outputs(P)) : x ⊨_β η }         (b) comm-reachable
            ∪  witnesses(η, β)                            (c) formula-supplied
            ∪  { fresh_β }                                (d) one fresh name
```

- **(a)** and **(b)** are finite and cheap. (b) is a subset of (a) but is listed
  separately because it is the only part that matters for `⟨τ⟩` — a received
  name can only participate in a communication if some output already names it.
- **(c)** `witnesses(η, β)` extracts constructive witnesses from `η` itself.
  `⌜x⌝` supplies `{x}`; `@φ` supplies canonical representatives of the processes
  satisfying `φ` when `φ` is *finitely satisfiable* (§8.6); `η₁ ∧ η₂` supplies
  the intersection of the two witness sets; `η₁ ∨ η₂` the union; `¬η` supplies
  nothing. This is the mechanism by which the namespace in a modality *is* the
  quantifier domain.
- **(d)** one fresh unforgeable name, the standard device for detecting that the
  behaviour is uniform in the received name.

**This is the principal algorithmic difference from a π checker.** In π the
instantiation domain is a property of the process. In rho it is a property of
the *formula being checked against the process*. §8.5 turns that into a design
claim rather than an implementation trick.

---

## 8. The hybrid logic

### 8.1 Grammar

Two sorts, mutually recursive.

```
Process formulae

φ, ψ ::=  ⊤ | ⊥ | ¬φ | φ ∧ ψ | φ ∨ ψ | φ ⇒ ψ | φ ⇔ ψ

       |  0                       null
       |  φ | ψ                   composition
       |  φ ▷_η ψ                 guarantee, relative to namespace η
       |  # ⋈ k                   component count, ⋈ ∈ {=, <, >}, k ∈ ℕ

       |  x : η                   name satisfaction
       |  *η                      descent

       |  a ® φ                   revelation
       |  a ®* φ                  revelation of all                     [TBC-2]
       |  H a. φ                  hiding
       |  N u ∉ η. φ              freshness relative to η
       |  free(a)                 free unforgeable name

       |  ⟨η ! η'⟩φ | [η ! η']φ   output modality
       |  ⟨η ? u⟩φ  | [η ? u]φ    input modality
       |  ⟨τ⟩φ      | [τ]φ        internal modality

       |  ∃u:η. φ | ∀u:η. φ       namespace-typed quantification
       |  ◇φ | □φ                 eventually / always

       |  maxfix X(ū).φ | minfix X(ū).φ | X(x̄)

Name formulae (namespaces)

η    ::=  ⊤_N | ⊥_N | ¬η | η ∧ η' | η ∨ η'
       |  @φ                      the namespace of names quoting φ-processes
       |  ⌜x⌝                      the singleton namespace of x
```

Abbreviations: `∃u. φ ≜ ∃u:⊤_N. φ`; `Nu. φ ≜ N u ∉ ⊥_N. φ`;
`x = y ≜ x : ⌜y⌝`; `x ≠ y ≜ ¬(x : ⌜y⌝)`; `φ ▷ ψ ≜ φ ▷_{⊤_N} ψ`.

Boolean closure at the name sort is an addition to `rhocaml`'s `logic.ml`, which
has only `Quotation` and `Naming`. The TGC'05 applications require it: a
port-range firewall constraint is an intersection of namespaces, and the XML
Schema fragment needs complement for negative content models.

### 8.2 Satisfaction at the name sort

```
x ⊨ ⊤_N                always
x ⊨ ⊥_N                never
x ⊨ ¬η                 iff  not (x ⊨ η)
x ⊨ η ∧ η'             iff  x ⊨ η  and  x ⊨ η'
x ⊨ η ∨ η'             iff  x ⊨ η  or   x ⊨ η'
x ⊨ ⌜y⌝                iff  x ≡_N y
x ⊨ @φ                 iff  𝒩(x) = @P for some P,  and  P ⊨ φ
```

The last clause is well defined precisely because of §6-N1's post-condition:
after canonicalisation every name is unambiguously either `@P` or unforgeable.

**`a ⊨ @φ` is false for every unforgeable `a` and every `φ`, including `⊤`.**
This is a decision, not an oversight: an unforgeable name is opaque and no
process-level property can be asserted of it.

The decision forces `⊤_N` to be **primitive** rather than an abbreviation for
`@⊤`. Otherwise `⟨⊤_N ! ⊤_N⟩` would fail to mean "any output", which is what
§8.4 needs. The payoff is two definable namespaces neither source logic could
write:

```
quoted names        ≜  @⊤
unforgeable names   ≜  ⊤_N ∧ ¬@⊤
```

The second is the namespace of capabilities that cannot be manufactured, and it
is the formula a security property will most often want.

### 8.3 Satisfaction at the process sort

Throughout, `P` is closed and `𝒩(P)` is its canonical form.

**Propositional** — standard, omitted.

**Spatial**
```
P ⊨ 0            iff  𝒩(P) = 0
P ⊨ φ | ψ        iff  ∃ P₁, P₂.  P ≡ P₁ | P₂  and  P₁ ⊨ φ  and  P₂ ⊨ ψ
P ⊨ φ ▷_η ψ      iff  ∀ R closed with n(R) ⊆ ⟦η⟧.  R ⊨ φ  ⟹  P | R ⊨ ψ
P ⊨ # ⋈ k        iff  |comps(𝒩(P))| ⋈ k
```
`comps(−)` is the top-level multiset of §6-N2, after N3 has minimised scope. The
guarantee is discussed in §8.6.

**Reflective**
```
P ⊨ x : η        iff  x ⊨ η                    (x a closed name term in φ)
P ⊨ *η           iff  ∃x.  P ≡ *x  and  x ⊨ η
```
`*η` generalises `rhocaml`'s `Descent of name` from a literal name to a
namespace, which costs nothing and is the obvious closure. It stays primitive
because `*x` has no transitions, so no modality reaches it.

**Restriction**
```
P ⊨ a ® φ        iff  ∃ b, P'.  P ≡ new b in P'  and  P'{a/b} ⊨ φ
P ⊨ H a. φ       iff  (new a in P) ⊨ φ
P ⊨ free(a)      iff  a ∈ n(𝒩(P))  and  a is unforgeable
P ⊨ N u ∉ η. φ   iff  P ⊨ φ{x/u}  for some (equivalently every) name x
                      with x ∉ n(𝒩(P)) and x ⊭ η
```
Revelation and hiding are adjoint in the usual way: `P ⊨ a ® φ` iff
`P ≡ new b in P'` with `P' ⊨ φ` after renaming, and `H a. φ` re-restricts.

`N u ∉ η. φ` is the freshness quantifier, generalised. The plain Gabbay–Pitts
`Nu. φ` is the case `η = ⊥_N`. The generalisation exists because freshness
fractures in a reflective calculus: an unforgeable name is fresh because it
cannot be forged; a quoted name is fresh only in the weaker sense that nobody has
yet constructed it. `N u ∉ @⊤. φ` is the strong, unforgeable reading;
`N u ∉ ⊥_N. φ` is the weak one. **v1 implements only the strong reading**; see
§11 [TBC-4].

The "some iff every" clause is the standard freshness property and is a proof
obligation: it requires that `φ` be equivariant in the fresh name, which the
grammar guarantees since no connective can inspect a name except through `η`,
and `x ⊭ η` is assumed.

**Modalities**
```
P ⊨ ⟨η ! η'⟩φ    iff  ∃ x, Q, P'.  x ⊨ η,  @Q ⊨ η',
                      P --x!(@Q)--> P',  and  P' ⊨ φ
P ⊨ ⟨η ? u⟩φ     iff  ∃ x, z, P'.  x ⊨ η,
                      P --x?(z)--> P',  and  P' ⊨ φ{z/u}
P ⊨ ⟨τ⟩φ         iff  ∃ P'.  P --τ--> P'  and  P' ⊨ φ
P ⊨ [α]φ         iff  ∀ the corresponding transitions,  P' ⊨ φ
```

The output modality ranges over **free** outputs only. Bound output is observed
by composing with revelation: `a ® ⟨η ! η'⟩φ` is the bound-output observation.
This follows Caires' design and keeps `(OPEN)` out of the modality's case
analysis.

The `z` in the input clause is drawn from `𝒟(P, ⊤_N, β)` in the unrestricted
case. §8.4 explains why in practice it is drawn from a namespace instead.

**Quantifiers and temporal**
```
P ⊨ ∃u:η. φ      iff  ∃x.  x ⊨ η  and  P ⊨ φ{x/u}
P ⊨ ∀u:η. φ      iff  ∀x.  x ⊨ η  ⟹  P ⊨ φ{x/u}
P ⊨ ◇φ           iff  ∃P'.  P --τ-->* P'  and  P' ⊨ φ
P ⊨ □φ           iff  ∀P'.  P --τ-->* P'  ⟹  P' ⊨ φ
```

**Fixpoints** — §8.7.

### 8.4 Derived forms: namespace-typed labels collapse the modality set

SLMC carries sixteen modality constructors. `rhocaml`'s namespace logic carries
`Elevation` and `Activity`. All eighteen are definable from the three primitives
of §8.3 once labels are typed by namespaces rather than by literal names.

| Source connective | Definition | Justification |
|---|---|---|
| `MayOutN(a, φ)` | `⟨⌜a⌝ ! ⊤_N⟩φ` | (D1) |
| `MayInpN(a, φ)` | `⟨⌜a⌝ ? u⟩φ`, `u ∉ fv(φ)` | (D2) |
| `MayOut(φ)` | `⟨⊤_N ! ⊤_N⟩φ` | (D3) |
| `MayInp(φ)` | `⟨⊤_N ? u⟩φ`, `u ∉ fv(φ)` | (D3) |
| `MayLab(a!⟨b⟩, φ)` | `⟨⌜a⌝ ! ⌜b⌝⟩φ` | (D4) |
| `MayLab(a?⟨b⟩, φ)` | `⟨⌜a⌝ ? u⟩(u : ⌜b⌝ ∧ φ)` | (D5) |
| `MayN(a, φ)` | `⟨⌜a⌝!⊤_N⟩φ ∨ ⟨⌜a⌝?u⟩φ` | (D6) |
| `May(φ)` | `⟨⊤_N!⊤_N⟩φ ∨ ⟨⊤_N?u⟩φ ∨ ⟨τ⟩φ` | (D7) |
| `Elevation(η, φ)` | `⟨η ! @φ⟩ 0` | (D8) |
| `Activity(η ? a, φ)` | `⟨η ? u⟩(u : ⌜a⌝ ∧ φ)` | (D9) |

and the `All*` duals by replacing `⟨−⟩` with `[−]` and `∨` with `∧` throughout.

**Proof sketches.**

*(D1)–(D4), (D6), (D7)* are immediate: each unfolds both sides against §8.3 and
observes that the side conditions coincide. For (D3), `x ⊨ ⊤_N` holds for every
name by §8.2, so the existential over `x` is unrestricted, which is exactly what
`MayOut` asks. Note that this step is where `⊤_N`-as-primitive is load-bearing:
were `⊤_N` an abbreviation for `@⊤`, (D3) would silently exclude outputs on
unforgeable subjects.

*(D5), (D9)*: the input modality binds the received name as `u`; asserting
`u : ⌜b⌝` in the continuation pins it to `b`. The `x : η` connective of §8.3 is
introduced precisely so that these two derivations exist; without it, literal
input labels would need a fourth primitive modality.

*(D8)* `Elevation(η, φ)` means "`P` is a single message on a subject in `η`
carrying a process satisfying `φ`". Right to left: suppose
`P ⊨ ⟨η ! @φ⟩ 0`. Then `P --x!(@Q)--> P'` with `x ⊨ η`, `@Q ⊨ @φ` — so by §8.2
`Q ⊨ φ` — and `P' ⊨ 0`, so `𝒩(P') = 0`. Inspecting §7.2, the only rules
producing a free output label are `(OUT)`, `(PAR)`, and `(STRUCT)`. `(OUT)`
alone gives `P ≡ x!(Q)` directly. `(PAR)` gives `P ≡ x!(Q) | R` with residual
`0 | R`, and `𝒩(0 | R) = 0` forces `R ≡ 0`, hence `P ≡ x!(Q)` again. `(STRUCT)`
is absorbed. Left to right is immediate from `(OUT)`. ∎

**Consequence for the implementation.** The checker has three modality cases
plus their duals, not sixteen. Every derived form is desugared in
`f1r3space-logic` before the checker sees it. The instantiation strategy of §7.4
has exactly one place to live, in the `⟨η ? u⟩` case.

**Test obligation.** Each of D1–D9 becomes a property test: implement the
primitive directly, implement the derived form, and assert agreement on random
processes. Run these during bring-up, then delete the direct implementations.
If any equality fails, the collapse does not hold and §8.4 must be revised
before the checker is written — this is the highest-information test in the
suite and should be written first.

### 8.5 Namespaces as quantifier domains

The design claim behind `∃u:η. φ` and `𝒟(−, η, −)`:

> Quantification over names is decidable in π because `fn(P) ∪ {fresh}` is
> finite. It is not finite in rho. The replacement is not a numeric bound but a
> **type**: the namespace. Where π bounds the domain by *what the process
> contains*, rho bounds it by *what the formula asks for*.

This is the same relativisation-to-a-context-class that appears in the
namespace-management analysis, here discharged as a decision procedure rather
than a framing. Untyped `∃u. φ` remains available as `∃u:⊤_N. φ` and is exactly
the case that returns `unknown` (§9).

### 8.6 Finite satisfiability, and the guarantee

Both `∃u:η. φ` and `φ ▷_η ψ` need `η` to circumscribe a finite search. Define:

> `η` is **finitely satisfiable at budget β** if `witnesses(η, β)` (§7.4) is a
> finite set `W` such that every `x ⊨ η` is `≡_N` to some `x' ∈ W`, and the
> computation of `W` stays within `β`.

Sufficient syntactic conditions, checkable in one pass:

- `⌜x⌝` is finitely satisfiable, with `W = {x}`.
- `η₁ ∨ η₂` is, if both are.
- `η₁ ∧ η₂` is, if *either* is (intersect the witness set of the finite one with
  a satisfaction test against the other).
- `@φ` is, if `φ` is a **finite-model formula** — conjunctions of `0`, `#=k`,
  `x : ⌜y⌝`, `*⌜x⌝`, `η!(φ')` with `φ'` finite-model, and `φ|ψ` with both
  finite-model. These pin a process down to finitely many canonical forms.
- `¬η` and `⊤_N` are **not** finitely satisfiable.

`φ ▷_η ψ` quantifies over environments `R` with `n(R) ⊆ ⟦η⟧`, which is finite
only if `η` is finitely satisfiable **and** `R` is bounded in size — so the
guarantee carries a size bound from `β` in addition to the namespace. Fully:

```
P ⊨_β φ ▷_η ψ    ranges over  { R : n(R) ⊆ witnesses(η, β), |R| ≤ size(β) }
```

The unrestricted `φ ▷ ψ` is `φ ▷_{⊤_N} ψ` and always returns `unknown` on a
non-trivial process. This is a strictly more useful connective than the
unrestricted one for the intended applications: a firewall property *is* a
guarantee against environments confined to a namespace, and the confinement is
the content of the property rather than an approximation of it.

### 8.7 Fixpoints

`maxfix X(ū).φ` and `minfix X(ū).φ` are the greatest and least fixpoints of the
functional induced by `φ` in `X`, with `X` occurring only positively (checked
syntactically at parse time; the check must count negations through `⇒` and `▷`,
whose left arguments are contravariant).

Semantics by approximation, memoised on `(canonical ProcId, X, instantiated ū)`.
The memo key uses the interned canonical form of §6, **not** the raw term; using
the raw term is the classic way to get a checker that is correct but
exponentially slow.

The memo domain grows during checking, because `(IN)` mints names. Termination
therefore is *not* guaranteed by the memo table and must come from the budget.
This is the single place where an implementer is most likely to write something
that appears to work on the corpus and diverges on the first real input.

---

## 9. Bounded evaluation

### 9.1 The budget

```
β  =  ( steps, depth, size, qdepth, perms )
```

- `steps` — transitions taken, decremented globally.
- `depth` — `--τ-->*` closure depth for `◇`, `□`, and fixpoint unrolling.
- `size` — maximum `|R|` for environments in `▷_η`, and maximum component count
  for constructed witnesses.
- `qdepth` — maximum quote depth (§6.4) of names admitted into any instantiation
  domain.
- `perms` — the `K` of §6-N6.

In the F1R3FLY reading, `steps` is phlo and the rest are shard configuration. In
the standalone tool all five are CLI flags.

### 9.2 The interval judgement

```
P ⊨_β φ  ⇒  ⟨m, M⟩          m, M ∈ {0,1},   m ≤ M
```

read as: `m = 1` implies `P ⊨ φ`; `M = 0` implies `P ⊭ φ`; `m < M` means
**unknown at this budget**.

```
⟦¬φ⟧        =  ⟨ 1 − M(φ),  1 − m(φ) ⟩
⟦φ ∧ ψ⟧     =  ⟨ min(m,m'), min(M,M') ⟩
⟦φ ∨ ψ⟧     =  ⟨ max(m,m'), max(M,M') ⟩

⟨α⟩φ, ∃, |   :  m = max over enumerated witnesses of m
                M = 1 if the enumeration was cut short by β,
                    else max over witnesses of M

[α]φ, ∀, ▷   :  M = min over enumerated witnesses of M
                m = 0 if the enumeration was cut short by β,
                    else min over witnesses of m

minfix       :  unroll upward from ⟨0,0⟩; on exhaustion return ⟨m_current, 1⟩
maxfix       :  unroll downward from ⟨1,1⟩; on exhaustion return ⟨0, M_current⟩
```

The **pair** form, rather than a single three-valued Kleene value, is what makes
negation correct under fixpoint alternation. A single `unknown` value propagated
through `¬` loses the information about *which* direction the approximation was
conservative in, and a `minfix` nested under a negation inside a `maxfix` then
reports the wrong side.

### 9.3 Properties, as proof and test obligations

**Soundness.** If `P ⊨_β φ ⇒ ⟨1, M⟩` then `P ⊨ φ`. If `P ⊨_β φ ⇒ ⟨m, 0⟩` then
`P ⊭ φ`. By induction on `φ`, with the cut-short cases discharged by the
direction of the default.

**Budget monotonicity.** If `β ≤ β'` componentwise, then
`⟦φ⟧_{β'} ⊆ ⟦φ⟧_β` as intervals: `m_β ≤ m_{β'} ≤ M_{β'} ≤ M_β`. Cheap to test
and it is the property that makes `unknown` trustworthy rather than merely
honest.

**Exactness.** If every quantifier and guarantee in `φ` is typed by a finitely
satisfiable namespace (§8.6), every fixpoint converges within `depth`, and no
enumeration is cut short, then `m = M` and the answer is the unbounded one.

The conjecture that the finitely-satisfiable fragment is *both* decidable and
adequate for a namespace-relative bisimulation is stated in `RHO-PORTING.md` §9
as open item 2. This document does not assume it; it only assumes exactness,
which is immediate.

---

## 10. Conformance obligations

A conforming implementation must pass all of the following. These are the
spec's teeth; an implementation that skips them is not conforming even if it
answers correctly on the corpus.

**C1 — Canonicalisation is sound.** For random `P`, `𝒩(P) ≡ P`, checked by
verifying that each rewrite applied is an instance of a §4 axiom.

**C2 — Canonicalisation is stable (metamorphic).** Generate `P`, apply a random
sequence of `≡`-preserving rewrites — commute a `|`, α-rename a binder, insert
`*@Q` for random `Q`, split or merge a `new` — and assert `𝒩` is unchanged.
This catches canonicaliser bugs that a differential test against a naive oracle
misses, because the naive oracle has the same blind spots.

**C3 — Congruence agrees with `rhocaml`.** Exhaustively, on all closed terms up
to 6 components, quote depth ≤ 3, over a 3-name alphabet: `𝒩(P) = 𝒩(Q)` iff
`rhocaml`'s `structurallyEquivalent P Q`, and `≡_N` iff `nameEquivalent`.

**C4 — `𝒩` refines the rholang normal form.** For every term that both accept,
if the rholang normaliser and sorter produce equal `Par`s then `𝒩` produces
equal canonical forms. The converse must **fail**, and a regression test should
pin the failing witness from §5.4 — this is the discrepancy, and silently
"fixing" it in either direction is a bug.

**C5 — Reduction is conservative over `rhocaml`.** `P --τ--> P'` in this LTS
iff `rhocaml`'s `reduceOnce` reports a step, on every corpus term without `new`.

**C6 — The derived forms hold.** D1–D9 of §8.4, as property tests, against
directly implemented primitives.

**C7 — Budget monotonicity.** §9.3, on random `(P, φ, β ≤ β')`.

**C8 — Negation under alternation.** A hand-built suite of formulae with
`minfix` under `¬` under `maxfix`, checked at a budget deliberately too small,
asserting the interval is on the correct side. This is the case that will be
wrong first.

**C9 — Exactness.** For formulae wholly within the finitely-satisfiable fragment
and a generous budget, `m = M` on every corpus entry.

**C10 — Namespace logic agreement.** Agreement with `rhocaml`'s `satisfies` on
the namespace-logic fragment, modulo its known `Activity` substitution defect
(`logic.ml` carries a `bug:` comment on collision handling, and both it and
`mc.ml` manufacture the substituted name as `@(x!(0) | y!(0))`, which is a
stand-in for freshness rather than freshness). Treat `rhocaml`'s `Activity`
answers as advisory and its `Mixture` and congruence answers as authoritative.

---

## 11. Open items

**[TBC-1] — `;` groups in receipts.** rholang 1.4 separates groups with `;`
while `&` joins within a group. The reading this document would adopt is that
groups are *alternatives* — the receipt commits when some one group is fully
matched — making `;` a guarded choice. That reading is not confirmed and is not
implemented in v1. It interacts with §7.2, since a choice needs either a
committed-choice τ rule or a labelled transition per group. Needs confirmation
before v1 freezes, because the knot-encoding corpus uses joins and would use
groups if they mean what is guessed here.

**[TBC-2] — `RevealAll`.** SLMC carries `RevealAll of string * formastnode`
alongside `Reveal`. The reading this document would adopt is the iterated form:
`P ⊨ a ®* φ` iff `P ≡ new b̄ in P'` for the *maximal* `b̄` and `P'{a.../b̄} ⊨ φ`
under some indexing of `a`. This needs to be checked against FoSSaCS'04 before
implementation; it is not derivable from `Reveal` and the rest, so guessing
wrong means a wrong connective rather than a missing one.

**[TBC-3] — Whether `≡_N` is the right name equivalence.** This document uses
structural congruence of quoted processes, following Meredith–Radestock and
`rhocaml`. If the eventual target is bisimulation rather than congruence, name
equivalence arguably wants to be *bisimilarity* of the quoted processes — a
strictly coarser and considerably more expensive relation, which would change
§3, §6 and the whole cost profile of §6-N6. This is the highest-leverage open
question in the document and should be settled before R1 starts.

**[TBC-4] — Which freshness v1 implements.** §8.3 specifies `N u ∉ η. φ` in
general but v1 implements only the unforgeable reading `N u ∉ @⊤. φ`. The weak
reading needs a notion of "the name universe constructed so far", which is a
stateful notion the current LTS does not carry.

**[TBC-5] — `⟨η ? u⟩` and joins.** Per §7.2 the input modality observes only
single-bind receipts. A joined receipt is not `⟨η?u⟩` composed with itself, and
neither source logic has a connective for it. Either a `k`-ary input modality
is added or the limitation is documented in the user manual. Interacts with
[TBC-1].

**[TBC-6] — Match and ground data.** Out of scope in §2.1, but every real
rholang contract uses them, so the F1R3FLY corpus is unreachable without them.
Adding `match` adds a spatial-pattern sublanguage that overlaps the logic's own
spatial connectives, and the relationship between the two is worth designing
rather than accreting.

---

## 12. Change log

| Rev | Date | Change |
|---|---|---|
| 0.1 | — | Initial draft. §5 findings from `f1r3node-rust@4a25cf48`. |

# F1R3Ware — development plan, version 4

**Stage two: grading.**
Implementing `F1R3Space/Softwhere/where-context-labels.tex` §15, against the
`fuzzyware` graded where-clause papers.
Supersedes `f1r3ware-dev-plan-v3.md` · August 2026

Version 3 closed the ten stage-one questions and phased the crisp checker.
Version 4 records six stage-two decisions, and the largest structural change
they force is a **reordering**: because the restriction to `⊨ true` removes the
outer modality, grading needs nothing from the context-label apparatus, and
Phases 4 and 5 — the largest and highest-risk of version 3 — leave the critical
path.

---

## 1. Decisions, closed

Version 3's Q1–Q10 stand except where noted. The stage-two decisions are
numbered G1–G6.

| | Question | Decision |
|---|---|---|
| G1 | What "2d reals" means | **`prin:metric`.** The clause value is *one*-dimensional — the power `s·c` — and confidence is the Fisher metric at that point. `(s,n)` lives in a learning-rule layer, never in the semiring. |
| G2 | Unknown propensity | **Query the questioner.** The elaborator halts, names the site, and offers interval semantics or a refined query. It does not silently emit a substochastic kernel and it does not refuse outright. |
| G3 | `peek` (`<<-`) | **In.** Reverses **Q6**. Peek is the plasticity operator; without it `dec:frame` has no substitute for the graded papers' `rem:plastic`. |
| G4 | `ℝ≥0` clause values | **Rates, with time units.** Not a bare jump chain. `Δt ~ Exp(a₀)` is in scope. |
| G5 | Resolution architecture | **One implementation, parameterised.** Layer 2 is a single arithmetic driven by a sealed discipline enum; backends fork only at the trajectory layer. |
| G6 | Where `λ₀` lives | **A parameter to `⊨`.** The judgement becomes `P ⊨_{β;Λ} φ ⇒ v`. `Λ` is a *rate environment*, kept separate from the budget `β`. |

### Why G6 is separate from β, and why it is a map

β bounds a resource and can be exhausted; `Λ` is a physical constant and cannot.
Folding `Λ` into β would put a rate into `CutReason`, which means nothing.

A single scalar `λ₀` multiplying every propensity scales `a₀` by `λ₀`, leaves
every ratio `aᵢ/a₀` fixed, and scales `Δt` by `1/λ₀`. **A uniform `λ₀` is
therefore exactly a choice of time unit and has no other content**, so no sweep
over it is informative. `Λ` is consequently a total map from sites to `ℝ>0`,
keyed by a namespace formula `@φ` on the site's channel. Constant `Λ` is unit
choice; non-constant `Λ` is kinetics, and only the latter is worth sweeping.

### What G1 and G6 jointly buy, and what they cost

They compose only through the new parameter: the power `s·c ∈ [0,1]` is
dimensionless, so the PLN propensity is `λ₀ · (s·c)` with `λ₀` drawn from `Λ`.
The papers supply the power and never the rate, so there is no default here and
none is invented.

The cost is that a term no longer determines its own dynamics. For F1R3Ware that
is right — it is an offline study tool and sweeping is the point. For f1r3node
it is not, and where a running shard obtains its rates is **not settled by this
plan**; see Risk RG4.

### The keying reunifies this with the weight-map story

| piece | lives in | keyed by | dimension |
|---|---|---|---|
| the graded clause | the term | candidate | dimensionless |
| the rate environment `Λ` | the judgement | site (`@φ`) | time⁻¹ |

`weighted-gslt` carried both in one map, which is why it needed the partition
discipline to keep that map single-valued. Splitting them *explains* the PLN
paper's remark that a single-valued clause makes the partition unnecessary: the
partition was doing the work of a missing second parameter. Because the keying
is the one `rho-weighted`'s `RateMap` already uses, that type ports across
nearly unchanged even as `Partition` is deleted (Phase G4).

---

## 2. The three layers

The seam that matters is not "which backend" but where the backends stop sharing
code.

| | Layer | Algebra-dependent? | Crate |
|---|---|---|---|
| L1 | enumeration: term → candidates, conflict components, maximal matchings | no | `fw-lts` (exists) |
| L2 | weighting and resolution: which set are the alternatives, whether they normalise, whether components interleave | **parameterised**, one impl (G5) | `fw-grade` (new) |
| L3 | trajectory: repeated application, owning time and side-state | **yes**, one impl per backend | `fw-sim` (new) |

L3 is not an architectural preference. The backends step different carriers:

| backend | steps | side-state |
|---|---|---|
| `Crisp` | one term | none |
| `Stochastic` | one term | clock; propensity cache |
| `PLN` | one term | clock; the learner's `(s,n)` fibre; eligibility trace |
| `Born` | a vector over configurations in `⊕_C H_reg(C)` | the register |

The `Born` backend never holds a term.

### The sealed discipline enum

The three dials are not independent, and every illegal combination is a known
bug — maximal progress over *candidates* is the interleaving inflation that
`prop:causal` was strengthened to rule out; normalisation together with
rate-with-units destroys the absolute `a₀` that G4 depends on. So L2 exposes a
sealed enum rather than three booleans, illegal states unrepresentable, in the
idiom version 3 used for `Budget`/`Checkable`.

| discipline | alternatives | normalise | progress | consumes `Λ` |
|---|---|---|---|---|
| `Crisp` | candidates | none | interleave | no — no clock |
| `Stochastic` | candidates | none (rates) | interleave | **yes** |
| `JumpChain` | candidates | per-component | interleave | no — cancels |
| `Born` | maximal matchings | per-component | maximal | no — amplitudes |

`ClauseLogic` declares `discipline()` alongside the existing `is_pure()`. Three
of four rows ignore `Λ`, which is evidence the parameter is in the right place.

**`JumpChain` is retained although nothing selects it.** It is what
`rem:gillespie` says the graded semantics actually defines, and under G5 it costs
nothing to build. It therefore serves as a differential oracle: `Stochastic` and
`JumpChain` on one term must agree on the *sequence of states* and differ only in
the clock — Obligation `ob:jump`.

**PLN is not a fourth discipline.** By G1 it is `Stochastic` verbatim, plus a
`LearningRule` at L3. Four backends, three disciplines, and the PLN backend
inherits the SSA stepper rather than duplicating it.

**`Born` has no proceed branch.** G2's interval carrier requires `V` ordered;
`C` has no order, so refusal is `Born`'s only behaviour on an unknown. A
derivation, not a special case.

---

## 3. Architecture

```
f1r3ware/
  crates/
    fw-arena/     + the peek arrow; the graded formula sort ψ
    fw-logic/     + ClauseLogic::Value : CommutativeSemiring
                  + discipline(); is_pure() unchanged
    fw-lts/       + peek in candidates / matchings / redex / fire      (G3)
    fw-grade/     NEW — layer 2: one arithmetic, four disciplines      (G5)
    fw-sim/       NEW — layer 3: Crisp, Stochastic, PLN, Born          (G1,G4)
    fw-check/     + Λ in the judgement; halt-and-query                 (G2,G6)
    fw-parse/     + peek accepted; graded clauses; `with rates { }`
    fw-labels/    unchanged — deferred, off the critical path
    fw-solve/     unchanged — deferred, off the critical path
    fw-conform/   + seven obligations, two retired
    f1r3ware/     the binary
```

Version 3's P1–P5 stand. Three principles are added.

**P6 — resolution is written once.** G5. Any arithmetic over candidates,
components or matchings that appears in `fw-sim` is a bug; `fw-sim` consumes
what `fw-grade` produces.

**P7 — the rate never enters the term.** G6. `Λ` reaches `fw-grade` from the
judgement. A graded program with no `Λ` in sight is still a legal classical
program, which is what `rem:oneslot` and the conservativity theorem require.

**P8 — groundedness is decided statically, so G2's query fires once.** Under
`dec:frame` the strata collapse to two rungs (`fw_logic::stratum`), so
groundedness is a syntactic property of the term and not of any run. The query
therefore happens at **elaboration**, once per `(P, Λ)`, never inside a
trajectory. Without this, a study sweep of ten thousand lives would stop to ask
ten thousand times.

---

## 4. What the two-rung collapse forces, and what it pays for

`fw_logic::stratum`'s finding applies verbatim to the graded modality: a clause
containing `⟨K⟩_V` consults the transition it gates, so under `dec:frame` it is
ungrounded. **Every live graded clause is therefore modality-free and
structural.** One loss and two gains.

The loss is the graded modality, unusable in the clause until an ambient frame
is on the table — which would cost `prop:closure`.

The first gain is a convergence: the modality-free graded fragment is exactly
`choice-formulae`'s `prop:bottom` fragment, χ = ⊥, the fragment that demands no
choice and the fragment the ZX pipeline extracts. The frame decision lands on it
independently.

The second is engineering. Structural clauses satisfy `rho-weighted`'s
requirement **R3 by construction**, which licenses locality of reclassification
and hence Gibson–Bruck incremental propensity. Since `dec:charge` bills every
clause evaluation including candidates that never fire, that incrementality is
not optional at simulation scale.

---

## 5. Peek, in detail (G3)

`dec:frame` stands as written. The redex grows to *consumed data + peeked data +
receipt*, and `prop:closure`'s proof goes through unchanged, since the redex is
still a sub-multiset of the components. `op:plasticity` and **Q6** close
together.

**The asymmetry is confined to matchings.** Two peeks of one datum do not exclude
each other; a peek and a consume do, in one direction only — and
`conflict_components`' union-find assumes symmetry. The repair keeps both
structures honest:

* **components** merge on *datum sharing*, symmetric, union-find **unchanged**.
  Over-merging is safe: a component is a unit of contention, not a claim of
  exclusion.
* **matchings** carry the asymmetry. A maximal matching may contain any number
  of peeks of a datum plus **at most one** consume of it, with the consume
  applied last.

So `conflict_components` is untouched and the peek case is confined to
`maximal_matchings` and `fire`.

Two side effects. Peek **multiplies** candidates rather than partitioning them,
since a peeked datum is available to every candidate at once, so the budget bill
under `dec:charge` rises with peek arity (Risk RG1). Against that, a peeked datum
persists across steps and is therefore stable in the dependency graph — peek is
friendly to the incremental propensity of §4. Purity is untouched: a peek is a
receipt, not a clause evaluation, so `is_pure` remains true for all three graded
backends.

---

## 6. Phases

Phase 3 has not yet frozen its enumerator, which is why G3 lands as an amendment
to it rather than as new work later. Risk R5 of version 3 said exactly this.

**Phase 3′ — peek into the enumerator** *(small; must precede any freeze)*
`Comp::Recv` gains the peek arrow; `fw-parse` accepts `<<-` where it previously
raised a named error. `def:cand`'s injective assignment, `def:redex`,
`maximal_matchings` and `fire` each gain a peek case per §5. `conflict_components`
unchanged, with a comment saying why.
**Green:** `ob:peek`.

**Phase G1 — the value interface** *(medium)*
`ClauseLogic::Value : CommutativeSemiring`, with the stage-one interval lattice
as the `Bool` instance and nothing above the interface moving. The `V`-interval
carrier `⟨v_lo, v_hi⟩` for ordered `V`. The graded formula sort ψ in `fw-arena`,
with `⌈β⌉` bridging to the crisp evaluator. `discipline()` on `ClauseLogic`.
**Green:** `ob:unit`, `ob:mono` (regained at `V`).

**Phase G2 — `fw-grade`** *(medium)*
Layer 2: one arithmetic, four disciplines, illegal states unrepresentable.
Reads `Contention` from `fw-lts`, evaluates clauses through `ClauseLogic`,
emits the weighted step structure.
**Green:** `ob:discipline`, `ob:support`, `ob:complete`.

**Phase G3 — the rate environment** *(small)*
`P ⊨_{β;Λ} φ`. `Λ` total and definite at elaboration — it comes from the
questioner, so there is no reason for it to be unknown, and requiring
definiteness keeps G2's query attributable solely to guard groundedness. One
source of interval width, not two. Script surface `check P |= true with rates
{ … }`; the *term* grammar is untouched. Halt-and-query per P8.
**Green:** `ob:clock`.

**Phase G4 — `fw-sim`, the `Stochastic` backend** *(medium; the first runnable
simulator)*
Port `rho-weighted` v0.3.1's SSA, `Generator::from_graph`, and the study/graph
surfaces onto `fw-arena` formulae. **Delete `Partition` and its enforcement
funnel** — a single-valued clause makes it unnecessary. Gibson–Bruck
incrementality per §4. `JumpChain` built alongside as the oracle.
**Green:** `ob:jump`.

**Phase G5 — PLN** *(medium)*
`LearningRule` at L3 owning `(s,n)`; the implicit natural-gradient revision step
of `thm:natgrad`; the eligibility trace as a message on a channel private to the
learner, per `cor:local` — no backward pass, no retained reduction graph.
Cross-check against `fibre.py` E1–E6 and `ecology.py`.

**Phase G6 — `Born`** *(large; highest risk)*
Port the quantum unravelling; the register-indexed carrier
`⊕_C H_reg(C)`; maximal progress; refusal-only on unknown. Constrained to the
staged, token-conserving, dual-rail fragment of quantum v6's `find:safe`.

**Phase G7 — context labels and σ** *(deferred)*
Version 3's Phases 4 and 5, unchanged in content and no longer blocking. Needed
only when the right-hand side of `⊨` stops being `true`.

---

## 7. Obligations

Two retire, seven are added, the rest carry over.

| | Obligation | Fate |
|---|---|---|
| `ob:dual` | duality as intervals | **no graded counterpart.** The graded sort has no negation, so swap-and-complement has nothing to act on. Record the absence; do not fake it. |
| `ob:alt` | negation under fixpoint alternation | crisp sort only, for the same reason |
| `ob:agree` | interpreter and checker agree | generalised by `ob:support` |
| `ob:peek` | a peeked datum is not consumed; two peeks do not conflict; peek-and-consume orders one way | Phase 3′ |
| `ob:unit` | a `Bool`-valued clause reproduces stage one exactly | Phase G1 |
| `ob:support` | graded support = crisp enabled set (conservativity) | Phase G2 |
| `ob:discipline` | each backend consumes the level its discipline declares | Phase G2 |
| `ob:complete` | per-component weights compose as the algebra declares | Phase G2 |
| `ob:clock` | the state sequence is invariant under uniform `λ₀`; holding times scale as `1/λ₀` | Phase G3 |
| `ob:jump` | `Stochastic` and `JumpChain` agree on states, differ only in the clock | Phase G4 |

`ob:jump` is `λ₀`-independent by `ob:clock`, which is the cleanest available
statement of what G4 bought.

---

## 8. Spec amendments the decisions imply

Small edits to `where-context-labels.tex`, so note and implementation do not
drift. Best taken as one short amendment note, which this plan then cites.

1. **§3 scope** — remove `peek` from the out-of-scope list (G3).
2. **§5** — `def:cand`, `def:redex` and §6.5's marking each gain a peek case;
   state that components merge symmetrically and matchings carry the asymmetry.
3. **§16 `op:plasticity` → closed** by peek, with `prop:closure` explicitly
   surviving.
4. **§16 `op:match`, `op:intensional`** — unchanged; still closed as Q7 and Q4.
5. **§12** — the judgement becomes `P ⊨_{β;Λ} φ ⇒ ⟨m,M⟩`, with a sentence on why
   `Λ` is not a sixth component of β.
6. **§15** — the three parameters left open there are now instantiated: `V` is a
   commutative semiring with the interval lattice as the stage-one instance;
   `ClauseLogic` is the interface, now with `discipline()`; purity is declared
   and is true for all three graded backends. Add a paragraph on the rate
   environment.
7. **§10** — record that the two-rung collapse renders `⟨K⟩_V` ungrounded under
   `dec:frame`, and that the resulting fragment coincides with
   `choice-formulae`'s χ = ⊥.
8. **New proposition** — uniform `λ₀` is a choice of time unit
   (`ob:clock`'s content).

---

## 9. Risks

**RG1 — peek arity inflates the budget.** Peek multiplies candidates and
`dec:charge` bills every clause evaluation. *Mitigation:* peeked data are stable
in the dependency graph, so §4's incremental propensity is worth the most exactly
where the risk bites; measure on the forager before Phase G4 closes.

**RG2 — the modality-free graded fragment may be too thin.** The two-rung
collapse forbids `⟨K⟩_V` in a live clause. *Mitigation:* check against the actual
clauses in `forager.py` and `ecology.py` **before** Phase G2. If they need the
graded modality, the ambient frame returns to the table and `prop:closure` is its
price — a different rule and a different theory, not a refactor. This is version
3's R5 in its second form.

**RG3 — the `rho-weighted` port.** v0.3.1 was verified against stable 1.75 with
no dependencies; F1R3Ware's baseline and the egglog toolchain differ.
*Mitigation:* port the algorithms into `fw-sim` rather than depending on the
crate, and keep its 91 tests as the differential corpus.

**RG4 — `Λ` for a running shard.** G6 puts the rate in the question, which is
right for a study tool and says nothing about where f1r3node gets one.
*Mitigation:* name it as an open item rather than letting the decision look
total. Note in passing that `prin:pricek`'s argument transfers verbatim — no
purely dynamical criterion selects a rate environment, and an ecology is what
prices one; `ecology.py`'s `kappa` parameters already do this job under another
name.

**RG5 — three fixpoints and now a clock.** Version 3's R4 stands, with the SSA
loop wrapped around it. *Mitigation:* P8 keeps groundedness out of the loop
entirely, which is the main defence; `ob:mono` continues to run at budgets
deliberately too small.

---

## 10. Shortest path to something running

Phase 3′, G1, G2, G3 and G4 give a tool that reads a term carrying graded
clauses, elaborates it under a declared rate environment, refuses or queries
where a guard is ungrounded, and runs a Gillespie trajectory with a clock — plus
`JumpChain` beside it as the oracle. That exercises six obligations, deletes a
partition discipline, and needs nothing from the label apparatus.

G5 then costs one layer-3 implementation rather than a backend, which is the
whole return on decision G1.

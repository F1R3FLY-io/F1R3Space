# F1R3Ware stage two — delivery note

**Artefact:** `f1r3ware-stage-two-grading.patch` (136 KB, 3,412 lines,
2,898 insertions / 63 deletions across 33 files)
**Against:** `F1R3FLY-io/F1R3Space`, repository root
**Implements:** `f1r3ware-dev-plan-v4.md` Phases 3′, G1, G2, G3, G4 and the
learning rule of G5
**Toolchain:** stable rustc 1.75.0, no dependencies, `std` only
August 2026

---

## Applying it

```
git clone https://github.com/F1R3FLY-io/F1R3Space.git
cd F1R3Space
git apply f1r3ware-stage-two-grading.patch
cd Softwhere/f1r3ware
cargo test
cargo run -p f1r3ware -- examples/firewall.fw
```

Verified end to end from a clean clone: **59 tests passing, 0 warnings.**
`cargo build` and `cargo run --theory` both clean; the binary's output on the
worked example is unchanged for every pre-existing entry.

One caveat about the environment rather than the patch: `Cargo.lock` in the
repository is lockfile format 4, which needs a newer cargo than 1.75. Testing
under 1.75 requires `version = 3` in that file. The patch does **not** change
it — the lockfile edit was reverted before the diff was taken, so nothing here
downgrades anyone's toolchain.

## What is in it

| | Crate | Lines | Realises |
|---|---|---|---|
| new | `fw-grade` | 984 src + 433 test | layer two — one resolution arithmetic, four disciplines |
| new | `fw-sim` | 583 src + 550 test | layer three — `Crisp`, `Stochastic`, `JumpChain`, the PLN learning rule, and the adapter |
| patched | `fw-arena` | +71 | `Bind`, and peek through canonicalisation and scoring |
| patched | `fw-lts` | +61 | peek in candidates, `compatible`, matchings and firing |
| patched | `fw-parse` | +56 | `<<-` accepted and printed |
| patched | `fw-conform`, `fw-logic` | +23 | the generator now emits peeks |

`fw-grade` depends on **nothing** — not on `fw-arena`, not on anything in the
workspace. Layer two's arithmetic needs candidate indices and clause values and
never terms, and the crate is written to prove that rather than assert it.
`fw-sim/src/adapter.rs` is the whole of the wiring back to the real machinery,
at 193 lines including its documentation.

## Obligations

Ten new, all green, plus the fifteen existing ones which stay green through the
peek refactor — including `ob:sound`, `ob:stable` and `ob:scope`, whose fuzz
generator now emits peeked binds, so canonicalisation is exercised against
guards that read without consuming.

| Obligation | Where |
|---|---|
| `ob:peek` | six tests in `fw-grade`; a parser/printer round trip and a one-step differential in `fw-sim` |
| `ob:unit` | `ob_unit_a_boolean_clause_reproduces_stage_one` |
| `ob:support` | `fw-grade`, and against the real `fw_check::Checker` in `ob_support_against_the_real_checker` |
| `ob:discipline` | `ob_discipline_each_consumes_the_level_it_declares`, `ob_discipline_the_table_is_what_the_plan_says` |
| `ob:complete` | `born_completion_is_per_component` |
| `ob:clock` | `ob_clock_*`, in the model and on a parsed term |
| `ob:jump` | `ob_jump_*`, in the model and on a parsed term |
| `ob:mono` | `ob_mono_intervals_shrink_with_budget` |
| `ob:dual` | **retired.** No negation in the graded sort, so swap-and-complement has nothing to act on. Recorded in `COVERAGE.md`, not faked. |
| `ob:alt` | crisp sort only, same reason |

Two of these carry negative controls, because without them they would pass
vacuously: `ob:clock` is paired with a non-uniform `Λ` that *does* move the
ratios, and `ob:natgrad` is paired with the Fisher information evaluated at the
prior count, which is wrong by O(1) rather than merely less accurate.

### Measured

* `ob:clock` — 200 steps, worst deviation of the holding times from `1/λ₀`
  scaling: **0.000e+00**. State sequences identical.
* `ob:jump` — 150 steps, `Stochastic` and `JumpChain` agree on every state and
  every candidate index; the jump chain's `a₀` is `1.0` at every step.
* `ob:natgrad` — 20,000 random `(s, n, x)`: worst `|revision − natural-gradient
  step|` with the Fisher information at the posterior count **< 1e-12**; at the
  prior count, **> 0.1**.
* `ob:stable` — 200,000 revisions, **0** escapes from `[0,1]`; the explicit
  control escapes.
* `prop:rm` — every `k ∈ {1, 4, 9, 64, 512}` has divergent `Σηⱼ` and convergent
  `Σηⱼ²` at `N = 2·10⁵`, so `k` is a transient parameter and only mortality can
  price it.

## Three findings from building it

**1. The plan's discipline table had `JumpChain` wrong, and the sealed enum is
what caught it.** Version 4 gave it per-component normalisation. A CTMC's
embedded jump chain normalises *globally*, `P(i→j) = q_ij/a₀`; per-component is
the Born condition, and giving it to `JumpChain` weights every component equally
regardless of mass, falsifying `ob:jump` on any term with more than one
component. Corrected in `fw_grade::discipline`, pinned by the test, and the plan
is amended in place. The meta-point is evidence for G5 itself: as three
independent booleans this would have looked like a plausible configuration; as
one row of one sealed table it was checkable.

**2. `Bind` is the right granularity, and one arrow per receipt was not.** The
plasticity case is a *mixed* receipt — consume the datum, peek the belief — so
peek cannot be a property of the receipt's arrow. Splitting `subjs: Vec<Name>`
into `binds: Vec<Bind>` puts peek on the datum and persistence on the receipt,
which is what `rem:linear` says they are, and it is why the parser no longer
folds `<<-` into the group's arrow check. The peek flag scores *before* the
subject, so a peek and a consume on one channel are never congruent — a
one-line decision in `score_term` that keeps N1–N6 honest.

**3. A term-stepping backend must memoise the reveal.** `Arena::open_new` mints
fresh atoms, so revealing a term twice gives two flat terms whose candidate
indices do not correspond — and layer three makes three passes over each state
(contention, a weight per candidate, then fire). The adapter caches per state.
This is now RG6 in the plan: `Born` inherits it, and nothing written against
`System` may assume `reveal` is a pure function of the term.

## The shape the decisions actually took in code

Worth reading in this order, since each is short and each is one decision made
concrete:

* `fw-grade/src/discipline.rs` — G5. Three dials, four named rows, and the
  three illegal combinations named as the bugs they are.
* `fw-grade/src/rate.rs` — G6. `Λ` total and definite, separate from `β`, with
  `is_uniform` distinguishing a choice of time unit from kinetics.
* `fw-grade/src/resolve.rs` — the whole arithmetic, and `elaborate`, which is
  G2's halt-and-ask. P8 is why it is a function called once per `(P, Λ)` rather
  than a check inside the loop.
* `fw-grade/src/semiring.rs` — G1's trait boundary. `Cx: Semiring` and *not*
  `Ordered`, so `Ival<Cx>` does not typecheck, so `Born` has no proceed branch.
  The derivation from the design note is a fact about the trait graph rather
  than a runtime check.
* `fw-sim/src/pln.rs` — G1's second half. PLN is `Stochastic` plus a
  `LearningRule`; there is no fourth discipline, and the PLN backend inherits
  the SSA stepper rather than duplicating it.

## Not built

* **`Born`** — Phase G6. It steps a vector over configurations rather than a
  term, so it shares layers one and two and nothing else.
* **The graded formula sort ψ in the arena** — Phase G1's remaining half. Until
  it lands, `fw-sim`'s adapter wraps the *crisp* guard, which is the plan's
  `ExprGuard`: a candidate's value is the site's declared weight when the guard
  is definitely true, zero when definitely false, and an interval on unknown.
  That is enough to run every obligation against the real evaluator and it is
  the shape `ob:agree` needs a graded counterpart of.
* **`Λ` keyed by namespace formula.** `SiteKey` is currently the receipt
  occurrence index — stable within a step, which is all resolution needs. The
  `@φ` keying is a one-function change in the adapter and is what makes
  `rho-weighted`'s `RateMap` port across.
* **Phases G7, and version 3's Phases 4–5** — context labels and `σ`. Not
  blocking, and not touched.

## What this leaves open, unchanged from the plan

RG2 remains the risk to watch: the two-rung collapse forbids `⟨K⟩_V` in any
live clause, and whether that bites is answerable cheaply by reading the clauses
in `forager.py` and `ecology.py`. Nothing in this delivery makes that question
easier or harder; it is still worth answering before Phase G2 is called done,
because the ambient frame is a different rule and a different theory rather than
a refactor.

RG4 also stands: putting the rate in the question is right for a study tool and
says nothing about where a running shard gets one.

## Suggested next steps, in order

1. **Read the clauses in `forager.py` and `ecology.py` against RG2.** Cheap,
   and it is the only thing that could invalidate the frame decision.
2. **The spec amendment note** — §8 of the plan, eight small edits to
   `where-context-labels.tex`. It is smaller than this patch and the plan
   already cites it.
3. **Phase G1's remaining half**: ψ in the arena, replacing `ExprGuard`.
4. **`SiteKey` as `@φ`**, which unlocks the `rho-weighted` port and with it the
   study/graph surfaces.

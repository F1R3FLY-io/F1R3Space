# Coverage

Tracked against the specification's own numbering, so nothing here is a
silent gap. `where-context-labels.tex` is the spec; the phase names are the
development plan's.

## The twelve conformance obligations (§14)

| | Obligation | Status |
|---|---|---|
| `ob:sound` | canonicalisation is sound, guards included | **green** — `ob_sound`, 200-term corpus with guards carrying quotes and restricted names |
| `ob:stable` | canonicalisation is stable under perturbation | **green** — `ob_stable` |
| `ob:scope` | scope minimisation respects guard occurrences | **green** — `ob_scope`, the witness pinned as a regression |
| `ob:react` | the reaction condition bites | Phase 4 — needs context labels |
| `ob:derived` | E1–E14 as property tests | partial — E1 (`⟨0⟩`), E13/E14 (`◇`,`□`) implemented; E2–E12 need labels (Phase 4) |
| `ob:dual` | duality as intervals at every budget | **green for the implemented pair** — `ob_dual`; `⟨K]`/`[K⟩` are Phase 4 |
| `ob:agree` | interpreter and checker agree; unknown never fires | **green within F1R3Ware** — `ob_agree`. The cross-repo half, against f1r3node's reduction on `feature/cost-accounting-transpiler`, is Phase 6 |
| `ob:mono` | budget monotonicity | **green** — `ob_mono` over a four-rung ladder |
| `ob:alt` | negation under fixpoint alternation | Phase 4 — needs `minfix`/`maxfix` |
| `ob:ground` | stratified guards converge; the others sit at unknown | **green** — `ob_ground`, both terms of Proposition 10.3 |
| `ob:closure` | composition closure | **green** — `ob_closure` |
| `ob:conserv` | agreement with draft 0.1 on guard-free input | Phase 6 — needs the `f1r3space` binary in the same workspace |

Seven green, one partial, four owed to Phases 4 and 6.

## Implemented from the logic (§7)

Propositional; `0`; `φ | ψ`; `# ⋈ k`; `x : η`; `*η`; the process nominal;
`free(a)`; `⟨0⟩φ` and its dual; `◇φ` and its dual. Name formulae: `topN`,
`botN`, `¬`, `∧`, `∨`, `@φ`, and the name-term nominal.

## Deliberately not implemented, and why

* **Context labels and the four modalities** (§6, §8) — Phase 4. `⟨0⟩` is
  E1, the identity-context case, which is the part that needs no label
  language.
* **`σ` provenance and the constraint store** (§9) — Phase 5, the largest
  and highest-risk phase. Per **Q7** the output-label case returns a *set*
  of constraints, `prop:mgu` restated as the variable-pattern case.
* **Typed quantification and fixpoints** (`∃u:η`, `μ`, `ν`) — Phase 4/5;
  they share the constraint store with the receipt's pattern variables.
* **`φ ▷_η ψ`, `rev`, `hide`, `fresh`** — carried over from draft 0.1;
  `op:guar` is unsettled and `rev`/`hide` want the label-side `new` of
  `op:new`.
* **`peek` (`<<-`)** — **Q6**, out of scope for this revision. The parser
  rejects it with a named error rather than mis-modelling it: a peek does
  not consume its datum, so Definition 5.1's injective assignment and
  Definition 6.5's marking both need a case.
* **`match`, ground data, `bundle`, `contract` sugar** — out of scope in
  the spec itself (§3).

## Two findings from building it

**1. Under `dec:frame`, Definition 10.5's strata collapse to two rungs.**
The frame is the redex, and a redex is `x1!(S1) | … | xm!(Sm) | for(ȳ α x̄
where c)P'` — it contains *exactly one* receipt, whatever the arity of the
join. So there is never a lower-stratum receipt in the frame for a
stratum-`k+1` guard to be interpreted over. Every guard is either
transition-free (stratum 0) or self-referential (no stratum), and there is
nothing in between. This is a consequence of the frame decision, not of the
implementation; an ambient frame would populate the middle strata and would
also cost Proposition 5.7. See `fw_logic::stratum`.

**2. N3 does most of N6's work before N6 runs.** Splitting a restriction
across the connected components of the binder-sharing graph reduces almost
every binder block to a singleton, where no permutation is needed. The first
draft of `n6_reports_rather_than_guesses` failed for this reason: five sends
on five distinct bound names split into five blocks of one. Forcing the
binders to share a component is what exercises N6 at all. This is the
concrete form of the draft-0.1 README's remark that "the `k` in `k!` is tiny
in practice" — and it means the residual pseudo-canonical cases are narrow
but real, which is exactly the profile the Phase 1 spike has to measure.

## Stage two — grading

Implemented against `f1r3ware-dev-plan-v4.md`'s six decisions G1–G6. Two new
crates, `fw-grade` (layer two) and `fw-sim` (layer three), plus the peek
amendment to Phase 3.

| | Obligation | Status |
|---|---|---|
| `ob:peek` | a peeked datum is not consumed; two peeks do not conflict; peek-and-consume orders one way | **green** — six tests in `fw-grade`, a parser/printer round trip and a one-step differential in `fw-sim` |
| `ob:unit` | a `B`-valued clause reproduces stage one exactly | **green** — `ob_unit_a_boolean_clause_reproduces_stage_one` |
| `ob:support` | graded support = crisp enabled set | **green** — in `fw-grade`, and against the real `fw_check::Checker` in `fw-sim`'s `ob_support_against_the_real_checker` |
| `ob:discipline` | each backend consumes the level its discipline declares | **green** — `ob_discipline_*` |
| `ob:complete` | per-component weights compose as the algebra declares | **green** — `born_completion_is_per_component` |
| `ob:clock` | the state sequence is invariant under uniform λ₀; holding times scale as 1/λ₀ | **green** — worst deviation 0 at 200 steps, with a non-uniform negative control |
| `ob:jump` | `Stochastic` and `JumpChain` agree on states, differ only in the clock | **green** — `ob_jump_*` |
| `ob:mono` | budget monotonicity, now at `V` | **green** — `ob_mono_intervals_shrink_with_budget` |
| `ob:dual` | — | **retired at stage two.** The graded sort has no negation, so swap-and-complement has nothing to act on. Recorded, not faked. |
| `ob:alt` | — | crisp sort only, same reason |

Not implemented: the `Born` backend (Phase G6) and the graded formula sort ψ
(Phase G1 in the arena — `fw-sim`'s adapter currently wraps the *crisp* guard,
which is the plan's `ExprGuard`).

### Three findings from building it

**1. The plan's discipline table had `JumpChain` wrong.** It gave it
per-component normalisation. The embedded jump chain of a CTMC normalises
**globally** — `P(i→j) = q_ij/a₀`. Per-component normalisation is the Born
condition, and giving it to `JumpChain` would weight every component equally
regardless of mass, which falsifies `ob:jump`. Corrected in
`fw_grade::discipline`, pinned by `ob_jump_*`, and the corresponding row of the
development plan should be amended.

**2. Peek needs the reveal memoised, and that is not incidental.**
`Arena::open_new` mints fresh atoms, so revealing a term twice yields two flat
terms whose candidate indices do not correspond. Layer three asks for
contention, then for a weight, then fires — three passes over one state — so
the adapter caches the reveal per state. Any future backend that steps a term
inherits this requirement.

**3. `Bind` is the right granularity, and one arrow per receipt was not.**
The plasticity use case is a *mixed* receipt — consume the datum, peek the
belief — so peek cannot be a property of the receipt's arrow. Splitting
`subjs: Vec<Name>` into `binds: Vec<Bind>` puts peek on the datum and
persistence on the receipt, which is what `rem:linear` says they are. The peek
flag scores before the subject, so a peek and a consume on one channel are
never congruent.

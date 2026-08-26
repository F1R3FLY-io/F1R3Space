# F1R3Ware

A bounded interval checker for the rho calculus **with `where` clauses**,
against the context-labelled hybrid logic of
`F1R3Space/Softwhere/where-context-labels.tex`.

Distinct from `f1r3space`, which remains the reference implementation of the
`MC-Rholang` draft-0.1 semantics note. The spec is explicit that it replaces
rather than extends that design — the label language, the transitions, the
symbolic-input machinery, satisfaction at the process sort, the derived
forms (whose polarity inverts), and the modality set, which grows from three
primitives to four.

```
cargo test                                  # the conformance suite
cargo run -p f1r3ware -- examples/firewall.fw
cargo run -p f1r3ware -- --theory           # the rho theory as an egglog program
```

## Layout

| Crate | Realises |
|---|---|
| `fw-arena` | §3–§4 — one arena for terms **and** formulae; N1–N6 with the three deltas |
| `f1r3eq` | the equational engine port, the `Canon` adapter, the egglog theory, the shared laws |
| `fw-logic` | §10 — N-guards, P-guards, strata, and the `ClauseLogic` interface |
| `fw-lts` | §5 — candidates → conflict components → maximal matchings → `(comm)` |
| `fw-check` | §7.2, §10.4, §12 — the interval evaluator and the budget |
| `fw-parse` | the spec-facing surface syntax (see the Q9 note in that crate) |
| `fw-conform` | §14 — the obligations, as a reusable suite |
| `fw-grade` | §15 — stage two, layer two: one resolution arithmetic, four disciplines |
| `fw-sim` | stage two, layer three: `Crisp`, `Stochastic`, `JumpChain`, and the PLN learning rule |

## The four ideas the implementation turns on

**One arena, terms and formulae together.** §4's N5 delta. Guard equality is
an identifier comparison for the same reason congruence is, which is what
makes Decision 4.4 — guards compare syntactically, ratified by **Q4** —
cheap rather than merely decidable.

**The guard is discharged at `(comm)`, not at satisfaction.** Remark 5.4.
Spatial and propositional connectives see it as inert syntax; only the
modalities consult it, through the transition relation, where the polarity
of the surrounding modality supplies the right quantifier automatically. A
receipt guarded by `⊥` is a component that is present and cannot move —
`dead_guard_is_inert_not_absent` pins the difference.

**Candidates are enumerated as conflict components and maximal matchings
from the first commit.** Definition 5.1 asks only for candidates, which is
what `MeTTaIL-Rust`'s `runtime/src/matchings.rs::enumerate_matchings`
already does one rule instance at a time. Stage two needs the cross-receipt
structure: conflict is a shared datum or a shared **linear** receipt,
components tensor rather than sum, and a component's alternatives are its
maximal matchings. Building it that way now avoids rewriting the hottest
code in the checker when grading lands.

**The checker returns an interval, and says which quantifier was cut.**
`Verdict { must, may }`, with negation as swap-and-complement. Decision 10.4
makes the same carrier load-bearing for the *definition*: ordered by
information, every clause is monotone, negation included, and the least
fixed point from all-unknown is what makes satisfaction well defined on
P-guards rather than merely approximate.

## On the equational engine

**Q3 settled on egglog**, and the argument is checkable in the house
codebase: `MeTTaIL-Rust`'s `macros/src/logic/` generates reflexivity rules,
per-constructor congruence rules for every argument position, and
thread-local `Vec` pools to make the encoding affordable. All three are an
e-graph's *invariant* rather than its input. egglog is ascent plus
congruence closure.

That engine needs a newer toolchain than the `Canon` baseline this workspace
builds on, so `f1r3eq` ships the rho theory **as an egglog program**
(`--theory`) rather than linking the engine. Three things in that encoding
are load-bearing: `|` is a `MultiSet` container and not a binary operator
with AC rewrite rules; `Proc`/`Name`/`Form` are three mutually recursive
sorts; and the reflexivity and congruence rules are conspicuously absent.
What the program cannot yet state is N3 and N6 — the binder requirements —
which is precisely what Phase 1's encoding spike settles, and saying so in
the emitted theory is the honest statement of where the spike starts.

`Canon` meanwhile is the compiling default and the differential oracle, and
it is honest about its own incompleteness: when N6's permutation search
exceeds `perms` the term is flagged pseudo-canonical, and
`EquationalEngine::equal` returns **unknown** rather than false. A cut-short
search is not evidence of non-congruence.

## Stage two, in one paragraph

Grading needs nothing from the context-label apparatus, because with `true` on
the right of `⊨` there is no outer modality: the checker stops checking and
becomes an *elaborator*, turning a term whose receipts carry graded clauses
into a weighted transition structure that a backend then runs. So `fw-grade`
and `fw-sim` sit on Phases 0–3 and the label phases are deferred. `fw-grade`
depends on nothing at all — layer two's arithmetic needs candidate indices and
clause values, never the arena — and `fw-sim::adapter` is the whole of the
wiring back to `fw-arena` and `fw-lts`.

The judgement gains a parameter: `P ⊨_{β; Λ} φ`, with `Λ` a rate environment
rather than a budget component. A uniform `Λ` is exactly a choice of time unit
and has no other content, which is `ob:clock`; a non-uniform `Λ` is kinetics.

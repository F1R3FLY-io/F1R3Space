# f1r3space

A model checker for the **rho calculus** — rholang with `new`, `@` and `*` —
against a hybrid logic combining Caires' spatial-behavioural connectives with
the name-sort connectives of namespace logic.

This is the reference implementation of `rho-slmc-semantics` draft 0.1. Every
module names the sections it realises, and the test suite is indexed by that
note's conformance obligations. It is deliberately dependency-free: `std` only,
so it builds offline and there is nothing between the specification and the code.

```
cargo test                                  # 25 conformance tests
cargo run -- examples/firewall.f1s          # worked example
cargo run                                   # read a script from stdin
```

## Layout

| File | Realises | Lines |
|---|---|---|
| `src/score.rs` | §5.3 — the total order, mirroring the node's `ScoreTree` | 73 |
| `src/term.rs` | §2–§6 — terms, hash-consing, canonicalisation N1–N6 | 842 |
| `src/lts.rs` | §7 — the labelled transition system | 405 |
| `src/logic.rs` | §8.1 — the two-sorted formula AST, derived forms D1–D9 | 214 |
| `src/check.rs` | §8.2–§9 — the bounded interval checker | 846 |
| `src/parse.rs` | surface syntax and printing | 651 |
| `src/main.rs` | script runner | 158 |
| `tests/conformance.rs` | obligations C1, C2, C4, C6, C7, C8 | 525 |

## The three ideas the implementation turns on

**Congruence is `TermId` equality.** Terms are hash-consed in canonical form, so
`P ≡ Q` is a `u32` comparison — no search at comparison time. All the work is in
`Arena::mk`, which runs N1 (reflection: `*@P → P`, `@(*x) → x`), N2 (the
component multiset, structural), N3 (scope minimisation, including splitting a
restriction across the connected components of the binder-sharing graph), N5
(sorting) and N6.

**N6 is where the hardness is, and it is bounded.** The node's normaliser
assigns de Bruijn levels in *declaration* order, so its normal form is strictly
finer than structural congruence — by exactly permutation of restriction
binders. `canonicalise_binders` closes that gap by choosing the least-scoring
permutation. Because N3 has already minimised every scope, the `k` in `k!` is
tiny in practice; when it is not, the term is flagged pseudo-canonical via
`Arena::is_exact` rather than silently answered wrong.

**The checker returns an interval, not a Boolean.** `Verdict { must, may }`.
`must` is a sound lower bound, `may` a sound upper bound, `must < may` is
*unknown at this budget*. Negation is swap-and-complement, which is what keeps
alternating fixpoints on the correct side — a single three-valued Kleene value
gets `minfix` under `¬` under `maxfix` wrong.

## Surface syntax

```
proc  Server = for(req <- @(0)){ *req } | for(req <= @(@(0)!(0))){ *req }
proc  Secret = new k in { k!(0) }

form  Allowed = [ ~({@(0)} \/ {@(@(0)!(0))}) ? u ] ff
check Server |= Allowed
check Secret |= rev b. <{b} ! topN> 0
```

Namespaces: `topN`, `botN`, `~N`, `N /\ N`, `N \/ N`, `@(F)`, `{x}`.
Modalities: `<N ! N> F`, `<N ? u> F`, `<tau> F`, and the `[...]` duals.
Also `ev`, `always`, `exists u : N.`, `forall u : N.`, `fresh u notin N.`,
`rev`, `hide`, `free(x)`, `#= k`, `* N`, `x : N`, `guar[N](F, G)`,
`maxfix X(). F`, `minfix X(). F`.

`set depth N`, `set size N`, `set steps N`, `set perms N` adjust the budget.

## What is not implemented

Tracked against the note's open items, so nothing here is a silent gap.

- **`OPEN` / bound output.** A transition whose label mentions a revealed atom
  is suppressed by `RES`, which is sound: the output modality is *defined* on
  free outputs, and extrusion is observed through revelation
  (`rev b. <{b} ! topN> φ`). Adding `OPEN` would widen the modality's domain.
- **Congruence fallback for pseudo-canonical terms** (note §6.2). `is_exact`
  reports the condition; the backtracking search that would recover exactness
  above the permutation budget is not written.
- **Input transitions for joined receipts** — TBC-5. `in_steps` skips receipts
  with more than one bind; `COMM` handles joins directly, so τ is unaffected.
- **`;` group separators** — TBC-1, pending confirmation of their semantics.
- **`match`, ground data, `bundle`** — TBC-6. Needed before the node's own
  contracts are reachable.
- **The `rhocaml` differential harness** — obligations C3, C5 and C10. That is
  Phase R0 infrastructure and needs the OCaml oracle standing up first.
- **The environment generator for `guar`** is a v0.1 placeholder: multisets of
  at most `size` components drawn from `x!(0)`, `for(u <- x)0` and `*x` over the
  namespace's witnesses. Sound as a refuter, weak as a confirmer, which is why
  the guarantee's lower bound is always widened away.

## One thing the tests found

`c6_d9_activity` — the derived form for `Activity` only agrees with a direct
implementation because the instantiation domain is read off the `u : {a}`
conjunct in the continuation rather than being the whole name sort. With a naive
domain the derived form returns *unknown* where the direct one returns *false*,
so D9 would hold semantically but fail at the level of the bounded checker. That
is the note's formula-directed instantiation (§7.4) earning its place: it is not
an optimisation, it is what makes the collapse of the modality set survive
bounding. See `demanded_ns` in `src/check.rs`.

## Licensing

Written from the semantics note, which was itself written from Caires
(FoSSaCS'04), Meredith–Radestock (TGC'05), `leithaus/rhocaml` and
`F1R3FLY-io/f1r3node-rust`. No SLMC source was consulted. Apache-2.0.

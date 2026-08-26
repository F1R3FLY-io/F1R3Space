# F1R3Ware — development plan, version 3

**Implementing `F1R3Space/Softwhere/where-context-labels.tex`**
Supersedes `f1r3ware-dev-plan-v2.md` · August 2026

All ten questions are now closed. Version 3 records Q3 (egglog) and Q9 (tree-sitter), and folds in `F1R3FLY-io/MeTTaIL-Rust`, which the Q3 answer pointed at and which turns out to change the shape of Phase 1 and the case for Q10.

---

## 1. Decisions, closed

| | Question | Decision |
|---|---|---|
| Q1 | Name | **F1R3Ware.** Crate `f1r3ware`, internal crates `fw-*`. |
| Q2 | Dependency posture | **Take the e-graph crates.** std-only stays with `f1r3space` as the draft-0.1 reference. |
| Q3 | Engine | **egglog.** Rationale sharpened in §2 — it is the closest relative of the `ascent` engine MeTTaIL-Rust already runs on. |
| Q4 | `op:intensional` | **Syntactic.** `dec:intensional` stands. No extensional path stubbed. |
| Q5 | `op:groups` | **Groups.** One guard per `;`-separated receipt group. TBC-1 closed. |
| Q6 | `peek_bind` | **Out of scope.** `<<-` rejected at parse time with a named error. |
| Q7 | `op:match` | Output-label case returns a **set** of constraints; `prop:mgu` restated as the variable-pattern case. |
| Q8 | `op:prims` | **Deferred** to Phase 5's cost measurements. `⟨K⟩` and `[K⟩` primitive in the interim. |
| Q9 | Parser | **Tree-sitter.** F1R3Ware consumes `rholang-parser` from `rholang-rs` behind `fw-parse`, pinned to the rev f1r3node uses. The formula and label language gets a tree-sitter grammar too, not a `.cf`. |
| Q10 | `fw-eq` location | **Standalone repo** (`f1r3eq`). §3 makes the case stronger than version 2 could. |

**Note on Q9, for the record.** Both bnfc forks were checked. `F1R3FLY-io/bnfc` has no Rust backend on any of its 28 branches; its nearest relevant asset is the TreeSitter backend (`f1c5101`), which is the `.cf → grammar.js` path `rholang-rs` descends from. `metaweta/bnfc` **does** have a complete Rust backend — 1,224 lines emitting a typed AST, a logos lexer, a LALRPOP grammar, a printer, a visitor skeleton and a Cargo project, wired to a `--rust` flag with an hspec suite. It was not taken. Two consequences worth carrying forward: (i) its test suite asserts on generated *text* and never compiles the output, so anyone who does pick it up later owes a build-and-round-trip smoke test first; (ii) the F1R3FLY ecosystem now has three parser stacks — tree-sitter in `rholang-rs`, LALRPOP in MeTTaIL-Rust, LALRPOP-via-BNFC in `metaweta/bnfc`. That is an observation, not a problem to solve here, but it is the sort of thing that is cheaper to notice than to discover.

---

## 2. Q3 — why egglog, stated precisely

The `ascent` comparison is exact, and checking MeTTaIL-Rust turns it into a concrete argument rather than an analogy.

**MeTTaIL-Rust is currently hand-rolling congruence closure in Datalog.** `macros/src/logic/` is 5,352 lines, of which `equations.rs` (217) and `congruence.rs` (851) generate, per language:

- **reflexivity rules** — `eq_cat(t, t) <-- cat(t)` for every category;
- **auto-generated congruence rules** — for every constructor and every argument position, including inside `List` and `Bag` literals, so that `eq(x,y) ⇒ eq(f(x), f(y))`, described in the source as "demand-driven ... only equate terms that already exist, not synthesize new ones";
- **the user's `equations` block** on top of those.

`equations.rs` also carries thread-local `Vec` pools "for zero-allocation iteration" — a hand-built performance workaround for exactly the pressure this encoding creates.

**All three of those are the e-graph's invariant rather than its input.** Reflexivity, congruence, and the demand-driven restriction are not rules you write against an e-graph; they are what the union-find plus the hashcons *is*. And the amortization matters: the egg paper's headline contribution is **rebuilding** — deferred, amortized restoration of the congruence invariant — which is precisely the amortization a Datalog encoding of congruence closure does not get, because it re-derives eagerly on every new equality.

So the accurate statement of Q3's rationale is: **egglog is ascent plus congruence closure.** Same Datalog-with-lattices programming model, same seminaive incremental execution, same "rules as data" surface — with roughly a thousand lines of generated rule machinery replaced by the data structure's own invariant. That is a better argument for egglog than anything in version 2's menu, and it is an argument from the house codebase rather than from the literature.

Three further fits, now that the requirements can be checked against something real:

| Requirement | How egglog answers it | House precedent |
|---|---|---|
| **R-a** three mutually recursive sorts (Proc, Name, Formula) in one arena | multi-sort datatypes, native | MeTTaIL-Rust already has `types { Proc Name }` |
| **R-b** AC monoid `\|` without an AC rewrite-rule explosion | `ContainerValue` — a multiset is a value, not a pair of rewrite rules | `runtime/src/hashbag.rs` (437 lines) is `HashBag(Proc)`, the same carrier |
| **R-f** a certificate that each rewrite instances a congruence axiom (`ob:sound`) | proof-reconstruction API | nothing equivalent today |

### 2.1 What Q3 does *not* settle: binders

Version 2's menu had `slotted-egraphs` as the only option answering N6's binder permutation and `ob:scope` structurally. Choosing egglog does not make those requirements go away; it relocates them. But the relocation is much cheaper than version 2 assumed, because **MeTTaIL-Rust has already picked a binding discipline**: `moniker 0.5`, with `runtime/src/binding.rs` (337 lines) and first-class binding in the generated AST — capture-avoiding, cross-category substitution.

`moniker` is a *nominal* library, which is the same family the slotted e-graph work draws on. So the open question narrows from "which engine" to "which encoding of binders into egglog", with two candidates and a house answer already in play:

- **(a) nominal, via the `moniker` discipline** — reuse what MeTTaIL-Rust does, and give egglog a canonical-under-α representation to hashcons. Cheapest, and it inherits whatever is already correct.
- **(b) slots as an egglog container plus an e-class analysis carrying the slot set** — version 2's option 5, which was "the fallback if both spike results are bad" and is now the only alternative to (a).

That is Phase 1's question, and it is an encoding spike, not an engine bake-off.

---

## 3. MeTTaIL-Rust as prior art and reuse surface

This is new to version 3 and it is the largest change. `MeTTaIL-Rust` (branch `dev`) is a workspace of `macros`, `runtime`, `languages`, `repl`, `prattail`, `query`, `ascent_syntax_export`. From a `language! { types / terms / equations / rewrites }` block it generates AST enums with first-class binding (`moniker`), LALRPOP grammars with bidirectional display, substitution methods, and an ascent rewrite engine. `languages/src/` ships `rhocalc.rs` (1,006 lines), plus `ambient.rs`, `lambda.rs`, `space.rs`, `calculator.rs`.

Four pieces bear directly on F1R3Ware.

**`runtime/src/matchings.rs` is `def:cand`.** Fifty-three lines: `enumerate_matchings` picks one candidate per group with distinct context indices and no reuse — "the rule should fire once per valid assignment". That is the spec's "injective assignment of the patterns of `r` to messages resting in `P`", already written and already exercised by the rho-calculus COMM rewrite. **P3 is therefore not a from-scratch build; it is a generalisation.** What exists enumerates injective assignments *within one rule instance*. What fuzzyware v5 needs is the cross-receipt structure on top: candidates conflict when they share a datum or a **linear** receipt, conflict components tensor rather than sum, and a component's alternatives are its **maximal** matchings. That is a strictly larger enumerator around a correct inner loop.

**`runtime/src/hashbag.rs` is R-b's carrier, already chosen.** `HashBag(Proc)` with `ps.*sep("|")` in the concrete syntax is the AC multiset for `|`. Whatever `f1r3eq` does about parallel composition should agree with it rather than invent a second representation.

**The `equations` block is not hypothetical.** Version 2 called S5 — one engine serving F1R3Ware's `≡` and MeTTaIL's `Theory` equations — the strategic payoff, in the conditional. It is not conditional: `equations { (NQuote (PDrop N)) = N ; }` is in the README, `logic/equations.rs` compiles it, and `rewrites` alongside it already carries the COMM rule, the drop rule, and the conditional congruence `if S ~> T then (PPar {S, ...rest}) ~> (PPar {T, ...rest})`. **A rho `Theory`'s equations and F1R3Ware's structural congruence are the same object today, in the same organisation, compiled twice.**

**This is what makes Q10 right.** `f1r3eq` as a standalone repo has two consumers on day one — F1R3Ware's `≡`, and a migration target for `logic/equations.rs` + `logic/congruence.rs` — and a third later in f1r3node's normalizer at compile time.

### 3.1 What is *not* being proposed

Not a rewrite of MeTTaIL-Rust. `ascent` is load-bearing for the **rewrite** engine as well as the equation engine, and rewriting is directed reduction, which is not what equality saturation is for. The proposal is narrower and should be evaluated on numbers before it is committed to:

> Replace the generated reflexivity and per-constructor congruence rules, and the user `equations` block, with an egglog e-graph — leaving `rewrites` on ascent — and measure against the existing thread-local-pool implementation on `rhocalc.rs`.

If that measurement does not come out in egglog's favour on a real language, the F1R3Ware decision is unaffected and the migration simply does not happen. Keeping the two decisions separable is the point.

---

## 4. Architecture

```
f1r3ware/                              # new workspace, in F1R3Space
  crates/
    fw-arena/     one arena: Proc | Name | Formula, interned together
    fw-logic/     formula AST; N-guards; P-guards; stratification
    fw-lts/       candidates → conflict components → matchings; COMM
    fw-labels/    context labels; Inst; the reaction marking
    fw-solve/     the constraint store; σ provenance; witnesses
    fw-check/     interval evaluator; the four modalities; budget
    fw-parse/     tree-sitter: rholang-parser for terms,
                  a new grammar for φ / η / K            (Q9)
    fw-conform/   the twelve obligations, as a reusable suite
    f1r3ware/     the binary

f1r3eq/                                # standalone repo            (Q10)
  the EquationalEngine port, the egglog adapter, the Canon oracle,
  and the shared conformance laws
```

### The five principles

**P1 — one arena for terms *and* formulae.** §4's N5 delta; what makes `dec:intensional` (ratified by Q4) an identifier comparison.

**P2 — port with adapters, laws shared.** The house pattern from the cost-accounting branch: one trait, one construction site, conformance laws as free functions over the trait, as `oslf.rs` does with `law_sound` and `law_reject_underfunded`. Q3 means the port now has **two** adapters rather than four — `Egglog` as the default and `Canon` (the lifted draft-0.1 canonicaliser) as the differential oracle. The port survives the decision because the oracle needs it, not because the engine is still open.

```rust
pub trait EquationalEngine {
    type Class: Copy + Eq;
    fn intern(&mut self, t: TermRef) -> Self::Class;
    fn equal(&mut self, a: Self::Class, b: Self::Class, b: Budget) -> Verdict;
    fn representative(&self, c: Self::Class) -> TermRef;
    fn certificate(&self, a: Self::Class, b: Self::Class) -> Option<Proof>;
}
```

**P3 — conflict components and maximal matchings from day one**, generalising `enumerate_matchings` rather than starting fresh (§3).

**P4 — `ClauseLogic` as an interface from the first commit** — §13's five operations plus `PURE` declared, not assumed. `NGuard` and `PGuard` at stage one; `ExprGuard` wrapping the node's boolean guard so `ob:agree` has a counterpart.

**P5 — the two quantifiers are never collapsed.** §11's warning: the modality evaluator returns a verdict plus which quantifier was cut and why.

---

## 5. Phases

**Phase 0 — unblock and set up** *(small)*
Repoint f1r3node's `[patch]` and `rholang/Cargo.toml:46` at the pushed `rholang-rs` branch `feature/cost-accounting-transpiler` (`02cef80`); drop the `skip-worktree` workaround from `docs/cost-accounting/transpiler.md`; verify a clean-clone build. Stand up `f1r3eq` and the `f1r3ware` workspace.

**Phase 1 — the binder-encoding spike** *(medium; the one remaining engine question)*
No longer a four-way bake-off. Build `f1r3eq` on egglog with the `Canon` oracle, and settle **one** question: nominal-via-`moniker` (a) versus slots-as-container (b). Measures:

| Measure | Why it decides something |
|---|---|
| Exactness: how often `Canon` reports pseudo-canonical vs. how often each encoding saturates in budget | N6, the `perms` budget, `Arena::is_exact` |
| `ob:scope`: does the guard-occurrence edge have to be coded, or is it structural | the delta the spec says will be implemented wrongly |
| Agreement with `moniker`'s substitution on the `rhocalc.rs` corpus | (a) only earns its cheapness if it actually inherits what is already correct |
| Certificate quality: is `ob:sound` a checked artefact or a property test | `ob:f` |

Second workstream, unchanged from version 2 and still important: prototype **namespace entailment** here rather than in Phase 5. It is the same engine on a much smaller language, and Phase 5 depends on it (R1). Q3 helps — entailment is where egglog's Datalog side earns its place, and it is the part of the engine that Q4's simplification did *not* remove.

**Phase 2 — arena and congruence** *(medium)*
One arena over three sorts. N1–N6 with the three deltas. `dec:intensional` as identifier equality on normalised guards, with no extensional path behind it.
**Green:** `ob:sound`, `ob:stable`, `ob:scope`.

**Phase 3 — reduction and the transition relation** *(medium)*
Generalise `enumerate_matchings` to conflict components and maximal matchings. Guarded `COMM` with the redex frame. Linear and persistent receipts; `<<-` rejected at parse time. `NGuard`; the stratification checker as a syntactic certificate that is not budgeted; the Fitting least-fixed-point iteration in the information order from all-unknown. The two terms of Prop. 10.3 as day-one fixtures.
**Green:** `ob:closure`, `ob:ground`.

**Phase 4 — context labels and the four modalities** *(medium)*
Label grammar; `def:wflabel` checked at parse time; `Inst(K)` with the all-σ continuation obligation; the reaction marking as a condition on the *derivation*, not the residual. Four modalities, environment quantifier outermost in all four, P5's cut reporting.
**Green:** `ob:react`, `ob:dual` — the latter as intervals at budgets deliberately too small.

**Phase 5 — σ provenance and the constraint store** *(large; highest risk)*
Output-label solving: Eq. (9.1)'s three conjuncts as one store, label specification and term guard as symmetric participants, returning a **set** of constraints per Q7. Input-label enumeration bounded by `|comps(Nf(P))|^m`. The store shared between receipt pattern variables and the formula's `∃u:η` binders. Namespace entailment lands here, prototyped in Phase 1.

**Phase 6 — derived forms, conformance, two differentials** *(medium)*
E1–E14 and N1–N2 as property tests during bring-up, then the direct implementations deleted per `ob:derived`. `rem:polarity` gets a prominent comment: an output label observes the term's input capability. `ob:conserv` against the draft-0.1 `f1r3space` binary; `ob:agree` against f1r3node's reduction on the cost-accounting branch via `ExprGuard`.
**Green:** `ob:derived`, `ob:agree`, `ob:mono`, `ob:alt`, `ob:conserv`.

**Phase 7 — stage-two hooks** *(small)*
`ClauseLogic::Value` generalised from the interval lattice to a commutative semiring, interval as the stage-one instance. §13's own point: a bounded distributive lattice makes the semiring interface honest from the start, and "fires when definitely true" becomes "fires when the value is not 0" — the graded papers' condition verbatim.

---

## 6. Spec amendments the decisions imply

Small edits to `where-context-labels.tex`, so the note and the implementation do not drift:

1. **§16 `op:groups` → closed.** One guard per `;`-separated receipt group; record the grammar evidence.
2. **§16 `op:match` → closed with Q7's answer.** `prop:mgu` restated as the variable-pattern case; output-label case returns a set. Say that this is forced by the node's existing structured patterns rather than chosen.
3. **§16 `op:intensional` → closed as syntactic.** Note that only half the pair is answered — the `≡`-versus-bisimilarity question about `n≡` one sort up remains open.
4. **New scope exclusion in §3.** Add `peek` (`<<-`) to the out-of-scope list alongside `match`, ground data, `bundle`, `contract` sugar and `;`, with the one-line reason: a peek does not consume its datum, so `def:cand`'s injective assignment and `def:react`'s marking both need a case.
5. **§2 naming paragraph → F1R3Ware.**

---

## 7. Risks

**R1 — receptivity may be answerable only on a thin fragment.** `[K⟩` is what the context-label apparatus exists to obtain, and it carries the ∀ on the expensive quantifier. Without symbolic namespace entailment it degrades to unknown outside finitely satisfiable namespaces. *Mitigation:* prototype entailment in Phase 1. Principal risk, and the reason Phase 1 has two workstreams.

**R2 — the migration temptation.** MeTTaIL-Rust's congruence machinery is a good target, and it is not on F1R3Ware's critical path. *Mitigation:* §3.1's separability — the migration is measured on `rhocalc.rs` and can fail without touching the F1R3Ware decision.

**R3 — binder encoding turns out to be neither cheap nor structural.** If (a) does not inherit `moniker`'s correctness cleanly and (b) is as much work as the slotted paper suggests, the binder cost lands back in `f1r3eq`. *Mitigation:* `Canon` never leaves the tree, so there is always a working, if incomplete, `≡`.

**R4 — the fixpoints nest.** `dec:fitting`'s information-order iteration sits inside modality evaluation, which sits inside `minfix`/`maxfix` alternation: three levels sharing one budget. *Mitigation:* `ob:alt` and `ob:mono` run from Phase 3 at budgets deliberately too small.

**R5 — plasticity.** `op:plasticity`: the redex frame buys composition closure at the cost of the graded papers' plasticity, and the substitute is unchecked against the uses plasticity is put to there. *Mitigation:* check against `forager.py` and `ecology.py` **before** Phase 3 fixes the frame in code — the ambient frame is a different rule and a different theory, not a refactor.

---

## 8. Shortest path to something running

Phases 0, 1, 2, and a cut-down Phase 3 with `NGuard` only plus `⟨0⟩` and `◇` gives a tool that reads a term with guards, canonicalises it with a certificate, and answers reachability. That exercises five of the twelve obligations and produces the binder-encoding numbers that everything downstream depends on.

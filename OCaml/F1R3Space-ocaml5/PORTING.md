# F1R3Space — porting SLMC v2.01 from OCaml to Rust

## 0. What the upstream code actually is

8,701 lines across 22 files. Module graph, in dependency order (this is also the
port order):

| Module | LoC | Role |
|---|---|---|
| `namegen` | 56 | fresh/bound name minting, string-encoded |
| `piastnode` | 190 | π-calculus surface AST; nodes are `piastnode ref` (mutable sharing) |
| `ccastnode` | 275 | Conversation Calculus AST + translation into π |
| `equations` | 1,714 | surface AST → **finite equation system** (the normal form) |
| `process` | 2,667 | runtime process rep from the equation system; `process_set` + congruence |
| `iterator` | 424 | stateful cursors: splits, revelations, transitions |
| `formastnode` | 1,057 | spatial-logic formula AST |
| `checker` | 1,390 | on-the-fly model-checking algorithm, fixpoints, environments |
| `mclexer`/`mcparser`/`mcmain` | 887 | REPL frontend |

Two observations that shape everything below.

**The algorithmic heart is `process.ml`, not `checker.ml`.** `checker.ml` is
mostly a structural recursion over `formastnode` — big, but shallow. The cost
and the subtlety live in `process.ml`: `exists_congruent_n` decides structural
congruence of two processes up to permutation of restricted names, and it is
what makes the on-the-fly search terminate on bounded processes. Port order and
test effort should be weighted accordingly.

**The spatial connectives are witness enumerators.** `iterator.mli` exposes
exactly three: `comp` (enumerate all `P ≡ P₁ | P₂`), `reveal` (enumerate all
`P ≡ (νn)P'`), `react` (enumerate all transitions on a label). `Comp`,
`Decomp`, `Reveal`, `RevealAll`, `Hidden`, and every modality in
`formastnode.mli` are decided by driving one of these three to exhaustion. In
OCaml they are mutable cursors that raise `No_more_comps` / `No_more_reveals` /
`No_more_reacts`. In Rust they are `Iterator` impls returning `None`. This is
the single cleanest structural win of the port, and it is worth doing first
among the hard modules because it fixes the shape of `process`'s public API.

## 1. Phase 0 — oracle and corpus (before writing any Rust)

The OCaml build (see `ocaml/dune`) exists to be a **differential oracle**, not
to be maintained. Deliverables:

1. **Done.** The five published examples (gossip, ring, phones, arrow,
   choreography) are vendored verbatim in `ocaml/test/upstream/` with promoted
   goldens; all 12 checks return *satisfied* and match the OCaml 4.14 oracle
   byte for byte. See `ocaml/test/upstream/README.md`. Still worth adding: the
   Needham-Schroeder and Correspondence scripts from SLMC-K, where they parse
   under stock v2.01.
2. Promote each to a golden `.expected` via `dune promote`.
3. Write `tools/difftest.rs` (or a shell driver) that runs a `.slmc` script
   through both binaries and diffs stdout. Point it at the oracle with
   `make oracle`.
4. Note what the upstream examples reach that hand-written cases did not:
   parameterised fixpoints with argument lists (`maxfix X(inLnk). … X(newInLnk)`),
   a fixpoint recursive call passing a name bound by a modality, `hidden` nested
   inside `minfix` inside `hidden`, and `fresh a. fresh b. <f?(a,b)>`. Treat
   these as the acceptance bar for Phase 5, not Phase 0.
5. A grammar-directed generator (`proptest`/`arbitrary`) emitting random
   well-formed `defproc`/`defprop`/`check` scripts over a small name alphabet.
   Bound process size hard, then shrink on divergence. Almost every real bug in
   this port will be found here rather than by hand-written tests.

Exit criterion: `cargo test -p difftest` runs, and the corpus passes trivially
because the Rust side is still a stub that shells out to the oracle.

## 2. Phase 1 — frontend

`lexer.rs`, `parser.rs`, `ast.rs`.

The `mcparser.mly` grammar is **conflict-free LALR(1)** at 479 states with the
declared precedences (`%left PIPE DBLPIPE`, `%left IMPLIES EQUIV`, `%left OR`,
`%left AND`, `%nonassoc NOT`) — verified with `ocamlyacc -v`. So:

- **Lexer:** `logos`. The upstream lexer is 112 lines and keyword recognition
  is a `match` on the matched identifier, which maps directly.
- **Parser:** `lalrpop`, which takes the same precedence declarations. A
  hand-written Pratt parser is also viable and would give better errors, but
  LALRPOP lets you transliterate the 579-line grammar with high confidence that
  you have not silently changed the language. Recommendation: LALRPOP first for
  conformance, revisit later if error quality matters.
- One wart to preserve deliberately: `AND` is declared twice in the `%token`
  lists (as a formula connective and as the `defproc ... and ...` separator).
  ocamlyacc accepts this and treats them as one token. Do the same, and put a
  comment on it.
- `Piastnode.piastnode ref` is mutable-sharing for a reason (`astFN` walks it,
  and the CC translation splices). In Rust use an arena (`id_arena` or a plain
  `Vec<Node>` + `NodeId`) rather than `Rc<RefCell<_>>`. The AST is built once and
  then consumed by `equations`; ownership is genuinely tree-shaped after
  construction.

Exit criterion: Rust parses every corpus script and pretty-prints an AST that
round-trips. Compare against `show` output from the oracle.

## 3. Phase 2 — equations (the normal form)

`equations.rs`. 1,714 lines, but it is the *easiest* large module: mostly pure
transformation into the `equation` record (`num_pars`, `num_rests`,
`num_fnouts`, `num_bnouts`, `num_fninps`, `num_bninps`, `num_tests`, plus
`act_set`/`tau_set`/`test_set` arrays).

- `eqname = Fn of string | In of int | Rn of int | Pn of int` becomes a
  4-variant enum. Intern free names to `u32` symbols (`string_interner`) here
  and never carry `String` past this boundary. Upstream carries strings all the
  way into the checker and pays for it in every comparison.
- This is where `UnguardedRec` is detected. Match the error text exactly for now
  (the corpus diffs on stdout).

Exit criterion: for every corpus process, the Rust equation system is
isomorphic to the OCaml one. Add a debug dump on both sides to diff.

## 4. Phase 3 — process representation and structural congruence

`process.rs`. **This is the risk concentration point. Budget half the schedule
here.**

`process.mli` is a wide, index-heavy API — `find_label`, `find_fn_tau`,
`find_bn_tau`, `find_test`, `find_new_pos`, `react_label`, `react_tau`,
`extract_comps`, `rev_comps` — all threading raw `int` component/action indices
and `bool array` markers. Two strategies:

- **(a) Transliterate.** Keep the index discipline, wrap the indices in
  newtypes (`CompIx`, `ActIx`) so the type system catches the swaps that
  `int`-everywhere invites. Ugly, faithful, fast to get green.
- **(b) Redesign.** Model a process as a canonical multiset of components with
  an explicit restriction environment, and derive the `find_*` operations.
  Cleaner and much better suited to the extensions in §8 — but you lose
  line-by-line correspondence with the oracle exactly where you most want it.

**Recommendation: (a) first, (b) as a separate refactor once the corpus is
green.** The differential harness is what makes (b) safe, and it does not exist
in a trustworthy form until (a) passes.

`exists_congruent_n` deserves its own design note. It is a congruence test up to
permutation of restricted names — a graph-isomorphism-flavoured backtracking
search (`Array.create (num_comps p1) (-1)` as the correspondence map, `marker`
as the used-set, in `process.ml` around lines 2400-2410). In Rust:

- Compute a canonical invariant hash per component (sorted action multiset,
  arity profile, restriction count) to bucket candidates before backtracking.
  Upstream does not do this; it is a pure win and does not change the answer.
- `process_set` should be a `HashMap<Invariant, Vec<Process>>`, not a list.
- Keep the exact search order behind a feature flag during bring-up: if
  divergence appears, being able to fall back to upstream's order isolates
  "wrong answer" from "different witness".

Exit criterion: congruence agrees with the oracle on an exhaustive
small-process enumeration (all processes up to ~6 components over 3 names),
not just the corpus.

## 5. Phase 4 — iterators

`iterator.rs`. 21 mutable fields across three cursor types. Straight
`impl Iterator for CompIter` etc., with the exception-as-termination pattern
becoming `Option`.

The subtlety: `next_comp` must enumerate splits **without allocating the full
set**, because the whole point of on-the-fly checking is not materialising it.
Rust iterators are lazy by default, so this is the one place where the idiom
matches better than OCaml's. Do not be tempted to `collect()`.

## 6. Phase 5 — the checker

`checker.rs`. Structural recursion over `formastnode`. Mostly mechanical, with
three real hazards:

1. **Stack depth.** The OCaml recursion nests formula recursion inside witness
   enumeration inside congruence search. OCaml's default stack is generous and
   4.14 will happily go deep. Rust's 8 MB main-thread stack will blow on the
   larger corpus entries. Either spawn the checker on a thread with an explicit
   large stack, or use `stacker::maybe_grow` at the `check_formula` entry.
   Decide this in week one of the phase, not after the first crash.
2. **Fixpoints.** `MaxFix`/`MinFix` with a memo table of
   (process, formula-variable, arguments) → status. Upstream uses hashtables
   keyed on structures; in Rust, key on the interned/canonicalised process
   invariant from Phase 3. Getting the memo key wrong is the classic way to get
   a checker that is correct but exponentially slow, or subtly unsound on
   nested fixpoints. Test with deliberately nested `maxfix`/`minfix`.
3. **Global mutable state.** 18 top-level `ref`s across the codebase
   (`max_threads`, `check_counter`, `show_time`, `trace`, plus the process and
   property environments). Do not reproduce these as `static mut` or
   `lazy_static`. Thread a `&mut CheckerState` / `Session` struct. This is
   prerequisite work for ever running checks in parallel, which is the obvious
   first performance win Rust buys you (the composition split enumeration is
   embarrassingly parallel via `rayon`).

Exit criterion: full corpus differential-green, plus the property-based
generator running clean for a sustained soak.

## 7. Phase 6 — REPL and the Conversation Calculus extension

`main.rs` + `cc.rs`. Deliberately last.

- The REPL (`mcmain.ml`) is error-recovery plumbing around a `Lexing.lexbuf`
  stack for nested `load`. Reimplement with `rustyline` for history and editing
  — a real improvement over upstream, and it is the first thing a user notices.
- **Preserve exact stdout during bring-up** (prompts, `> `, the banner, the
  `* Process P satisfies the formula F *` phrasing), because that is what the
  golden corpus diffs on. Once the corpus is green, add a `--json` output mode
  and let the human-readable mode drift.
- `ccastnode.translate_ccast` is a self-contained source-to-source translation
  into π. It has no dependency on `process`/`checker`, so it can be ported by a
  second person in parallel with Phases 3–5.

## 8. Phase 7 — beyond parity

Worth naming now because it changes one decision above.

If F1R3Space is eventually to check **rho**-calculus processes rather than only
π, then the `process` representation of Phase 3 wants to be parameterised over
the calculus: names-as-quoted-processes changes `namegen`, changes what
`Reveal`/`Hidden`/`Fresh` mean, and makes the congruence check in
`exists_congruent_n` recursive (structural congruence of names is structural
congruence of processes). That is the argument for taking option (b) in Phase 3
sooner rather than later — but it is *not* an argument for taking it first.
Reach parity against the oracle, then generalise, with the corpus as the
regression net.

Other post-parity items, in rough value order: parallel witness enumeration via
`rayon`; a `check` API as a library crate (`f1r3space-core`) separate from the
CLI so a F1R3FLY node can call it in-process; counterexample/witness extraction
(upstream only reports yes/no plus an optional trace); WASM target for the
browser demo.

## 9. Licensing

Upstream SLMC is **GPL-2.0**. The current F1R3Space repo declares Apache-2.0.
A line-by-line Rust port is a derivative work and cannot be relicensed
unilaterally. Options: ship the port under GPL-2.0; obtain a relicensing grant
from Caires and Vieira (both reachable, and both have an interest in the tool
having a maintained successor); or do a clean-room reimplementation from the
published papers and the user's manual, which the algorithm descriptions in the
FoSSaCS'04 and TACAS'12 papers plausibly support but which forfeits the
differential-testing strategy that makes this plan tractable.

**Resolve this before Phase 1.** It is the only item here that can invalidate
the work rather than delay it.

## 10. Schedule sketch

| Phase | Work | Calendar (1 FTE) |
|---|---|---|
| 0 | oracle, corpus, difftest harness | 1 week |
| 1 | lexer, parser, AST | 1.5 weeks |
| 2 | equations / normal form | 2 weeks |
| 3 | process + congruence | 5 weeks |
| 4 | iterators | 1.5 weeks |
| 5 | checker + fixpoints | 4 weeks |
| 6 | REPL + CC | 2 weeks |
| | **parity** | **~17 weeks** |
| 7 | rho generalisation, parallelism, library API | open |

Phases 1–2 and phase 6's CC half parallelise across two engineers; phases 3–5
do not, and should stay with one person for coherence.

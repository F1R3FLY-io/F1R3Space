# F1R3Space — Rust port

## Status: front end done, semantic core not started

Read this table before anything else.

| OCaml module | LoC | Rust | State |
|---|---|---|---|
| `mclexer.mll` | 112 | `slmc-syntax/src/lexer.rs` | **done**, verified |
| `mcparser.mly` | 579 | `slmc-syntax/src/parser.rs` | **done**, verified |
| `piastnode.ml` | 190 | `slmc-syntax/src/{ast,print}.rs` | **done**, verified |
| `formastnode.ml` | 1,057 | `slmc-syntax/src/{ast,print}.rs` | AST + printer **done**; the substitution and free-name machinery is not |
| `ccastnode.ml` | 275 | `slmc-syntax/src/translate.rs` | **done**, verified (CC→pi translation, `namegen`) |
| `namegen.ml` | 56 | `slmc-syntax/src/translate.rs` | **done** |
| `mcmain.ml` | 196 | `slmc-cli/src/main.rs` | REPL **done** except `load`/`cd` |
| `equations.ml` | 1,714 | — | **not started** |
| `process.ml` | 2,667 | — | **not started** |
| `iterator.ml` | 424 | — | **not started** |
| `checker.ml` | 1,390 | — | **not started** |

Roughly 2,400 of 8,700 lines are ported. The remaining 6,200 are the model
checking algorithm itself, which `PORTING.md` budgets at about twelve weeks.
**`check` returns no verdict.** It prints

```text
*** NOT PORTED: check *** Process P |= <formula> ***
```

which cannot be mistaken for an answer by a human or by the harness. The
formula IS printed, through the ported `print_form`, so the parse and the
pretty-print are still verified against the oracle on every case even though
the answer is missing. A port that returned plausible-looking verdicts from an
unfinished checker would be far worse than one that returns none.

## What is verified, and how

```
$ make -C .. rust-difftest

  SLMC differential harness   OCaml oracle vs Rust port

  upstream/
    arrow                 12/14  lines       56ms   pending (2 check lines)
    choreography          15/18  lines        5ms   pending (3 check lines)
    gossip                15/18  lines        3ms   pending (3 check lines)
    phones                12/14  lines        7ms   pending (2 check lines)
    ring                  12/14  lines        5ms   pending (2 check lines)
  cases/
    00_smoke              18/22  lines        2ms   pending (4 check lines)
    01_behavioural        42/54  lines        3ms   pending (12 check lines)
    02_spatial            51/66  lines        2ms   pending (15 check lines)
    03_names_quant        27/34  lines        3ms   pending (7 check lines)
    04_params             62/65  lines        3ms   pending (1 check lines)
    05_conversation       52/62  lines        3ms   pending (10 check lines; …)
    06_fixpoint_args      24/30  lines        2ms   pending (6 check lines)
    07_cc_switch_crash     4/5   lines        3ms   expected divergence

  13 cases: 0 fully matching, 12 pending, 1 expected-divergence, 0 broken
  346/416 output lines identical, 67 awaiting the checker port
```

**346 of 416 output lines are byte-identical to the OCaml oracle. The other 70
are the `check` verdicts and one documented divergence.** Nothing is broken.

Every line the front end is responsible for — banners, prompts, `show`,
`list procs`, `list props`, the whole `parameter` family, `trace`, `pd`,
`help`, error messages, and the CC→pi translation — matches exactly. That
matters more than it sounds: `list procs` prints the *translated* pi term for a
CC declaration, so the oracle publishes the expected output for the entire
translation, fresh names and all.

Plus 23 unit tests in `slmc-syntax`, which pin the details most likely to be
got wrong silently (see below).

## Design decisions, and where they changed

**No dependencies.** `slmc-syntax` has an empty `[dependencies]`.
`PORTING.md` originally recommended LALRPOP, to avoid changing the language
while transcribing a 579-line grammar. That is withdrawn: the toolchain here is
Rust 1.75 and current proc-macro crates need 1.80+, and pinning a dependency
graph to old versions is worse than hand-writing a parser for a conflict-free
LALR(1) grammar. Zero dependencies is also the right answer for a crate a
F1R3FLY node will embed. The mitigation for hand-writing it is the differential
harness, which round-trips every AST node through the printers against the
oracle.

**Plain `Box`, not `Rc<RefCell<_>>`.** Upstream's `piastnode` puts every node
behind a mutable `ref`, but nothing assigns through those refs after
construction. If a later phase needs in-place splicing, use an arena
(`Vec<Node>` + `NodeId`), not interior mutability.

**Upstream quirks are preserved, and commented.** A few that will bite anyone
who "fixes" them:

- `0` is **not** an INT. `mclexer.mll:9` matches `['1'-'9']['0'-'9']*`, so a
  bare `0` lexes as `ZERO`. That is why `check P |= 0` means *void* while
  `check P |= 2` means *two components*.
- The CC `if (a=b) then P else Q` production **discards `a` and `b`** — the
  parser action is `CCIfThenElse($8,$10)`. It is an internal choice.
- `translate_ccastlist` recurses on the **tail first**, so
  `switch { a?(x).P; b?(x).Q }` prints as `{[l=b]. … + [l=a]. …}` — b before a.
  Getting the recursion order wrong changes the printed output.
- A CC declaration gains **two implicit parameters**, `up` and `here`,
  prepended. A CC process of arity 0 is invoked as `Sys(u,h)`.
- `list procs` shows the translated pi term; `show` shows the CC source. The
  harness caught this backwards on the first run.

## The one expected divergence

`cases/07_cc_switch_crash` pins a genuine upstream defect: a CC `switch` whose
branches disagree on parameter names raises `Ccastnode.Ill_formed_ast_cc`,
which `mcmain.ml` does not catch, killing the REPL with a fatal exception. The
Rust port deliberately does not reproduce that. The sibling
`.diverges` file marks the difference as intended, and the harness reports it
as `expected divergence` rather than a failure.

## Fresh-name numbering

`namegen.ml` has one counter shared by the CC translation and by the equation
normaliser. The normaliser is not ported, so the OCaml burns names the Rust
does not and every `#nameN` index is shifted, even where the terms are
structurally identical. The harness canonicalises `#nameN`/`$nameN` by order of
first appearance and reports those lines as
`match modulo #name numbering`. This stays correct once the normaliser lands:
if the two ever disagree *structurally*, the canonical forms still differ.

## Next: the semantic core

Order and rationale are in `../PORTING.md`. Three things learned here that
change how to approach it:

1. **`process.ml` is the risk, not `checker.ml`.** Budget half the remaining
   schedule for `exists_congruent_n`, the congruence test up to permutation of
   restricted names.
2. **Mutation-test the harness, don't trust corpus breadth.** Reversing the
   fixpoint argument list in `checker.ml` leaves all five published examples
   passing, because every parameterised fixpoint upstream ships has arity 1.
   `cases/06_fixpoint_args` exists to kill that mutation and is currently the
   only case that does.
3. **Decide the stack question early.** OCaml 5 grows fibre stacks
   dynamically, so the oracle will not overflow on the deep
   formula-inside-enumeration-inside-congruence recursion. Rust's fixed 8 MB
   main-thread stack will. Choose `stacker::maybe_grow` or a large-stack thread
   in week one of the checker phase, not after the first crash.

## Building

```
cd rust
cargo build --release
cargo test
cargo clippy --all-targets -- -D warnings
```

Or from the repo root: `make rust`, `make rust-test`, `make rust-difftest`.

# Porting SLMC v2.01 to OCaml 5.5.0

**Target:** OCaml 5.5.0 (released 2026-06-19), the current general release.
**Result:** builds warning-clean in bytecode and native, and produces
**byte-identical output** to the unmodified upstream source on OCaml 4.14.

## The whole port is 52 lines

Every stdlib call in the 8,701-line source was inventoried. Exactly one
identifier is gone in OCaml 5:

| API | Uses | Status in 5.5 |
|---|---|---|
| `Array.create` | **52** | **removed** — `array.mli` no longer declares it |
| `Array.make`, `Array.make_matrix`, `Array.of_list`, `Array.length`, `Array.to_list` | 31 | unchanged |
| `Hashtbl.*` (find/add/mem/remove/create/replace/clear/hash) | 461 | unchanged |
| `List.*` (length/iter/hd/tl/rev/mem/append/nth) | 419 | unchanged |
| `String.length`, `String.sub` | 9 | unchanged |
| `Lexing.*`, `Parsing.Parse_error` | 12 | unchanged, `Parsing` still ships unaliased |
| `Sys.time`, `Sys.getcwd`, `Sys.chdir` | 4 | unchanged |

The source uses no `Pervasives`, `Stream`, `Genlex`, `Sort`, mutable strings,
or `Obj` — the four usual OCaml 5 landmines are all absent. `ocamllex` and
`ocamlyacc` still ship with 5.5 and the grammar builds unchanged (479 LALR
states, zero conflicts).

So the port is:

```
Array.create  ->  Array.make
```

in `equations.ml` (9), `iterator.ml` (2), `process.ml` (41). This is
semantics-preserving by construction: pre-5.0 `Array.create` was a deprecated
alias for `Array.make`, not a distinct function. Note that upstream already
calls `Array.make` once, so the port makes the file internally consistent
rather than introducing a foreign style.

## What was deliberately *not* changed

Under `-w +a` the source also emits ~290 unused-variable and unused-open
warnings. **None were touched.** Two reasons:

1. They are not errors on any compiler, and silencing them means editing ~290
   lines across every module — a diff 6x the size of the port itself, with no
   functional benefit.
2. The Rust port depends on line-by-line correspondence with this tree. A large
   cosmetic diff makes every later "why does the Rust differ here?" question
   harder to answer.

The warning set is suppressed in `ocaml/src/dune` instead, where it is one line
and reversible. If you later want the tree clean under `-w +a`, do it as a
separate, single-purpose commit after the Rust port reaches parity.

Likewise unchanged: the mixed CRLF/LF line endings (12 files CRLF, 10 LF,
`piastnode.mli` with one stray CR). The `sed` was applied in-line so CR counts
are preserved exactly. `.gitattributes` marks `OCaml/** -text` to stop git
normalising them.

## Repository layout

```
OCaml/sl-mc-v2.01/            pristine upstream import — BYTE-IDENTICAL, never edited
ocaml/upstream-to-ocaml5.patch  the 52-line port, as one auditable file
ocaml/src/                    the maintained tree = pristine + patch
ocaml/provenance/             CI guard: re-derives ocaml/src from pristine + patch
ocaml/test/cases/             golden corpus (.slmc scripts + .expected outputs)
```

`make provenance` re-applies the patch to the pristine import and diffs
against `ocaml/src/`. If anyone edits `ocaml/src/` without recording it in the
patch, it fails. That keeps the provenance claim true rather than aspirational
— which matters both for the GPL-2.0 question and for the Rust port's
differential testing.

It is deliberately **not** part of `make` or `make test`: a newcomer typing
`make` should get a compiler, not an audit. CI runs it as an explicit step. It
needs `OCaml/sl-mc-v2.01/` to be present, and says so plainly and immediately
if it is not.

## Verification

The port is not asserted, it is measured. Two binaries were built:

- upstream source, unmodified, on **OCaml 4.14.1** (bytecode)
- ported source on **OCaml 5.5.0** (native)

and run against a corpus of six scripts producing **39 model-checking
verdicts** plus parameter, listing, `show`, error-recovery and Conversation
Calculus output. Every byte of stdout matched.

Corpus coverage:

| Case | Exercises |
|---|---|
| `01_behavioural` | `maxfix`/`minfix`, `<>`/`[]`, labelled and unlabelled may/all modalities, `tau`, `eventually`, `always` |
| `02_spatial` | `void`, `0`, component counting (`n`, `>n`, `<n`), `\|`, `\|\|` decomposition, `reveal`, `revealall`, `hidden`, `fresh`, `@` free-name, `inside` |
| `03_names_quant` | `==`, `!=`, `exists`, `forall`, parameterised `defprop` |
| `04_params` | `parameter`, `max_threads`, `check_counter`, `show_time`, `trace`, `list`, `show`, `clear`, `help` |
| `05_conversation` | Conversation Calculus: `context`, `def`, `new .. <=`, up-communication `^!`, CC-to-pi translation |
| `00_smoke` | the original smoke case |

Since then the **five published SLMC examples** (`ocaml/test/upstream/`) have
been added verbatim: gossip, ring, phones (Milner's handover), arrow (Demmer &
Herlihy), and choreography (Carbone/Honda/Yoshida). All 12 of their checks
return *satisfied* on the 5.5 port and match the 4.14 oracle byte for byte.
They reach constructs the synthetic cases never did — parameterised fixpoints,
`hidden` nested inside `minfix`, `fresh` under a labelled modality. Total corpus is now **13 scripts / 67 verdicts**, all matching the 4.14
oracle byte for byte.

Two of the synthetic cases exist because of things the corpus itself
uncovered:

- `06_fixpoint_args` -- every parameterised fixpoint in the published
  examples has arity 1, so permuting a fixpoint's argument list is invisible
  to them. This case uses two- and three-argument fixpoints with verdicts
  that are asymmetric under permutation.
- `07_cc_switch_crash` -- pins a genuine upstream defect. A Conversation
  Calculus `switch` whose branches disagree on parameter names raises
  `Ccastnode.Ill_formed_ast_cc`, which `mcmain.ml` does not catch (unlike
  `Piastnode.Ill_formed_ast` and `Formastnode.Ill_formed_form`), killing the
  REPL with a fatal exception. Confirmed identical on unmodified upstream
  under OCaml 4.14, so it is not a porting regression. Left unfixed to keep
  the port diff minimal; the Rust port should report an error and keep the
  session alive instead.

An upstream build on 4.14 is retained in CI precisely so this comparison stays
runnable: when the Rust port disagrees with something, you want to know whether
the OCaml 5 move or the Rust rewrite introduced it.

## Effect on the Rust port plan

`PORTING.md` is unaffected except that the oracle is now the 5.5 build at
`_build/default/ocaml/src/mcmain.exe` (`make oracle`). One item does change:

The Phase 5 stack-depth hazard is now easier to characterise. OCaml 5 grows
fibre stacks dynamically, so the deep nesting of formula recursion inside
witness enumeration inside congruence search will not overflow on the oracle
even on large inputs. Rust's fixed 8 MB main-thread stack will. Do not read
"the oracle handles it" as "the depth is bounded" — decide the
`stacker::maybe_grow` / large-stack-thread question on its own merits early in
Phase 5, as planned.

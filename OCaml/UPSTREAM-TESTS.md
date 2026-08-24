# Published SLMC examples, as tests

The five `.slmc` files here are the example scripts from the SLMC project
page, **verbatim and byte-for-byte** as distributed. They are not adapted,
reformatted, or extended. If they need to change, the change belongs in a
separate file under `../cases/`, not here — the point of this directory is that
it is the upstream author's own test of the tool.

| File | Source | System | Checks |
|---|---|---|---|
| `gossip.slmc` | `http://ctp.di.fct.unl.pt/SLMC/examples/gossip.html` | name-passing gossip network | 3 |
| `ring.slmc` | `…/examples/ring.html` | token ring, 5 nodes | 2 |
| `phones.slmc` | `…/examples/phones.html` | Milner's handover protocol (CUP 1999) | 2 |
| `arrow.slmc` | `…/examples/arrow.html` | Arrow distributed directory (Demmer & Herlihy 98) | 2 |
| `choreography.slmc` | `…/examples/choreography.html` | Buyer/Seller/Shipper (Carbone, Honda, Yoshida) | 3 |

Copyright remains with Luís Caires and Hugo Torres Vieira. SLMC is GPL-2.0.

## Result

All 12 checks return **satisfied**. No syntax errors, no `Unknown identifier`,
no `topped out on number of threads`. Whole suite runs in well under a second;
the slowest single check is `arrow`'s `always(live)` at ~32 ms.

```
gossip        4 and (<>3) and (<><>2) and (<><><>1)   satisfied
gossip        everybody_gets_to_know                   satisfied
gossip        all_gossipers                            satisfied
ring          always eventually 0                      satisfied
ring          always ring                              satisfied
phones        deadLockFree                             satisfied
phones        raceFree                                 satisfied
arrow         deadlockfree                             satisfied
arrow         always(live)                             satisfied
choreography  sGlobalDescription                       satisfied
choreography  aLive                                    satisfied
choreography  raceFree                                 satisfied
```

These are the intended verdicts, not merely the observed ones. The
`gossip_info.html` and `choreography_info.html` commentaries state that the
systems are meant to satisfy each property, and the TACAS'12 paper reports the
Ring verification, race-freedom for the Handover system, and the Arrow liveness
property ("every node may eventually gain exclusive access to the shared
object") as results of the tool. So a regression here means the port is wrong,
not that the golden file drifted.

## Why these matter more than the synthetic cases

The examples in `../cases/` were written to touch every connective. These five
were written to *demonstrate the tool*, which makes them harder and more
representative:

- `ring` and `choreography` use **parameterised fixpoints** with argument lists
  — `maxfix X(inLnk). … X(newInLnk)` and `minfix Y(x). … Y(y)` — including a
  fixpoint whose recursive call passes a name bound by a modality. This is the
  part of `checker.ml` most likely to be got wrong in the Rust port, and no
  synthetic case reached it.
- `ring` nests `hidden` inside `minfix` inside `hidden`, exercising restricted-
  name revelation interleaved with fixpoint unfolding.
- `arrow` uses `fresh a. fresh b. <f?(a,b)>` — freshness quantifiers under a
  labelled modality with a two-argument label.
- `choreography` is the only case using `show_fail`, and the only one whose
  `defproc` bodies mix `select` branches with name-matching tests
  (`[choice=accept]`).
- `phones` and `choreography` both define `hasRace` as
  `inside (exists x.( write(x) | write(x) | read(x) | true))` — an existential
  over names inside a four-way spatial decomposition under `inside`. This is
  the single most expensive kind of formula in the corpus.

One discrepancy worth knowing about: the commentary pages give `aLive` and
`raceFree` in their `always(…)` forms, while the downloadable scripts use the
equivalent `maxfix X.(… and []X)` encodings. The scripts here follow the
scripts, which is what the tool actually ships.

## Running

```
make test          # runs the corpus and PRINTS a per-case summary
make test-verbose  # same, plus the full output of every case
make test-quiet    # dune-native; silent on success. What CI runs.
make promote       # accept new output after an intentional change
```

`dune test` on its own is silent when everything passes -- that is dune's
convention, and it makes "13 passed" indistinguishable from "0 ran".
`make test` exists so a human can see what happened.

Each case runs under `../run-case.sh`, which feeds stdin from the script and
enforces a wall-clock limit (300 s here) using a POSIX watchdog rather than
`timeout(1)`, which stock macOS does not have. A case that hangs fails; it does
not stall the build.


## What these examples do *not* cover

Established by mutation testing, not by inspection. Reversing the fixpoint
argument list at the real binding site in `checker.ml` —

```
fixpoint_args new_nenv nparams nargs
  ->  fixpoint_args new_nenv nparams (List.rev nargs)
```

— leaves **all five upstream examples passing**. Every parameterised fixpoint
in them has arity 1 (`maxfix X(inLnk)`, `minfix Y(x)`), so reversing a
one-element list is a no-op. `../cases/06_fixpoint_args.slmc` was written to
close that hole: it uses two- and three-argument fixpoints whose verdicts are
asymmetric under permutation, and it is currently the only case in the corpus
that kills that mutation.

The lesson generalises for the Rust port: the published examples are excellent
at reaching *constructs* and poor at discriminating *argument order and arity*
within them. Both kinds of case are needed.

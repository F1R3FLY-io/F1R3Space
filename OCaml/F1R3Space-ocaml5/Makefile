# Thin wrapper over dune. `make` is the one command a newcomer should need.
.PHONY: all deps build test test-quiet test-verbose promote provenance oracle run clean

all: build

deps:
	opam install --deps-only --with-test -y .

build:
	@dune build @all

# `dune test` is silent on success by design, which makes it impossible to
# tell "13 tests passed" from "0 tests ran". `make test` runs the same corpus
# and prints a per-case summary. Both gate on the same golden files.
test: build
	@dune build @runtest
	@sh ocaml/test/report.sh $(CURDIR)/_build/default/ocaml/src/mcmain.exe

test-verbose: build
	@sh ocaml/test/report.sh $(CURDIR)/_build/default/ocaml/src/mcmain.exe -v

# dune-native, silent on success. What CI runs.
test-quiet:
	@dune test

promote:
	@dune promote

# Re-derive ocaml/src/ from the pristine import + patch and diff.
# Requires OCaml/sl-mc-v2.01/. NOT run by `make` or `make test`.
provenance:
	@dune build @provenance

# Path to the reference binary, for the Rust differential harness.
oracle: build
	@echo $(CURDIR)/_build/default/ocaml/src/mcmain.exe

run: build
	@dune exec slmc

clean:
	@dune clean

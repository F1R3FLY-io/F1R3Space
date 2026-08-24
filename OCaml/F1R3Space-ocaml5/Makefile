# Thin wrapper over dune. `make` is the one command a newcomer should need.
.PHONY: all deps build test promote provenance oracle run clean

all: build

deps:
	opam install --deps-only --with-test -y .

build:
	dune build @all

test:
	dune test

promote:
	dune promote

# Re-derive ocaml/src/ from the pristine import + patch and diff.
# Requires OCaml/sl-mc-v2.01/ to be present. NOT run by `make` or `make test`.
provenance:
	dune build @provenance

# Path to the reference binary, for the Rust differential harness.
oracle: build
	@echo $(CURDIR)/_build/default/ocaml/src/mcmain.exe

run: build
	@dune exec slmc

clean:
	dune clean

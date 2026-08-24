# Thin wrapper over dune. `make` is the one command a newcomer should need.
.PHONY: all build test promote clean fmt oracle deps

all: build

deps:
	opam install --deps-only --with-test -y .

build:
	dune build @all

test:
	dune test

promote:
	dune promote

# Path to the reference binary, for the Rust differential harness.
oracle: build
	@echo $(CURDIR)/_build/default/ocaml/mcmain.exe

clean:
	dune clean

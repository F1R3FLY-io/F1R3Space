#!/usr/bin/env bash
# Verify that ocaml/src/ is exactly the pristine upstream import plus
# ocaml/upstream-to-ocaml5.patch, and nothing else.
#
# This script must NEVER prompt and NEVER block. `patch` asks "File to patch:"
# when a target is missing, and BSD patch reads that prompt from /dev/tty,
# which hangs under a build system that buffers output. --batch --forward
# plus </dev/null makes prompting impossible on both GNU and BSD patch.

set -u

root=$(cd "$(dirname "$0")/../.." && pwd)
pristine="$root/OCaml/sl-mc-v2.01"
patchfile="$root/ocaml/upstream-to-ocaml5.patch"
src="$root/ocaml/src"

fail() { echo "provenance: $*" >&2; exit 1; }

[ -d "$pristine" ]  || fail "pristine import not found at OCaml/sl-mc-v2.01/
  The provenance check compares ocaml/src/ against the upstream import.
  If you are working from a standalone extract without OCaml/, skip this
  check -- it is not part of 'make' or 'make test'."
[ -f "$patchfile" ] || fail "patch not found at ocaml/upstream-to-ocaml5.patch"
[ -d "$src" ]       || fail "ported tree not found at ocaml/src/"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/slmc-provenance.XXXXXX") || fail "mktemp failed"
trap 'rm -rf "$tmp"' EXIT

cp "$pristine"/*.ml "$pristine"/*.mli "$pristine"/*.mll "$pristine"/*.mly "$tmp"/ \
  || fail "could not copy pristine sources"

# -p3 strips "a/OCaml/sl-mc-v2.01/" from the patch headers, leaving bare
# filenames, which is how they sit in $tmp.
if ! ( cd "$tmp" && patch --batch --forward -p3 -s -r - -i "$patchfile" </dev/null ); then
  fail "patch did not apply cleanly to the pristine import"
fi

status=0
for f in "$tmp"/*; do
  b=$(basename "$f")
  if ! cmp -s "$f" "$src/$b"; then
    echo "provenance: DIVERGED: ocaml/src/$b is not (pristine + patch)" >&2
    status=1
  fi
done
# Files dune generates into its copy of ocaml/src/ and which have no upstream
# counterpart: ocamllex/ocamlyacc output, and the empty .mli dune synthesises
# for an executable's main module. Not drift.
generated=" mclexer.ml mcparser.ml mcparser.mli mcmain.mli "

for f in "$src"/*.ml "$src"/*.mli "$src"/*.mll "$src"/*.mly; do
  [ -e "$f" ] || continue
  b=$(basename "$f")
  case "$generated" in *" $b "*) continue ;; esac
  [ -e "$tmp/$b" ] || { echo "provenance: EXTRA: ocaml/src/$b has no upstream counterpart" >&2; status=1; }
done

[ "$status" -eq 0 ] || fail "ocaml/src/ has drifted; record the change in upstream-to-ocaml5.patch"
echo "provenance ok: ocaml/src == OCaml/sl-mc-v2.01 + upstream-to-ocaml5.patch"

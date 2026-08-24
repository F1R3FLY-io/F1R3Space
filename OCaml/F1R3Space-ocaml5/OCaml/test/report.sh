#!/usr/bin/env sh
# Run the golden corpus and PRINT WHAT HAPPENED.
#
# `dune test` is silent on success by design. That is fine for CI and useless
# for a human, who cannot tell "12 tests passed" from "0 tests ran". This
# script runs every case through run-case.sh, diffs against the golden, and
# prints a per-case table plus a total. Exit status is 0 iff everything passed.
#
#   report.sh <binary> [-v]
#
# -v also dumps the full output of every case.

set -u

bin=$1
verbose=${2:-}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/slmc-report.XXXXXX") || exit 1
trap 'rm -rf "$tmp"' EXIT

total=0; passed=0; failed=0; verdicts=0; sat=0; unsat=0

printf '\n  SLMC golden corpus  (%s)\n\n' "$($bin < /dev/null 2>&1 | sed -n 's/^\*\*\* *\(v[0-9].*[0-9]\) *\*\*\*$/\1/p' | head -1)"

run_dir() {
  dir=$1; label=$2; limit=$3
  [ -d "$here/$dir" ] || return 0
  printf '  %s\n' "$label"
  for case_file in "$here/$dir"/*.slmc; do
    [ -e "$case_file" ] || continue
    name=$(basename "$case_file" .slmc)
    exp="$here/$dir/$name.expected"
    out="$tmp/$dir-$name.out"

    sh "$here/run-case.sh" "$bin" "$case_file" "$limit" > "$out" 2>&1
    rc=$?

    # grep -c prints a count and exits 1 when the count is 0; the count on
    # stdout is what we want, so the nonzero status is deliberately ignored.
    n_sat=$(grep -c 'satisfies the formula' "$out" 2>/dev/null); n_sat=${n_sat:-0}
    n_uns=$(grep -c 'does not satisfy'      "$out" 2>/dev/null); n_uns=${n_uns:-0}
    n_chk=$((n_sat + n_uns))

    total=$((total+1)); verdicts=$((verdicts+n_chk)); sat=$((sat+n_sat)); unsat=$((unsat+n_uns))

    if [ ! -e "$exp" ]; then
      status="NO GOLDEN"; failed=$((failed+1))
    elif [ "$rc" -ne 0 ]; then
      status="TIMEOUT";   failed=$((failed+1))
    elif cmp -s "$out" "$exp"; then
      status="pass";      passed=$((passed+1))
    else
      status="FAIL";      failed=$((failed+1))
    fi

    printf '    %-18s %2d checks  %2d sat  %2d unsat   %s\n' \
      "$name" "$n_chk" "$n_sat" "$n_uns" "$status"

    if [ "$status" = "FAIL" ]; then
      echo "      --- expected vs actual ---"
      diff "$exp" "$out" | sed 's/^/      /' | head -20
    fi
    if [ "$verbose" = "-v" ]; then
      sed 's/^/      | /' "$out"
    fi
  done
  echo
}

run_dir upstream "upstream/   published SLMC examples (ctp.di.fct.unl.pt/SLMC)" 300
run_dir cases    "cases/      synthetic coverage" 120

printf '  %d cases, %d verdicts (%d satisfied, %d unsatisfied)\n' \
  "$total" "$verdicts" "$sat" "$unsat"
if [ "$failed" -eq 0 ]; then
  printf '  %d passed, 0 failed\n\n' "$passed"
  exit 0
else
  printf '  %d passed, %d FAILED\n\n' "$passed" "$failed"
  exit 1
fi

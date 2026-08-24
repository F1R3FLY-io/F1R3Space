#!/usr/bin/env sh
# Run one .slmc script through the checker and print its stdout+stderr.
#
#   run-case.sh <binary> <case.slmc> [timeout-seconds]
#
# Two hard requirements, both learned the hard way:
#
#  1. stdin MUST be the script and nothing else. The SLMC REPL reads stdin
#     until `quit;` or EOF; if a case is ever fed from a terminal it will sit
#     there forever, and a build system that buffers output shows no prompt.
#  2. There MUST be a wall-clock limit. A malformed or pathological case can
#     make the on-the-fly search run unboundedly. `timeout(1)` is GNU-only and
#     absent on stock macOS, so the watchdog below is written in POSIX sh.

set -u

bin=$1
case_file=$2
limit=${3:-300}

"$bin" < "$case_file" 2>&1 &
pid=$!

( sleep "$limit"; kill -9 "$pid" 2>/dev/null ) &
watchdog=$!

wait "$pid"
rc=$?

kill "$watchdog" 2>/dev/null
wait "$watchdog" 2>/dev/null

if [ "$rc" -ge 128 ]; then
  echo "*** CASE KILLED: exceeded ${limit}s wall clock ***"
  exit 1
fi
exit 0

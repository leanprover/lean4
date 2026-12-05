#!/usr/bin/env bash
source ../common.sh
./clean.sh

# This test covers issue 15435
# https://github.com/leanprover/lean4/issues/15435

# A facet key in `needs` or `plugins` should resolve to the same job as direct
# routes and be fetched directly for static targets rather than spawning
# concurrent duplicate jobs from async continuations.

assert_one_job() {
  test_cmd test "$(grep -c -E -- "\] [A-Za-z]+ $1( |\$)" produced.out)" = 1
}

test_one_job() {
  caption=$1; shift
  lake_out "$@" -v
  assert_one_job "$caption"
}

for cfg in lakefile.toml lakefile.lean; do
  ./clean.sh
  test_one_job a:exe -f $cfg build a NeedsElided
  ./clean.sh
  test_one_job a:exe -f $cfg build a NeedsNamed
  ./clean.sh
  test_one_job Lib:c.o -f $cfg build +Lib:c.o.noexport NeedsModule
  ./clean.sh
  lake_out -f $cfg build NeedsDup -v
  assert_one_job A
  assert_one_job A:c.o
  assert_one_job a:exe
  ./clean.sh
  lake_out -f $cfg build Plugged -v
  assert_one_job Lib
  assert_one_job Lib:c.o
  assert_one_job Lib:shared
done

# Deterministic check that facets of static targets are stored before the
# calling fetch function returns (see `checkStored`).
for target in pluginsFetched linkLibsFetched needsFetched buildKeyFetched; do
  ./clean.sh
  LEAN_NUM_THREADS=1 test_run -f lakefile.lean build "$target"
done

# A facet of a dynamic custom target whose job has not finished must still use
# an async continuation (otherwise `delayedFetched` would deadlock).
./clean.sh
test_run -f lakefile.lean build delayedFetched

# Cycles through static facet keys must still be detected.
./clean.sh
test_err "build cycle detected" -f lakefile.lean build CycleA:extraDep

# Cleanup
./clean.sh

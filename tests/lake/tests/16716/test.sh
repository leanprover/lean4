#!/usr/bin/env bash
source ../common.sh
./clean.sh

# This test covers issue 16716
# https://github.com/leanprover/lean4/issues/16716

# A chain of non-module files, each importing the module-system package `dep`
# and the previous file. Each file gets the warning about its own import of
# `dep`. The warning must not be copied into the logs of the files that import
# it, which would grow exponentially with the length of the chain.

N=10
copy_to_work lakefile.toml dep
mkdir Test
echo 'import Dep' > Test/L0.lean
for k in $(seq 1 $((N-1))); do
  printf 'import Dep\nimport Test.L%d\n' $((k-1)) > Test/L$k.lean
done

WARNING="designed for use with the module system"
L0_WARNING='Test/L0.lean: imports `Dep`'
LAST=L$((N-1))

test_run resolve-deps
test_out "$L0_WARNING" build
# A file's warning appears in its `elabArts` and its `irArts` job only.
test_cmd test "$(grep -c -F -- "$WARNING" produced.out)" -le $((2*N))
test_cmd test "$(grep -c -F -- "$L0_WARNING" .lake/build/lib/lean/Test/$LAST.trace)" = 0

# A rebuild replays the logs of the saved traces, so the count stays bounded.
test_out "$L0_WARNING" build
test_cmd test "$(grep -c -F -- "$WARNING" produced.out)" -le $((2*N))

# An error in the first file still fails the last one.
echo 'def bad : Nat := "bad"' >> Test/L0.lean
test_err "error: Test/L0.lean:2:" build Test.$LAST

# Cleanup
cd ..
./clean.sh

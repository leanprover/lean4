#!/usr/bin/env bash
source ../common.sh

./clean.sh

# Test 1: --summary with a successful build
echo "# TEST: --summary successful build"
test_out "1 job completed" build Good --summary

# Test 2: --summary with an up-to-date build (replays shouldn't count as "completed")
echo "# TEST: --summary up-to-date build"
test_out "All targets up-to-date" build Good --no-build --summary

./clean.sh

# Test 3: --summary with a failing module
echo "# TEST: --summary with failure"
test_err "1 job failed" build A B C --summary

./clean.sh

# Test 4: --summary with a warning, which succeeds without --wfail
echo "# TEST: --summary with warning"
test_out "1 job succeeded with warnings" build W --summary

./clean.sh

# Test 5: --summary with a warning under --wfail, which fails
echo "# TEST: --summary with warning and --wfail"
test_err "1 job failed with warnings" build W --summary --wfail

./clean.sh

# Test 6: --summary with only an info message, which succeeds without --iofail
echo "# TEST: --summary with info"
test_out "1 job completed" build I --summary

./clean.sh

# Test 7: --summary with only an info message under --iofail, which fails.
# The job has no warnings or errors, so it lands in the "completed" bucket.
echo "# TEST: --summary with info and --iofail"
test_err "1 job completed" build I --summary --iofail
no_match_text "succeeded" produced.out

./clean.sh

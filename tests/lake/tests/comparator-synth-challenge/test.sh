#!/usr/bin/env bash
source ../common.sh

./clean.sh

init_check_sandbox

"$LAKE" resolve-deps

# Legitimate standalone theorems pass with synthesized clean challenge and --emit-challenge.
test_status_out 0 'Your solution is okay!' comparator --config legit.json --emit-challenge emitted.lean
match_text 'theorem _root_.comm' emitted.lean
match_text 'theorem _root_.poly_add.{u}' emitted.lean

# JSON output works identically with synthesized challenge.
if command -v jq > /dev/null; then
  test_status_json 0 comparator --json --config legit.json
  [ ! -s produced.err ]
  match_json '.version == "0.2.0" and .judgement == "accepted" and .sandboxed == true'
  match_json '.report.build_challenge.judgement == "success"'
  match_json '.report.export_challenge.judgement == "success"'
  match_json '.report.compare_statements.comparator.judgement == "success"'
  match_json '.report.check_axioms.judgement == "success"'
  match_json '.report.kernel_reports["Lean default"].judgement == "success"'
fi

# Budden's zero-axiom 0 = 1 proof is caught as a theorem statement mismatch.
test_status_out 1 "Challenge and solution theorem statement do not match: 'separation.identity'" \
  comparator --config budden.json

# Local Add Nat override proving 1 + 1 = 0 is caught as a theorem statement mismatch.
test_status_out 1 "Challenge and solution theorem statement do not match: 'one_plus_one_eq_zero'" \
  comparator --config add-override.json

# Private definition leaking into a public theorem statement fails clean challenge compilation.
test_status_out 1 'Child exited with' comparator --config private-leak.json

# Definition holes require an explicit challenge_module.
test_status_out 2 'cannot synthesize a challenge when `definition_names` is non-empty' \
  comparator --config def-hole.json

./clean.sh

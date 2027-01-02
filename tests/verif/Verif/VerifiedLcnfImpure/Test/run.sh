#!/usr/bin/env bash
# Runs the real compiler's impure pipeline on `Test/Util/Samples.lean` (`Test/DiffTest/Dump.lean`),
# replays every recorded invocation against the verified pass translations (`Test/DiffTest.lean`),
# and checks the `Sem.ToImpureOk` preconditions on the `toImpure` output (`Test/Precondition.lean`).
set -euo pipefail
cd "$(dirname "$0")/../../.."
bash Verif/VerifiedLcnfImpure/Test/check_src_diffs.sh
lake build Verif.VerifiedLcnfImpure.Test.Util.Samples \
  Verif.VerifiedLcnfImpure.Test.DiffTest.Dump \
  Verif.VerifiedLcnfImpure.Test.DiffTest \
  Verif.VerifiedLcnfImpure.Test.Precondition
tmp="$(mktemp --suffix=.json)"
trap 'rm -f "$tmp"' EXIT
lake env lean --run Verif/VerifiedLcnfImpure/Test/DiffTest/Dump.lean "$tmp"
lake env lean --run Verif/VerifiedLcnfImpure/Test/DiffTest.lean "$tmp"
lake env lean --run Verif/VerifiedLcnfImpure/Test/Precondition.lean "$tmp"

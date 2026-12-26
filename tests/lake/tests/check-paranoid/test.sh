#!/usr/bin/env bash
source ../common.sh

./clean.sh

init_check_sandbox

# Both commands resolve dependencies inside the sandbox, which cannot write to the project
# directory, so the manifest has to be in place first.
"$LAKE" resolve-deps

SYSROOT="$("$LAKE" env printenv LEAN_SYSROOT)"
# lean4lean and nanoda: disabled until caught up with the kernel renovation
BUNDLED=(leanchecker-paranoid con-leche con-ron)
KERNELS=("Lean paranoid" con-leche con-ron)

# `CHECK_PARANOID_PART` selects `bundled` (the real checkers only) or `stubs` (the rest only);
# `tests/CMakeLists.txt` registers the two parts as separate tests.
PART="${CHECK_PARANOID_PART:-all}"

# The real checkers are bundled into release toolchains only.
bundled=1
for exe in "${BUNDLED[@]}"; do
  [ -x "$SYSROOT/bin/$exe" ] || bundled=0
done
if [ $bundled = 1 ] && [ "$PART" != stubs ]; then
  test_status_out 0 'Uses axioms: propext, Classical.choice, Quot.sound' check --paranoid
  for kernel in "${KERNELS[@]}" "Lean default"; do
    match_text "$kernel kernel accepts the solution" produced.out
  done
  test_status_out 0 'Your solution is okay!' comparator --config config.json --paranoid
  for kernel in "${KERNELS[@]}" "Lean default"; do
    match_text "$kernel kernel accepts the solution" produced.out
  done
  match_text 'con-leche kernel accepts the solution and its statements' produced.out
fi

if [ "$PART" = bundled ]; then
  rm -f produced.out
  exit 0
fi

if [ "$UNAME" = Darwin ]; then
  echo "Skipping the rest of the test: the stub toolchain links to files outside of the sandbox"
  rm -f produced.out
  exit 0
fi

# Everywhere else, point Lake at a copy of this toolchain whose bundled checkers are stubs that
# report what they were handed. Checkers run with a cleared environment, so the stubs are plain
# `sh`, and a marker file rather than a variable makes one reject.
STUB_SYSROOT="$PWD/work/sysroot"
mkdir -p "$STUB_SYSROOT/bin"
for f in "$SYSROOT"/*; do
  [ "${f##*/}" = bin ] || ln -s "$f" "$STUB_SYSROOT/"
done
for f in "$SYSROOT"/bin/*; do
  [ "${f##*/}" = leanchecker ] || ln -s "$f" "$STUB_SYSROOT/bin/"
done
for exe in "${BUNDLED[@]}"; do
  rm -f "$STUB_SYSROOT/bin/$exe"
  cat > "$STUB_SYSROOT/bin/$exe" <<EOF
#!/bin/sh
echo "$exe stub got: \$*"
if [ $exe = nanoda_bin ]; then
  while IFS= read -r line || [ -n "\$line" ]; do echo "\$line"; done < "\$1"; echo
fi
if [ "\$1" = --compare ]; then
  [ ! -e "$PWD/work/reject-$exe-compare" ]
  exit
fi
[ ! -e "$PWD/work/reject-$exe" ]
EOF
  chmod +x "$STUB_SYSROOT/bin/$exe"
done
cat > "$STUB_SYSROOT/bin/leanchecker" <<EOF
#!/bin/sh
echo "leanchecker args: \$*"
exec "$SYSROOT/bin/leanchecker" "\$@"
EOF
chmod +x "$STUB_SYSROOT/bin/leanchecker"
export LAKE_OVERRIDE_LEAN=true LEAN_SYSROOT="$STUB_SYSROOT"

# `lake check` exports every axiom in scope, used or not, so a checker that polices axioms itself
# skips the ones not permitted and fails only on a use.
test_status_out 0 'Uses axioms: propext, Classical.choice, Quot.sound' check --paranoid
match_text 'leanchecker-paranoid stub got: --silent --no-nbe --from-export /' produced.out
match_text 'leanchecker args: --silent --no-nbe --from-export /' produced.out
# lean4lean and nanoda: disabled until caught up with the kernel renovation
# match_text 'lean4lean stub got: --import /' produced.out
# match_text 'nanoda_bin stub got: /' produced.out
match_text 'con-leche stub got: /' produced.out
match_text 'con-ron stub got: /' produced.out
# `lake check` has no challenge, so it compares nothing.
no_match_text 'con-leche stub got: --compare' produced.out
# Only the nanoda stub prints its config. nanoda: disabled until caught up with the kernel renovation
# match_text '"permitted_axioms":["propext","Classical.choice","Quot.sound"]' produced.out
# match_text '"unpermitted_axiom_hard_error":false' produced.out
for kernel in "${KERNELS[@]}" "Lean default"; do
  match_text "$kernel kernel accepts the solution" produced.out
done

# `lake comparator` holds such a checker to the challenge's permitted axioms.
# `con-leche` both compares and checks in one run.
test_status_out 0 'Your solution is okay!' comparator --config config.json --paranoid
match_text 'leanchecker args: --silent --no-nbe --from-export /' produced.out
match_text 'con-leche stub got: --compare /' produced.out
[ "$(grep -c 'con-leche stub got' produced.out)" = 1 ]
match_text 'con-leche kernel accepts the solution and its statements' produced.out
# match_text '"permitted_axioms":["propext","Quot.sound","Classical.choice"]' produced.out
# match_text '"unpermitted_axiom_hard_error":false' produced.out
for kernel in "${KERNELS[@]}" "Lean default"; do
  match_text "$kernel kernel accepts the solution" produced.out
done

# One rejection rejects the solution, and every other checker still reports.
touch work/reject-con-ron
test_status_out 1 'con-ron kernel rejected the solution' \
  comparator --config config.json --paranoid
match_text 'error: con-ron exited with 1' produced.out
match_text 'con-leche kernel accepts the solution' produced.out
match_text 'Lean paranoid kernel accepts the solution' produced.out
match_text 'Lean default kernel accepts the solution' produced.out
rm work/reject-con-ron

# Its compare run rejecting the solution does not stop the other kernels.
touch work/reject-con-leche-compare
test_status_out 1 'con-leche kernel rejected the solution or its statements' \
  comparator --config config.json --paranoid
match_text 'error: con-leche exited with 1' produced.out
match_text 'con-ron kernel accepts the solution' produced.out
match_text 'Lean default kernel accepts the solution' produced.out
rm work/reject-con-leche-compare

# Without `--paranoid`, only `leanchecker` runs.
test_status_out 0 'Lean default kernel accepts the solution' comparator --config config.json
no_match_text 'stub got:' produced.out
match_text 'leanchecker args: --silent --from-export /' produced.out

# A toolchain missing one of them fails the run rather than passing it with fewer checkers, and only
# with `--paranoid`.
rm "$STUB_SYSROOT/bin/leanchecker-paranoid"
test_status_out 1 'error: Lean paranoid exited with' comparator --config config.json --paranoid
test_status_out 0 'Lean default kernel accepts the solution' comparator --config config.json

rm -f produced.out

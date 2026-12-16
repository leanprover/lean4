#!/usr/bin/env bash
source ../common.sh

# Tests that the commands which load the workspace re-run themselves in the sandbox on request,
# and which grants each of them gets.

./clean.sh

if [ "$UNAME" != Linux ] && [ "$UNAME" != Darwin ]; then
  echo "Skipping test: Lake has no sandbox for this platform"
  exit 0
fi

# On Linux, user namespaces cannot be assumed available in CI containers; see `../fake-bwrap.sh`.
# The shim isolates nothing but the environment, so the grants are checked on the `bwrap` command
# lines that `log-bwrap.sh` records. On macOS, the commands run under the real sandbox.
LOG="$PWD/bwrap.log"
export COMPARATOR_BWRAP="$PWD/log-bwrap.sh"
unset LAKE_INADVISABLY_NO_SANDBOX LAKE_SANDBOX

copy_to_work lakefile.toml Lib.lean Main.lean
mkdir .git cache
PROJ="$(pwd -P)"
export LAKE_CACHE_DIR="$PROJ/cache"

on_linux() {
  if [ "$UNAME" = Linux ]; then "$@"; fi
}

# Collects the sandboxed runs of `lake <args>` in `runs.log`.
runs_of() {
  grep -- " $1\$" "$LOG" > runs.log || true
}

# The sandbox has to be asked for.
test_run check-build
on_linux test_exp ! -e "$LOG"
test_run --sandbox check-build
on_linux test_exp -s "$LOG"
rm -f "$LOG"
export LAKE_SANDBOX=1

# A build first resolves dependencies, the only step with a network and a writable manifest, and
# then runs the command itself without either.
test_run build
test_exp -f .lake/build/lib/lean/Lib.olean
test_exp -s lake-manifest.json
linux_build_grants() {
  runs_of resolve-deps
  match_text "--share-net" runs.log
  match_text "--bind $PROJ/lake-manifest.json $PROJ/lake-manifest.json" runs.log
  match_text "--ro-bind $PROJ $PROJ" runs.log
  match_text "--bind $PROJ/.lake $PROJ/.lake" runs.log
  runs_of build
  test_exp "$(wc -l < runs.log)" = 1
  no_match_text "--share-net" runs.log
  no_match_text "lake-manifest.json" runs.log
  match_text "--tmpfs /home" runs.log
  match_text "--tmpfs /run" runs.log
  match_text "--ro-bind $PROJ $PROJ" runs.log
  match_text "--bind $PROJ/.lake $PROJ/.lake" runs.log
  match_text "--chdir $PROJ" runs.log
  no_match_text "--bind $PROJ $PROJ" runs.log
}
on_linux linux_build_grants

# The test driver runs inside the sandbox. It keeps Lean's and Lake's own variables and loses the
# rest of the environment, it does not sandbox again, and it has a Lake cache of its own.
export SANDBOX_TEST_SECRET=shown LAKE_CACHE_KEY=secret
test_out "secret= key= sandbox=1 nosandbox=1 cache=$PROJ/cache-sandbox" test
test_exp -d cache-sandbox

# `lake exe` runs the program inside the sandbox as well, like the test driver, and passes on its
# exit code.
rm -f "$LOG"
test_out "secret= key= sandbox=1 nosandbox=1 cache=$PROJ/cache-sandbox" exe hello
test_status 4 exe hello arg
linux_exe_grants() {
  runs_of "exe hello"
  test_exp "$(wc -l < runs.log)" = 1
  no_match_text "--share-net" runs.log
  match_text "--tmpfs /home" runs.log
}
on_linux linux_exe_grants

# So does the command of `lake env`, also where the sandbox was asked for by option. Without a
# command, it prints the environment inside the sandbox.
test_status 1 env printenv SANDBOX_TEST_SECRET
test_status 3 env sh -c 'exit 3'
(unset LAKE_SANDBOX; test_out "1" --sandbox env printenv LAKE_INADVISABLY_NO_SANDBOX)
test_out "LAKE_CACHE_DIR=$PROJ/cache-sandbox" env

# A script runs inside the sandbox too, and so does the configuration that defines it.
mkdir script
cat > script/lakefile.lean <<'EOF'
import Lake
open Lake DSL

package scripts

script greet do
  IO.println s!"secret={(← IO.getEnv "SANDBOX_TEST_SECRET").getD ""} \
    nosandbox={(← IO.getEnv "LAKE_INADVISABLY_NO_SANDBOX").getD ""}"
  return 0
EOF
rm -f "$LOG"
(cd script && unset LAKE_SANDBOX && test_out "secret= nosandbox=1" --sandbox run greet)
linux_run_grants() {
  runs_of "resolve-deps"
  match_text "--share-net" runs.log
  runs_of "run greet"
  test_exp "$(wc -l < runs.log)" = 1
  no_match_text "--share-net" runs.log
}
on_linux linux_run_grants
unset SANDBOX_TEST_SECRET LAKE_CACHE_KEY

# The exit code of a sandboxed command is the command's.
test_status 1 build +Missing

# `lake update` is the resolution, so it runs once, with a network and the manifest.
rm -f "$LOG"
test_run update
linux_update_grants() {
  test_exp "$(grep -c -- '--chdir' "$LOG")" = 1
  runs_of update
  match_text "--share-net" runs.log
  match_text "--bind $PROJ/lake-manifest.json $PROJ/lake-manifest.json" runs.log
  no_match_text "--bind $PROJ $PROJ" runs.log
}
on_linux linux_update_grants

# So does a command that updates on load.
rm -f "$LOG"
test_run build --update
linux_update_on_load_grants() {
  test_exp "$(grep -c -- '--chdir' "$LOG")" = 1
  runs_of "build --update"
  match_text "--share-net" runs.log
}
on_linux linux_update_on_load_grants

# A resolution may move `lean-toolchain` to a newer release, and to nothing else.
mkdir toolchain
echo 'leanprover/lean4:v4.0.0' > toolchain/lean-toolchain
cat > toolchain/lakefile.lean <<'EOF'
import Lake
open Lake DSL

#eval show IO Unit from do
  IO.FS.writeFile "lean-toolchain" (← IO.FS.readFile "new-toolchain")

package tc
EOF
(cd toolchain &&
  echo 'evil/lean4:v9.0.0' > new-toolchain &&
  test_status_out 1 "the change was undone" update &&
  test_cmd_out "leanprover/lean4:v4.0.0" cat lean-toolchain &&
  echo 'leanprover/lean4:v4.1.0' > new-toolchain &&
  test_run update -R &&
  test_cmd_out "leanprover/lean4:v4.1.0" cat lean-toolchain)

# Leading options reach the resolution too.
rm -f "$LOG"
test_run -Kfoo=bar build
linux_leading_option_grants() {
  runs_of "-Kfoo=bar --log-level=error resolve-deps"
  match_text "--share-net" runs.log
  runs_of "-Kfoo=bar build"
  test_exp -s runs.log
}
on_linux linux_leading_option_grants

# The sandbox cannot be combined with a package elsewhere yet, but without the sandbox that works.
rm -f "$LOG"
(cd .. && test_status_out 1 "cannot be combined with" -d work build &&
  test_status_out 1 "cannot be combined with" -f work/lakefile.toml build &&
  test_run --inadvisably-no-sandbox -d work build)
test_status_out 1 "cannot be combined with" -f lakefile.toml build
on_linux test_exp ! -e "$LOG"

# The user's Lake configuration is readable inside.
rm -f "$LOG"
touch config.toml
LAKE_CONFIG="$PROJ/config.toml" test_run check-build
linux_config_grants() {
  runs_of check-build
  match_text "--ro-bind $PROJ/config.toml $PROJ/config.toml" runs.log
  match_text "--setenv LAKE_CONFIG $PROJ/config.toml" runs.log
}
on_linux linux_config_grants

# Both opt-outs win over the request, and are passed on to what the command starts.
rm -f "$LOG"
test_run --inadvisably-no-sandbox build
LAKE_INADVISABLY_NO_SANDBOX=1 test_run build
test_out "1" --inadvisably-no-sandbox env printenv LAKE_INADVISABLY_NO_SANDBOX
on_linux test_exp ! -e "$LOG"

# Nothing of the workspace is loaded without a configuration file, so there is nothing to contain.
mkdir empty
test_run -d empty env true
on_linux test_exp ! -e "$LOG"

# A command that cannot be sandboxed refuses the request instead of loading the workspace without
# the sandbox, unless the request is overridden.
test_status_out 1 "does not support running inside of a sandbox" cache services
test_status_out 1 "does not support running inside of a sandbox" upload v1
(unset LAKE_SANDBOX; test_status_out 1 "does not support running inside of a sandbox" \
  --sandbox cache services)
test_out "reservoir" --inadvisably-no-sandbox cache services
on_linux test_exp ! -e "$LOG"

# A `bwrap` that is missing or cannot create namespaces is an error.
linux_unusable_bwrap() {
  COMPARATOR_BWRAP=false test_status_out 1 "cannot create a sandbox here" build
  COMPARATOR_BWRAP=lake-missing-sandbox test_status_out 1 "was not found" build
  COMPARATOR_BWRAP=false test_run --inadvisably-no-sandbox build
  test_exp ! -e "$LOG"
}
on_linux linux_unusable_bwrap

# A command that edits the sources gets the project writable, except for its `.git`.
test_run translate-config lean
test_exp -f lakefile.lean
linux_source_grants() {
  runs_of "translate-config lean"
  match_pat "--bind $PROJ $PROJ .*--ro-bind $PROJ/.git $PROJ/.git" runs.log
}
on_linux linux_source_grants

rm -f produced.out "$LOG"

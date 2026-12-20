#!/usr/bin/env bash
source ../common.sh
NO_BUILD_CODE=3

./clean.sh

# Test the functionality of the Lake artifact cache

# Store Lake cache in a local directory
TEST_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" &> /dev/null && pwd)"
CACHE_DIR="$(norm_path "$TEST_DIR")/.lake/cache"
export LAKE_CACHE_DIR="$CACHE_DIR"

# Verify that `lake cache clean` works without a cache directory
test_exp ! -d "$CACHE_DIR"
test_run cache clean

# Test `lake cache services`
# The system configuration shadows the root's `cdn`,
# and the root shadows the dependency's `shared`
test_run -f dep.toml resolve-deps
LAKE_CONFIG=services.toml test_out_diff <(cat << EOF
cdn
bogus
reservoir
shared (from test)
dep-only (from dep)
EOF
) -f dep.toml cache services

# Verify packages without `enableArtifactCache` do not use the cache by default
test_run build -f unset.toml Test:static
test_exp ! -d "$CACHE_DIR"
# Verify they also do not if `LAKE_ARTIFACT_CACHE` is set to `false`
LAKE_ARTIFACT_CACHE=false test_run build -f unset.toml Test:static
test_exp ! -d "$CACHE_DIR"
# Verify packages with `enableArtifactCache` set to `false``
# also do not if `LAKE_ARTIFACT_CACHE` is set to `true`
LAKE_ARTIFACT_CACHE=true test_run build -f disabled.toml Test:static
test_exp ! -d "$CACHE_DIR"
# Verify that packages without `enableArtifactCache` and
# `LAKE_ARTIFACT_CACHE` is set to `true` do use the cache
LAKE_ARTIFACT_CACHE=true test_run build -f unset.toml Test:static
test_exp -d "$CACHE_DIR"
./clean.sh

# Ensure a build runs properly with some artifacts cached
test_run build Test:static
test_run build Test:static --no-build --wfail

# Test replay of a cached build
test_out 'Replayed Test:c.o' build +Test:o -v

# Verify that a rebuild with the cache disabled is a no-op
test_run -f disabled.toml build +Test:o --no-build --wfail
test_run -f disabled.toml build Test:static --no-build --wfail

# Verify the cache directory structure was created
test_exp -d "$CACHE_DIR"
test_exp -d "$CACHE_DIR/outputs"
test_exp -d "$CACHE_DIR/artifacts"

# Copy the basic mappings for later
test_cmd cp -r "$CACHE_DIR/outputs" .lake/backup-outputs

# Checked that the cached artifact is in the expected location
# and equivalent to the standard artifact
local_art="$($LAKE -f disabled.toml query +Test:o)"
cache_art="$($LAKE query +Test:o)"
test_exp "$(norm_dirname "$cache_art")" = "$CACHE_DIR/artifacts"
test_exp "$cache_art" != "$local_art"
test_cmd cmp -s "$cache_art" "$local_art"

# Verify supported artifacts use the cache directory
test_run build test:exe Test:static Test:shared \
  +Test:dynlib +Test:o.export +Test:o.noexport +Module
test_cached() {
  target="$1"; shift
  art="$($LAKE query $target)"
  hardlinks="$(stat_ch "$art")"
  echo "${1:-?} artifact cached (links: $hardlinks): $target -> $art"
  test ${1:-} "$(norm_dirname "$art")" = "$CACHE_DIR/artifacts"
  test $hardlinks -gt 1 # check that the cached artifact is hard linked
}
test_cached test:exe !
test_cached Test:static !
test_cached Test:shared !
test_cached +Test:o.export
test_cached +Test:o.noexport
test_cached +Test:dynlib !
test_cached +Test:olean
test_cached +Test:ilean !
test_cached +Test:c
test_cached +Module:olean
test_cached +Module:olean.server
test_cached +Module:olean.private
test_cached +Module:ir

# Verify no `.hash` files end up in the cache directory
check_diff /dev/null <(ls -1 "$CACHE_DIR/*.hash" 2>/dev/null)

# Verify that the executable has the right permissions to be run
test_run exe test

# Create a test module that can be arbitrarily edited and cached
# The `Test` module's artifacts are more carefully managed throught this test
touch Ignored.lean
test_run -v build +Ignored

# Verify that using the cache can be disabled
test_cmd rm -f .lake/build/lib/lean/Ignored.trace
test_status $NO_BUILD_CODE -v -f disabled.toml build +Ignored --no-build
LAKE_ARTIFACT_CACHE=false test_status $NO_BUILD_CODE -v \
  -f unset.toml build +Ignored --no-build

# Verify that using the cache creates a trace file that does not replay
test_out "Reused Ignored" -v build +Ignored
test_exp -f .lake/build/lib/lean/Ignored.trace
test_out "Reused Ignored" -v build +Ignored

# Verify that modifications invalidate the cache
echo "def foo := ()" > Ignored.lean
test_out "Built Ignored" -v build +Ignored

# Test that repeated switching between different versions
# of a file works correctly with `restoreAllArtifacts = true`
test_run resolve-deps -R -KrestoreAll=true
echo "def bar := ()" > Ignored.lean
test_out "Built Ignored" -v build +Ignored
echo "def foo := ()" > Ignored.lean
test_out "restored artifact from cache" -v build +Ignored --no-build
echo "def bar := ()" > Ignored.lean
test_out "restored artifact from cache" -v build +Ignored --no-build
test_run -v build Test.ImportIgnored
test_run resolve-deps -R

# Test that `LAKE_RESTORE_ARTIFACTS` overrides the
# workspace's (unset) `restoreAllArtifacts` default.
echo "def foo := ()" > Ignored.lean
test_not_out "Ignored.olean" -v build +Ignored --no-build
echo "def bar := ()" > Ignored.lean
LAKE_RESTORE_ARTIFACTS=true test_out "Ignored.olean" -v build +Ignored --no-build

# Test that outdated files are not stored in the cache with `--old`
echo "def baz := ()" > Ignored.lean
test_out "Built Ignored" -v build +Ignored --old
test_out "Replayed Test.ImportIgnored" -v build Test.ImportIgnored --no-build --old
test_err 'Unknown identifier `bar`' -v build Test.ImportIgnored

# Test that truly up-to-date files are still cached with `--old`
test_cmd rm -f .lake/build/lib/lean/Ignored.*
test_out "restored artifact from cache" -v build +Ignored --no-build

# Verify module ileans are restored from the cache
test_run build +Test --no-build
test_cmd rm -f .lake/build/lib/lean/Test.ilean
test_out "restored artifact from cache" -v build +Test --no-build
test_exp -f .lake/build/lib/lean/Test.ilean

# Verify that things work properly if the cached artifact is removed
test_cmd rm -f "$cache_art"
test_out "Replayed Test:c.o" build +Test:o -v --no-build
test_exp -f "$cache_art" # artifact should be re-cached
test_cmd rm -r "$CACHE_DIR/outputs"
test_out "Replayed Test:c.o" build +Test:o -v --no-build
test_exp -f "$cache_art" # artifact should be re-cached

# Verify that upstream cache mappings are restored
test_out "Replayed Test:c.o" build Test:static -v --no-build
ls .lake/backup-outputs > .lake/backup-outputs.txt
check_diff .lake/backup-outputs.txt <(ls "$CACHE_DIR/outputs")

# Verify that things work properly if the local artifact is removed
test_cmd rm -f "$local_art"
test_out "Replayed Test:c.o" build +Test:o -v --no-build
test_cmd rm -f "$local_art.trace"
test_out "Reused Test:c.o" build +Test:o -v --no-build

# Verify that if the input cache is missing,
# the cached artifact is still used via the output hash in the trace
test_cmd rm -rf "$CACHE_DIR/outputs" .lake/build/ir/Test.c
test_run -v build +Test:c --no-build

# Verify that Lake does not attempt overwrite an existing artifact
test_cmd rm -rf "$CACHE_DIR/outputs" .lake/build/lib/lean/Ignored.trace
test_run -v build +Ignored

# Verify that the olean does not need to be present in the build directory
test_cmd rm -f .lake/build/lib/lean/Test.olean .lake/build/lib/lean/Test/Imported.olean
test_run -v build +Test.Imported --no-build --wfail
test_run -v build +Test

# Test producing an output mappings file
test_lines() {
  expected=$1; file=$2
  actual=$(wc -l < $file)
  echo "? wc -l $file ($actual) = $expected"
  if test $actual = $expected; then
    return 0
  else
    cat "$file"
    return 1
  fi
}
test_run build Test -o .lake/outputs.jsonl
test_exp -f .lake/outputs.jsonl
test_lines 3 .lake/outputs.jsonl
test_run build Test:static -o .lake/outputs.jsonl
test_lines 6 .lake/outputs.jsonl

# Test that platform-dependent outputs are not included
# in the mappings file for platform-independent packages
test_run -f platformIndependent.toml build Test:static -o .lake/outputs.jsonl
test_lines 3 .lake/outputs.jsonl

# Test producing output mappings for a dependency with `--package`
test_run -f dep.toml update
# Only the covered targets of the selected package are tracked,
# even when targets of other packages are built as well
test_run -f dep.toml build Test @dep/Dep -o .lake/outputs.jsonl --package=dep
test_lines 2 .lake/outputs.jsonl
test_run -f dep.toml build Test -o .lake/outputs.jsonl --package=dep
test_lines 1 .lake/outputs.jsonl
# Without `--package`, the root is tracked
test_run -f dep.toml build Test @dep/Dep -o .lake/outputs.jsonl
test_lines 3 .lake/outputs.jsonl
# The platform independence of the selected package (not of the root)
# decides whether platform-dependent outputs are included
test_run -f dep.toml build @dep/Dep:static -o .lake/outputs.jsonl --package=dep
test_lines 4 .lake/outputs.jsonl
test_run -f dep.toml build Test:static -o .lake/outputs.jsonl
test_lines 3 .lake/outputs.jsonl
# A selected package without the artifact cache enabled is reported,
# but its mappings are still produced
LAKE_ARTIFACT_CACHE=false test_out \
  'dep: the artifact cache is not enabled for this package' \
  -f dep.toml build @dep/Dep -o .lake/outputs.jsonl --package=dep
test_lines 2 .lake/outputs.jsonl
test_err 'unknown package `bogus`' \
  -f dep.toml build Test -o .lake/outputs.jsonl --package=bogus
test_err '`--package` requires `-o`' -f dep.toml build Test --package=dep
test_run update

# Test `lake cache stage` and `lake cache unstage`
test_run build Test:static -o .lake/outputs.jsonl
test_lines 6 .lake/outputs.jsonl

# Verify `cache stage` copies artifacts to the staging directory
test_run cache stage .lake/outputs.jsonl .lake/staging
test_exp -d .lake/staging
test_exp -f .lake/staging/outputs.jsonl
test_cmd cmp -s .lake/outputs.jsonl .lake/staging/outputs.jsonl

# Verify `cache unstage` restores artifacts to the cache
test_cmd rm -rf "$CACHE_DIR/artifacts"
test_exp ! -d "$CACHE_DIR/artifacts"
test_run cache unstage .lake/staging
test_exp -d "$CACHE_DIR/artifacts"
test_run build Test:static --no-build

# Verify that `cache stage` fails if cached artifacts are missing
test_cmd rm -rf "$CACHE_DIR/artifacts"
test_err 'artifact not found in cache' cache stage .lake/outputs.jsonl .lake/staging-fail
test_run cache unstage .lake/staging

# Verify that `cache unstage` fails if staging artifacts are missing
test_cmd mkdir -p .lake/staging-empty
test_cmd cp .lake/outputs.jsonl .lake/staging-empty/outputs.jsonl
test_err 'artifact not found in staging directory' cache unstage .lake/staging-empty \
  --force-overwrite # needed since the artifact is in the cache

# Test stage/unstage behavior regarding `--no-overwrite` / `--force-overwrite`
test_cmd rm -rf "$CACHE_DIR"
test_run build Test:static -o .lake/outputs.jsonl
cache_art=$(echo "$CACHE_DIR"/artifacts/*.a)
test_exp -s $cache_art
staging_art=$(echo .lake/staging/*.a)
test_exp -s $staging_art
# Verify stage overwritting
test_cmd rm -rf .lake/staging
test_run cache stage .lake/outputs.jsonl .lake/staging --no-overwrite
test_exp -f $staging_art # verify copy can occur with `--no-overwrite`
test_cmd rm $staging_art
test_cmd touch $staging_art
test_exp ! -s $staging_art
test_run cache stage .lake/outputs.jsonl .lake/staging
test_exp ! -s $staging_art
test_run cache stage .lake/outputs.jsonl .lake/staging --force-overwrite
test_exp -s $staging_art
# Verify unstage overwritting
test_cmd rm -rf "$CACHE_DIR"
test_run cache unstage .lake/staging --no-overwrite
test_exp -f $cache_art # verify copy can occur with `--no-overwrite`
test_cmd rm $staging_art
test_cmd touch $staging_art
test_exp ! -s $staging_art
test_run cache unstage .lake/staging
test_exp -s $cache_art
test_run cache unstage .lake/staging --force-overwrite
test_exp ! -s $cache_art

# Verify that `lake cache clean` deletes the cache directory
test_exp -d "$CACHE_DIR"
test_run cache clean
test_exp ! -d "$CACHE_DIR"

# Verify cached artifacts are not re-downloaded and that
# artifacts sharing a content hash across extensions are restored locally
# (and thus that artifacts are deduplicated by hash)
rm -rf "$CACHE_DIR"
mkdir -p "$CACHE_DIR/artifacts"
hsh=0123456789abcdef
schema_ver=2026-03-17 # cache map schema version
echo "arbitrary artifact contents" > "$CACHE_DIR/artifacts/$hsh.o"
# An already-cached artifact is not re-downloaded
cat <<EOF > .lake/dummy-outputs.jsonl
"$schema_ver"
["aaaaaaaaaaaaaaaa","$hsh.o"]
EOF
test_run cache get .lake/dummy-outputs.jsonl --scope=test
# A shared content hash restores each extension by local copy
test_exp ! -f "$CACHE_DIR/artifacts/$hsh.dup"
cat <<EOF > .lake/dummy-outputs.jsonl
"$schema_ver"
["aaaaaaaaaaaaaaaa","$hsh.o"]
["bbbbbbbbbbbbbbbb","$hsh.dup"]
EOF
test_run cache get .lake/dummy-outputs.jsonl --scope=test
test_exp -f "$CACHE_DIR/artifacts/$hsh.dup"
test_cmd cmp -s "$CACHE_DIR/artifacts/$hsh.o" "$CACHE_DIR/artifacts/$hsh.dup"

# Verify that malformed lines in a map are skipped with a warning,
# that the mappings around them are kept, and that later mappings win
test_cmd rm -rf "$CACHE_DIR/outputs"
lake_out cache add malformed-map.jsonl
match_text 'invalid JSON on line 3' produced.out
match_text 'invalid JSON on line 5: expected array of size > 1' produced.out
match_text 'invalid JSON on line 6: expected array of size > 1' produced.out
no_match_text 'line 2' produced.out
no_match_text 'line 4' produced.out
no_match_text 'line 7' produced.out
no_match_text 'line 8' produced.out
test_exp $(ls "$CACHE_DIR/outputs/test" | wc -l) -eq 3
test_cmd grep -F fedcba9876543210 "$CACHE_DIR/outputs/test/1111111111111111.json"
test_cmd grep -F 0123456789abcdef "$CACHE_DIR/outputs/test/2222222222222222.json"
test_cmd grep -F 0123456789abcdef "$CACHE_DIR/outputs/test/4444444444444444.json"

# Verify all artifacts restore from the cache and
# use the build directory with `restoreAllArtifacts`
test_cmd rm -rf "$CACHE_DIR" .lake/build
test_run build -R -KrestoreAll=true test:exe Test:static Test:shared \
  +Test:dynlib +Test:o.export +Test:o.noexport +Module
test_cmd rm -rf .lake/build
test_run build -v --no-build test:exe Test:static Test:shared \
  +Test:dynlib +Test:o.export +Test:o.noexport +Module
test_restored() {
  target="$1"; shift
  art="$($LAKE query $target)"
  hardlinks="$(stat_ch "$art")"
  echo "! artifact cached (links: $hardlinks): $target -> $art"
  test ! "$(norm_dirname "$art")" = "$CACHE_DIR/artifacts"
  test $hardlinks -gt 1 # check that the restored artifact is hard linked
  if [ -n "${1:-}" ]; then
    test "$(basename "$art")" = "$1"
  fi
}
test_restored test:exe
test_restored Test:static
test_restored Test:shared
test_restored +Test:o.export Test.c.o.export
test_restored +Test:o.noexport Test.c.o.noexport
test_restored +Test:dynlib
test_restored +Test:olean Test.olean
test_restored +Test:ilean Test.ilean
test_restored +Test:c Test.c
test_restored +Module:olean Module.olean
test_restored +Module:olean.server Module.olean.server
test_restored +Module:olean.private Module.olean.private
test_restored +Module:ir Module.ir

# Verify that a hard linked restored executable is given the right
# permissions to run even if the cached artifact lacked them (e.g.,
# because it came from `lake cache get`)
test_cmd chmod 444 $CACHE_DIR/artifacts/*
test_cmd rm -rf .lake/build/bin
test_run exe test

# Verify that invalid outputs do not break Lake.
# https://github.com/leanprover/lean4/issues/14670
if command -v jq > /dev/null; then # skip if no jq found
  libPath=$($LAKE query Test:static)
  test_cmd rm -f $libPath
  inputHash=$(jq -r '.depHash' $libPath.trace)
  echo $inputHash
  test_cmd rm -f $libPath.trace
  echo bogus > "$CACHE_DIR/outputs/test/$inputHash.json"
  test_out 'invalid JSON' build Test:static -v --iofail
  test_exp -f $libPath
  test_cmd rm -f $libPath $libPath.trace
  echo '"bogus"' > "$CACHE_DIR/outputs/test/$inputHash.json"
  test_out 'some output(s) have issues' build Test:static -v --iofail
  test_exp -f $libPath
fi

# Cleanup
rm -f produced.* Ignored.lean

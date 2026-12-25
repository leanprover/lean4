#!/usr/bin/env bash
# usage: bolt-leanshared.sh <libleanshared.so> <profile dir>
# Converts the `*.perf.data` LBR profiles in the profile directory and rewrites the library in place
# with `llvm-bolt`. An already optimized library is left alone until it is relinked.
# Expects `LLVM_BOLT`, `PERF2BOLT`, `MERGE_FDATA` and `PERF` to point at the tools.
set -euo pipefail

lib=$1 dir=$2

if readelf -S "$lib" | grep -q '\.note\.bolt_info'; then
  echo "$lib is already optimized, relink it to optimize it again" >&2
  exit 0
fi
shopt -s nullglob
profiles=("$dir"/*.perf.data)
if (( ${#profiles[@]} == 0 )); then
  echo "no profiles found in $dir" >&2
  exit 1
fi

common_args=(
  # We found higher thread count barely improves wall-time
  -thread-count=1
  # Normal mode consumes much more RAM and time for barely any payoff
  -lite=1
)
perf2bolt_args=(
  "${common_args[@]}"
  # Necessary for lite mode
  -strict=0
)
llvm_bolt_args=(
  "${common_args[@]}"
  # Reorder basic blocks to improve icache behavior
  -reorder-blocks=ext-tsp
  # Reorder functions to improve icache behavior
  -reorder-functions=cdsort
  # Outline cold basic blocks from functions
  -split-functions
  # Outline as many cold basic blocks as possible
  -split-all-cold
  # Safe identical code folding
  -icf=safe
  # Back hot code with 2MB huge pages
  -hugify
)

export PATH="$(dirname "$PERF"):$PATH"
for p in "${profiles[@]}"; do
  log="${p%.perf.data}.perf2bolt.log"
  "$PERF2BOLT" "${perf2bolt_args[@]}" -p "$p" -o "${p%.perf.data}.fdata" "$lib" > "$log" 2>&1 \
    || { cat "$log" >&2; exit 1; }
done
"$MERGE_FDATA" -q -o "$dir/merged.fdata.tmp" "${profiles[@]/%.perf.data/.fdata}"
mv "$dir/merged.fdata.tmp" "$dir/merged.fdata"

if ! "$LLVM_BOLT" "$lib" -o "$lib.bolt.tmp" -data "$dir/merged.fdata" "${llvm_bolt_args[@]}" \
    > "$dir/llvm-bolt.log" 2>&1; then
  rm -f "$lib.bolt.tmp"
  cat "$dir/llvm-bolt.log" >&2
  exit 1
fi
mv "$lib.bolt.tmp" "$lib"

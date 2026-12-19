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
# `perf2bolt` runs `perf script` and matches samples by the library's file name, as it has no build
# id. Lite mode, which only processes profiled functions, keeps both tools below 8 GB of memory
# instead of 18 GB at about the same speedup. They gain little from threads, which mostly contend in
# the kernel.
export PATH="$(dirname "$PERF"):$PATH"
for p in "${profiles[@]}"; do
  log="${p%.perf.data}.perf2bolt.log"
  "$PERF2BOLT" -thread-count=1 -strict=0 -lite=1 -p "$p" -o "${p%.perf.data}.fdata" "$lib" > "$log" 2>&1 \
    || { cat "$log" >&2; exit 1; }
done
"$MERGE_FDATA" -q -o "$dir/merged.fdata.tmp" "${profiles[@]/%.perf.data/.fdata}"
mv "$dir/merged.fdata.tmp" "$dir/merged.fdata"
if ! "$LLVM_BOLT" "$lib" -o "$lib.bolt.tmp" -data "$dir/merged.fdata" \
    -reorder-blocks=ext-tsp -reorder-functions=cdsort -split-functions -split-all-cold \
    -icf=safe -lite=1 -thread-count=1 > "$dir/llvm-bolt.log" 2>&1; then
  rm -f "$lib.bolt.tmp"
  cat "$dir/llvm-bolt.log" >&2
  exit 1
fi
mv "$lib.bolt.tmp" "$lib"

#!/usr/bin/env bash
# usage: bolt-leanshared.sh restore|optimize <libleanshared.so> <profile dir>
# `restore` puts back the unoptimized library and clears the profile directory so new profiles can
# be recorded against it. `optimize` converts the `*.perf.data` LBR profiles in the profile
# directory and rewrites the library with `llvm-bolt`, keeping the input as `*.prebolt.so`.
# Expects `LLVM_BOLT`, `PERF2BOLT`, `MERGE_FDATA` and `PERF` to point at the tools.
set -euo pipefail

cmd=$1 lib=$2 dir=$3
prebolt="${lib%.so}.prebolt.so"

is_bolted() { readelf -S "$1" | grep -q '\.note\.bolt_info'; }

case "$cmd" in
restore)
  if is_bolted "$lib"; then
    mv "$prebolt" "$lib"
  else
    rm -f "$prebolt"
  fi
  rm -rf "$dir"
  mkdir -p "$dir"
  ;;
optimize)
  if is_bolted "$lib"; then
    echo "$lib is already optimized, run the restore step and record new profiles first" >&2
    exit 1
  fi
  shopt -s nullglob
  profiles=("$dir"/*.perf.data)
  if (( ${#profiles[@]} == 0 )); then
    echo "no profiles found in $dir" >&2
    exit 1
  fi
  # `perf2bolt` runs `perf script` and matches samples by the library's file name, as it has no
  # build id, so it must run before the library is moved. Lite mode, which only processes profiled
  # functions, keeps both tools below 8 GB of memory instead of 18 GB at about the same speedup.
  # They gain little from threads, which mostly contend in the kernel.
  export PATH="$(dirname "$PERF"):$PATH"
  for p in "${profiles[@]}"; do
    log="${p%.perf.data}.perf2bolt.log"
    "$PERF2BOLT" -thread-count=1 -strict=0 -lite=1 -p "$p" -o "${p%.perf.data}.fdata" "$lib" > "$log" 2>&1 \
      || { cat "$log" >&2; exit 1; }
  done
  "$MERGE_FDATA" -q -o "$dir/merged.fdata.tmp" "${profiles[@]/%.perf.data/.fdata}"
  mv "$dir/merged.fdata.tmp" "$dir/merged.fdata"
  mv "$lib" "$prebolt"
  if ! "$LLVM_BOLT" "$prebolt" -o "$lib" -data "$dir/merged.fdata" \
      -reorder-blocks=ext-tsp -reorder-functions=cdsort -split-functions -split-all-cold -split-eh \
      -icf=safe -lite=1 -thread-count=1 > "$dir/llvm-bolt.log" 2>&1; then
    mv "$prebolt" "$lib"
    cat "$dir/llvm-bolt.log" >&2
    exit 1
  fi
  ;;
*)
  echo "unknown command $cmd" >&2
  exit 1
  ;;
esac

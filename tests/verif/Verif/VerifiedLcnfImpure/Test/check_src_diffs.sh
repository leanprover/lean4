#!/usr/bin/env bash
# Golden-patch check asserting that every mirrored file in `Base/` and `Passes/` matches
# `src/Lean/Compiler/LCNF/<file>` up to its expected diff in `Test/SrcDiffs/{Base,Passes}/<file>.patch`.
#
# Usage:
#   check_src_diffs.sh          # fail if any diff drifts or any patch is missing/orphaned
#   check_src_diffs.sh --update # regenerate all golden patches under `Test/SrcDiffs/`
set -euo pipefail

UPDATE=0
if [[ "${1:-}" == "--update" ]]; then
  UPDATE=1
elif [[ $# -gt 0 ]]; then
  echo "usage: $0 [--update]" >&2
  exit 2
fi

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
VERIF_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
REPO_ROOT="$(cd "$VERIF_ROOT/../../../.." && pwd)"
SRC_LCNF="$REPO_ROOT/src/Lean/Compiler/LCNF"
PATCH_ROOT="$SCRIPT_DIR/SrcDiffs"

# Verification-only files in `Base/` with no counterpart in `src/Lean/Compiler/LCNF/`.
is_verif_only_base() {
  case "$1" in
    Axioms.lean|Termination.lean) return 0 ;;
    *) return 1 ;;
  esac
}

if [[ "$UPDATE" -eq 1 ]]; then
  rm -rf "$PATCH_ROOT"
  mkdir -p "$PATCH_ROOT/Base" "$PATCH_ROOT/Passes"
fi

checked=0
failures=0

for dir in Base Passes; do
  for verif_file in "$VERIF_ROOT/$dir"/*.lean; do
    base="$(basename "$verif_file")"
    if [[ "$dir" == "Base" ]] && is_verif_only_base "$base"; then
      continue
    fi
    src_file="$SRC_LCNF/$base"
    patch_file="$PATCH_ROOT/$dir/$base.patch"
    if [[ ! -f "$src_file" ]]; then
      echo "MISSING SRC: $dir/$base has no counterpart at src/Lean/Compiler/LCNF/$base" >&2
      failures=$((failures + 1))
      continue
    fi
    actual="$(diff -u --label "src/Lean/Compiler/LCNF/$base" --label "$dir/$base" "$src_file" "$verif_file" || true)"
    if [[ "$UPDATE" -eq 1 ]]; then
      if [[ -n "$actual" ]]; then
        printf '%s\n' "$actual" > "$patch_file"
      else
        : > "$patch_file"
      fi
      checked=$((checked + 1))
      continue
    fi
    if [[ ! -f "$patch_file" ]]; then
      echo "MISSING PATCH: $patch_file (run Test/check_src_diffs.sh --update after reviewing)" >&2
      failures=$((failures + 1))
      continue
    fi
    tmp="$(mktemp)"
    if [[ -n "$actual" ]]; then
      printf '%s\n' "$actual" > "$tmp"
    else
      : > "$tmp"
    fi
    if ! diff -u --label "expected:$dir/$base.patch" --label "actual:$dir/$base.patch" "$patch_file" "$tmp"; then
      echo "PATCH MISMATCH: $dir/$base vs src/Lean/Compiler/LCNF/$base drifted from Test/SrcDiffs/$dir/$base.patch" >&2
      failures=$((failures + 1))
    fi
    rm -f "$tmp"
    checked=$((checked + 1))
  done
done

if [[ "$UPDATE" -eq 0 ]]; then
  for dir in Base Passes; do
    if [[ -d "$PATCH_ROOT/$dir" ]]; then
      for patch_file in "$PATCH_ROOT/$dir"/*.patch; do
        [[ -e "$patch_file" ]] || continue
        base="$(basename "$patch_file" .patch)"
        if [[ ! -f "$VERIF_ROOT/$dir/$base" ]]; then
          echo "ORPHANED PATCH: Test/SrcDiffs/$dir/$base.patch has no matching $dir/$base" >&2
          failures=$((failures + 1))
        fi
      done
    fi
  done
fi

if [[ "$UPDATE" -eq 1 ]]; then
  echo "Updated $checked golden patches in Test/SrcDiffs/"
else
  echo "CheckSrcDiffs: $checked mirrored files checked against src/Lean/Compiler/LCNF/, $failures fail"
fi

[[ "$failures" -eq 0 ]]

#!/usr/bin/env bash
# Records each `bwrap` command line in `bwrap.log` next to this script, then defers to
# `../fake-bwrap.sh`. Lake starts the sandbox through `env -i`, so nothing here may rely on `PATH`.
# The values of the environment handed to the command are the caller's and are left out, except for
# those of Lake's own variables.
dir="${BASH_SOURCE[0]%/*}"
line=()
args=("$@")
for ((i = 0; i < ${#args[@]}; i++)); do
  line+=("${args[i]}")
  if [[ "${args[i]}" == --setenv ]]; then
    line+=("${args[i+1]}")
    if [[ "${args[i+1]}" == LAKE_* ]]; then
      line+=("${args[i+2]}")
    fi
    i=$((i + 2))
  fi
done
echo "${line[*]}" >> "$dir/bwrap.log"
# Sourced, since without `PATH` neither `bash` nor `$BASH` leads back to this interpreter.
source "$dir/../fake-bwrap.sh"

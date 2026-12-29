#!/usr/bin/env bash
# Runs the target with several memory return policies. Each argument is "<purge MB or ->:<idle ms or ->".
# usage: policy.sh <target> <policy>...
L=${LBW_OUT:-/tmp/lbw}
S0=$(dirname "$0")
T=$1; shift
export MIMALLOC_ARENA_PURGE_MIN_SIZE=64
for p in "$@"; do
  unset WPURGE WIDLE
  a=${p%%:*}; b=${p##*:}
  [ "$a" != "-" ] && export WPURGE=$a
  [ "$b" != "-" ] && export WIDLE=$b
  echo "== purge threshold MB: $a, idle ms: $b"
  bash $S0/mbench.sh t16 16 $L/m-pol-$a-$b $T 2>&1 | grep -E "wall_s|workers at session end: anon|peak_not" | sed "s/^mode.*killed=0 //" | cut -c1-210
done

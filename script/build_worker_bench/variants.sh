#!/usr/bin/env bash
# Runs worker variants on a target: each argument is "<mode>" or "<mode>:<VAR=value,...>".
L=${LBW_OUT:-/tmp/lbw}
S0=$(dirname "$0")
T=$1; shift
for v in "$@"; do
  m=${v%%:*}; e=""
  [ "$v" != "$m" ] && e=$(echo "${v#*:}" | tr ',' ' ')
  echo "== $v"
  WEXTRA="$e" bash $S0/mbench.sh $m 16 $L/m-var $T 2>&1 | grep -E "wall_s|^mode" | sed "s/^mode.*killed=0 //" | cut -c1-210
done

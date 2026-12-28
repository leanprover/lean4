#!/usr/bin/env bash
# Runs a target in several modes and prints cost, memory peak, and the workers' memory report.
# usage: memrun.sh <target> <mode>...
L=${LBW_OUT:-/tmp/lbw}
S0=$(dirname "$0")
T=$1; shift
for m in "$@"; do
  bash $S0/mbench.sh $m 16 $L/m-mem-$m $T 2>&1 | grep -E "^mode|wall_s|workers" | cut -c1-210
done

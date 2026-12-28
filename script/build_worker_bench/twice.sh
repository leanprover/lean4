#!/usr/bin/env bash
# Builds a target twice in each given mode and compares the runs of a mode with each other.
# usage: twice.sh <target> <mode>...
L=${LBW_OUT:-/tmp/lbw}
S0=$(dirname "$0")
T=$1; shift
for m in "$@"; do
  for i in 1 2; do
    bash $S0/mbench.sh $m 16 $L/m-twice-$m-$i $T > /dev/null 2>&1
    echo "$m run $i: $(sed -n 2p $L/m-twice-$m-$i/summary.txt | cut -c1-60)"
  done
  echo "$m run 1 vs run 2: outputs differ: $(diff $L/m-twice-$m-1/sums.txt $L/m-twice-$m-2/sums.txt | grep -c '^>')"
done
FIRST=$1
for m in "$@"; do
  [ $m = $FIRST ] || echo "$FIRST run 1 vs $m run 1: outputs differ: $(diff $L/m-twice-$FIRST-1/sums.txt $L/m-twice-$m-1/sums.txt | grep -c '^>')"
done

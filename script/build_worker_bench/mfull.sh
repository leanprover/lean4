#!/usr/bin/env bash
# Full Mathlib build in several modes: usage: mfull.sh <jobs> <mode>...
L=${LBW_OUT:-/tmp/lbw}
S0=$(dirname "$0")
JOBS=$1; shift
for m in "$@"; do
  bash $S0/mbench.sh $m $JOBS $L/m-full-$m Mathlib 2>&1 | sed -n 1,5p
  if [ $m != base ] && [ -f $L/m-full-base/sums.txt ]; then
    echo "   vs base: outputs differ: $(diff $L/m-full-base/sums.txt $L/m-full-$m/sums.txt | grep -c '^>') (mathlib: $(diff $L/m-full-base/sums.txt $L/m-full-$m/sums.txt | grep '^>' | grep -c '/mathlib4/'))  message lines differ: $(diff $L/m-full-base/messages.txt $L/m-full-$m/messages.txt | grep -c '^[<>]')"
  fi
done

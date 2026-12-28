#!/usr/bin/env bash
# Runs one target of the downstream monorepo in several modes and compares against the first mode.
# usage: msmoke.sh <jobs> <target> <mode>...
L=${LBW_OUT:-/tmp/lbw}
S0=$(dirname "$0")
JOBS=$1; TARGET=$2; shift 2
FIRST=$1
for m in "$@"; do
  bash $S0/mbench.sh $m $JOBS $L/m-smoke-$m $TARGET 2>&1 | sed -n 1,10p
  if [ $m != $FIRST ]; then
    echo "   vs $FIRST: outputs differ: $(diff $L/m-smoke-$FIRST/sums.txt $L/m-smoke-$m/sums.txt | grep -c '^>')  message lines differ: $(diff $L/m-smoke-$FIRST/messages.txt $L/m-smoke-$m/messages.txt | grep -c '^[<>]')"
  fi
done

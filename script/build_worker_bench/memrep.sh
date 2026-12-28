#!/usr/bin/env bash
# Runs a target with heap reports on and prints the report of the largest worker.
# usage: memrep.sh <target> <mode>
L=${LBW_OUT:-/tmp/lbw}
S0=$(dirname "$0")
export LEAN_BUILD_WORKER_HEAP_REPORT=1
bash $S0/mbench.sh $2 16 $L/m-mem-$2 $1 > $L/m-mem-$2.out 2>&1
grep -E "wall_s" $L/m-mem-$2.out | cut -c1-200
W=$L/m-mem-$2/worker.log
echo "== mappings, summed over workers"
grep "mapping: anonymous" $W | sed 's/.*anonymous \([0-9]*\) MB of \([0-9]*\) MB: \(.*\)/\1 \2 \3/' | awk '{k=$2; a[k]+=$1; n[k]++} END{for (k in a) printf "%7d MB anonymous in %4d mappings of size %d MB\n", a[k], n[k], k}' | sort -rn | head -8
echo "== allocator statistics (first worker that printed them)"
grep -v "build worker" $W | head -45 | cut -c1-150

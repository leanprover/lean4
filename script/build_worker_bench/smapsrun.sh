#!/usr/bin/env bash
# Runs a target with the full reports on and attributes the workers' memory at session end.
# usage: smapsrun.sh <target> <mode>   (set WPURGE, WIDLE, MIMALLOC_* as needed)
L=${LBW_OUT:-/tmp/lbw}
S0=$(dirname "$0")
D=$L/smaps-$2
rm -rf $D; mkdir -p $D
export LEAN_BUILD_WORKER_HEAP_REPORT=1 LEAN_BUILD_WORKER_SMAPS_DIR=$D
bash $S0/mbench.sh $2 16 $L/m-mem-$2 $1 2>&1 | grep -E "wall_s|workers at session end: anon" | cut -c1-210
python3 $S0/smaps.py $D

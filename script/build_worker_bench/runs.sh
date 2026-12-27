#!/usr/bin/env bash
# Repeats bench.sh for several modes and prints one summary line per run.
# usage: runs.sh <package dir> <jobs> <repeats> <mode>...
PKG=$1; JOBS=$2; REP=$3; shift 3
printf "%-7s %8s %9s %10s %10s %10s %9s\n" mode wall_s cpu_s instr_u_G instr_k_G faults_k rss_MB
for r in $(seq "$REP"); do
  for mode in "$@"; do
    out=${LBW_OUT:-/tmp/lbw}/out-$mode
    log=$(bash "$(dirname "$0")/bench.sh" "$PKG" "$mode" "$out" "$JOBS" 2>&1)
    wall=$(echo "$log" | sed -n 's/.*wall=\([0-9.]*\)s.*/\1/p')
    rc=$(echo "$log" | sed -n 's/.*rc=\([0-9]*\) .*/\1/p')
    get() { awk -F, -v k="$1" '$3==k{print $1}' "$out/perf.csv"; }
    rss=$(sort -n "$out/rss.log" | tail -1)
    printf "%-7s %8.2f %9.1f %10.1f %10.1f %10.0f %9.0f%s\n" "$mode" "$wall" \
      "$(echo "$(get task-clock) / 1000" | bc -l)" \
      "$(echo "$(get instructions:u) / 1000000000" | bc -l)" \
      "$(echo "$(get instructions:k) / 1000000000" | bc -l)" \
      "$(echo "$(get page-faults) / 1000" | bc -l)" \
      "$(echo "$rss / 1024" | bc -l)" \
      "$([ "$rc" = 0 ] || echo "  FAILED rc=$rc")"
  done
done

#!/usr/bin/env bash
# Builds a target of the downstream monorepo from scratch and records cost, memory, and output
# checksums.
#
# usage: mbench.sh <mode: base|w<n>> <jobs> <out dir> <target>...
set -u
MODE=$1; JOBS=$2; OUT=$3; shift 3
ROOT=${DOWNSTREAM:?set DOWNSTREAM to a checkout of leanprover/downstream-lean4}
STAGE1=${STAGE1:?set STAGE1 to a stage1 directory, e.g. build/release/stage1}
ANON_LIMIT_MB=${ANON_LIMIT_MB:-33000}
CG=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
rm -rf "$OUT"; mkdir -p "$OUT"
# clean the build outputs of all packages, keep the package overrides
for d in "$ROOT"/*/.lake/build; do rm -rf "$d"; done
cd "$ROOT/mathlib4" || exit 1
export LEAN_NUM_THREADS=$JOBS
export LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false LAKE_NO_CACHE=true
export LEAN_BUILD_SESSION_TCP=1
unset LAKE_LEAN_WORKER LEAN_ABORT_ON_PANIC ELAN_TOOLCHAIN LEAN_BUILD_WORKER_LEAK LEAN_BUILD_WORKER_HEADER_CACHE LEAN_BUILD_WORKER_HEAPS LEAN_BUILD_WORKERS_EXCLUSIVE LEAN_BUILD_WORKER_PURGE LEAN_BUILD_WORKER_ARENA LEAN_BUILD_WORKER_KEEP_ALLOCATOR_OPTIONS
export LAKE_LEAN_WORKER_LOG="$OUT/worker.log"
WEXTRA_SAVED=${WEXTRA:-}
case $MODE in
  w[0-9]*) export LAKE_LEAN_WORKER=${MODE#w} ;;
  r[0-9]*) export LAKE_LEAN_WORKER=${MODE#r} LEAN_BUILD_WORKER_LEAK=1 ;;
  h[0-9]*) export LAKE_LEAN_WORKER=${MODE#h} LEAN_BUILD_WORKER_HEAPS=1 ;;
  x[0-9]*) export LAKE_LEAN_WORKER=${MODE#x} LEAN_BUILD_WORKER_HEAPS=1 LEAN_BUILD_WORKERS_EXCLUSIVE=1 ;;
  o[0-9]*) export LAKE_LEAN_WORKER=${MODE#o} LEAN_BUILD_WORKER_HEAPS=1 LEAN_BUILD_WORKERS_EXCLUSIVE=1 LEAN_BUILD_WORKER_PURGE=off LEAN_BUILD_WORKER_ARENA=0 LEAN_BUILD_WORKER_KEEP_ALLOCATOR_OPTIONS=1 ;;
  p[0-9]*) export LAKE_LEAN_WORKER=${MODE#p} LEAN_BUILD_WORKER_HEAPS=1 LEAN_BUILD_WORKERS_EXCLUSIVE=1 LEAN_BUILD_WORKER_PURGE=0 ;;
  a[0-9]*) export LAKE_LEAN_WORKER=${MODE#a} LEAN_BUILD_WORKER_HEAPS=1 LEAN_BUILD_WORKERS_EXCLUSIVE=1 LEAN_BUILD_WORKER_ARENA=64 ;;
  t[0-9]*) export LAKE_LEAN_WORKER=${MODE#t} LEAN_BUILD_WORKER_HEAPS=1 LEAN_BUILD_WORKERS_EXCLUSIVE=1 LEAN_BUILD_WORKER_ARENA=64 ${WPURGE:+LEAN_BUILD_WORKER_PURGE=$WPURGE} ${WIDLE:+LEAN_BUILD_WORKER_IDLE_PURGE=$WIDLE} ;;
  q[0-9]*) export LAKE_LEAN_WORKER=${MODE#q} LEAN_BUILD_WORKER_HEAPS=1 LEAN_BUILD_WORKERS_EXCLUSIVE=1 LEAN_BUILD_WORKER_ARENA=64 LEAN_BUILD_WORKER_PURGE=0 ;;
  e[0-9]*) export LAKE_LEAN_WORKER=${MODE#e} LEAN_BUILD_WORKERS_EXCLUSIVE=1 ;;
  f[0-9]*) export LAKE_LEAN_WORKER=${MODE#f} LEAN_BUILD_WORKER_LEAK=1 LEAN_BUILD_WORKERS_EXCLUSIVE=1 ;;
  c[0-9]*) export LAKE_LEAN_WORKER=${MODE#c} LEAN_BUILD_WORKER_HEADER_CACHE=1 ;;
esac
# extra variables for the workers, e.g. WEXTRA="A=1 B=2"
[ -n "$WEXTRA_SAVED" ] && export $WEXTRA_SAVED
T0=$(date +%s.%N)
setsid perf stat -x, -o "$OUT/perf.csv" -e task-clock,instructions:u,instructions:k,page-faults,context-switches,cycles:u,cycles:k \
  "$STAGE1/bin/lake" build "$@" > "$OUT/build.log" 2>&1 &
PID=$!
# Watch the memory of this session's control group; anonymous memory is what cannot be reclaimed.
PEAK=0; PEAK2=0; KILLED=0
while kill -0 $PID 2>/dev/null; do
  ANON=$(awk '$1=="anon"{print int($2/1048576)}' "$CG/memory.stat" 2>/dev/null)
  ANON=${ANON:-0}
  [ "$ANON" -gt "$PEAK" ] && PEAK=$ANON
  # anonymous pages on the LRU lists leave out pages that the process gave up with MADV_FREE
  LRU=$(awk '$1=="active_anon"||$1=="inactive_anon"{s+=$2} END{print int(s/1048576)}' "$CG/memory.stat" 2>/dev/null)
  LRU=${LRU:-0}
  [ "$LRU" -gt "$PEAK2" ] && PEAK2=$LRU
  echo "$(date +%s) $ANON $LRU" >> "$OUT/mem.log"
  if [ "$ANON" -gt "$ANON_LIMIT_MB" ]; then
    echo "memory watchdog: anon ${ANON} MB over limit, stopping the build" | tee -a "$OUT/build.log"
    kill -TERM -- -$PID 2>/dev/null; KILLED=1
    sleep 5; kill -KILL -- -$PID 2>/dev/null
    break
  fi
  sleep 1
done
wait $PID; RC=$?
T1=$(date +%s.%N)
get() { awk -F, -v k="$1" '$3==k{print $1}' "$OUT/perf.csv" 2>/dev/null; }
{
  echo "mode=$MODE jobs=$JOBS targets=$* rc=$RC killed=$KILLED peak_not_lazy_free_MB=$PEAK2"
  printf "wall_s=%.1f cpu_s=%.1f instr_u_G=%.1f instr_k_G=%.1f faults_k=%.0f ctxsw_k=%.0f peak_anon_MB=%s cycles_u_G=%.1f cycles_k_G=%.1f\n" \
    "$(echo "$T1 - $T0" | bc)" "$(echo "$(get task-clock) / 1000" | bc -l)" \
    "$(echo "$(get instructions:u) / 1000000000" | bc -l)" "$(echo "$(get instructions:k) / 1000000000" | bc -l)" \
    "$(echo "$(get page-faults) / 1000" | bc -l)" "$(echo "$(get context-switches) / 1000" | bc -l)" "$PEAK" \
    "$(echo "$(get cycles:u) / 1000000000" | bc -l)" "$(echo "$(get cycles:k) / 1000000000" | bc -l)"
  echo "log: $(grep -c '^error' "$OUT/build.log") error lines, $(grep -c '^warning' "$OUT/build.log") warning lines, $(grep -c 'PANIC' "$OUT/build.log") panics"
  tail -2 "$OUT/build.log"
  if [ -f "$OUT/worker.log" ]; then
    grep -o 'request heaps.*' "$OUT/worker.log" | awk '{s+=$3; d+=$5; e+=$8} END{if (NR) print "workers: " NR ", request heaps " s ", destroyed " d ", escaped values " e}'
    grep -v "session ended\|anonymous memory\|by mapping" "$OUT/worker.log" | cut -c1-200 | sort | uniq -c | sort -rn | head -5
    grep "by mapping" "$OUT/worker.log" | awk '{f+=$7; m+=$10; o+=$13; n++} END{if (n) printf "workers at session end: module file pages %d MB (%d mappings), other %d MB\n", f, m, o}'
    grep "anonymous memory" "$OUT/worker.log" | awk '{b+=$5; a+=$(NF-1); n++} END{if (n) printf "workers at session end: anonymous %d MB in total, %d MB after returning idle memory (%d workers)\n", b, a, n}'
  fi
} | tee "$OUT/summary.txt"
# checksums of all build outputs, for comparison between modes
( cd "$ROOT" && find . -path '*/.lake/build/lib/*' -type f \( -name '*.olean' -o -name '*.olean.*' -o -name '*.ilean' -o -name '*.ir' -o -name '*.ir.sig' \) ! -name '*.hash' -print0 \
    | sort -z | xargs -0 sha256sum ) > "$OUT/sums.txt" 2>/dev/null
grep -E "^(info|warning|error):" "$OUT/build.log" | sort > "$OUT/messages.txt"
echo "outputs: $(wc -l < "$OUT/sums.txt") files"

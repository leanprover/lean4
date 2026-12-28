#!/usr/bin/env bash
# Builds a package twice from scratch, with one `lean` process per module (base) and with one
# shared `lean --build-worker` process (worker), and reports cost and output equality.
#
# usage: bench.sh <package dir> <mode: base|worker|leak> <out dir> [jobs]
set -u
PKG=$1; MODE=$2; OUT=$3; JOBS=${4:-32}
STAGE1=${STAGE1:?set STAGE1 to a stage1 directory, e.g. build/release/stage1}
LAKE=$STAGE1/bin/lake
cd "$PKG" || exit 1
rm -rf .lake "$OUT"
mkdir -p "$OUT"
export LEAN_NUM_THREADS=$JOBS
export LAKE_ARTIFACT_CACHE=false
export LAKE_NO_CACHE=true
export LEAN_BUILD_SESSION_TCP=1
unset LAKE_LEAN_WORKER LEAN_BUILD_WORKER_LEAK LEAN_BUILD_WORKER_HEAPS LEAN_BUILD_WORKER_HEADER_CACHE
export LAKE_LEAN_WORKER_LOG="$OUT/worker.log"
case $MODE in
  worker) export LAKE_LEAN_WORKER=1 LEAN_BUILD_WORKER_STATS=1 ;;
  w[0-9]*) export LAKE_LEAN_WORKER=${MODE#w} LEAN_BUILD_WORKER_STATS=1 ;;
  c[0-9]*) export LAKE_LEAN_WORKER=${MODE#c} LEAN_BUILD_WORKER_HEADER_CACHE=1 ;;
  h[0-9]*) export LAKE_LEAN_WORKER=${MODE#h} LEAN_BUILD_WORKER_HEAPS=1 ;;
  r[0-9]*) export LAKE_LEAN_WORKER=${MODE#r} LEAN_BUILD_WORKER_LEAK=1 ;;
  leak)   export LAKE_LEAN_WORKER=1 LEAN_BUILD_WORKER_STATS=1 LEAN_BUILD_WORKER_LEAK=1 ;;
esac
# peak memory of the whole build: poll the cgroup-independent sum of RSS of our process tree
( while sleep 0.2; do
    ps -eo rss=,comm= 2>/dev/null | awk '$2=="lean"||$2=="lake"{s+=$1} END{print s+0}'
  done > "$OUT/rss.log" ) &
POLL=$!
T0=$(date +%s.%N)
perf stat -x, -o "$OUT/perf.csv" -e task-clock,instructions:u,instructions:k,page-faults \
  "$LAKE" build > "$OUT/build.log" 2>&1
RC=$?
T1=$(date +%s.%N)
kill $POLL 2>/dev/null
echo "mode=$MODE rc=$RC wall=$(echo "$T1 - $T0" | bc)s"
tail -3 "$OUT/build.log"
awk -F, '{printf "  %-16s %s\n", $3, $1}' "$OUT/perf.csv"
grep -E "seconds|elapsed" "$OUT/perf.csv" | head -3
sort -n "$OUT/rss.log" | tail -1 | awk '{printf "  peak summed RSS  %.0f MB\n", $1/1024}'
cp -r .lake/build "$OUT/build"

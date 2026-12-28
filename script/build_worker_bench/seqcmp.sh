#!/usr/bin/env bash
# Elaborates modules in sequence in one worker and compares the outputs of the last one with a
# plain process. usage: seqcmp.sh <worker env or -> <pkg>:<module path>...
ENVV=$1; shift
R=${DOWNSTREAM:?set DOWNSTREAM to a checkout of leanprover/downstream-lean4}
S=${STAGE1:?set STAGE1 to a stage1 directory, e.g. build/release/stage1}
L=${LBW_OUT:-/tmp/lbw}
S0=$(dirname "$0")
P=""
for d in $R/*/.lake/build/lib/lean; do P="$P:$d"; done
export LEAN_PATH="${P#:}" LEAN_NUM_THREADS=${THREADS:-16}
A=$L/seqcmp-a; B=$L/seqcmp-b; T=$L/seqcmp-t; rm -rf $A $B $T; mkdir -p $A $B $T
D=$L/seqcmp-sess; rm -rf $D; mkdir -p $D
run() { # $1 = pkg:mod, $2 = out dir
  local pkg=${1%%:*} mod=${1#*:}
  local setup=$R/$pkg/.lake/build/ir/$mod.setup.json
  local c=""
  [ -f $R/$pkg/.lake/build/ir/$mod.c ] && c="-c $2/x.c"
  ( cd $R/mathlib4 && $S/bin/lean $R/$pkg/$mod.lean -o $2/x.olean -i $2/x.ilean $c --setup $setup --json > $2/out.json 2> $2/err.txt )
  echo "  $1: rc=$? messages=$(grep -c severity $2/out.json)"
}
LAST="${@: -1}"
echo "process:"; run $LAST $A
echo "worker ($ENVV):"
(
  flock -x 9
  export LEAN_BUILD_SESSION=$D LEAN_BUILD_SESSION_TCP=1
  [ "$ENVV" != - ] && export $ENVV
  n=$#; i=0
  for m in "$@"; do
    i=$((i+1))
    if [ $i -lt $n ]; then run $m $T 9>&-; else run $m $B 9>&-; fi
  done
) 9> $D/session.lock
sleep 0.3
grep -v "session ended" $D/w0.sock.log | head -3
for f in $(ls $A); do
  cmp -s $A/$f $B/$f || echo "  DIFFERS: $f ($(cmp -l $A/$f $B/$f 2>/dev/null | wc -l) bytes)"
done
echo "  (end of comparison)"

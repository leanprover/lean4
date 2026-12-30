#!/usr/bin/env bash
source ../common.sh

./clean.sh

# With `LAKE_LEAN_WORKER`, the `lean` build steps of Lake hand their work to build workers.
# The build must produce the same files and messages as one without workers.

# Build workers are Linux-only.
if [ "$UNAME" != Linux ]; then
  echo "Skipping test: no build workers on this platform"
  exit 0
fi

sums() {
  (cd .lake/build && find . -name '*.olean*' -o -name '*.ilean' -o -name '*.c' | sort | xargs sha256sum)
}

test_run build -v | grep -F "counter 2" > produced.plain.msg
sums > produced.plain.sums
rm -rf .lake

LAKE_LEAN_WORKER=1 LAKE_LEAN_WORKER_STATS="$PWD/produced.stats" test_run build -v \
  | grep -F "counter 2" > produced.worker.msg
sums > produced.worker.sums

test_cmd diff produced.plain.msg produced.worker.msg
test_cmd diff produced.plain.sums produced.worker.sums
# the workers served every module
test_cmd grep -F '"requests":4' produced.stats

# cleanup
rm -f produced.*

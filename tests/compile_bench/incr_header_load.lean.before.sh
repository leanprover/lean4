#!/usr/bin/env bash
# Create the snapshot the bench reads. Runs outside the measured binary so the
# save cost isn't conflated with the load cost.
set -euo pipefail
echo "import Lean" > _tmp_incr_header_load_src.lean
lean --incr-header-save=_tmp_incr_header_load.snap _tmp_incr_header_load_src.lean
# Reset the page cache state of the snapshot, like `recache_lib` in `util.sh` does for the library.
if [[ -n ${TEST_BENCH-} ]]; then "$TEST_DIR/evict.py" --read-back _tmp_incr_header_load.snap; fi

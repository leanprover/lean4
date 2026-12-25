cd ../../src
"$TEST_DIR/measure.py" -t "$TOPIC" -d -o "$OUT" "${RECACHE_LIB_ARGS[@]}" -- \
  lean --setup="$BUILD_DIR/lib/temp/Lean.setup.json" Lean.lean

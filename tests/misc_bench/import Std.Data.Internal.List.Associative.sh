cd ../../src
"$TEST_DIR/measure.py" -t "$TOPIC" -d -o "$OUT" "${RECACHE_LIB_ARGS[@]}" -- \
  lean Std/Data/Internal/List/Associative.lean

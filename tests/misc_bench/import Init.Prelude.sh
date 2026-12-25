cd ../../src
"$TEST_DIR/measure.py" -t "$TOPIC" -d -o "$OUT" "${RECACHE_LIB_ARGS[@]}" -- \
  lean Init/Prelude.lean

cd ../../src

capture_only "$FILE" \
  "$TEST_DIR/measure.py" -t "$TOPIC" -d -o "$OUT" "${RECACHE_LIB_ARGS[@]}" -- \
  lean --run "$SCRIPT_DIR/benchReelabWatchdogRss.lean" lean Init/Data/List/Sublist.lean 10 -j4
check_exit_is_success
extract_measurements "$TOPIC"

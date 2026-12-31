source setup.sh

rm -f measurements.jsonl

# The generator runs before the measurement. Thus the metrics cover only the client and the server.
# Half of the declarations of the profile keeps the run short.
generate_environment 50
# Reset the page cache state of the generated environment, like `recache_lib` does for the library.
"$TEST_DIR/evict.py" --read-back "_tmp_env/*.olean*"

TOPIC="completion"
capture_and_measure Client.lean "$TOPIC" \
  lean "${LEAN_LINTER_ARGS[@]}" --run Client.lean Synthetic.lean
check_exit_is_success
extract_measurements "$TOPIC"
mv Client.lean.measurements.jsonl measurements.jsonl

rm -rf _tmp_env

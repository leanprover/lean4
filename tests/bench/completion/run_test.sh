source setup.sh

# A small environment is sufficient to test the generator, the client and the scenarios.
generate_environment 5

capture_only Client.lean \
  lean "${LEAN_LINTER_ARGS[@]}" --run Client.lean Synthetic.lean
normalize_measurements
check_out_file
check_exit_is_success

rm -rf _tmp_env

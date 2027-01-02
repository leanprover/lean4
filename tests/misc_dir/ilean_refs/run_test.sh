lean "${LEAN_LINTER_ARGS[@]}" -i "$TMP_DIR/IleanRefs.ilean" IleanRefs.lean
# One reference entry per line for readable diffs
capture_only IleanRefs.lean sed -e 's/\],/],\n/g' "$TMP_DIR/IleanRefs.ilean"
check_out_file
check_exit_is_success

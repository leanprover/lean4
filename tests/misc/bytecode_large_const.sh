# Checks a constant whose variables need more than 64 KiB of the value stack. The interpreter runs no
# other code in this file, so that nothing else prepares the value stack.
{
  echo 'set_option compiler.extract_closed false'
  echo 'set_option maxRecDepth 100000'
  echo 'set_option trustEvalAsAxioms true'
  printf 'def large : Array Nat := #[0'
  for i in $(seq 1 7999); do printf ', %d' "$i"; done
  echo ']'
  echo 'theorem large_size : large.size = 8000 := by native_decide'
} > "$TMP_DIR"/large_const.lean
lean "$TMP_DIR"/large_const.lean || fail "Failed to evaluate a constant with many variables"

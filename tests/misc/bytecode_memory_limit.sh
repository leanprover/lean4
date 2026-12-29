# Checks that a memory limit stops an interpreted loop that allocates without end.
! grep -q -e -fsanitize= "$BUILD_DIR/lakefile.toml" || exit 0
cat > "$TMP_DIR/grow.lean" <<'LEAN'
def grow (xs : List Nat) (n : Nat) : Nat :=
  match n with
  | 0 => xs.length
  | n + 1 => grow (n :: xs) n

def main (args : List String) : IO Unit := IO.println (grow [] args.head!.toNat!)
LEAN
out="$(lean -M 2000 --run "$TMP_DIR/grow.lean" 1000 2>&1)" || fail "The program failed below the limit: $out"
[ "$out" = 1000 ] || fail "Unexpected output: $out"
! out="$(ulimit -v 40000000; lean -M 2000 --run "$TMP_DIR/grow.lean" 1000000000 2>&1)" || fail "Expected an error"
[[ "$out" == *"excessive memory consumption"* ]] || fail "Unexpected output: $out"

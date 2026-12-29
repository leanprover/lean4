# Checks that the depth of interpreted recursion grows with the thread stack size, and that recursion
# too deep for a small stack reports a stack overflow.
! grep -q -e -fsanitize= "$BUILD_DIR/lakefile.toml" || exit 0

cat > "$TMP_DIR/deep.lean" <<'LEAN'
def depth (a b c d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => depth b c d (a + 1) n + (a + b + c + d) % 2 + 1

def main (args : List String) : IO Unit :=
  IO.println (if depth 0 0 0 0 args.head!.toNat! > 0 then "ok" else "wrong")
LEAN

out="$(lean --run "$TMP_DIR/deep.lean" 1000000 2>&1)" || fail "Recursion failed with the default stack: $out"
[ "$out" = ok ] || fail "Unexpected output: $out"

! out="$(lean --tstack=65536 --run "$TMP_DIR/deep.lean" 1000000 2>&1)" || fail "Expected a stack overflow"
[[ "$out" == *"tack overflow"* || "$out" == *"deep recursion"* ]] || fail "Unexpected output: $out"

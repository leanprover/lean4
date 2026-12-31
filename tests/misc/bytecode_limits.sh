# Checks programs that need much of the value stack, of the thread stack or of the heap.

# Checks a constant whose variables need more than 64 KiB of the value stack. The interpreter runs no
# other code in this file, so that nothing else prepares the value stack.
{
  echo 'set_option compiler.extract_closed false'
  echo 'set_option maxRecDepth 100000'
  echo 'set_option trustEvalAsAxioms true'
  printf 'def large : Array Nat := #[0'
  for i in $(seq 1 4999); do printf ', %d' "$i"; done
  echo ']'
  echo 'theorem large_size : large.size = 5000 := by native_decide'
} > "$TMP_DIR"/large_const.lean
lean "$TMP_DIR"/large_const.lean || fail "Failed to evaluate a constant with many variables"

# the sanitizers change the stack and heap sizes
! grep -q -e -fsanitize= "$BUILD_DIR/lakefile.toml" || exit 0

# Checks that the depth of interpreted recursion grows with the thread stack size, that recursion too
# deep for a small stack reports a stack overflow, and that the arms of a `match` share their stack
# slots, so that a function with many arms can recurse deeply. Also checks that the lowering of deeply
# nested code needs little stack.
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

{
  echo 'def wide (a b c d : Nat) : Nat → Nat'
  echo '  | 0 => 0'
  echo '  | n + 1 => match n % 64 with'
  for i in $(seq 0 62); do
    echo "    | $i => wide (b * c % 7) (c * d % 5) (d * a % 11) ((a + $i) * b % 13) n + (a * b + c * d + $i) % 3"
  done
  echo '    | _ => wide b c d a n + 1'
  echo 'def main : IO Unit := IO.println (if wide 1 2 3 4 200000 > 0 then "ok" else "wrong")'
} > "$TMP_DIR/wide.lean"

out="$(lean --run "$TMP_DIR/wide.lean" 2>&1)" || fail "Recursion with many arms failed: $out"
[ "$out" = ok ] || fail "Unexpected output: $out"

cat > "$TMP_DIR/nested.lean" <<'LEAN'
import Lean
open Lean IR

def param (x : Nat) : Param := { x := ⟨x⟩, borrow := false, ty := .tobject }

/-- `case x_1 of 0 → ret x_1; default → case x_1 of …`, nested `n` times -/
def cases (n : Nat) : FnBody :=
  n.fold (init := .ret (.var ⟨1⟩)) fun _ _ b =>
    .case `Bool ⟨1⟩ .tobject #[
      .ctor { name := `Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } b,
      .default (.ret (.var ⟨1⟩))]

/-- `join j_1 x_3 := (join j_0 x_2 := ret x_2; jmp j_0 x_1); jmp j_1 x_1`, nested `n` times -/
def joins (n : Nat) : FnBody :=
  n.fold (init := .ret (.var ⟨2⟩)) fun i _ b =>
    .jdecl ⟨i⟩ #[param (i + 2)] b (.jmp ⟨i⟩ #[.var ⟨1⟩])

run_meta
  for body in [cases 100000, joins 100000] do
    let f : Decl := .fdecl `f #[param 1] .tobject body { maxVar := 100001, maxJp := 100000 }
    let env := declMapExt.addEntry (← getEnv) f
    let f ← ofExcept <| unsafe env.evalConst (Nat → Nat) {} `f
    IO.println s!"{f 1}"
LEAN

out="$(lean --tstack=8192 "$TMP_DIR/nested.lean" 2>&1)" || fail "Lowering of nested code failed: $out"
[ "$out" = $'1\n1' ] || fail "Unexpected output: $out"

# Checks that a memory limit stops an interpreted loop that allocates without end.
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

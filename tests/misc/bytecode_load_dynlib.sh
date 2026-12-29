# Checks that interpreted code can call an `extern` function from a library that it loads itself. The
# interpreter creates the bytecode of the caller, which refers to the function, before the library is
# loaded. The library has no `_boxed` function for `refCount`, so its function borrows the argument.
cat > "$TMP_DIR"/Loaded.lean <<'LEAN'
@[extern "bytecode_test_loaded"] opaque loaded (n : @& Nat) : Nat
LEAN
cat > "$TMP_DIR"/RefCount.lean <<'LEAN'
@[extern "bytecode_test_ref_count"] opaque refCount (xs : @& Array Nat) : Nat
LEAN
cat > "$TMP_DIR"/impl.c <<'C'
#include <lean/lean.h>
LEAN_EXPORT lean_obj_res bytecode_test_loaded(b_lean_obj_arg n) { return lean_nat_add(n, lean_box(100)); }
LEAN_EXPORT lean_obj_res l_refCount(b_lean_obj_arg xs) { return lean_box(xs->m_rc); }
C
cat > "$TMP_DIR"/same_function.lean <<'LEAN'
import Lean.LoadDynlib
import Loaded

def main (args : List String) : IO Unit := do
  Lean.loadDynlib "./Loaded.so"
  IO.println s!"{loaded args.length}"
LEAN
cat > "$TMP_DIR"/borrowed_arg.lean <<'LEAN'
import Lean.LoadDynlib
import RefCount

def main (args : List String) : IO Unit := do
  Lean.loadDynlib "./Loaded.so"
  let xs := args.toArray.map (·.length)
  let n := refCount xs
  let m := refCount xs
  IO.println s!"{n} {m} {xs.size}"
LEAN
cat > "$TMP_DIR"/other_branch.lean <<'LEAN'
import Lean.LoadDynlib
import Loaded

def f (call : Bool) (n : Nat) : IO Nat := do
  if call then return loaded n else return n

#eval f false 1
#eval Lean.loadDynlib "./Loaded.so"
#eval f true 1
LEAN
cd "$TMP_DIR"
lean -R . -o Loaded.olean -c Loaded.c Loaded.lean || fail "Failed to compile the library to C"
leanc ${LEANC_OPTS-} -O3 -DNDEBUG -DLEAN_EXPORTING -shared -o Loaded.so Loaded.c impl.c || fail "Failed to compile the C code of the library"
out="$(LEAN_PATH=. lean --run same_function.lean a b)" || fail "The interpreted program failed"
[ "$out" = "102" ] || fail "Unexpected output: $out"
lean -R . -o RefCount.olean RefCount.lean || fail "Failed to compile RefCount.lean"
out="$(LEAN_PATH=. lean --run borrowed_arg.lean a b)" || fail "The interpreted program failed"
[ "$out" = "1 1 2" ] || fail "Unexpected output: $out"
out="$(LEAN_PATH=. lean other_branch.lean)" || fail "The evaluation failed"
[ "$out" = $'1\n101' ] || fail "Unexpected output: $out"

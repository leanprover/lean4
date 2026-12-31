# Check the calling convention across separately compiled modules.
cat > "$TMP_DIR/Producer.lean" <<'LEAN'
/-! Exercise both tag orders, multiple fields and an incompatible layout. -/
@[noinline] def checkNat (x : Nat) : Except Nat Nat :=
  if x == 0 then .error x else .ok (x + 1)
@[noinline] def checkScalar (x : UInt64) : Except UInt64 UInt64 :=
  if x == 0 then .error x else .ok (x + 1)
-- The exported name and the C struct tag must be able to coexist.
@[noinline, export lean_results_1] def checkExport (x : Nat) : Except Nat Nat :=
  checkNat x
initialize initial : Nat ← pure 42
initialize unless initial == 42 do throw <| IO.userError "initialization"
@[noinline] def checkEIO (x : Nat) : EIO Nat Nat := do
  if x == 0 then throw x else return x + 1
@[unbox] inductive Result where
  | first (a b : Nat)
  | second (a b : Nat)
  | third (a b : Nat)
@[noinline] def checkPair (x : Nat) : Result :=
  if x == 0 then .first x x else if x == 1 then .second x x else .third x (x+1)
@[unbox] inductive Uneven where
  | first (a : Nat)
  | second (a b : Nat)
@[noinline] def checkUneven (x : Nat) : Uneven :=
  if x == 0 then .first x else .second x x
@[unbox] inductive Cached where
  | first (x : Nat)
  | second (x : Nat)
with
  @[computed_field] value : Cached → Nat
    | .first x => x + 10
    | .second x => x + 20
@[noinline] def makeCached (x : Nat) : Cached :=
  if x == 0 then .first x else .second x
LEAN
cat > "$TMP_DIR/Consumer.lean" <<'LEAN'
import Producer
/-! Direct calls should use multiple results even for imported declarations. -/
def consume (x : Nat) : Nat :=
  match checkNat x with
  | .ok y => y
  | .error _ => 42
def chain (x : Nat) : EIO Nat Nat := do
  checkEIO (← checkEIO x)
def sum (x : Nat) : Nat :=
  match checkPair x with
  | .first a _ => a
  | .second _ b => b
  | .third a b => a + b
@[noinline] def makeImportedCached (x : Nat) : Cached := .second x
@[noinline] def readCached (r : Cached) : Nat :=
  match r with
  | .first x | .second x => x + r.value
@[noinline, nospecialize] def call (f : α → Except α α) (x : α) : Except α α := f x
def main : IO Unit := do
  unless initial == 42 do throw <| IO.userError "initialized constant"
  unless (checkExport 41).toOption == some 42 do throw <| IO.userError "export"
  unless (call checkNat 41).toOption == some 42 do throw <| IO.userError "closure"
  unless (call checkScalar 41).toOption == some 42 do throw <| IO.userError "scalar closure"
  unless sum 0 == 0 && sum 1 == 1 && sum 42 == 85 do throw <| IO.userError "two fields"
  unless readCached (makeCached 0) == 10 && readCached (makeCached 11) == 42 &&
      readCached (makeImportedCached 11) == 42 do throw <| IO.userError "computed field"
  unless consume 0 == 42 && consume 42 == 43 do throw <| IO.userError "Except"
  let .error 0 ← (chain 0).toBaseIO | throw <| IO.userError "error"
  let .ok 44 ← (chain 42).toBaseIO | throw <| IO.userError "success"
LEAN
export LEAN_PATH="$TMP_DIR${LEAN_PATH:+:$LEAN_PATH}"
cat > "$TMP_DIR/Partial.lean" <<'LEAN'
module
meta import Lean.Compiler.LCNF.EmitC
/-! Partial C emission must include dependencies of both forms of initializer. -/
open Lean Compiler LCNF
@[init] public def start : IO Unit := pure ()
public def makeValue : IO Nat := pure 42
@[builtin_init makeValue] public opaque value : Nat
run_meta do
  let c ← emitCForDecls (← getMainModule) #[``start, ``value]
  IO.FS.writeFile "Partial.c" c
LEAN
(cd "$TMP_DIR" && lean Partial.lean) || fail "Partial C emission failed"
leanc ${LEANC_OPTS-} -Werror=implicit-function-declaration -c "$TMP_DIR/Partial.c" -o "$TMP_DIR/Partial.o" ||
  fail "Missing initializer dependency"

compile_module() {
  local mod="$1"
  shift
  lean -Dcompiler.check=true "$@" --root="$TMP_DIR" -o "$TMP_DIR/$mod.olean" -c "$TMP_DIR/$mod.c" "$TMP_DIR/$mod.lean" ||
    fail "Failed to compile $mod"
}
check_program() {
  leanc ${LEANC_OPTS-} -o "$TMP_DIR/test" "$TMP_DIR/Producer.c" "$TMP_DIR/Consumer.c" || fail "Linking failed"
  "$TMP_DIR/test" || fail "Unexpected result"
}
compile_module Producer
compile_module Consumer
for mod in Producer Consumer; do
  grep -Eq '^LEAN_EXPORT lean_object\* l_make(Imported)?Cached\(' "$TMP_DIR/$mod.c" ||
    fail "Expected a boxed result for computed fields in $mod"
done
if [[ "$(lean --features)" == *LLVM* ]]; then
  if grep -Eq 'lean_results_[12] l_check' "$TMP_DIR/Producer.c"; then
    fail "Expected a shared boxed ABI for C and LLVM"
  fi
  check_program
  return
fi
for fn in checkNat checkEIO checkPair; do
  grep -Eq "struct lean_results_[12] _res = l_${fn}\\(" "$TMP_DIR/Consumer.c" || fail "Missing multiple-result call to $fn"
done
awk '
  /^(LEAN_EXPORT|static) .*\{$/ {
    worker = / struct lean_results_[12] l_check(Nat|EIO|Pair)\(/
    if (worker) count++
  }
  worker && /lean_alloc_ctor\(/ { allocated = 1 }
  END { exit (count != 3 || allocated) }
' "$TMP_DIR/Producer.c" || fail "Expected three workers without constructor allocations"
grep -Fq 'LEAN_EXPORT lean_object* lean_results_1(' "$TMP_DIR/Producer.c" || fail "Export ABI changed"
if grep -Eq 'lean_results_[12] l_checkUneven' "$TMP_DIR/Producer.c"; then fail "Uneven constructor layouts"; fi
for fn in checkNat checkScalar; do
  grep -Eq "^LEAN_EXPORT struct lean_results_1 l_${fn}\(" "$TMP_DIR/Producer.c" || fail "Missing native entry"
  grep -Eq "^LEAN_EXPORT lean_object\* l_${fn}___boxed\(" "$TMP_DIR/Producer.c" || fail "Missing closure entry"
done
if grep -Eq 'lean_results_l_|lean_object\* l_check(Nat|Scalar)\(' "$TMP_DIR/Producer.c"; then
  fail "Redundant result adapter"
fi
check_program
lean --root="$TMP_DIR" --run "$TMP_DIR/Consumer.lean" || fail "Interpreting failed"

compile_module Consumer -Dcompiler.unboxResults=false
check_program

# The caller must respect the entry points available in the imported module.
compile_module Producer -Dcompiler.unboxResults=false
compile_module Consumer
if grep -Eq 'lean_results_[12] l_check' "$TMP_DIR/Producer.c" "$TMP_DIR/Consumer.c"; then
  fail "Expected boxed calls when only the caller enables unboxing"
fi
check_program

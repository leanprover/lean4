# Checks the calls of native functions from interpreted code. Each section compiles its own library in its
# own directory.

mkdir "$TMP_DIR"/narrow_args
cd "$TMP_DIR"/narrow_args
# Checks interpreted calls of native functions with integer parameters at their largest values. The
# functions take up to 12 arguments, so that some of them are passed on the stack. Also checks native
# functions with a float result.
cat > NarrowNative.lean <<'LEAN'
@[noinline] def narrow8 (a : UInt8) (b : UInt16) (c : UInt32) (d : UInt8) (e : UInt16) (f : UInt32)
    (g : UInt8) (h : UInt16) : List Nat :=
  [a.toNat, b.toNat, c.toNat, d.toNat, e.toNat, f.toNat, g.toNat, h.toNat]

@[noinline] def narrow12 (a : UInt8) (b : UInt16) (c : UInt32) (d : UInt8) (e : UInt16) (f : UInt32)
    (g : UInt8) (h : UInt16) (i : UInt32) (j : UInt8) (k : UInt16) (l : UInt32) : List Nat :=
  [a.toNat, b.toNat, c.toNat, d.toNat, e.toNat, f.toNat, g.toNat, h.toNat, i.toNat, j.toNat,
    k.toNat, l.toNat]

@[noinline] def mixed12 (a : String) (b : UInt8) (c : USize) (d : UInt16) (e : UInt64) (f : UInt32)
    (g : Array Nat) (h : UInt8) (i : UInt64) (j : UInt16) (k : String) (l : UInt8) : List Nat :=
  [a.length, b.toNat, c.toNat, d.toNat, e.toNat, f.toNat, g.size, h.toNat, i.toNat, j.toNat,
    k.length, l.toNat]

@[noinline] def wide12 (a b c d e f g h i j k l : UInt64) : UInt64 :=
  a - b + c - d + e - f + g - h + i - j + k - l

@[noinline] def result8 (a : UInt8) (n : Nat) : UInt8 := a + n.toUInt8
@[noinline] def result16 (a : UInt16) (n : Nat) : UInt16 := a + n.toUInt16
@[noinline] def result32 (a : UInt32) (n : Nat) : UInt32 := a + n.toUInt32

/-- C passes no argument to this function -/
@[noinline] def float0 : BaseIO Float := return (← IO.getNumHeartbeats).toFloat * 0 + 2.5
@[noinline] def float32 : BaseIO Float32 := return (← IO.getNumHeartbeats).toFloat32 * 0 + 2.5
@[noinline] def float1 (a : Nat) : Float := a.toFloat + 0.5
LEAN
cat > narrow_main.lean <<'LEAN'
import NarrowNative

/-- `n - 1` for the size `n` of an integer type, computed at run time -/
@[noinline] def last (n : Nat) : IO Nat := return n - 1

def check (name : String) (actual expected : List Nat) : IO Unit :=
  unless actual == expected do throw <| .userError s!"{name}: {actual}, expected {expected}"

def main : IO Unit := do
  let n8 ← last UInt8.size
  let n16 ← last UInt16.size
  let n32 ← last UInt32.size
  let n64 ← last UInt64.size
  let (u8, u16, u32, u64) := (n8.toUInt8, n16.toUInt16, n32.toUInt32, n64.toUInt64)
  check "narrow8" (narrow8 u8 u16 u32 u8 u16 u32 u8 u16) [n8, n16, n32, n8, n16, n32, n8, n16]
  check "narrow12" (narrow12 u8 u16 u32 u8 u16 u32 u8 u16 u32 u8 u16 u32)
    [n8, n16, n32, n8, n16, n32, n8, n16, n32, n8, n16, n32]
  check "mixed12" (mixed12 "a" u8 7 u16 u64 u32 #[1, 2] u8 u64 u16 "abc" u8)
    [1, n8, 7, n16, n64, n32, 2, n8, n64, n16, 3, n8]
  check "wide12" [(wide12 u64 1 2 3 4 5 6 7 8 9 10 u64).toNat] [5]
  -- the results wrap around, so that the upper bits of a register can be set
  check "result8" [(result8 (result8 u8 3) n8).toNat] [1]
  check "result16" [(result16 (result16 u16 3) n16).toNat] [1]
  check "result32" [(result32 (result32 u32 3) n32).toNat] [1]
  unless (← float0) == 2.5 && (← float32) == 2.5 && float1 n8 == 255.5 do throw <| .userError "float"
  IO.println "ok"
LEAN
lean -R . -o NarrowNative.olean -c NarrowNative.c NarrowNative.lean || fail "Failed to compile the library to C"
leanc ${LEANC_OPTS-} -O3 -DNDEBUG -DLEAN_EXPORTING -shared -o NarrowNative.so NarrowNative.c || fail "Failed to compile the C code of the library"
out="$(LEAN_PATH=. lean --load-dynlib=./NarrowNative.so --run narrow_main.lean)" || fail "The interpreted program failed"
[ "$out" = "ok" ] || fail "Unexpected output: $out"

mkdir "$TMP_DIR"/export_erased
cd "$TMP_DIR"/export_erased
# Checks interpreted calls of exported Lean functions with an erased parameter, whose native code takes an
# argument for this parameter. The IR of a function in a `module` is not exported.
cat > ExportErased.lean <<'LEAN'
module
public section
@[export export_erased_first, noinline]
def first (h : PLift (1 = 1)) (f : PLift (1 = 1) → Nat → Nat) (n : Nat) : Nat := f h n + 1

/-- the result and `m` are integers in C -/
@[export export_erased_middle, noinline]
def middle (m : UInt8) (h : PLift (1 = 1)) (f : PLift (1 = 1) → Nat → Nat) (n : Nat) : UInt8 :=
  (f h n).toUInt8 - m
LEAN
cat > export_erased_main.lean <<'LEAN'
module
import ExportErased
def callFirst (n : Nat) : Nat := first ⟨rfl⟩ (fun _ n => n * 2) n
def callMiddle (n : Nat) : UInt8 := middle 3 ⟨rfl⟩ (fun _ n => n * 2) n
#eval callFirst 41
#eval callMiddle 41
LEAN
lean -R . -o ExportErased.olean -c ExportErased.c ExportErased.lean || fail "Failed to compile the library to C"
leanc ${LEANC_OPTS-} -O3 -DNDEBUG -DLEAN_EXPORTING -shared -o ExportErased.so ExportErased.c || fail "Failed to compile the C code of the library"
out="$(LEAN_PATH=. lean --load-dynlib=./ExportErased.so export_erased_main.lean)" || fail "The interpreted program failed"
[ "$out" = "83
79" ] || fail "Unexpected output: $out"

mkdir "$TMP_DIR"/same_c_name
cd "$TMP_DIR"/same_c_name
# Checks that interpreted code calls an `extern` function as the library that declares it does: also if
# another library of the process has a C function with the same name, and also if the borrow annotation of
# the declaration is newer than the library.
cat > Decls.lean <<'LEAN'
@[extern "truncate"] opaque truncate (x bits : UInt64) : UInt64
@[extern "bytecode_test_first"] opaque first (xs : Array Nat) : Nat
def viaNative (x : UInt64) : UInt64 := truncate x 4
LEAN
cat > impl.c <<'C'
#include <lean/lean.h>
/* the C library has another function `truncate` */
__attribute__((visibility("hidden"))) uint64_t truncate(uint64_t x, uint64_t bits) { return x & ((1ull << bits) - 1); }
LEAN_EXPORT lean_obj_res bytecode_test_first(lean_obj_arg xs) {
  lean_object * r = lean_array_get_core(xs, 0);
  lean_inc(r);
  lean_dec(xs);
  return r;
}
C
cat > main.lean <<'LEAN'
import Decls

@[noinline] def callTruncate (x : UInt64) : UInt64 := truncate x 4

@[noinline] def mk (n : Nat) : Array Nat := (Array.range 5).map (· + n)

/-- `first` must not free `xs`, which `ys` and `zs` could overwrite -/
@[noinline] def callFirst (n : Nat) : Nat × Array Nat × Array Nat × Array Nat :=
  let xs := mk n
  let r := first xs
  let ys := mk (n + 1000)
  let zs := mk (n + 2000)
  (r, xs, ys, zs)

#eval (viaNative 0xabcd, callTruncate 0xabcd)
#eval callFirst 10
LEAN
lean -R . -c Decls.c Decls.lean || fail "Failed to compile the library to C"
leanc ${LEANC_OPTS-} -O3 -DNDEBUG -DLEAN_EXPORTING -shared -o Decls.so Decls.c impl.c || fail "Failed to compile the C code of the library"
sed -i.bak 's/(xs : Array Nat)/(xs : @\& Array Nat)/' Decls.lean
lean -R . -o Decls.olean Decls.lean || fail "Failed to compile the new declarations"
out="$(LEAN_PATH=. lean --load-dynlib=./Decls.so main.lean)" || fail "The evaluation failed"
[ "$out" = "(13, 13)
(10, #[10, 11, 12, 13, 14], #[1010, 1011, 1012, 1013, 1014], #[2010, 2011, 2012, 2013, 2014])" ] || fail "Unexpected output: $out"

mkdir "$TMP_DIR"/load_dynlib
cd "$TMP_DIR"/load_dynlib
# Checks that interpreted code can call an `extern` function from a library that it loads itself. The
# interpreter creates the bytecode of the caller, which refers to the function, before the library is
# loaded. The library has no `_boxed` function for `refCount`, so its function borrows the argument.
cat > Loaded.lean <<'LEAN'
@[extern "bytecode_test_loaded"] opaque loaded (n : @& Nat) : Nat
LEAN
cat > RefCount.lean <<'LEAN'
@[extern "bytecode_test_ref_count"] opaque refCount (xs : @& Array Nat) : Nat
LEAN
cat > impl.c <<'C'
#include <lean/lean.h>
LEAN_EXPORT lean_obj_res bytecode_test_loaded(b_lean_obj_arg n) { return lean_nat_add(n, lean_box(100)); }
LEAN_EXPORT lean_obj_res l_refCount(b_lean_obj_arg xs) { return lean_box(xs->m_rc); }
C
cat > same_function.lean <<'LEAN'
import Lean.LoadDynlib
import Loaded

def main (args : List String) : IO Unit := do
  Lean.loadDynlib "./Loaded.so"
  IO.println s!"{loaded args.length}"
LEAN
cat > borrowed_arg.lean <<'LEAN'
import Lean.LoadDynlib
import RefCount

def main (args : List String) : IO Unit := do
  Lean.loadDynlib "./Loaded.so"
  let xs := args.toArray.map (·.length)
  let n := refCount xs
  let m := refCount xs
  IO.println s!"{n} {m} {xs.size}"
LEAN
cat > other_branch.lean <<'LEAN'
import Lean.LoadDynlib
import Loaded

def f (call : Bool) (n : Nat) : IO Nat := do
  if call then return loaded n else return n

#eval f false 1
#eval Lean.loadDynlib "./Loaded.so"
#eval f true 1
LEAN
lean -R . -o Loaded.olean -c Loaded.c Loaded.lean || fail "Failed to compile the library to C"
leanc ${LEANC_OPTS-} -O3 -DNDEBUG -DLEAN_EXPORTING -shared -o Loaded.so Loaded.c impl.c || fail "Failed to compile the C code of the library"
out="$(LEAN_PATH=. lean --run same_function.lean a b)" || fail "The interpreted program failed"
[ "$out" = "102" ] || fail "Unexpected output: $out"
lean -R . -o RefCount.olean RefCount.lean || fail "Failed to compile RefCount.lean"
out="$(LEAN_PATH=. lean --run borrowed_arg.lean a b)" || fail "The interpreted program failed"
[ "$out" = "1 1 2" ] || fail "Unexpected output: $out"
out="$(LEAN_PATH=. lean other_branch.lean)" || fail "The evaluation failed"
[ "$out" = $'1\n101' ] || fail "Unexpected output: $out"

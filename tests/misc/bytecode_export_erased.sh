# Checks interpreted calls of exported Lean functions with an erased parameter, whose native code takes an
# argument for this parameter. The IR of a function in a `module` is not exported.
cat > "$TMP_DIR"/ExportErased.lean <<'LEAN'
module
public section
@[export export_erased_first, noinline]
def first (h : PLift (1 = 1)) (f : PLift (1 = 1) → Nat → Nat) (n : Nat) : Nat := f h n + 1

/-- the result and `m` are integers in C -/
@[export export_erased_middle, noinline]
def middle (m : UInt8) (h : PLift (1 = 1)) (f : PLift (1 = 1) → Nat → Nat) (n : Nat) : UInt8 :=
  (f h n).toUInt8 - m
LEAN
cat > "$TMP_DIR"/export_erased_main.lean <<'LEAN'
module
import ExportErased
def callFirst (n : Nat) : Nat := first ⟨rfl⟩ (fun _ n => n * 2) n
def callMiddle (n : Nat) : UInt8 := middle 3 ⟨rfl⟩ (fun _ n => n * 2) n
#eval callFirst 41
#eval callMiddle 41
LEAN
cd "$TMP_DIR"
lean -R . -o ExportErased.olean -c ExportErased.c ExportErased.lean || fail "Failed to compile the library to C"
leanc ${LEANC_OPTS-} -O3 -DNDEBUG -DLEAN_EXPORTING -shared -o ExportErased.so ExportErased.c || fail "Failed to compile the C code of the library"
out="$(LEAN_PATH=. lean --load-dynlib=./ExportErased.so export_erased_main.lean)" || fail "The interpreted program failed"
[ "$out" = "83
79" ] || fail "Unexpected output: $out"

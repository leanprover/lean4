# Checks that interpreted code calls an `extern` function as the library that declares it does: also if
# another library of the process has a C function with the same name, and also if the borrow annotation of
# the declaration is newer than the library.
cat > "$TMP_DIR"/Decls.lean <<'LEAN'
@[extern "truncate"] opaque truncate (x bits : UInt64) : UInt64
@[extern "bytecode_test_first"] opaque first (xs : Array Nat) : Nat
def viaNative (x : UInt64) : UInt64 := truncate x 4
LEAN
cat > "$TMP_DIR"/impl.c <<'C'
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
cat > "$TMP_DIR"/main.lean <<'LEAN'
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
cd "$TMP_DIR"
lean -R . -c Decls.c Decls.lean || fail "Failed to compile the library to C"
leanc ${LEANC_OPTS-} -O3 -DNDEBUG -DLEAN_EXPORTING -shared -o Decls.so Decls.c impl.c || fail "Failed to compile the C code of the library"
sed -i.bak 's/(xs : Array Nat)/(xs : @\& Array Nat)/' Decls.lean
lean -R . -o Decls.olean Decls.lean || fail "Failed to compile the new declarations"
out="$(LEAN_PATH=. lean --load-dynlib=./Decls.so main.lean)" || fail "The evaluation failed"
[ "$out" = "(13, 13)
(10, #[10, 11, 12, 13, 14], #[1010, 1011, 1012, 1013, 1014], #[2010, 2011, 2012, 2013, 2014])" ] || fail "Unexpected output: $out"

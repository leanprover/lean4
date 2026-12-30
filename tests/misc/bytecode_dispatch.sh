# Checks that the bytecode loop `lean_bc_run` has at least one indirect jump per op, so that each op
# dispatches the next one itself. The test compiles the loop with the current `EmitC` and with the C
# flags of the library `Lean`. With ThinLTO, it takes the assembly from the link step.
#
# The test also checks that most ops jump without a register copy directly before the jump. If `clang`
# keeps the position in the bytecode in two registers, every op needs such a copy.
[ "$(uname -sm)" = "Linux x86_64" ] || exit 0
leanc --version 2>&1 | grep -q clang || exit 0
# sanitizers change the control flow
! grep -q -e -fsanitize= "$BUILD_DIR/lakefile.toml" || exit 0

flags="$(awk '/^\[\[/ {lib = 0} /^name = "Lean"$/ {lib = 1} lib && /^moreLeancArgs = / {gsub(/^[^[]*\[|\].*$|[",]/, ""); print}' "$BUILD_DIR/lakefile.toml")"
lean -R "$SRC_DIR" -c "$TMP_DIR"/loop.c "$SRC_DIR/Lean/Compiler/Bytecode/Loop.lean" || fail "Failed to compile the loop to C"
if grep -q -e -flto=thin "$BUILD_DIR/lakefile.toml"; then
  link_flags="$(grep -o -e '-Wl,-mllvm,[^ ]*' "$BUILD_DIR/stdlib.make" | sort -u || true)"
  (cd "$TMP_DIR"
   leanc -O3 -DNDEBUG -fPIC -flto=thin -ffat-lto-objects $flags -c -o loop.o loop.c
   leanc -shared -Wl,--fat-lto-objects,--lto-O3,--lto-emit-asm,-u,lean_bc_run $link_flags -o loop.s loop.o
   mv loop.s.lto.* loop.s) || fail "Failed to link the loop with ThinLTO"
else
  leanc -O3 -DNDEBUG $flags -S -o "$TMP_DIR"/loop.s "$TMP_DIR"/loop.c || fail "Failed to compile the C code of the loop"
fi

ops="$(awk '/^(lean_object\*|LEAN_EXPORT|static).*\{$/ {p = / lean_bc_run\(/} p && /^case [0-9]+:$/ && !seen[$0]++ {n++} END {print n + 0}' "$TMP_DIR"/loop.c)"
awk '/^lean_bc_run:/ {p = 1} p && /\.size\tlean_bc_run/ {exit} p' "$TMP_DIR"/loop.s > "$TMP_DIR"/run.s
jumps="$(grep -cE '\sjmpq?\s+\*' "$TMP_DIR"/run.s || true)"
copies="$(awk '/\sjmpq?\s+\*/ && copy {n++} {copy = /\smovq\s+%r[a-z0-9]+, %r[a-z0-9]+$/} END {print n + 0}' "$TMP_DIR"/run.s)"
echo "$ops ops, $jumps indirect jumps, $copies register copies before them"
[ "$ops" -gt 0 ] || fail "Found no op in the C code of the loop"
[ "$jumps" -ge "$ops" ] || fail "The ops of the bytecode loop share their dispatch"
[ "$((4 * copies))" -lt "$jumps" ] || fail "The ops of the bytecode loop copy a register for the dispatch"

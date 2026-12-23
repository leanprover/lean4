# Checks that the bytecode loop `lean_bc_run` has at least one indirect jump per op, so that each op
# dispatches the next one itself. The test compiles the loop with the current `EmitC` and with the C
# flags of the library `Lean`.
[ "$(uname -sm)" = "Linux x86_64" ] || exit 0
leanc --version 2>&1 | grep -q clang || exit 0
# sanitizers change the control flow
! grep -q -e -fsanitize= "$BUILD_DIR/lakefile.toml" || exit 0

flags="$(awk '/^\[\[/ {lib = 0} /^name = "Lean"$/ {lib = 1} lib && /^moreLeancArgs = / {gsub(/^[^[]*\[|\].*$|[",]/, ""); print}' "$BUILD_DIR/lakefile.toml")"
lean -R "$SRC_DIR" -c "$TMP_DIR"/loop.c "$SRC_DIR/Lean/Compiler/IR/BytecodeLoop.lean" || fail "Failed to compile the loop to C"
leanc -O3 -DNDEBUG $flags -S -o "$TMP_DIR"/loop.s "$TMP_DIR"/loop.c || fail "Failed to compile the C code of the loop"

ops="$(awk '/^lean_object\*|^LEAN_EXPORT|^static/ {p = / lean_bc_run\(.*\{$/} p && /^case [0-9]+:$/ && !seen[$0]++ {n++} END {print n + 0}' "$TMP_DIR"/loop.c)"
jumps="$(awk '/^lean_bc_run:/ {p = 1} p && /\.size\tlean_bc_run/ {exit} p' "$TMP_DIR"/loop.s | grep -cE '\sjmpq?\s+\*' || true)"
echo "$ops ops, $jumps indirect jumps"
[ "$ops" -gt 0 ] || fail "Found no op in the C code of the loop"
[ "$jumps" -ge "$ops" ] || fail "The ops of the bytecode loop share their dispatch"

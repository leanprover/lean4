# Checks closures of interpreted functions in a saved environment: the loading process has other bytecode
# functions than the saving one.
cat > "$TMP_DIR/SnapshotTac.lean" <<'LEAN'
import Lean
open Lean Elab Command
elab "#foo_cmd" n:num : command => logInfo m!"foo {n.getNat + 1}"
LEAN
cd "$TMP_DIR"
lean -o SnapshotTac.olean SnapshotTac.lean || fail "Failed to compile the elaborator"
export LEAN_PATH=.

echo 'import SnapshotTac' > header.lean
lean --incr-header-save=header.snap header.lean || fail "Failed to save the header"
check() {
  out="$(lean --incr-load="$1" "$2" 2>&1)" || fail "$2 failed: $out"
  [[ "$out" == *"$3"* ]] || fail "Unexpected output of $2: $out"
}
printf 'import SnapshotTac\n#foo_cmd 41\n' > first.lean
check header.snap first.lean "foo 42"
# the index of the elaborator belongs to another function
printf 'import SnapshotTac\n#eval (List.range 5).map (· * 2)\n#foo_cmd 41\n' > second.lean
check header.snap second.lean "foo 42"

# an elaborator in the saved file itself
printf 'import Lean\nopen Lean Elab Command\nelab "#bar_cmd" n:num : command => logInfo m!"bar {n.getNat + 1}"\n' > local.lean
cp local.lean local_use.lean
echo '#bar_cmd 41' >> local_use.lean
lean --incr-save=local.snap local.lean || fail "Failed to save the file"
check local.snap local_use.lean "bar 42"

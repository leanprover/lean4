# `IO.FS.writeFile` and `IO.FS.writeBinFile` must report a write error even when the content fits
# in the handle's buffer (#16685). A file size limit of zero makes every write to a file fail.

# There is no file size limit on Windows.
[[ "$OSTYPE" != msys* && "$OSTYPE" != cygwin* ]] || exit 0

cat > "$TMP_DIR/main.lean" <<'EOS'
def report (what : String) (act : IO Unit) : IO Unit := do
  try
    act
    IO.println s!"{what}: no error"
  catch _ =>
    IO.println s!"{what}: error"

def main (args : List String) : IO Unit := do
  let file := args[0]!
  report "writeFile" (IO.FS.writeFile file "hello")
  report "writeBinFile" (IO.FS.writeBinFile file "hello".toUTF8)
EOS

# Ignore `SIGXFSZ` so that the write fails with `EFBIG` instead of killing the process.
out="$(trap '' XFSZ; ulimit -f 0; lean --run "$TMP_DIR/main.lean" "$TMP_DIR/out.txt" 2>&1)" \
  || fail "lean failed under the file size limit: $out"
expected="writeFile: error
writeBinFile: error"
[[ "$out" == "$expected" ]] || fail "unexpected output: $out"

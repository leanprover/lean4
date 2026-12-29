# Checks interpreted calls of native functions with integer parameters at their largest values. The
# functions take up to 12 arguments, so that some of them are passed on the stack. Also checks native
# functions with a float result.
cat > "$TMP_DIR"/NarrowNative.lean <<'LEAN'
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
cat > "$TMP_DIR"/narrow_main.lean <<'LEAN'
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
cd "$TMP_DIR"
lean -R . -o NarrowNative.olean -c NarrowNative.c NarrowNative.lean || fail "Failed to compile the library to C"
leanc ${LEANC_OPTS-} -O3 -DNDEBUG -DLEAN_EXPORTING -shared -o NarrowNative.so NarrowNative.c || fail "Failed to compile the C code of the library"
out="$(LEAN_PATH=. lean --load-dynlib=./NarrowNative.so --run narrow_main.lean)" || fail "The interpreted program failed"
[ "$out" = "ok" ] || fail "Unexpected output: $out"

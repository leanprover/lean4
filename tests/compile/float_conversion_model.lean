/-!
Checks that the logical models of `Float32.toFloat` and `Float.toFloat32` agree with the compiled
conversions, bit for bit, with `NaN` results compared as a class.
-/

def f64ToF32Agrees (bits : UInt64) : Bool :=
  let x := Float.ofBits bits
  let native := x.toFloat32
  let model := Float32.ofModel x.toModel.toFloat32
  if native.isNaN then model.isNaN else native.toBits == model.toBits

def f32ToF64Agrees (bits : UInt32) : Bool :=
  let x := Float32.ofBits bits
  let native := x.toFloat
  let model := Float.ofModel x.toModel.toFloat
  if native.isNaN then model.isNaN else native.toBits == model.toBits

/-- A linear congruential generator, enough to spread the inputs over the bit patterns. -/
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def f64Special : List UInt64 := [
  0x0000000000000000, 0x8000000000000000, -- zeroes
  0x7FF0000000000000, 0xFFF0000000000000, -- infinities
  0x7FF8000000000000, 0xFFF8000000000001, 0x7FF0000000000001, -- NaNs
  0x0000000000000001, 0x000FFFFFFFFFFFFF, -- subnormals, far below the `Float32` range
  0x3FF0000000000000, 0xBFF0000000000000, -- ±1
  0x3FF0000010000000, -- 1 + 2^-24: a tie, rounds down to even
  0x3FF0000030000000, -- 1 + 3 * 2^-24: a tie, rounds up to even
  0x3FF0000010000001, -- just above a tie, rounds up
  0x47EFFFFFE0000000, -- the largest `Float32`
  0x47EFFFFFEFFFFFFF, -- just below the overflow threshold, rounds to the largest `Float32`
  0x47EFFFFFF0000000, -- the overflow threshold, rounds to infinity
  0xC7EFFFFFF0000000, -- the negative overflow threshold
  0x3810000000000000, -- the smallest normal `Float32`
  0x380FFFFFF0000000, -- just below it, rounds up to it
  0x36A0000000000000, -- the smallest subnormal `Float32`, 2^-149
  0x3690000000000000, -- 2^-150: a tie between zero and 2^-149, rounds to zero
  0x3690000000000001, -- just above 2^-150, rounds to 2^-149
  0x36A8000000000000, -- 3 * 2^-150: a tie, rounds to 2^-148
  0xB690000000000000  -- -2^-150, rounds to negative zero
]

def f32Special : List UInt32 := [
  0x00000000, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00001, 0x7F800001,
  0x00000001, 0x007FFFFF, 0x00800000, 0x3F800000, 0x7F7FFFFF, 0xFF7FFFFF
]

def main : IO Unit := do
  let mut failures := 0
  for b in f64Special do
    unless f64ToF32Agrees b do
      IO.println s!"Float.toFloat32 mismatch on {b}"
      failures := failures + 1
  for b in f32Special do
    unless f32ToF64Agrees b do
      IO.println s!"Float32.toFloat mismatch on {b}"
      failures := failures + 1
  let mut s : UInt64 := 0
  for _ in [0:20000] do
    s := next s
    -- Any bit pattern.
    unless f64ToF32Agrees s && f32ToF64Agrees (s >>> 32).toUInt32 do
      IO.println s!"mismatch on {s}"
      failures := failures + 1
    -- A `Float` with its exponent near the `Float32` range, so that the conversion rounds.
    let e : UInt64 := (863 : UInt64) + (s >>> 52) % (300 : UInt64) -- from 2^-160 to 2^139
    let d : UInt64 := (s &&& (0x800FFFFFFFFFFFFF : UInt64)) ||| (e <<< (52 : UInt64))
    unless f64ToF32Agrees d do
      IO.println s!"Float.toFloat32 mismatch on {d}"
      failures := failures + 1
    -- The same, with the bits below the `Float32` mantissa set to a tie.
    let t : UInt64 := (d &&& (0xFFFFFFFFE0000000 : UInt64)) ||| (0x10000000 : UInt64)
    unless f64ToF32Agrees t do
      IO.println s!"Float.toFloat32 mismatch on {t}"
      failures := failures + 1
  IO.println s!"{failures} failures"

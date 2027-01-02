/-!
Tests for `Dyadic.toFloat` and `Dyadic.toFloat32`.
-/

/-! Particular roundings. -/

#guard ((3 : Dyadic) >>> 1).toFloat == 1.5
#guard (0 : Dyadic).toFloat.toBits = 0
#guard (1 : Dyadic).toFloat.toBits = (1.0 : Float).toBits
-- ties go to even
#guard ((2 : Dyadic) ^ 53 + 1).toFloat.toBits = (9007199254740992.0 : Float).toBits
#guard ((2 : Dyadic) ^ 53 + 3).toFloat.toBits = (9007199254740996.0 : Float).toBits
#guard ((2 : Dyadic) ^ 53 + (3 : Dyadic) >>> 1).toFloat.toBits = (9007199254740994.0 : Float).toBits
-- subnormals and underflow
#guard ((1 : Dyadic) >>> 1074).toFloat.toBits = 1
#guard ((1 : Dyadic) >>> 1075).toFloat.toBits = 0
#guard ((3 : Dyadic) >>> 1075).toFloat.toBits = 2
#guard ((3 : Dyadic) >>> 1076).toFloat.toBits = 1
#guard (-((1 : Dyadic) >>> 1076)).toFloat.toBits = 0x8000000000000000
-- the overflow threshold `2 ^ 1024 - 2 ^ 970`
#guard ((2 : Dyadic) ^ 1024 - 2 ^ 970).toFloat == Float.inf
#guard ((2 : Dyadic) ^ 1024 - 2 ^ 970 - 1).toFloat.toBits = 0x7FEFFFFFFFFFFFFF
#guard (-(2 ^ 1024 - 2 ^ 970 : Dyadic)).toFloat == -Float.inf
#guard ((2 : Dyadic) ^ 2000).toFloat == Float.inf

#guard ((3 : Dyadic) >>> 1).toFloat32 == 1.5
#guard ((2 : Dyadic) ^ 24 + 1).toFloat32.toBits = (16777216.0 : Float32).toBits
#guard ((2 : Dyadic) ^ 24 + 3).toFloat32.toBits = (16777220.0 : Float32).toBits
#guard ((1 : Dyadic) >>> 149).toFloat32.toBits = 1
#guard ((1 : Dyadic) >>> 150).toFloat32.toBits = 0
#guard ((3 : Dyadic) >>> 150).toFloat32.toBits = 2
#guard ((2 : Dyadic) ^ 128 - 2 ^ 103).toFloat32 == Float32.inf
#guard ((2 : Dyadic) ^ 128 - 2 ^ 103 - 1).toFloat32.toBits = 0x7F7FFFFF

/-!
Comparison with the hardware: on finite floats `x` and `y`, the native `x + y` and `x * y` are
correctly rounded, so they are the roundings of the exact sum and product of the values. Zero
results are compared by value, since the sign of a zero sum or product is not that of the
rounding.
-/

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- `n` pseudo-random bit patterns, with exponent fields restricted by `mask` and `base`. -/
def randomBits (n : Nat) (mask base : UInt64) : List UInt64 := Id.run do
  let mut s : UInt64 := 12345
  let mut out := []
  for _ in [0:n] do
    s := lcg s
    out := ((s &&& mask) ||| base) :: out
  return out

def agree (r : Float) (d : Dyadic) : Bool :=
  if d = 0 then r.toDyadic? = some 0 else d.toFloat.toBits == r.toBits

def agree32 (r : Float32) (d : Dyadic) : Bool :=
  if d = 0 then r.toDyadic? = some 0 else d.toFloat32.toBits == r.toBits

def checkPairs (xs : List Float) : Bool :=
  (xs.zip xs.reverse).all fun (x, y) =>
    match x.toDyadic?, y.toDyadic? with
    | some a, some b => agree (x + y) (a + b) && agree (x * y) (a * b) &&
        agree (x - y) (a - b)
    | _, _ => true

def checkPairs32 (xs : List Float32) : Bool :=
  (xs.zip xs.reverse).all fun (x, y) =>
    match x.toDyadic?, y.toDyadic? with
    | some a, some b => agree32 (x + y) (a + b) && agree32 (x * y) (a * b) &&
        agree32 (x - y) (a - b)
    | _, _ => true

-- all exponents
#guard checkPairs ((randomBits 1000 0xFFFFFFFFFFFFFFFF 0).map Float.ofBits)
-- exponents near `1`, so that sums round
#guard checkPairs ((randomBits 1000 0x801FFFFFFFFFFFFF 0x3FE0000000000000).map Float.ofBits)
-- small exponents, so that products underflow to subnormals
#guard checkPairs ((randomBits 1000 0x801FFFFFFFFFFFFF 0x1FE0000000000000).map Float.ofBits)
-- large exponents, so that sums and products overflow
#guard checkPairs ((randomBits 1000 0x801FFFFFFFFFFFFF 0x7FC0000000000000).map Float.ofBits)

#guard checkPairs32 ((randomBits 1000 0xFFFFFFFF 0).map (Float32.ofBits ·.toUInt32))
#guard checkPairs32 ((randomBits 1000 0x80FFFFFF 0x3F000000).map (Float32.ofBits ·.toUInt32))
#guard checkPairs32 ((randomBits 1000 0x80FFFFFF 0x1F000000).map (Float32.ofBits ·.toUInt32))
#guard checkPairs32 ((randomBits 1000 0x80FFFFFF 0x7F000000).map (Float32.ofBits ·.toUInt32))

/-! Rounding the value of a finite float gives it back, except for `-0`. -/

#guard ((randomBits 1000 0xFFFFFFFFFFFFFFFF 0).map Float.ofBits).all fun x =>
  match x.toDyadic? with
  | some a => a.toFloat.toBits == x.toBits || a = 0
  | none => true

/-! The lemmas. -/

example (x : Dyadic) : x.toFloat.isFinite = true ↔ x.abs < 2 ^ 1024 - 2 ^ 970 :=
  Dyadic.isFinite_toFloat_iff x
example (x y : Dyadic) (h : x ≤ y) : x.toFloat ≤ y.toFloat := Dyadic.toFloat_le_toFloat h
example (x : Float) (a : Dyadic) (h : x.toDyadic? = some a) (h0 : a ≠ 0) : a.toFloat = x :=
  Dyadic.toFloat_of_toDyadic?_eq_some h h0
example (x r a : Dyadic) (y : Float) (hr : x.toFloat.toDyadic? = some r)
    (ha : y.toDyadic? = some a) : (x - r).abs ≤ (x - a).abs :=
  Dyadic.abs_sub_toFloat_le hr ha
example (x r a : Dyadic) (y : Float32) (hr : x.toFloat32.toDyadic? = some r)
    (ha : y.toDyadic? = some a) (heq : (x - r).abs = (x - a).abs) (hne : a ≠ r) :
    x.toFloat32.toBits.toNat % 2 = 0 :=
  Dyadic.toBits_toFloat32_mod_two hr ha heq hne

/-!
Tests for `Float.toDyadic?` and `Float32.toDyadic?`.
-/

/-! Values of particular floats. -/

#guard (0.0 : Float).toDyadic? = some 0
#guard (-0.0 : Float).toDyadic? = some 0
#guard (1.5 : Float).toDyadic? = some ((3 : Dyadic) >>> 1)
#guard (-0.75 : Float).toDyadic? = some (-((3 : Dyadic) >>> 2))
#guard (1e300 : Float).toDyadic?.isSome
#guard Float.inf.toDyadic? = none
#guard (-Float.inf).toDyadic? = none
#guard Float.nan.toDyadic? = none
-- the smallest subnormal, the largest subnormal, the smallest normal and the largest finite float
#guard (Float.ofBits 1).toDyadic? = some ((1 : Dyadic) >>> 1074)
#guard (Float.ofBits 0x000FFFFFFFFFFFFF).toDyadic? = some (((2 : Dyadic) ^ 52 - 1) >>> 1074)
#guard (Float.ofBits 0x0010000000000000).toDyadic? = some ((1 : Dyadic) >>> 1022)
#guard (Float.ofBits 0x7FEFFFFFFFFFFFFF).toDyadic? = some (((2 : Dyadic) ^ 53 - 1) <<< 971)

#guard (0.0 : Float32).toDyadic? = some 0
#guard (-0.0 : Float32).toDyadic? = some 0
#guard (1.5 : Float32).toDyadic? = some ((3 : Dyadic) >>> 1)
#guard Float32.inf.toDyadic? = none
#guard Float32.nan.toDyadic? = none
#guard (Float32.ofBits 1).toDyadic? = some ((1 : Dyadic) >>> 149)
#guard (Float32.ofBits 0x7F7FFFFF).toDyadic? = some (((2 : Dyadic) ^ 24 - 1) <<< 104)

/-! On finite floats, `<`, `≤` and `==` agree with the values. -/

def floatSamples : List Float :=
  [0.0, -0.0, 1.0, -1.0, 0.5, 1.5, 2.0, 3.0, 1e-300, -1e-300, 1e300, -1e300, 0.1, 0.2, 0.3,
    Float.ofBits 1, Float.ofBits 2, Float.ofBits 0x8000000000000001,
    Float.ofBits 0x000FFFFFFFFFFFFF,
    Float.ofBits 0x0010000000000000, Float.ofBits 0x7FEFFFFFFFFFFFFF,
    Float.ofBits 0xFFEFFFFFFFFFFFFF, Float.inf, -Float.inf, Float.nan]

def float32Samples : List Float32 :=
  [0.0, -0.0, 1.0, -1.0, 0.5, 1.5, 2.0, 3.0, 1e-30, -1e-30, 1e30, -1e30, 0.1, 0.2, 0.3,
    Float32.ofBits 1, Float32.ofBits 2, Float32.ofBits 0x80000001, Float32.ofBits 0x007FFFFF,
    Float32.ofBits 0x00800000, Float32.ofBits 0x7F7FFFFF, Float32.ofBits 0xFF7FFFFF,
    Float32.inf, -Float32.inf, Float32.nan]

#guard floatSamples.all fun x => floatSamples.all fun y =>
  match x.toDyadic?, y.toDyadic? with
  | some a, some b => decide (x < y) == decide (a < b) && decide (x ≤ y) == decide (a ≤ b) &&
      (x == y) == decide (a = b)
  | _, _ => x.isFinite == false || y.isFinite == false

#guard float32Samples.all fun x => float32Samples.all fun y =>
  match x.toDyadic?, y.toDyadic? with
  | some a, some b => decide (x < y) == decide (a < b) && decide (x ≤ y) == decide (a ≤ b) &&
      (x == y) == decide (a = b)
  | _, _ => x.isFinite == false || y.isFinite == false

#guard floatSamples.all fun x => (-x).toDyadic? = x.toDyadic?.map (- ·)
#guard float32Samples.all fun x => (-x).toDyadic? = x.toDyadic?.map (- ·)
#guard floatSamples.all fun x => x.toDyadic?.isSome == x.isFinite

/-! The lemmas. -/

example (x : Float) : x.toDyadic? = none ↔ x.isFinite = false := Float.toDyadic?_eq_none_iff
example (x : Float) : (-x).toDyadic? = x.toDyadic?.map (- ·) := Float.toDyadic?_neg x
example (x y : Float) (a b : Dyadic) (hx : x.toDyadic? = some a) (hy : y.toDyadic? = some b) :
    x < y ↔ a < b := Float.lt_iff_of_toDyadic?_eq_some hx hy
example (x y : Float32) (a b : Dyadic) (hx : x.toDyadic? = some a) (hy : y.toDyadic? = some b) :
    x ≤ y ↔ a ≤ b := Float32.le_iff_of_toDyadic?_eq_some hx hy

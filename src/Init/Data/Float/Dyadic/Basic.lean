/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Init.Data.Dyadic.Basic
import all Init.Data.Float.Dyadic.Unpacked
public import Init.Data.Float.Float
public import Init.Data.Float.Float32
import Init.Data.Dyadic.Lemmas
import Init.ByCases
import Init.Data.Int.Compare
import Init.Data.Int.OfNat
import Init.Data.Nat.Compare
import Init.Data.Nat.Mod
import Init.Data.Rat.Lemmas
import Init.Grind

/-!
# The value of a `Float` as a dyadic rational

`Float.toDyadic?` and `Float32.toDyadic?` give the value of a finite float as a `Dyadic`, and
`none` for an infinity or `NaN`. Both zeros have value `0`.

On finite floats, core's `<`, `≤` and `==` are the order and equality of these values, and
negation negates them.
-/

set_option linter.missingDocs true

@[expose] public section

open Float.Model


namespace Float

/--
The value of a finite `Float` as a dyadic rational number, or `none` if the float is an infinity
or `NaN`. Both `0` and `-0` have value `0`.
-/
def toDyadic? (x : Float) : Option Dyadic :=
  match x.toModel.unpack with
  | .finite s m e _ => some (.ofIntWithPrec (s.apply m) (-e))
  | .zero _ => some 0
  | _ => none

/-- The unpacked model of a float is valid. -/
private theorem isValid_toModel_unpack (x : Float) :
    UnpackedFloat.IsValid .binary64 x.toModel.unpack :=
  UnpackedFloat.unpack_isValid _ _

/-- A float has a value exactly when it is finite. -/
theorem toDyadic?_eq_none_iff {x : Float} : x.toDyadic? = none ↔ x.isFinite = false :=
  UnpackedFloat.toDyadic?_eq_none_iff

/-- A float has a value exactly when it is finite. -/
theorem isSome_toDyadic? {x : Float} : x.toDyadic?.isSome = x.isFinite := by
  cases h : x.toDyadic? <;> cases h' : x.isFinite <;> simp_all [toDyadic?_eq_none_iff] <;>
    simp_all [← toDyadic?_eq_none_iff]

/-- A float with a value is finite. -/
theorem isFinite_of_toDyadic?_eq_some {x : Float} {a : Dyadic} (h : x.toDyadic? = some a) :
    x.isFinite = true := by
  rw [← isSome_toDyadic?, h]; rfl

/-- Negation negates the value. -/
theorem toDyadic?_neg (x : Float) : (-x).toDyadic? = x.toDyadic?.map (- ·) := by
  change (UnpackedFloat.unpack .binary64
      (UnpackedFloat.pack .binary64 x.toModel.unpack.neg)).toDyadic? = _
  rw [UnpackedFloat.unpack_pack_of_isValid (UnpackedFloat.isValid_neg x.isValid_toModel_unpack),
    UnpackedFloat.toDyadic?_neg]
  rfl

/-- On finite floats, `<` is the order of the values. -/
theorem lt_iff_of_toDyadic?_eq_some {x y : Float} {a b : Dyadic} (hx : x.toDyadic? = some a)
    (hy : y.toDyadic? = some b) : x < y ↔ a < b := by
  have hx' := isFinite_of_toDyadic?_eq_some hx
  have hy' := isFinite_of_toDyadic?_eq_some hy
  change x.toModel.unpack.toDyadic? = some a at hx
  change y.toModel.unpack.toDyadic? = some b at hy
  rw [UnpackedFloat.toDyadic?_eq_some_intVal x.isValid_toModel_unpack hx', Option.some.injEq] at hx
  rw [UnpackedFloat.toDyadic?_eq_some_intVal y.isValid_toModel_unpack hy', Option.some.injEq] at hy
  subst hx hy
  rw [Dyadic.ofIntWithPrec_lt_ofIntWithPrec_iff,
    ← UnpackedFloat.lt_eq_true_iff x.isValid_toModel_unpack y.isValid_toModel_unpack hx' hy']
  change decide (x.toModel.unpack.lt y.toModel.unpack = true) = true ↔ _
  simp

/-- On finite floats, `≤` is the order of the values. -/
theorem le_iff_of_toDyadic?_eq_some {x y : Float} {a b : Dyadic} (hx : x.toDyadic? = some a)
    (hy : y.toDyadic? = some b) : x ≤ y ↔ a ≤ b := by
  have hx' := isFinite_of_toDyadic?_eq_some hx
  have hy' := isFinite_of_toDyadic?_eq_some hy
  change x.toModel.unpack.toDyadic? = some a at hx
  change y.toModel.unpack.toDyadic? = some b at hy
  rw [UnpackedFloat.toDyadic?_eq_some_intVal x.isValid_toModel_unpack hx', Option.some.injEq] at hx
  rw [UnpackedFloat.toDyadic?_eq_some_intVal y.isValid_toModel_unpack hy', Option.some.injEq] at hy
  subst hx hy
  rw [Dyadic.ofIntWithPrec_le_ofIntWithPrec_iff,
    ← UnpackedFloat.le_eq_true_iff x.isValid_toModel_unpack y.isValid_toModel_unpack hx' hy']
  change decide (x.toModel.unpack.le y.toModel.unpack = true) = true ↔ _
  simp

end Float

namespace Float

/-- On finite floats, `==` is equality of the values. In particular `0 == -0`. -/
theorem beq_iff_of_toDyadic?_eq_some {x y : Float} {a b : Dyadic} (hx : x.toDyadic? = some a)
    (hy : y.toDyadic? = some b) : (x == y) = true ↔ a = b := by
  have hx' := isFinite_of_toDyadic?_eq_some hx
  have hy' := isFinite_of_toDyadic?_eq_some hy
  change x.toModel.unpack.toDyadic? = some a at hx
  change y.toModel.unpack.toDyadic? = some b at hy
  rw [UnpackedFloat.toDyadic?_eq_some_intVal x.isValid_toModel_unpack hx', Option.some.injEq] at hx
  rw [UnpackedFloat.toDyadic?_eq_some_intVal y.isValid_toModel_unpack hy', Option.some.injEq] at hy
  subst hx hy
  rw [Dyadic.ofIntWithPrec_inj,
    ← UnpackedFloat.beq_eq_true_iff x.isValid_toModel_unpack y.isValid_toModel_unpack hx' hy']
  rfl

end Float


namespace Float32

/--
The value of a finite `Float32` as a dyadic rational number, or `none` if the float is an infinity
or `NaN`. Both `0` and `-0` have value `0`.
-/
def toDyadic? (x : Float32) : Option Dyadic :=
  match x.toModel.unpack with
  | .finite s m e _ => some (.ofIntWithPrec (s.apply m) (-e))
  | .zero _ => some 0
  | _ => none

/-- The unpacked model of a float is valid. -/
private theorem isValid_toModel_unpack (x : Float32) :
    UnpackedFloat.IsValid .binary32 x.toModel.unpack :=
  UnpackedFloat.unpack_isValid _ _

/-- A float has a value exactly when it is finite. -/
theorem toDyadic?_eq_none_iff {x : Float32} : x.toDyadic? = none ↔ x.isFinite = false :=
  UnpackedFloat.toDyadic?_eq_none_iff

/-- A float has a value exactly when it is finite. -/
theorem isSome_toDyadic? {x : Float32} : x.toDyadic?.isSome = x.isFinite := by
  cases h : x.toDyadic? <;> cases h' : x.isFinite <;> simp_all [toDyadic?_eq_none_iff] <;>
    simp_all [← toDyadic?_eq_none_iff]

/-- A float with a value is finite. -/
theorem isFinite_of_toDyadic?_eq_some {x : Float32} {a : Dyadic} (h : x.toDyadic? = some a) :
    x.isFinite = true := by
  rw [← isSome_toDyadic?, h]; rfl

/-- Negation negates the value. -/
theorem toDyadic?_neg (x : Float32) : (-x).toDyadic? = x.toDyadic?.map (- ·) := by
  change (UnpackedFloat.unpack .binary32
      (UnpackedFloat.pack .binary32 x.toModel.unpack.neg)).toDyadic? = _
  rw [UnpackedFloat.unpack_pack_of_isValid (UnpackedFloat.isValid_neg x.isValid_toModel_unpack),
    UnpackedFloat.toDyadic?_neg]
  rfl

/-- On finite floats, `<` is the order of the values. -/
theorem lt_iff_of_toDyadic?_eq_some {x y : Float32} {a b : Dyadic} (hx : x.toDyadic? = some a)
    (hy : y.toDyadic? = some b) : x < y ↔ a < b := by
  have hx' := isFinite_of_toDyadic?_eq_some hx
  have hy' := isFinite_of_toDyadic?_eq_some hy
  change x.toModel.unpack.toDyadic? = some a at hx
  change y.toModel.unpack.toDyadic? = some b at hy
  rw [UnpackedFloat.toDyadic?_eq_some_intVal x.isValid_toModel_unpack hx', Option.some.injEq] at hx
  rw [UnpackedFloat.toDyadic?_eq_some_intVal y.isValid_toModel_unpack hy', Option.some.injEq] at hy
  subst hx hy
  rw [Dyadic.ofIntWithPrec_lt_ofIntWithPrec_iff,
    ← UnpackedFloat.lt_eq_true_iff x.isValid_toModel_unpack y.isValid_toModel_unpack hx' hy']
  change decide (x.toModel.unpack.lt y.toModel.unpack = true) = true ↔ _
  simp

/-- On finite floats, `≤` is the order of the values. -/
theorem le_iff_of_toDyadic?_eq_some {x y : Float32} {a b : Dyadic} (hx : x.toDyadic? = some a)
    (hy : y.toDyadic? = some b) : x ≤ y ↔ a ≤ b := by
  have hx' := isFinite_of_toDyadic?_eq_some hx
  have hy' := isFinite_of_toDyadic?_eq_some hy
  change x.toModel.unpack.toDyadic? = some a at hx
  change y.toModel.unpack.toDyadic? = some b at hy
  rw [UnpackedFloat.toDyadic?_eq_some_intVal x.isValid_toModel_unpack hx', Option.some.injEq] at hx
  rw [UnpackedFloat.toDyadic?_eq_some_intVal y.isValid_toModel_unpack hy', Option.some.injEq] at hy
  subst hx hy
  rw [Dyadic.ofIntWithPrec_le_ofIntWithPrec_iff,
    ← UnpackedFloat.le_eq_true_iff x.isValid_toModel_unpack y.isValid_toModel_unpack hx' hy']
  change decide (x.toModel.unpack.le y.toModel.unpack = true) = true ↔ _
  simp

end Float32

namespace Float32

/-- On finite floats, `==` is equality of the values. In particular `0 == -0`. -/
theorem beq_iff_of_toDyadic?_eq_some {x y : Float32} {a b : Dyadic} (hx : x.toDyadic? = some a)
    (hy : y.toDyadic? = some b) : (x == y) = true ↔ a = b := by
  have hx' := isFinite_of_toDyadic?_eq_some hx
  have hy' := isFinite_of_toDyadic?_eq_some hy
  change x.toModel.unpack.toDyadic? = some a at hx
  change y.toModel.unpack.toDyadic? = some b at hy
  rw [UnpackedFloat.toDyadic?_eq_some_intVal x.isValid_toModel_unpack hx', Option.some.injEq] at hx
  rw [UnpackedFloat.toDyadic?_eq_some_intVal y.isValid_toModel_unpack hy', Option.some.injEq] at hy
  subst hx hy
  rw [Dyadic.ofIntWithPrec_inj,
    ← UnpackedFloat.beq_eq_true_iff x.isValid_toModel_unpack y.isValid_toModel_unpack hx' hy']
  rfl

end Float32

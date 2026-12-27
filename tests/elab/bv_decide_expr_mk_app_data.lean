import Std.Tactic.BVDecide

/-!
Prove that `lean_expr_mk_app_data_core` in `src/include/lean/lean.h`, which combines the depth, flags and
loose bound variable range in the upper 32 bits, computes the same value as a field-by-field
implementation. The hash function is uninterpreted.
-/

/-- `std::max` on unsigned values. -/
def umax (x y : BitVec w) : BitVec w := if x.ult y then y else x

/-- `std::min` on unsigned values. -/
def umin (x y : BitVec w) : BitVec w := if y.ult x then y else x

/-- `get_approx_depth`: `uint16_t` result of `(data >> 32) & 255`. -/
def getApproxDepth (data : BitVec 64) : BitVec 16 := ((data >>> 32) &&& 255).setWidth 16

/-- `get_bvar_range`: `uint32_t` result of `data >> 44`. -/
def getBVarRange (data : BitVec 64) : BitVec 32 := (data >>> 44).setWidth 32

/-- The field-by-field implementation. -/
def mkAppDataOld (mixHash : BitVec 32 → BitVec 32 → BitVec 32) (fData aData : BitVec 64) : BitVec 64 :=
  let depth : BitVec 16 := umax (getApproxDepth fData) (getApproxDepth aData) + 1
  let depth : BitVec 16 := if (255 : BitVec 16).ult depth then 255 else depth
  let range : BitVec 32 := umax (getBVarRange fData) (getBVarRange aData)
  let h : BitVec 32 := mixHash (fData.setWidth 32) (aData.setWidth 32)
  ((fData ||| aData) &&& ((15 : BitVec 64) <<< 40)) ||| h.setWidth 64 |||
    (depth.setWidth 64 <<< 32) ||| (range.setWidth 64 <<< 44)

/-- The implementation in `src/kernel/expr.cpp`. -/
def mkAppDataNew (mixHash : BitVec 32 → BitVec 32 → BitVec 32) (fData aData : BitVec 64) : BitVec 64 :=
  let f : BitVec 32 := (fData >>> 32).setWidth 32
  let a : BitVec 32 := (aData >>> 32).setWidth 32
  let depth : BitVec 32 := umin (umax (f &&& 255) (a &&& 255) + 1) 255
  let flags : BitVec 32 := (f ||| a) &&& 0xf00
  let range : BitVec 32 := umax f a &&& 0xfffff000
  let h : BitVec 32 := mixHash (fData.setWidth 32) (aData.setWidth 32)
  ((range ||| flags ||| depth).setWidth 64 <<< 32) ||| h.setWidth 64

theorem mkAppDataNew_eq_mkAppDataOld (mixHash : BitVec 32 → BitVec 32 → BitVec 32)
    (fData aData : BitVec 64) :
    mkAppDataNew mixHash fData aData = mkAppDataOld mixHash fData aData := by
  simp only [mkAppDataNew, mkAppDataOld, umax, umin, getApproxDepth, getBVarRange]
  bv_decide

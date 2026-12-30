module
import Lean.Expr

/-!
Compare the packed metadata of lambda and forall expressions with a field-by-field construction,
including depth saturation and the largest representable loose bound variable range.
-/

open Lean

def check (kindHash : UInt32) (t b : Expr.Data) : IO Unit := do
  let expected := Expr.mkData (mixHash32 (mixHash32 kindHash t.hash) b.hash)
    (max t.looseBVarRange.toNat (b.looseBVarRange.toNat - 1))
    (max t.approxDepth.toUInt32 b.approxDepth.toUInt32 + 1)
    (t.hasFVar || b.hasFVar) (t.hasExprMVar || b.hasExprMVar)
    (t.hasLevelMVar || b.hasLevelMVar) (t.hasLevelParam || b.hasLevelParam)
  unless Expr.mkBinderData kindHash t b == expected do
    throw <| IO.userError s!"mismatch: {repr t} {repr b}"

public def main : IO Unit := do
  let mut ds : Array Expr.Data := #[]
  for flags in [0:16] do
    for range in [0, 1, 2, 3, 1000, 1048574, 1048575] do
      for depth in [0, 1, 254, 255] do
        ds := ds.push <| Expr.mkData (hash (flags, range, depth)).toUInt32 range depth.toUInt32
          (flags.testBit 0) (flags.testBit 1) (flags.testBit 2) (flags.testBit 3)
  for t in ds do
    for b in ds do
      check 29 t b
      check 31 t b
  let x := mkBVar 0
  unless (mkLambda `x .default (mkConst `Nat) x).looseBVarRange == 0 do
    throw <| IO.userError "unexpected range"
  unless (mkForall `x .default x (mkBVar 1)).looseBVarRange == 1 do
    throw <| IO.userError "unexpected range"

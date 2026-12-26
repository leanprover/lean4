module
import Lean.Expr

/-!
Compare the packed application metadata with a field-by-field construction, including depth
saturation and the largest representable loose bound variable range.
-/

open Lean

def check (f a : Expr.Data) : IO Unit := do
  let expected := Expr.mkData (mixHash32 f.hash a.hash)
    (max f.looseBVarRange a.looseBVarRange).toNat
    ((max f.approxDepth a.approxDepth).toUInt32 + 1)
    (f.hasFVar || a.hasFVar) (f.hasExprMVar || a.hasExprMVar)
    (f.hasLevelMVar || a.hasLevelMVar) (f.hasLevelParam || a.hasLevelParam)
  unless Expr.mkAppData f a == expected do
    throw <| IO.userError "incorrect application metadata"

public def main : IO Unit := do
  let mut cases := #[]
  for range in [0, 1, 1048574, 1048575] do
    for depth in [0, 1, 253, 254, 255] do
      for flags in [0:16] do
        cases := cases.push (Expr.mkData (range + flags).toUInt32 range depth
          (flags.testBit 0) (flags.testBit 1) (flags.testBit 2) (flags.testBit 3))
  for f in cases do
    for a in cases do
      check f a

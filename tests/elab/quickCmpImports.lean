module
prelude
public import Lean.Data.Name

/-! Test that clients using only Lean.Data.Name can inline both name comparisons. -/

open Lean

@[inline] public def cmpNames (a b : Name) := a.quickCmp b
@[inline] public def ltNames (a b : Name) := a.quickLt b

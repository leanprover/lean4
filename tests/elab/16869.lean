import Lean
/-!
# Pretty printing should be more tolerant to bvars

This test used to cause PANICs due to Meta computations on expressions containing bvars.

https://github.com/leanprover/lean4/issues/16869
-/

open Lean

/-- info: @id #1 #0 0 -/
#guard_msgs in #eval show MetaM Unit from do
  logInfo m!"{mkApp3 (mkConst ``id [1]) (.bvar 1) (.bvar 0) (mkNatLit 0)}"

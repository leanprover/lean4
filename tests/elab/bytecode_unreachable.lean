import Lean

/-!
Checks that interpreted code that reaches `unreachable` throws an exception. The IR of a function with an
`init` or `implemented_by` attribute has such a body.
-/

open Lean IR

/-- info: unreachable code -/
#guard_msgs in
run_meta
  let x : Param := { x := ⟨1⟩, borrow := false, ty := .tobject }
  let f := mkDummyExternDecl `unreachableF #[x] .tobject
  let c := .fdecl `unreachableC #[] .tobject
    (.vdecl ⟨1⟩ .tobject (.fap `unreachableF #[.erased] .anonymous) (.ret (.var ⟨1⟩)))
    { maxVar := 1, maxJp := 0 }
  let env := declMapExt.addEntry (declMapExt.addEntry (← getEnv) f) c
  match unsafe env.evalConst Nat {} `unreachableC with
  | .ok n => logInfo m!"{n}"
  | .error e => logInfo m!"{e}"

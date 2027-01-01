import Verif.VerifiedLcnfImpure.Test.Precondition.ImpureTyped
import Verif.VerifiedLcnfImpure.Test.Precondition.CtorsCovered

/-!
Top-level entrypoint for checking `Sem.ToImpureOk` preconditions on the recorded `toImpure` output
of the real Lean compiler.

Usage: `lake env lean --run Verif/VerifiedLcnfImpure/Test/Precondition.lean [<dump.json>]`
-/

open Lean Compiler LCNF Ser

namespace VerifPrecondition

def liftDec (x : DecodeM α) : IO α :=
  match x with
  | .ok a => return a
  | .error e => throw <| IO.userError e

def run (path : String) : IO UInt32 := do
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let invocations ← liftDec <| getArr "invocations" (← liftDec <| field json "invocations")
  let r₁ ← ImpureTyped.check invocations
  let r₂ ← CtorsCovered.check invocations
  return if r₁ == 0 && r₂ == 0 then 0 else 1

end VerifPrecondition

def main (args : List String) : IO UInt32 :=
  Lean.Compiler.LCNF.Ser.withDump args VerifPrecondition.run

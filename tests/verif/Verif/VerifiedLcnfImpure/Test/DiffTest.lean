import Verif.VerifiedLcnfImpure.Test.DiffTest.Check

/-!
Top-level entrypoint for differential testing of the verified impure LCNF passes against the real
Lean compiler.

Usage: `lake env lean --run Verif/VerifiedLcnfImpure/Test/DiffTest.lean [<dump.json>]`
-/

def main (args : List String) : IO UInt32 :=
  Lean.Compiler.LCNF.Ser.withDump args VerifDiffCheck.run

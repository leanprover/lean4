module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Refinement
meta import all Lean.Kernel.VM.Refinement.StringEq
meta import all Lean.Kernel.VM.Spec

/-! Test string comparison, byte offsets and reconstruction from a UTF-8 byte array. -/

namespace Lean.Kernel.VM.Core.StringTests
open Lean Elab Command Meta

def rebuilt (s : String) := String.fromUTF8 s.toUTF8 s.isValidUTF8
def unequal (x y : String) := @BEq.beq String ⟨fun _ _ => false⟩ x y

run_cmd do
  let c : Refinement.Context := {env := (← getEnv).toKernelEnv}
  unless Refinement.StringCells.check c do throwError "expected byte comparison"
  let actual : Refinement.Context := {env := .custom (fun n => c.env.find? n) 0 0}
  unless Refinement.StringCells.check actual do throwError "expected uncached byte comparison"
  for dep in [``List.beq, .str ``List.beq "_f", ``List.brecOn, ``instDecidableEqUInt8] do
    let missing : Refinement.Context :=
      {env := .custom (fun n => if n == dep then none else c.env.find? n) 0 0}
    if Refinement.StringCells.check missing then throwError "compared bytes without {dep}"

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop,answer) in [
      (← `("" = ""), LBool.true),
      (← `("".toList.length = 0), .true),
      (← `("aα猫🐈".length = 4), .true),
      (← `("aα猫🐈".toList.length = 3), .false),
      (← `(("aα猫🐈".toList.map Char.toNat).getD 0 0 = 97), .true),
      (← `(("aα猫🐈".toList.map Char.toNat).getD 1 0 = 945), .true),
      (← `(("aα猫🐈".toList.map Char.toNat).getD 2 0 = 29483), .true),
      (← `(("aα猫🐈".toList.map Char.toNat).getD 3 0 = 128008), .true),
      (← `("a" = ""), .false),
      (← `("αβ" = "αβ"), .true),
      (← `("αβ" = "αγ"), .false),
      (← `(("αβ" == "αβ") = true), .true),
      (← `(unequal "x" "x" = true), .false),
      (← `(rebuilt "cat" = "cat"), .true),
      (← `(rebuilt "cat" = "dog"), .false),
      (← `(rebuilt "a" = "aa"), .false),
      (← `(rebuilt "aα" = "a"), .false),
      (← `(rebuilt "aα" = "aβ"), .false),
      (← `(rebuilt "aα" = "aα"), .true),
      (← `((rebuilt "αβ").toByteArray.size = 4), .true),
      (← `((rebuilt "αβ").utf8ByteSize = 4), .true),
      (← `("abc".utf8ByteSize = 3), .true),
      (← `("α".getUTF8Byte ⟨1⟩ (by decide) = 177), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let actual := evaluate env e
    unless actual == answer do logError m!"unexpected result {actual} for {e}, expected {answer}"

end Lean.Kernel.VM.Core.StringTests

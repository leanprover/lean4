module

meta import Lean
meta import all Lean.Kernel.VM.Core

/-! Check Fin constructor, projection, numeral and primitive operations. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `(((⟨1,by decide⟩ : Fin 3)).val = 1), LBool.true),
      (← `((7 : Fin 3).val = 1), .true),
      (← `((5 : Fin 4) = 1), .true),
      (← `((3 : Fin 4) = 1), .false),
      (← `((1 : Fin 4) < 3), .true),
      (← `((3 : Fin 4) ≤ 2), .false),
      (← `(Fin.add (3 : Fin 4) 2 = 1), .true),
      (← `(Fin.sub (0 : Fin 4) 1 = 3), .true),
      (← `(Fin.mul (3 : Fin 4) 2 = 2), .true),
      (← `(Fin.div (6 : Fin 7) 2 = 3), .true),
      (← `(Fin.div (6 : Fin 7) 0 = 0), .true),
      (← `(Fin.mod (6 : Fin 7) 4 = 2), .true),
      (← `(Fin.mod (6 : Fin 7) 0 = 6), .true),
      (← `(Fin.modn (6 : Fin 7) 5 = 1), .true),
      (← `((let i : Fin 5 := 7; Fin.add i i).val = 4), .true),
      (← `((Fin.ofNat 3 12).val = 0), .true),
      (← `(((0 : Fin 1).succ).val = 1), .true),
      (← `((Array.replicate 4 (3 : Fin 5))[2].val = 3), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    if p.val.decls.any (fun d => d.name == ``OfNat.ofNat || d.name == ``instOfNat) then
      throwError "compiled numeral wrappers for {e}"
    let actual := evaluate env e
    unless actual == expected do
      logError "unexpected result {actual} for {e}, expected {expected}"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for term in [
      (← `(Nat.beq (Fin.ofNat 3 19).val 1)),
      (← `(Nat.beq (Nat.mod 19 0) 19)),
      (← `(Nat.beq (Nat.mod 9223372036854775807 8) 7)),
      (← `(Nat.beq (Nat.mod 0 0) 0))] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 512 | throwError "could not compile {e}"
    unless evaluate env e == .true do throwError "wrong remainder in {e}"
    if r.val.decls.any (·.name == ``Nat.mod) then
      throwError "recomputed a constant remainder in {e}"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term,want) in [
      (← `(decide ((3 : Fin 5) = 3)), LBool.true),
      (← `(decide ((3 : Fin 5) = 4)), .false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 512 | throwError "could not compile {e}"
    unless evaluate env e == want do throwError "wrong comparison in {e}"
    unless r.val.main matches .call _ #[_,_] do throwError "built a decision record for {e}"

end Lean.Kernel.VM.Core

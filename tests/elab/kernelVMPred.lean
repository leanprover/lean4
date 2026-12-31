module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.List
meta import all Lean.Kernel.VM.Run

/-! Run predicate closures over empty, packed, linked and computed lists. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

run_cmd do
  let env := (← getEnv).toKernelEnv
  let checks : ListChecks env := {}
  unless (checks.any.get matches .isTrue _) && (checks.all.get matches .isTrue _) &&
      (checks.filter.get matches .isTrue _) && (checks.filterMap.get matches .isTrue _) do
    throwError "failed to derive list predicate equations"

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `(([] : List Nat).any (fun n => n == 4) = true), LBool.false),
      (← `(([] : List Bool).all (fun b => b) = true), .true),
      (← `([true, true, false].all (fun b => b) = false), .true),
      (← `([1, 2, 4].any (fun n => n == 2) = false), .false),
      (← `((List.range 512).all (fun n => !(n == 512)) = true), .true),
      (← `((let i := 3; [2,3,5].any (fun x => x == i)) = true), .true),
      (← `((let i := 3; [1,2].any (fun x => x < i) && [false,true].any id) = true), .true),
      (← `((List.replicate 8 false).any (fun b => b) = true), .false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    unless p.val.decls.any (fun d => d.name == ``List.any || d.name == ``List.all) do
      throwError "missing list traversal for {e}"
    let answer := evaluate env e
    unless answer == expected do
      logError "got {answer} for {e}, expected {expected}"

end Lean.Kernel.VM.Core

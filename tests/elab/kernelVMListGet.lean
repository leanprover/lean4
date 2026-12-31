module

meta import Lean
meta import all Lean.Kernel.VM.Spec
meta import all Lean.Kernel.VM.Refinement
meta import all Lean.Kernel.VM.Refinement.ListBang
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.ListGet
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Refinement.ArrayGet

/-! Require primitive list indexing for Fin, optional, and defaulted lookups. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

open Refinement in
run_cmd do
  let c : Refinement.Context := ⟨.kernel (← getEnv).toKernelEnv, 134217728, none⟩
  unless ArrayGet.listCheck c do throwError "expected indexed reads"
  for name in [``List.get, .str ``List.get "_f", ``List.brecOn, ``Fin.mk, ``Nat.rec] do
    let missing : Refinement.Context :=
      ⟨.custom (fun n => if n == name then none else c.env.find? n) 0 0, c.limit, none⟩
    if ArrayGet.listCheck missing then throwError "indexed without {name}"
  for mode in [ListIndex.Mode.total, .optional, .update] do
    unless ListIndex.check c mode do throwError "expected {mode.name}"
    for name in [mode.name, .str mode.name "_f", ``List.brecOn, ``Nat.rec] do
      let missing : Refinement.Context :=
        ⟨.custom (fun n => if n == name then none else c.env.find? n) 0 0, c.limit, none⟩
      if ListIndex.check missing mode then throwError "indexed without {name}"

abbrev custom : GetElem? (List Nat) Nat Nat (fun xs i => i < xs.length) where
  getElem xs i h := xs.get ⟨i,h⟩
  getElem? _ _ := some 42

def indexed (first : Option Nat) (more : List Nat) (i : Nat) : Option Nat :=
  if i = 0 then first else more[i-1]?

def pick (lhs rhs : List Nat) (i : Nat) : Option Nat :=
  if i = 0 then lhs[0]? else rhs[i-1]?

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for term in [← `(List.get?Internal ([] : List Nat) 0),
      ← `(([] : List Nat)[2]?), ← `((([],7) : List Nat × Nat).1[3]?)] do
    let x ← Term.elabTerm term none
    Term.synthesizeSyntheticMVarsNoPostponing
    let x ← instantiateMVars x
    let some out := lower {nums := numerals env, dec := decisions env} 256 [] x .empty
      | throwError "could not compile {x}"
    let .data (.record ``Option.none 0 .nil) := out.result
      | throwError "expected a known none for {x}"
  let e ← Term.elabTerm (← `(@GetElem?.getElem? _ _ _ _ custom [3,9] 1)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if (selectListGet (env := env) (fun _ _ _ => none) e).isSome then
    logError "treated a custom dictionary as a built-in lookup"
  for (prop,key,answer) in [
      (← `(List.getD [3,9] 1 4 = 9), ``List.getD, LBool.true),
      (← `(List.getD [3,9] 2 4 = 9), ``List.getD, .false),
      (← `(List.getD [] 0 42 = 42), ``List.getD, .true),
      (← `(List.getD [] 0 42#8 = 42#8), ``List.getD, .true),
      (← `((List.getD [some 4] 1 none).isSome = false), ``List.getD, .true),
      (← `(List.getD [5#8,6#8] 2 3#8 = 3#8), ``List.getD, .true),
      (← `(List.get [3,9] ⟨0, by decide⟩ = 3), ``List.get, .true),
      (← `((List.get?Internal [3,9] 2).isSome = false), ``List.get?Internal, .true),
      (← `(([] : List Nat)[5]?.isNone = true), ``List.get?Internal, .true),
      (← `((pick [] [] 3).isNone = true), ``List.get?Internal, .true),
      (← `((pick [3] [] 0).isNone = true), ``List.get?Internal, .false),
      (← `([3,9][1]?.isSome = true), ``List.get?Internal, .true),
      (← `(([3,9][1]?, [4,5][7]?, [2,3][0]!, [3,5][1]!) =
        (some 9, none, 2, 5)), ``List.get?Internal, .true),
      (← `((indexed none [] 1).isNone = true), ``List.get?Internal, .true),
      (← `((indexed none [2] 0).isSome = true), ``List.get?Internal, .false),
      (← `((indexed none [2] 1).getD 0 = 2), ``List.get?Internal, .true),
      (← `((indexed (some 6) [2] 0).getD 0 = 6), ``List.get?Internal, .true),
      (← `((indexed (some 6) [2] 2).isNone = true), ``List.get?Internal, .true),
      (← `((pick [] [2] 1).isNone = true), ``List.get?Internal, .false),
      (← `((List.get?Internal [3,9,7,5] 3) = some 5), ``List.get?Internal, .true),
      (← `(List.get!Internal [3,9,7,5] 3 = 5), ``List.get?Internal, .true),
      (← `(List.get!Internal [3,9,7,5] 4 = 0), ``List.get?Internal, .true),
      (← `(List.get!Internal [3,9] 1 = 9), ``List.get?Internal, .true),
      (← `([3,9][1]! = 9), ``List.get?Internal, .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let some p := compile env e 512 | logError m!"could not compile {e}"; continue
    let emitted := p.val.decls.any fun d => match d.op with
      | .prim _ n _ => n == key
      | _ => false
    unless emitted do logError m!"did not emit {key} for {e}"
    let actual := evaluate env e
    unless actual == answer do logError m!"unexpected result {actual} for {e}, expected {answer}"

end Lean.Kernel.VM.Core

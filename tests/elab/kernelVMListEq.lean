module

meta import Lean
meta import all Lean.Kernel.VM.Spec
meta import all Lean.Kernel.VM.Refinement
meta import all Lean.Kernel.VM.Refinement.ListRules
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Check list equality, prefix comparison and membership under the active equality dictionary. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

run_cmd do
  let c : Refinement.Context := ⟨.kernel (← getEnv).toKernelEnv, 134217728, none⟩
  for (name,allowSuffix) in [(``List.beq,false),(``List.isPrefixOf,true)] do
    unless Refinement.ListComparison.compareCheck allowSuffix c name do throwError "expected {name}"
    if Refinement.ListComparison.compareCheck (!allowSuffix) c name then throwError "ignored suffix behavior of {name}"
    for dep in [name, .str name "_f", ``List.brecOn, ``List.rec] do
      let missing : Refinement.Context :=
        ⟨.custom (fun n => if n == dep then none else c.env.find? n) 0 0, c.limit, none⟩
      if Refinement.ListComparison.compareCheck allowSuffix missing name then throwError "compared lists without {dep}"

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `(List.beq [1,2,3] [1,2,3] = true), LBool.true),
      (← `(List.isPrefixOf ([] : List Nat) [] = true), .true),
      (← `(List.isPrefixOf ([] : List Char) ['a'] = true), .true),
      (← `(List.isPrefixOf [true] [] = true), .false),
      (← `(List.isPrefixOf [1,2] [1,2,3] = true), .true),
      (← `(List.isPrefixOf [1,2] [1,3,2] = true), .false),
      (← `(List.isPrefixOf ['a','b'] ['a','b'] = true), .true),
      (← `(List.isPrefixOf [[1],[2,3]] [[1],[2,3],[4]] = true), .true),
      (← `(List.beq [1,2,3] [1,2] = true), .false),
      (← `(List.beq ([1,2] : List Nat) [1,2,3] = true), .false),
      (← `(List.beq (List.range 512) (List.range 512) = true), .true),
      (← `(let tail := [1,2]; List.elem 3 (3 :: tail) = true), .true),
      (← `(List.elem 'a' ([] : List Char) = false), .true),
      (← `(List.beq ['a'] [] = false), .true),
      (← `(List.elem [true] [[],[true]] = true), .true),
      (← `(List.elem (4 : UInt32) [5,4] = true), .true),
      (← `(List.elem 4 [1,2,3] = true), .false),
      (← `(List.elem 2 [1,2,3] = true), .true),
      (← `(List.elem ['a','b'] [['a','c'],['a','b']] = true), .true),
      (← `(4 ∉ [1,2,3]), .true),
      (← `(2 ∉ [1,2,3]), .false),
      (← `(['a'] ∈ [['a'],['b']]), .true),
      (← `(['m','a','i','n'] ∉ [['a','b'],['x','s']]), .true),
      (← `(List.elem true [false,true] = true), .true),
      (← `(List.elem [true, false] [[true,true], [true]] = false), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let answer := evaluate env e
    unless answer == expected do
      logError m!"got {answer} for {e}, expected {expected}"

  for prop in [← `(List.isPrefixOf (List.range 512) (List.range 513) = true),
               ← `(List.isPrefixOf (List.replicate 512 'a') (List.replicate 512 'a') = true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    unless evaluate (← getEnv).toKernelEnv e 250 == .true do
      logError m!"unexpected work for {e}"

  for prop in [← `((@List.isPrefixOf Nat ⟨fun _ _ => false⟩ [1] [1]) = true),
               ← `((@List.elem Nat ⟨fun _ _ => false⟩ 1 [1]) = true),
               ← `((@List.beq Nat ⟨fun _ _ => false⟩ [1] [1]) = true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    if evaluate (← getEnv).toKernelEnv e == .true then
      logError m!"ignored the equality dictionary for {e}"

end Lean.Kernel.VM.Core

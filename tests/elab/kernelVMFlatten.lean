module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run


/-! Test List.flatten and List.flatMap on nested list layouts and rows of varying length. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

structure Packet where
  code : Nat
  token : List (if True then Bool else Nat)

def expand (xs : List Packet) : List Nat :=
  xs.attach.flatMap fun ⟨x,_⟩ =>
    [x.code,x.code]

opaque hidden : Nat → List Nat

def sparse (xs : List Nat) := xs.attach.flatMap fun ⟨x,_⟩ => hidden x

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in [
      (← `((List.flatten ([] : List (List Nat))).length = 0), LBool.true),
      (← `(List.beq [[1],[],[2,3]].flatten [1,2,3] = true), .true),
      (← `((expand []).length = 0), .true),
      (← `((sparse []).length = 0), .true),
      (← `((sparse [7]).length = 0), .undef),
      (← `((expand [⟨2,[true]⟩]).length = 2), .true),
      (← `((expand [⟨2,[true]⟩,⟨2,[true]⟩]).getD 2 0 = 3), .false),
      (← `(List.beq [[1],[],[2,3]].flatten [1,3,2] = true), .false),
      (← `((List.flatMap (fun x : Nat => [x, x+x]) [1,2,3]).length = 6), .true),
      (← `(List.beq ([2,3,1].flatMap List.range) [0,1,0,1,2,0] = true), .true),
      (← `((List.flatMap List.range (List.range 64)).length = 2016), .true),
      (← `((List.flatMap (fun b => [b, !b]) [false,true]).length = 5), .false),
      (← `(List.elem 'a' [[],['b'],['a']].flatten = true), .true),
      (← `((List.flatten (List.replicate 5 (List.range 10))).length = 50), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let answer := evaluate env e
    unless answer == expected do
      logError m!"got {answer} for {e}, expected {expected}"

end Lean.Kernel.VM.Core

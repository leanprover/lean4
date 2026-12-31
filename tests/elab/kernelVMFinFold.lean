module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Check Fin folds, direction, empty ranges and captured parameters. -/

namespace Lean.Kernel.VM.Core
open Lean Meta Elab Command

def digits (n x : Nat) := Fin.foldl n (fun a i => 10 * a + i.val) x

def pairs {α : Type} (xs : List α) : List (List α) :=
  List.ofFn fun i : Fin (xs.length / 2) => (xs.drop (2 * i.val)).take 2

def byChunks (f : Nat → List Nat → Nat) (xs : List Nat) : Nat :=
  (pairs xs).foldl f 0

def count (n : Nat) (xs : List Nat) := n + xs.length

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in [
      (← `(Fin.foldl 0 (fun a i => a + i.val) 8 = 8), LBool.true),
      (← `(digits 4 2 = 20123), .true),
      (← `((pairs [1,2,3,4]).length = 2), .true),
      (← `(byChunks count (List.range 8) = 8), .true),
      (← `(byChunks (fun n xs => n + xs.length) (List.range 9) = 9), .false),
      (← `(byChunks count [1,2,3,4] = 4), .true),
      (← `(byChunks (fun n xs => n + xs.length) [1,2,3,4] = 4), .true),
      (← `((pairs (List.range 7)).length = 3), .true),
      (← `((pairs (List.range 7)).flatten.length = 7), .false),
      (← `((pairs (List.range 7)).flatten.getD 4 8 = 4), .true),
      (← `((pairs ((List.range 4).map (BitVec.ofNat 8))).length = 2), .true),
      (← `(digits 4 2 = 23210), .false),
      (← `(Fin.foldr 4 (fun i a => 10 * a + i.val) 2 = 23210), .true),
      (← `(Fin.foldr 0 (fun i a => a + i.val) 9 = 9), .true),
      (← `(Fin.foldl 512 (fun a i => a + i.val) 0 = 130816), .true),
      (← `(∀ k : Fin 8, Fin.foldl 8 (fun a i => a + i.val + k.val) 0 = 28 + 8*k.val), .true),
      (← `(Fin.foldl 8 (fun a i => a + BitVec.ofNat 8 i.val) 0#8 = 28#8), .true)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    let some p := compile env e 512 | logError m!"could not compile {e}"; continue
    unless p.val.decls.any (fun d => d.op matches .body (.fold ..)) do
      logError m!"missing fold instruction for {e}"
    unless evaluate env e == expected do logError m!"wrong result at {e}"
end Lean.Kernel.VM.Core

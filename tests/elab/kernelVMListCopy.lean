module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Check append and slicing on literal lists and packed ranges. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `((List.append [1,2] [3,4]).length = 4), LBool.true),
      (← `((([1,2] ++ [3,4]) : List Nat).foldl (fun x y => 10*x+y) 0 = 1234), .true),
      (← `((([none] ++ [some 7]) : List (Option Nat)).length = 2), .true),
      (← `((([some 7] ++ [none]) : List (Option Nat)).length = 3), .false),
      (← `((([some 7] ++ [none]).getD 1 (some 0)).getD 9 = 9), .true),
      (← `((([List.range 3] ++ [[7]]).length = 2)), .true),
      (← `(([List.range 3] ++ [[7]]).Nodup), .true),
      (← `(([List.range 3] ++ [[0,1,2]]).Nodup), .false),
      (← `((([1,2].map (fun n => some n)) ++ [none]).length = 4), .false),
      (← `(((List.range 512) ++ [512]).foldl Nat.add 0 = 131328), .true),
      (← `((([] : List Bool) ++ [true]).any (fun b => b) = false), .false),
      (← `(([1,2,3].take 2).foldl Nat.add 0 = 3), .true),
      (← `(((List.range 512).drop 510).foldl Nat.add 0 = 1021), .true),
      (← `(((List.range 512).take 999).length = 512), .true),
      (← `(((List.range 5).map fun x => (List.drop 1 [0,x+1]).getD 0 0).foldl Nat.add 0 = 15), .true),
      (← `(([true,false,true].drop 999).length = 0), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    unless p.val.decls.any (fun d => d.name == ``List.append || d.name == ``List.take || d.name == ``List.drop) do
      throwError "missing append or slice for {e}"
    let answer := evaluate env e
    unless answer == expected do
      logError "got {answer} for {e}, expected {expected}"

def flags := [false,true,true,false,true]

structure Table where
  rows : List Nat

def table : Table :=
  ⟨have a := [12,13,14,15,16,17,18,19,20,21,22,23,24]
   have b := 9 :: 10 :: 11 :: a
   have c := 6 :: 7 :: 8 :: b
   0 :: 1 :: 2 :: 3 :: 4 :: 5 :: c⟩

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `(((table.rows.drop 10).take 2).foldl Nat.add 0 = 21), LBool.true),
      (← `((table.rows.drop 9).getD 0 0 = 10), .false),
      (← `((table.rows.drop 6).length = 19), .true),
      (← `((table.rows.drop 12).foldl Nat.add 0 = 234), .true),
      (← `((table.rows.drop 3).getD 1 0 = 4), .true),
      (← `((flags.drop 2).getD 1 true = false), .true),
      (← `((List.drop 3 (have a := [4,5]; have b := 2; 0 :: 1 :: b :: a)).length = 2), .true),
      (← `((List.drop 3 [9,8,7,6,5]).length = 2), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    if p.val.decls.any (fun d => d.name == ``List.drop) then
      throwError "compiled an unused literal prefix in {e}"
    unless evaluate env e == expected do throwError "incorrect suffix for {e}"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let term ← `(Nat.beq (Nat.add table.rows.length (table.rows.drop 12).length) 38)
  let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
  let some r := compile env e 1024 | throwError "could not compile shared table"
  let lists := r.val.decls.filter fun d => d.name matches .num .anonymous _
  unless lists.size == 1 do throwError "compiled {lists.size} literals for the table and its suffix"
  unless (run r.val).answer == .true do throwError "incorrect shared table suffix"

def suffix : List Nat :=
  have rest := [(List.range 4).length, 5, 6]
  0 :: 1 :: 2 :: 3 :: rest

def nestedSuffix : List Nat :=
  have rest := [(List.range 7).length, 8]
  have middle := 4 :: 5 :: (List.range 6).length :: rest
  0 :: 1 :: 2 :: 3 :: middle

def usesTail : List Nat :=
  have rest := [10, 11, 12]
  0 :: rest.length :: 2 :: rest

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for t in [← `(Nat.beq (((suffix.drop 1).take 2).foldl Nat.add 0) 3),
            ← `(Nat.beq (((nestedSuffix.drop 2).take 4).foldl Nat.add 0) 14)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize t none)
    let some r := compile env e 1024 | throwError "could not compile bounded slice"
    if r.val.decls.any (fun d => d.name == ``List.range) then
      throwError "compiled an unused literal suffix"
    unless (run r.val).answer == .true do throwError "incorrect slice for {e}"
  for (prop, expected) in [
      (← `(((suffix.drop 1).take 2).foldl Nat.add 0 = 3), LBool.true),
      (← `(((suffix.drop 2).take 2).foldl Nat.add 0 = 6), .false),
      (← `(((suffix.drop 3).take 2).foldl Nat.add 0 = 7), .true),
      (← `(((suffix.drop 3).take 8).foldl Nat.add 0 = 18), .true),
      (← `(((suffix.drop 1).take 2).foldl Nat.add 0 + (suffix.drop 1).foldl Nat.add 0 = 24), .true),
      (← `(((suffix.drop 1).take 1).foldl Nat.add 0 + ((suffix.drop 1).take 4).foldl Nat.add 0 = 11), .true),
      (← `(((nestedSuffix.drop 2).take 0).length = 0), .true),
      (← `(((usesTail.drop 1).take 1).foldl Nat.add 0 = 3), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    unless evaluate env e == expected do throwError "incorrect slice for {e}"

end Lean.Kernel.VM.Core

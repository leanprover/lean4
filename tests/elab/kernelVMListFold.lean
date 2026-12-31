module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Compile sums and left folds on empty, literal, linked and computed lists. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

def applyStep (n : Nat) (f : Nat → Nat) := f n
opaque unknownList : List Nat
opaque unknownSeed : Nat

-- A list of functions uses the ordinary definition of foldl. Trying each
-- specialization must not recompile the accumulator at every nesting level.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let fn := mkForall .anonymous .default nat nat
  let succ := mkLambda .anonymous .default nat (mkApp (mkConst ``Nat.succ) (mkBVar 0))
  let fs := mkApp3 (mkConst ``List.cons [0]) fn succ (mkApp (mkConst ``List.nil [0]) fn)
  let one := mkRawNatLit 1
  let nil := mkApp (mkConst ``List.nil [0]) nat
  for (elem, step, xs, seed, expected) in [
      (fn, ``applyStep, fs, one, LBool.true),
      (nat, ``Nat.add, mkConst ``unknownList, one, .undef),
      (nat, ``Nat.add, nil, mkConst ``unknownSeed, .undef)] do
    let fold x := mkApp5 (mkConst ``List.foldl [0,0]) nat elem (mkConst step) x xs
    let e := mkApp2 (mkConst ``Nat.beq) (Nat.iterate fold 8 seed) (mkRawNatLit 9)
    let start ← IO.getNumHeartbeats
    let result := compile env e 1024
    let work := (← IO.getNumHeartbeats) - start
    if work > 30000 then throwError "recompiled nested folds ({work} heartbeats)"
    let actual := match result with
      | some p => (Lean.Kernel.VM.run p.val 2000).answer
      | none => .undef
    unless actual == expected do throwError "wrong fold result for {e}"

-- The seed contains only none. The callback changes the constructor, so
-- the compiler can reject the loop layout after compiling the callback.
def changeTag (x : Nat) :=
  ((List.foldl (fun (_ : List (Option Nat)) (_ : Nat) => [some x]) [none] [1]).headD none).getD 0

def blocked (x : Nat) :=
  List.foldl (fun (_ _ : Nat) => x + List.foldl Nat.add 0 unknownList) 0 [1]

run_cmd do
  let env := (← getEnv).toKernelEnv
  let one := mkRawNatLit 1
  for (name, expected) in [(``changeTag, LBool.true), (``blocked, .undef)] do
    let some (.defnInfo d) := env.find? name | throwError "missing {name}"
    let body := d.value.bindingBody!
    let expr := Nat.iterate (fun x => body.instantiate1 x) 8 one
    let e := mkApp2 (mkConst ``Nat.beq) expr one
    let start ← IO.getNumHeartbeats
    let some p := compile env e 1024 | throwError "failed to compile {name}"
    let work := (← IO.getNumHeartbeats) - start
    if work > 80000 then throwError "retried nested callbacks in {name} ({work} heartbeats)"
    unless (Lean.Kernel.VM.run p.val 2500).answer == expected do throwError "wrong result for {name}"

run_cmd liftTermElabM do
  for (prop, expected, expectFold) in [
      (← `(([] : List Nat).foldl Nat.add 7 = 7), LBool.true, false),
      (← `([2, 3, 5].foldl Nat.mul 2 = 60), .true, true),
      (← `([2, 3, 5].foldl Nat.sub 14 = 4), .true, true),
      (← `([2, 3, 5].foldl Nat.gcd 7 = 2), .false, true),
      (← `([1, 2, 3].foldl (· + ·) 2 = 8), .true, true),
      (← `((List.replicate 8 3).foldl Nat.add 0 = 24), .true, true),
      (← `((let i := 7; (List.replicate 3 i).foldl (· + ·) i) = 2), .false, true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    let used := p.val.decls.any fun d => d.name == ``List.foldl
    unless used == expectFold do
      throwError "unexpected list fold selection for {e}"
    let answer := evaluate env e
    unless answer == expected do
      logError "got {answer} for {e}, expected {expected}"

abbrev oddAdd : Add Nat := ⟨fun x y => 1 + x + y⟩

run_cmd liftTermElabM do
  for (prop, expected, standard) in [
      (← `(([] : List Nat).sum = 0), LBool.true, true),
      (← `([2, 5, 6].sum = 14), .false, true),
      (← `(((List.replicate 4 2).map Nat.succ).sum = 12), .true, false),
      (← `(@List.sum Nat oddAdd (inferInstance : Zero Nat) [1,2,3] = 9), .true, false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    let used := p.val.decls.any fun d => d.name == ``List.sum && d.op matches .prim ..
    unless used == standard do logError m!"incorrect specialization of {e}"
    unless evaluate env e == expected do logError m!"incorrect sum for {e}"

def replicatedSum (n x : Nat) :=
  ((List.replicate n x).map (fun i => 2 * i + 1)).sum

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `(replicatedSum 4 3 = 28), LBool.true),
      (← `(replicatedSum 0 3 = 0), .true),
      (← `(replicatedSum 3 2 = 9), .false),
      (← `((List.replicate 12 3).sum = 36), .true),
      (← `((((List.replicate 3 2).map Nat.succ).map (fun i => i*2)).sum = 18), .true),
      (← `(((List.replicate 4 true).map (fun b => if b then 7 else 5)).sum = 28), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    unless (p.val.decls.any (·.name == ``Nat.mul)) &&
        !(p.val.decls.any (·.name == ``List.replicate)) do
      throwError "materialized a repeated list for {e}"
    unless evaluate env e == expected && Kernel.VM.Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "incorrect repeated sum for {e}"

def expensive : Nat → Nat
  | 0 => 0
  | n+1 => expensive n + 1

def sumMap (n : Nat) :=
  ((List.replicate n ()).map (fun _ => expensive 10000)).sum

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, fuel) in [(← `(sumMap 0 = 0), 200), (← `(sumMap 1 = 10000), defaultFuel)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let actual := evaluate env e fuel
    unless actual == .true do
      logError m!"unexpected result {actual} for {e} with {fuel} fuel"

end Lean.Kernel.VM.Core

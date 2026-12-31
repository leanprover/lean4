module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Run map closures over empty, packed, linked and computed lists. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

inductive Tag where
  | index (i : Fin 4)
  | other

inductive Nest where
  | tree (children : List Nest)

structure Row where
  value : Nat
  children : Nest

opaque inspectRow : Row → Nat

def distinctKeys (keys : List Nat) := decide keys.Nodup

def distinctEmpty : Bool :=
  distinctKeys (([] : List Nat).map Nat.succ ++ ([].append []) ++ [])

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in [
      (← `(distinctEmpty = true), LBool.true),
      (← `(distinctKeys [7, 9] = true), .true),
      (← `(distinctKeys ([] ++ [7, 9]) = true), .true),
      (← `(distinctKeys ([].append [7, 9, 7]) = true), .false),
      (← `(distinctKeys [7, 9, 7] = true), .false)] do
    let x ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars x))
    let some p := compile env e 4096 | throwError "failed to compile {e}"
    unless evaluate env e == expected && Kernel.VM.Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "wrong result for {e}"
    if e.find? (·.isConstOf ``distinctEmpty) |>.isSome then
      if p.val.decls.any (·.name == ``List.nodupDecidable) then
        throwError "compiled an open-list callback over a known empty input"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for prop in [
      (← `((([] : List Nat).map Nat.succ).length = 0)),
      (← `((([] : List Row).map (fun r => r.value)).length = 0)),
      (← `((([] : List Row).map inspectRow).length = 0)),
      (← `(((([] : List Nat).map Nat.succ).map (fun n => decide (n < 5))).length = 0))] do
    let x ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars x))
    let some p := compile env e 4096 | throwError "failed to compile {e}"
    unless evaluate env e == .true && Kernel.VM.Spec.evalBool (.kernel env) e 30000 == .true do
      throwError "wrong result for {e}"
    if p.val.decls.any (·.name == ``List.map) then
      throwError "unnecessary map loop for {e}"

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `((([⟨3,.tree []⟩] : List Row).map (fun r => r.value)).head? = some 3), LBool.true),
      (← `(((List.finRange 4).map Tag.index).length = 4), .true),
      (← `((([1,4,9].map some).getD 2 (some 0)).getD 0 = 9), .true),
      (← `((([1,4,9].map some).getD 0 (some 0)).getD 0 = 9), .false),
      (← `((([5,12] : List UInt8).map UInt8.toBitVec).getD 1 0#8 = 12#8), .true),
      (← `((([5,12] : List UInt16).map UInt16.toBitVec).getD 0 0#16 = 5#16), .true),
      (← `((([8,12] : List UInt32).map UInt32.toNat).getD 1 0 = 12), .true),
      (← `((([2,10] : List UInt64).map UInt64.toFin).length = 1), .false),
      (← `((([5,12] : List Int8).map Int8.toUInt8).getD 0 0 = 5), .true),
      (← `(([3#8,13#8].map UInt8.ofBitVec).getD 1 0 = 13), .true),
      (← `(([2#8,5#8].map BitVec.toNat).getD 1 0 = 5), .true),
      (← `((([3,5] : List (Fin 10)).map Fin.val).getD 0 0 = 3), .true),
      (← `(([1,2,3].map (· * 2)).foldl Nat.add 0 = 12), .true),
      (← `(([1,2,3].map (· + 1)).foldl (fun x y => 10*x + y) 0 = 234), .true),
      (← `(([1,2,3].map (· == 2)).any (fun b => b) = true), .true),
      (← `(((List.range 512).map Nat.succ).foldl Nat.add 0 = 131328), .true),
      (← `(([true,false,true].map (fun b => if b then 2 else 1)).foldl Nat.add 0 = 5), .true),
      (← `((let i := 3; ([2,3,5].map (fun x => i * x)).foldl Nat.add 0) = 29), .false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    unless p.val.decls.any (fun d => d.name == ``List.map) do
      throwError "missing list traversal for {e}"
    let answer := evaluate env e
    unless answer == expected do
      logError "got {answer} for {e}, expected {expected}"

def shiftValues {α : Type} (xs : List (α × Nat)) (k : Nat) :=
  xs.map fun (a,n) => (a,n+k)

def scaleCounts (k : Nat) (xs : List (Bool × Nat)) :=
  xs.map fun (a,n) => (a,n*k)

def leCounts (xs : List (Bool × Nat)) (k : Nat) :=
  xs.map fun (a,n) => (a,Nat.ble n k)

def decCounts (xs : List (Bool × Nat)) (k : Nat) :=
  xs.map fun (a,n) => (a,n-k)

def rekey (xs : List (Bool × Nat)) (k : Nat) :=
  xs.map fun (a,n) => (!a,n+k)

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected, fused) in [
      (← `(shiftValues [(true,4),(false,0)] 3 = [(true,7),(false,3)]), LBool.true, true),
      (← `((shiftValues [(4,9)] 5).getD 0 (0,0) = (4,13)), .false, true),
      (← `(scaleCounts 7 [(false,0),(true,6)] = [(false,0),(true,42)]), .true, true),
      (← `(leCounts [(true,4),(false,9)] 5 = [(true,true),(false,false)]), .true, true),
      (← `(decCounts [(true,4),(false,1)] 3 = [(true,1),(false,0)]), .true, true),
      (← `(rekey [(true,4)] 3 = [(false,7)]), .true, false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let some r := compile env e 4096 | throwError "could not compile {e}"
    unless evaluate env e == expected && Kernel.VM.Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "wrong result for {e}"
    let emitted := r.val.decls.any fun d => d.name == ``List.map && d.arity == 2
    unless emitted == fused do throwError "unexpected pair traversal for {e}"

end Lean.Kernel.VM.Core

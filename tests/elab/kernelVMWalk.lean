module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run
meta import all Lean.Kernel.VM.Core.Key
meta import all Lean.Kernel.VM.Core.Emit

/-! Compile left folds with general closures and traversals capturing a natural number. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

def prepend (acc x : List Nat) := x ++ acc

def rearrange (xs : List Nat) := List.foldl prepend [] (xs.map (fun x => [x].map Nat.succ))

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `([2, 3, 5].foldl (fun x y => x * 2 + y) 0 = 19), LBool.true),
      (← `(([1,2,3].foldl (fun (acc : Option Nat) n => if n == 2 then some n else acc) none).getD 9 = 2), .true),
      (← `(([1,4,3].foldl (fun (acc : Option Nat) n => if n == 2 then some n else acc) none).getD 9 = 2), .false),
      (← `(([1,4].foldl (fun (_ : Option Nat) n => some n) none).getD 0 = 4), .true),
      (← `((rearrange (List.range 8)).length = 8), .true),
      (← `((rearrange (List.range 8)).getD 0 0 = 0), .false),
      (← `([true, false, true].foldl (fun (n : Nat) b => if b then n + 1 else n) 0 = 2), .true),
      (← `([1, 2, 4].foldl (fun (n : Int) (x : Nat) => n - x) 0 = -7), .true),
      (← `((let i := 3; [2,3,5].foldl (fun acc x => x * i + acc) 0) = 29), .false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    unless p.val.decls.any (fun d => d.name == ``List.foldl) do
      throwError "missing list fold for {e}"
    let answer := evaluate env e
    unless answer == expected do
      logError "got {answer} for {e}, expected {expected}"

opaque dormantFold : Nat → Nat → Nat

run_cmd liftTermElabM do
  for prop in [
      ← `(([] : List Nat).foldl dormantFold 42 = 42),
      ← `((let xs : List Nat := []; xs.foldr dormantFold 9) = 9)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    if p.val.decls.any (fun d => d.name == ``List.foldl || d.name == ``List.foldr) then
      throwError "compiled an unreachable traversal for {e}"
    unless evaluate env e == .true do throwError "wrong initial value for {e}"

def below (xs : List Nat) (k : Nat) : Bool := xs.any fun x => x < k
def keep (xs : List Nat) (k : Nat) := xs.filter fun x => k ≤ x
def add (xs : List Nat) (k : Nat) := xs.map fun x => 2 * x + k
def skip (xs : List Nat) (k : Nat) := xs.filterMap fun x => if x < k then none else some (x-k)
def shifted (xs : List Nat) (k : Nat) (_extra : Nat) :=
  xs.filterMap fun x => if k = x then some (x + k) else none

run_cmd liftTermElabM do
  for (prop, expected, op) in [
      (← `(below [5,8,2] 3 = true), LBool.true, ``List.any),
      (← `(below (List.range 42) 0 = true), .false, ``List.any),
      (← `((keep (List.range 11) 5).length = 6), .true, ``List.filter),
      (← `((add [1,2,3] 5).getD 2 0 = 11), .true, ``List.map),
      (← `((skip [1,2,3,4] 3).getD 0 42 = 3), .false, ``List.filterMap),
      (← `((shifted [1,2,3] 2 8).getD 0 0 = 4), .true, ``List.filterMap)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    unless p.val.decls.any (fun d => d.name == op && d.op matches .prim (.binary _) ..) do
      logError m!"did not specialize traversal in {e}"
    unless evaluate env e == expected do
      logError m!"incorrect traversal in {e}"

def interval (xs : List Nat) (k n : Nat) := xs.any fun x => x + k < n

run_cmd liftTermElabM do
  let expr ← Term.elabTermEnsuringType (← `(interval [3,5,7] 2 4 = true)) (mkSort .zero)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
  let env := (← getEnv).toKernelEnv
  let some p := compile env e 512 | throwError "could not compile {e}"
  if p.val.decls.any (fun d => d.name == ``List.any && d.op matches .prim (.binary _) ..) then
    logError "two distinct captures were treated as a single capture"
  unless evaluate env e == .false do
    logError "incorrect result with two captures"

def inspectRows (rows : List (List Nat)) (n : Nat) : Nat :=
  if rows.any (fun xs => !xs.isEmpty) then 0 else n

def scanRows (rows : List (List Nat)) : Nat :=
  inspectRows rows 3 + inspectRows rows 4 + inspectRows rows 5

def checkRows (rows : List (List Nat)) (n : Nat) : Nat :=
  if rows.all (fun xs => xs.isEmpty) then n else 0

def sumRows (rows : List (List Nat)) : Nat :=
  checkRows rows 1 + checkRows rows 2 + checkRows rows 3

def containsLength (rows : List (List Nat)) (n : Nat) : Bool :=
  rows.any fun xs => xs.length == n

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop,expected) in [
      (← `(scanRows [[], [], [], [], [], []] = 12), LBool.true),
      (← `(scanRows [[], [3], []] = 12), .false),
      (← `(sumRows [[], [], [], [], [], []] = 6), .true),
      (← `(sumRows [[], [1], []] = 6), .false),
      (← `((containsLength [[], [1]] 1 && containsLength [[], [1]] 2) = true), .false),
      (← `((containsLength [[], [1]] 2 || containsLength [[], [1]] 1) = true), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let some p := compile env e 1024 | throwError "could not compile {e}"
    let r := run p.val defaultFuel true
    unless r.answer == expected do throwError "wrong predicate result for {e}"
    let mut scans := 0
    for d in p.val.decls, n in r.calls do
      if d.name == ``List.any || d.name == ``List.all then scans := scans + n
    if scans > 9 then throwError "repeated a closed scan, {scans} predicate loop calls"

inductive Location where
  | reg (n : Nat)
  | saved

def locIndex : Location → Nat
  | .reg n => n+1
  | .saved => 0

instance locEq : DecidableEq Location := fun a b =>
  if h : locIndex a = locIndex b then
    .isTrue (by cases a <;> cases b <;> simp [locIndex] at h ⊢ <;> omega)
  else
    .isFalse (fun eq => h (congrArg locIndex eq))

def removeLoc (xs : List (Location × Nat)) (k : Location) :=
  xs.filter fun x => decide (x.1 ≠ k)

def eraseKey (xs : List (Nat × Bool)) (k : Nat) :=
  xs.filter fun x => decide (x.1 ≠ k)

def keepKey (xs : List (Nat × Bool)) (k : Nat) :=
  xs.filter fun x => decide (x.1 = k)

def otherKey (xs : List (Nat × Bool)) (k : Nat) :=
  xs.filter fun x => decide (x.1 + 1 ≠ k)

run_cmd liftTermElabM do
  for (prop, expected, direct) in #[
      (← `((eraseKey [(3,true),(0,false),(3,false)] 3).length = 1), LBool.true, true),
      (← `((eraseKey [(3,true),(0,false)] 4).length = 1), .false, true),
      (← `((keepKey [(3,true),(0,false),(3,false)] 3).length = 2), .true, true),
      (← `((removeLoc [(.reg 2,1),(.saved,4),(.reg 2,5)] (.reg 2)).length = 1), .true, true),
      (← `((removeLoc [(.reg 0,1),(.saved,4)] .saved).length = 2), .false, true),
      (← `((otherKey [(3,true),(0,false)] 3).length = 1), .false, false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    unless evaluate env e == expected && Kernel.VM.Spec.evalBool (.kernel env) e 100000 == expected do
      throwError "wrong filter result for {e}"
    let found := p.val.decls.any (fun d => d.name == ``List.filter && d.op matches .prim (.binary _) ..)
    unless found == direct do logError m!"incorrect filter selection for {e}"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let mut session := Session.empty env
  for (prop, expected) in [
      (← `((removeLoc [(.reg 1,4),(.saved,5)] .saved).length = 1), LBool.true),
      (← `((removeLoc [(.reg 3,1),(.reg 2,5)] (.reg 1)).length = 1), .false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let (answer, next) := session.eval e
    unless answer == expected do throwError "incorrect answer for {e}"
    let some (_, key) := next.state.val.bodies.keys.toList.find? (fun (_, v) => v.name == ``locIndex)
      | throwError "missing compiled key"
    let keyHash := mixHash (``locIndex).hash key.ty.layoutHash
    unless (next.state.val.bodies.keys[keyHash]?).isSome do
      throwError "compiled key missing at (name, layoutHash) slot"
    let entries := next.state.val.bodies.keys
    let lookup := fun xs => Key.cached (env := env) xs {} key.ty (some ``locIndex)
    let some (_, hit) := lookup entries | throwError "could not reuse compiled key"
    unless hit.keys.isEmpty do throwError "recompiled an existing key"
    for other in [{key with name := ``Nat.succ}, {key with ty := .nat}] do
      let some (_, miss) := lookup (entries.insert keyHash other)
        | throwError "could not derive key after a hash collision"
      if miss.keys.isEmpty then throwError "reused a different key or layout"
    session := next

end Lean.Kernel.VM.Core

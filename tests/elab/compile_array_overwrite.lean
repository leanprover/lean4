module
meta import Lean.Compiler.LCNF.EmitUtil

/-! Check that an array loop can omit a temporary scalar write only when it is unobservable. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public def firsts (xs : Array (Nat × Nat)) := xs.map Prod.fst

public def twice (xs : Array Nat) (i v : Nat) (h : i < xs.size) :=
  let ys := xs.set i 0
  ys.set i v (by simpa [ys])

public def distinct (xs : Array Nat) (i j v : Nat) (h : i < xs.size) (k : j < xs.size) :=
  let ys := xs.set i 0
  ys.set j v (by simpa [ys])

public def shared (xs : Array Nat) (i v : Nat) (h : i < xs.size) :=
  let ys := xs.set i 0
  (ys, ys.set i v (by simpa [ys]))

public def owned (xs : Array Nat) (i u v : Nat) (h : i < xs.size) :=
  let ys := xs.set i u
  ys.set i v (by simpa [ys])

@[noinline] public def bump (n : Nat) := n + 1

public def bumpAll (xs : Array Nat) := xs.map bump

public def modifyRow (xs : Array (Array Nat)) (i v : Nat) :=
  xs.modify i fun row => row.push v

public def updateChoice (xs : Array (Option Nat)) (i : Nat) :=
  xs.modify i fun
    | none => some 0
    | some n => some (bump n)

@[noinline] public def retain (xs : @& Array Nat) := (xs, xs.size)

public def escaping (xs : Array Nat) (i v : Nat) (h : i < xs.size) :=
  let ys := xs.set i 0
  let r := retain ys
  (r, ys.set i v (by simpa [ys]))

@[noinline] public def useUnit (u : Unit) : Nat := if u == () then 1 else 2
public def popAndPush (xs : Array (Array Nat)) (n : Nat) : Array (Array Nat) × Unit :=
  let v := useUnit ()
  (xs.modify n (fun row => row.push v), ())

@[noinline] public def stepArray (xs : Array Nat) : Option (Array Nat) :=
  if xs.isEmpty then none else some (xs.push 9)

public def tryRows (xs : Array (Array Nat)) :=
  xs.mapFinIdxM fun i a _ => if i == 0 then some a else stepArray a

@[noinline] public def checkValue (v : Nat) : Except Nat Nat :=
  if v == 0 then .error v else .ok (v + 1)

public def tryValues (xs : Array Nat) :=
  xs.mapFinIdxM fun i a _ => if i == 0 then pure a else checkValue a

public def refill (xs : Array Nat) (i v : Nat) (h : i < xs.size) :=
  let ys := xs.set i 0
  match checkValue v with
  | .error _ => ys
  | .ok w => ys.set i w (by simpa [ys])

@[noinline] public def retainArray (xs : @& Array Nat) : Except Nat (Array Nat) :=
  if xs.isEmpty then .error 0 else .ok xs

public def checkedEscape (xs : Array Nat) (i v : Nat) (h : i < xs.size) : Except Nat (Array Nat × Array Nat) := do
  let ys := xs.set i 0
  let r ← retainArray ys
  return (r, ys.set i v (by simpa [ys]))

private meta def countWrites (name : Name) (checked : Bool) : CoreM Nat := do
  let (decls, _) ← collectUsedDecls #[name]
  let count : StateM Nat Unit := do
    for d in decls do
      d.value.forCodeM fun k => k.forM fun code => do
        let .let decl _ := code | return
        let .fap fn .. := decl.value | return
        let isWrite := if checked then
            fn == ``Array.set || fn == ``Array.uset || fn == ``Array.setNoDec || fn == ``Array.usetNoDec
          else fn == ``Array.setExclusiveNoDec || fn == ``Array.usetExclusiveNoDec
        if isWrite then
          modify (· + 1)
  return (count.run 0).2

run_meta do
  for (name, checked, exclusive) in [(``firsts, 1, 0), (``twice, 1, 0), (``distinct, 2, 0),
      (``shared, 2, 0), (``owned, 2, 0), (``bumpAll, 1, 1), (``modifyRow, 1, 1),
      (``updateChoice, 1, 2), (``escaping, 2, 0), (``tryRows, 1, 1), (``popAndPush, 1, 1),
      (``tryValues, 1, 1), (``refill, 1, 1), (``checkedEscape, 2, 0)] do
    let c ← countWrites name true
    let e ← countWrites name false
    unless (c, e) == (checked, exclusive) do
      logError m!"{name} has {c} checked and {e} exclusive writes, expected {checked} and {exclusive}"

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
      (``updateChoice, 1, 2), (``escaping, 2, 0)] do
    let c ← countWrites name true
    let e ← countWrites name false
    unless (c, e) == (checked, exclusive) do
      logError m!"{name} has {c} checked and {e} exclusive writes, expected {checked} and {exclusive}"

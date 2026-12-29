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

private meta def countWrites (name : Name) : CoreM Nat := do
  let (decls, _) ← collectUsedDecls #[name]
  let count : StateM Nat Unit := do
    for d in decls do
      d.value.forCodeM fun k => k.forM fun code => do
        let .let decl _ := code | return
        let .fap fn .. := decl.value | return
        if fn == ``Array.set || fn == ``Array.uset then
          modify (· + 1)
  return (count.run 0).2

run_meta do
  for (name, expected) in [(``firsts, 1), (``twice, 1), (``distinct, 2), (``shared, 2), (``owned, 2)] do
    let n ← countWrites name
    unless n == expected do
      logError m!"{name} contains {n} checked writes, expected {expected}"

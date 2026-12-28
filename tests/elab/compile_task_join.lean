module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil
public import Init

/-! Fold completed tasks at jumps that immediately get their result. -/

open Lean Compiler LCNF

set_option compiler.postponeCompile false

public def readTask (b : Bool) (t : Task (Array Nat)) (x : Nat) : Nat :=
  let a := if b then Task.pure #[x, x + 2] else t
  let xs := a.get
  xs.size + xs[0]! + xs[1]!

public def readOpt (x : Option Nat) (t : Task (Option Nat)) : Option Nat :=
  let a := match x with
    | some n => Task.pure (some (n+1))
    | none => t
  a.get.map (· * 2)

run_meta do
  unless readTask true (.pure #[2,7]) 3 == 10 && readTask false (.pure #[2,7]) 3 == 11 &&
      readOpt (some 3) (.pure none) == some 8 && readOpt none (.pure (some 4)) == some 8 &&
      readOpt none (.pure none) == none do
    throwError "incorrect result"
  for n in [``readTask, ``readOpt] do
    let (decls, _) ← collectUsedDecls #[n]
    let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
    if c.contains "lean_task_pure(" || !c.contains "lean_task_get" then
      throwError "unexpected code for {n}"

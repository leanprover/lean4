module
public import Init
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Sink captured closures into the only branch that uses them. -/

set_option compiler.postponeCompile false

@[noinline] public def plus (x y : Nat) := x + y
@[noinline] public def runFn (k : Nat → Nat) (n : Nat) := k n
@[noinline] public def runIO (n : Nat) : IO Nat :=
  if n == 0 then throw (IO.userError "zero") else return n+1

public def fallback (x y : Nat) : IO Nat := do
  let f := plus x
  try
    return ← runIO y
  catch _ =>
    return runFn f y

public def split (x y : Nat) (b : Bool) : Nat :=
  let f := plus x
  if x == 0 then runFn f y else if b then y else runFn f 30

public def difficult (x y : Nat) : IO Nat := do
  let f := plus x
  let z ← runIO y
  if z == x then return z
  return runFn f z

open Lean Compiler LCNF

run_meta do
  for n in [``fallback, ``difficult] do
    let (ds, _) ← collectUsedDecls #[n]
    let c ← emitCForDecls (← getMainModule) (ds.map (·.name))
    let [before, _] := c.splitOn " = lean_alloc_closure(" | throwError "expected one closure in {n}"
    unless before.contains " = l_runIO" do throwError "allocated a closure before the call in {n}"
  let (ds, _) ← collectUsedDecls #[``split]
  let c ← emitCForDecls (← getMainModule) (ds.map (·.name))
  unless (c.splitOn " = lean_alloc_closure(").length == 2 do
    throwError "duplicated a closure across branches"

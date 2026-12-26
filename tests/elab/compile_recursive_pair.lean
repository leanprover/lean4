module
meta import all Lean.Compiler.LCNF.EmitC

/-! Check when recursive calls can pass back the fields of a fresh pair directly. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

@[noinline] public partial def walk (n : Nat) (xs : List Nat) : Bool × List Nat :=
  if n == 0 then (xs.isEmpty, 42 :: xs)
  else
    let p := walk (n - 1) xs
    if p.1 then walk (n - 1) p.2 else p

@[noinline] public def observe (p : Bool × List Nat) : Bool := p.1 && !p.2.isEmpty

@[noinline] public partial def escapes (n : Nat) (xs : List Nat) : Bool × List Nat :=
  if n == 0 then (xs.isEmpty, 42 :: xs)
  else
    let p := escapes (n - 1) xs
    if observe p then escapes (n - 1) p.2 else p

@[noinline] public partial def sharedResult (n : Nat) (p : Bool × List Nat) : Bool × List Nat :=
  if n == 0 then p
  else if n == 1 then (p.2.isEmpty, 42 :: p.2)
  else
    let q := sharedResult (n - 1) p
    if q.1 then sharedResult (n - 1) (false, q.2) else q

run_meta do
  let c ← emitC (← getMainModule)
  unless c.contains "lean_pair_worker_l_walk(" do
    throwError "expected the recursive call to use the two fields directly"
  if c.contains "lean_pair_worker_l_escapes(" || c.contains "lean_pair_worker_l_sharedResult(" then
    throwError "expected to preserve the heap pair"

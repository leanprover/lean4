module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Propagate exclusivity of captured arrays into joins only when every jump preserves it. -/

set_option compiler.postponeCompile false

public def update (xs : Array (Option Nat)) (i n : Nat) : Array (Option Nat) :=
  xs.modify i fun x =>
    match x with
    | none => some n
    | some k => if k == n then none else some (k + n)

@[noinline] public def retain (xs : @& Array Nat) : Array Nat := xs

public def sometimesShared (a : Array Nat) (b : Bool) (n : Nat) : Array Nat × Array Nat :=
  let xs := a.push n
  let ys := if b then retain xs else #[]
  (xs.push (n+1), ys)

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  let c ← emit ``update
  if c.contains "lean_array_fset(v_" || !c.contains "lean_array_fset_exclusive" then
    throwError "expected exclusive writes through the join"
  if (← emit ``sometimesShared).contains "lean_array_push_exclusive(" then
    throwError "the retained array might be shared"

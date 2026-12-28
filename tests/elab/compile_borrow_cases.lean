module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Test projection chains that cross case analysis. -/

set_option compiler.postponeCompile false

public structure Frame where
  values : List (Nat × Nat)
  last : Nat

@[noinline] public def frame (n : Nat) : Frame :=
  ⟨if n == 0 then [] else [(n, n+1)], n⟩

public def readFrame (n : Nat) :=
  match (frame n).values with
  | [] => 0
  | p :: _ => p.2

@[noinline] public def maybe (n : Nat) : Option Nat × Nat :=
  (if n == 0 then none else some (n+1), n)

public def select (n : Nat) := (maybe n).1.getD n

@[noinline] public def head? (n : Nat) : Option (Option Nat) × Nat :=
  (if n == 0 then none else some (if n == 1 then none else some (n+1)), n)

public def selectHead (n : Nat) := (head? n).1.getD none

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  for (n, field) in [(``readFrame, "values"), (``selectHead, "fst")] do
    let c ← emit n
    if c.contains s!"lean_inc(v_{field}_" || c.contains s!"lean_inc_ref(v_{field}_" then
      throwError "unnecessary reference for {n}"
    unless c.contains "lean_dec_ref(" do throwError "lost parent release in {n}"
  unless (← emit ``select).contains "lean_inc(v_fst_" do
    throwError "moved a release across another release"

import Lean

/-!
Interprets a function with 100000 variables. Its frame is much larger than usual frames.
-/

open Lean IR

/-- the declaration `f x_1 := let x_2 := 0; …; let x_{n+1} := n - 1; ret x_{n+1}` -/
def manyVars (f : Name) (n : Nat) : Decl :=
  let body := n.fold (init := FnBody.ret (.var ⟨n + 1⟩)) fun i _ b =>
    .vdecl ⟨n + 1 - i⟩ .tagged (.lit (.num (n - 1 - i))) b
  .fdecl f #[{ x := ⟨1⟩, borrow := false, ty := .object }] .tobject body { maxVar := n + 1, maxJp := 0 }

/-- info: 99999 -/
#guard_msgs in
run_meta
  let env := declMapExt.addEntry (← getEnv) (manyVars `manyVars.f 100000)
  let f ← ofExcept <| unsafe env.evalConst (Nat → Nat) {} `manyVars.f
  logInfo m!"{f 1}"

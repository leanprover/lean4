import Lean

/-!
The interpreter frees the bytecode of declarations that no environment refers to. This test runs
declarations of the same names in many environments, each of which is dropped before the next one. A
closure from the first environment runs again at the end.
-/

open Lean IR

/-- the declaration `f x_1 := let x_2 := k; let x_3 := g x_2; ret x_3` or, without `g`, `f x_1 := k` -/
def mkDecl (f : Name) (k : Nat) (g? : Option Name) : Decl :=
  let ret (x : Index) := FnBody.ret (.var ⟨x⟩)
  let body := FnBody.vdecl ⟨2⟩ .tobject (.lit (.num k)) <| match g? with
    | some g => .vdecl ⟨3⟩ .tobject (.fap g #[.var ⟨2⟩] .anonymous) (ret 3)
    | none => ret 2
  .fdecl f #[{ x := ⟨1⟩, borrow := false, ty := .tobject }] .tobject body { maxVar := 3, maxJp := 0 }

unsafe def evalIn (k : Nat) : CoreM (Nat → Nat) := do
  let env ← getEnv
  let env := declMapExt.addEntry env (mkDecl `sweepG (2 ^ 70 + k) none)
  let env := declMapExt.addEntry env (mkDecl `sweepF k (some `sweepG))
  IO.ofExcept <| env.evalConst (Nat → Nat) {} `sweepF

unsafe def test : CoreM Unit := do
  let first ← evalIn 0
  for k in *...5000 do
    let n := (← evalIn k) 0
    unless n == 2 ^ 70 + k do throwError "{n}, expected 2 ^ 70 + {k}"
  IO.println s!"{first 0 == 2 ^ 70}"

/-- info: true -/
#guard_msgs in
#eval test

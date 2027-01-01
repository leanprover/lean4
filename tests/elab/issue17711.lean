import Lean

/-!
Regression test for #17711: the binder names of a constructor's `hinj` theorem must not depend
on the context of the proof that first requests it, or `.olean` files differ between runs.
-/

open Lean Meta

inductive Vec (α : Type) : Nat → Type
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (n + 1)

theorem one : True := by
  have := @Vec.cons.hinj
  trivial

/--
info: [α, n, a, v, α, n, a, v, x._@._hyg.4, x._@._hyg.3, x._@._hyg.2]
-/
#guard_msgs in
run_meta do
  let info ← getConstInfo ``Vec.cons.hinj
  let rec go : Expr → List Name
    | .forallE n _ b _ => n :: go b
    | _ => []
  logInfo m!"{go info.type}"

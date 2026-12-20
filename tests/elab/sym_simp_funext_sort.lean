import Lean
open Lean Meta Elab Tactic

/-!
`Sym.simp` builds a valid function extensionality proof for lambdas whose type lives in a universe
that may be `0`, where `Quot` lands in `Sort (max 1 u)`.
-/

elab "sym_simp" "[" declNames:ident,* "]" : tactic => do
  let declNames ← declNames.getElems.mapM fun s => realizeGlobalConstNoOverload s.raw
  liftMetaTactic1 <| Sym.simpGoalUsing declNames

example {α : Sort u} (f : α → α) : (fun x : α => f (id x)) = f := by
  sym_simp [id_eq]
  rfl

example {α : Sort u} {β : α → Sort v} (f : (x : α) → β x) : (fun x : α => id (f x)) = f := by
  sym_simp [id_eq]
  rfl

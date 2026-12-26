module
meta import Lean.Meta.Tactic.FVarSubst

/-!
Check composition of free-variable substitutions against sequential insertion, including the
order of the resulting entries, overlapping domains and dependencies between values.
-/

open Lean Meta

meta section

private def subst (xs : List (Name × Expr)) : FVarSubst :=
  ⟨xs.foldr (fun (k, v) m => m.insertNew ⟨k⟩ v) {}⟩

#eval show IO Unit from do
  let x := mkFVar ⟨`x⟩
  let y := mkFVar ⟨`y⟩
  let z := mkFVar ⟨`z⟩
  let w := mkFVar ⟨`w⟩
  let f := mkConst `f
  let shared := (16 : Nat).iterate (fun t => mkApp t t) w
  let inputs := [
    subst [], subst [(`x, y)], subst [(`x, x)], subst [(`y, z), (`x, w)],
    subst [(`x, mkApp f y), (`y, z)], subst [(`x, y), (`y, x)],
    subst [(`z, x), (`y, mkApp f w)], subst [(`z, mkBVar 0)],
    subst [(`x, shared), (`y, mkLambda `a .default f (mkApp w (mkBVar 0)))],
    subst [(`a, mkApp x y), (`b, mkApp z shared), (`c, f)]]
  for s in inputs do
    for t in inputs do
      let expected := s.map.foldl (fun r k v => r.insert k (t.apply v)) t
      let actual := s.append t
      unless actual.map.toList == expected.map.toList do
        throw <| IO.userError s!"unexpected composition for {s.domain.map (·.name)} and {t.domain.map (·.name)}"

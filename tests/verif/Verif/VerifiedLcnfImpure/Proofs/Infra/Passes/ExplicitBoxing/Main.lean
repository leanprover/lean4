module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Pass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Code
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Pass

/-!
Facts about the output of `explicitBoxing` from its shape (`Shape`): the auxiliary declarations
have unique binders.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem

theorem BoxConstDecl.uniqueBinders
    {v : LetValue .impure} {t₁ t₂ : Expr} {d : Decl .impure} (h : BoxConstDecl v t₁ t₂ d)
    : Decl.UniqueBinders d := by
  obtain ⟨hp, -, c, hc, hb⟩ := h
  simp only [Decl.UniqueBinders, Decl.paramIds, hc, hp]
  match c, hb with
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .box _ _⟩ (.return _)), ⟨_, _, _, hne, _⟩ =>
    simp [Code.binders, Ne.symm hne]

theorem find?_name_eq
    {l : List (Decl .impure)} (hnd : (l.map (·.name)).Nodup) {d : Decl .impure} (hd : d ∈ l)
    : l.find? (·.name == d.name) = some d := by
  induction l with
  | nil => cases hd
  | cons e l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.1 hd with rfl | hd
    · simp
    · grind

theorem find?_name_none {l : List (Decl .impure)} {f : Name} (h : ∀ d ∈ l, d.name ≠ f)
    : l.find? (·.name == f) = none := by
  grind

end Lean.Compiler.LCNF.ExplicitBoxingSpec

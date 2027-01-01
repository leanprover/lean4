module

public import Lean.Expr
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.AlphaEqv
import all Lean.Compiler.LCNF.Basic

/-!
Consequences of `==` on declarations and code (the derived `BEq` instances, and `Code.beq`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF

theorem List.exists_of_lookup
    {α β} [BEq α] {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b)
    : ∃ k, (k, b) ∈ l ∧ (a == k) = true := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    rcases e with ⟨k, b'⟩
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨k, by simp, by assumption⟩
    · grind

theorem Array.eq_empty_of_beq_empty {α} [BEq α] {xs : Array α} (h : (#[] == xs) = true)
    : xs = #[] := by
  grind

theorem LetDecl.fvarId_value_of_beq {d₁ d₂ : LetDecl .impure} (h : (d₁ == d₂) = true)
    : d₁.fvarId = d₂.fvarId ∧ (d₁.value == d₂.value) = true := by
  rcases d₁ with ⟨_, _, _, _⟩
  rcases d₂ with ⟨_, _, _, _⟩
  simp only [BEq.beq, instBEqLetDecl.beq, Bool.and_eq_true] at h
  exact ⟨LawfulBEq.eq_of_beq (h.1 : (_ == _) = true), h.2.2.2⟩

theorem Decl.params_value_of_beq {d d' : Decl .impure} (h : (d == d') = true)
    : (d.params == d'.params) = true ∧ (d.value == d'.value) = true := by
  simp_all [BEq.beq, instBEqDecl.beq, instBEqSignature.beq, Bool.and_eq_true]

theorem DeclValue.code_of_beq {c : Code .impure} {v : DeclValue .impure} (h : (.code c == v) = true)
    : ∃ c', v = .code c' ∧ Code.beq c c' = true := by
  cases v with
  | extern e => exact Bool.noConfusion (h.symm.trans (rfl : _ = false))
  | code c' => exact ⟨c', rfl, h⟩

theorem AuxDeclCacheKey.impure_of_beq
    {d : Decl .impure} {k : AuxDeclCacheKey} (h : ((⟨.impure, d⟩ : AuxDeclCacheKey) == k) = true)
    : ∃ d', k = ⟨.impure, d'⟩ ∧ (d == d') = true := by
  rcases k with ⟨pu, d'⟩
  cases pu
  · simp [BEq.beq, instBEqAuxDeclCacheKeyModel.beq] at h
  · exact ⟨d', rfl, by simpa [BEq.beq, instBEqAuxDeclCacheKeyModel.beq] using h⟩

end Lean.Compiler.LCNF

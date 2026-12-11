/-
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module

prelude
public import Init.Grind.Tactics

public section

@[expose] section

universe u v

namespace Prod

section
variable {α : Type u} {β : Type v} {r : α → α → Prop} {s : β → β → Prop}

/--
The lexicographical order on pairs based on the orders `r` and `s` for the components: the first
components are ordered by `r`, or they are equal and the second components are ordered by `s`.
-/
protected def Lex (r : α → α → Prop) (s : β → β → Prop) (p q : α × β) : Prop :=
  r p.1 q.1 ∨ p.1 = q.1 ∧ s p.2 q.2

@[grind =]
theorem lex_iff {p q : α × β} : Prod.Lex r s p q ↔ r p.1 q.1 ∨ p.1 = q.1 ∧ s p.2 q.2 :=
  .rfl

@[deprecated lex_iff (since := "2026-12-11")]
theorem lex_def {p q : α × β} : Prod.Lex r s p q ↔ r p.1 q.1 ∨ p.1 = q.1 ∧ s p.2 q.2 :=
  lex_iff

namespace Lex

/-- If the first components of two pairs are ordered, then the pairs are lexicographically ordered. -/
theorem left {a₁ : α} (b₁ : β) {a₂ : α} (b₂ : β) (h : r a₁ a₂) : Prod.Lex r s (a₁, b₁) (a₂, b₂) :=
  Or.inl h

/--
If the first components of two pairs are equal, then the pairs are lexicographically ordered if
the second components are ordered.
-/
theorem right (a : α) {b₁ b₂ : β} (h : s b₁ b₂) : Prod.Lex r s (a, b₁) (a, b₂) :=
  Or.inr ⟨rfl, h⟩

instance [DecidableEq α] [DecidableRel r] [DecidableRel s] : DecidableRel (Prod.Lex r s) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

-- TODO: generalize
theorem right' (s : β → β → Prop) {a₁ a₂ : Nat} {b₁ b₂ : β} (h₁ : a₁ ≤ a₂) (h₂ : s b₁ b₂) :
    Prod.Lex Nat.lt s (a₁, b₁) (a₂, b₂) :=
  match Nat.eq_or_lt_of_le h₁ with
  | Or.inl h => h ▸ Prod.Lex.right a₁ h₂
  | Or.inr h => Prod.Lex.left b₁ _ h

end Lex

end

/--
Lexicographical order for products.

Two pairs are lexicographically ordered if their first elements are ordered or if their first
elements are equal and their second elements are ordered.
-/
@[deprecated "use `Prod.Lex (· < ·) (· < ·)` instead" (since := "2026-12-11")]
def lexLt [LT α] [LT β] (s : α × β) (t : α × β) : Prop :=
  s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2 < t.2)

@[deprecated "use `Prod.Lex (· < ·) (· < ·)` instead" (since := "2026-12-11")]
instance lexLtDec
    [LT α] [LT β] [DecidableEq α]
    [(a b : α) → Decidable (a < b)] [(a b : β) → Decidable (a < b)]
    : (s t : α × β) → Decidable (Prod.lexLt s t) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

@[deprecated lex_iff +typeChanged (since := "2026-12-11")]
theorem lexLt_def [LT α] [LT β] (s t : α × β) : (Prod.lexLt s t) = (s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2 < t.2)) :=
  rfl

end Prod

import Std.Data.HashMap
import Std.Data.ExtHashMap

/-! `simp` can reason about `mergeWith` through the lemmas that mirror the `union` ones. -/

open Std

example {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (m₁ m₂ : HashMap α β) (f : α → β → β → β) (k : α) (h : k ∈ m₂) :
    (m₁.mergeWith f m₂).getKey? k = m₂.getKey? k := by
  simp [HashMap.getKey?_mergeWith_of_mem_right, h]

example {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (m₁ m₂ : HashMap α β) (f : α → β → β → β) (k : α) :
    (m₁.mergeWith? (fun a b₁ b₂ => some (f a b₁ b₂)) m₂).getKey? k =
      (m₂.getKey? k).or (m₁.getKey? k) := by
  simp [HashMap.getKey?_mergeWith]

example {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (m₁ m₂ : HashMap α β) (f : α → β → β → β) (k : α) (fallback : β) (h : k ∉ m₁) :
    (m₁.mergeWith f m₂).getD k fallback = m₂.getD k fallback := by
  simp [HashMap.getD_mergeWith_of_not_mem_left, h]

example {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (m₁ m₂ : HashMap α β) (f : α → β → β → β) :
    (m₁.mergeWith f m₂).isEmpty = (m₁.isEmpty && m₂.isEmpty) := by
  simp

example {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (m₁ m₂ : HashMap α β) (f : α → β → β → β) :
    m₁.size ≤ (m₁.mergeWith f m₂).size :=
  HashMap.size_left_le_size_mergeWith

example {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (m₁ m₂ : ExtHashMap α β) (f : α → β → β → β) (k : α) (h₁ : k ∈ m₁) (h₂ : k ∈ m₂) :
    (m₁.mergeWith f m₂)[k]? = some (f (m₂.getKey k h₂) m₁[k] m₂[k]) := by
  simp [ExtHashMap.getElem?_mergeWith_of_mem_left_of_mem_right h₁ h₂]

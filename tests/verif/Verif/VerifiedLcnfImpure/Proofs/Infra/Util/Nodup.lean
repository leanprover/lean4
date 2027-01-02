module

public import Init.Data.List.Perm

/-! Lists whose images under a function `f` (e.g. the names of declarations) have no duplicates. -/

@[expose] public section

namespace List

variable {α β : Type} {f : α → β}

theorem nodup_of_nodup_map {l : List α} (h : (l.map f).Nodup) : l.Nodup :=
  Pairwise.of_map f (fun _ _ h heq => h (heq ▸ rfl)) h

theorem eq_of_nodup_map
    {l : List α} (h : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : f a = f b)
    : a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [map_cons, nodup_cons] at h
    rcases mem_cons.1 ha with rfl | ha' <;> rcases mem_cons.1 hb with rfl | hb'
    · rfl
    · exact (h.1 (hab ▸ mem_map_of_mem hb')).elim
    · exact (h.1 (hab.symm ▸ mem_map_of_mem ha')).elim
    · exact ih h.2 ha' hb'

/--
`l₁` is a permutation of `l₂` if both have no duplicates under `f`, every element of `l₁` is in
`l₂`, and the image of `l₁` contains the image of every element of `l₂`.
-/
theorem perm_of_nodup_map
    {l₁ l₂ : List α} (h₁ : (l₁.map f).Nodup) (h₂ : (l₂.map f).Nodup) (hsub : ∀ a ∈ l₁, a ∈ l₂)
    (hmem : ∀ b ∈ l₂, f b ∈ l₁.map f)
    : l₁.Perm l₂ := by
  refine (perm_ext_iff_of_nodup (nodup_of_nodup_map h₁) (nodup_of_nodup_map h₂)).2 fun a =>
    ⟨hsub a, fun ha => ?_⟩
  obtain ⟨a', ha', heq⟩ := mem_map.1 (hmem a ha)
  exact eq_of_nodup_map h₂ (hsub a' ha') ha heq ▸ ha'

end List

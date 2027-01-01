module

public import Std.Data.HashMap.Lemmas

/-! Lookups in `Std.HashMap.ofList` and `Std.HashMap.ofArray` with pairwise distinct keys. -/

@[expose] public section

theorem List.pairwise_beq_fst_of_nodup
    {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} (h : (l.map Prod.fst).Nodup)
    : l.Pairwise (fun a b => (a.1 == b.1) = false) := by
  grind

namespace Std.HashMap

variable {α β : Type} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]

theorem getElem?_insert_of_ne (m : HashMap α β) {a b : α} (v : β) (h : a ≠ b)
    : (m.insert a v)[b]? = m[b]? := by
  simp [getElem?_insert, h]

theorem getElem?_ofList_eq_some_iff {l : List (α × β)} (h : (l.map Prod.fst).Nodup) {k : α} {v : β}
    : (ofList l)[k]? = some v ↔ (k, v) ∈ l := by
  constructor
  · intro hv
    cases hc : (l.map Prod.fst).contains k
    · rw [getElem?_ofList_of_contains_eq_false hc] at hv; cases hv
    · obtain ⟨⟨k', v'⟩, hmem, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 hc)
      rw [getElem?_ofList_of_mem (k := k') BEq.rfl (List.pairwise_beq_fst_of_nodup h) hmem] at hv
      cases hv
      exact hmem
  · exact getElem?_ofList_of_mem BEq.rfl (List.pairwise_beq_fst_of_nodup h)

theorem getElem?_ofArray_eq_some_iff
    {xs : Array (α × β)} (h : (xs.toList.map Prod.fst).Nodup) {k : α} {v : β}
    : (ofArray xs)[k]? = some v ↔ (k, v) ∈ xs := by
  rw [ofArray_eq_ofList, getElem?_ofList_eq_some_iff h, Array.mem_def]

end Std.HashMap

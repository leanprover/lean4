/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.PArray
import Init.Data.Array.Lemmas
import Init.Data.List.Lemmas
import Init.Omega
import Init.ByCases
import Init.Data.Option.Lemmas

/-! Relate the persistent array to the list of cells in the graph evaluator. -/

namespace Lean.Kernel.Nbe.PArray
variable {α : Type} {x y : α} {i j : Nat}

namespace Node
variable {xs : Array α} {t : Node α}

theorem get_replicate {n i : Nat} (h : i < n) (x : α) : (replicate n x).get? i = some x := by
  rw [replicate]
  split
  · rw [get?]
    simp [show i < 32 by omega, Array.getElem?_replicate]
    omega
  · rw [get?]
    split
    · simp [Array.getElem?_replicate]
      omega
    · rw [Array.getElem?_replicate, ite_eq_left (by omega), Option.bind_some]
      exact get_replicate (n := n / 32) (i := i / 32 - 1) (by omega) x
termination_by n
decreasing_by omega

theorem put_self (xs : Array α) (i : Nat) (x : α) : (put xs i x)[i]? = some x := by
  unfold put
  split
  · simp
  split
  · simp_all
  · rw [Array.getElem?_append_right (by omega), Array.getElem?_replicate]
    split <;> first | rfl | omega

theorem put_other (h : xs[j]? = some y) (hne : j ≠ i) (x : α) :
    (put xs i x)[j]? = some y := by
  have hj := (Array.getElem?_eq_some_iff.mp h).choose
  unfold put
  split
  · simpa [Array.getElem?_set, hne, Ne.symm hne] using h
  split
  · simpa [Array.getElem?_push, show j ≠ xs.size by omega] using h
  · rwa [Array.getElem?_append_left hj]

theorem modifyChild_eq (cs : Array (Node α)) (i : Nat) (f : Node α → Node α) :
    modifyChild cs i f = put cs i (f (cs[i]?.getD (.mk #[] #[]))) := by
  unfold modifyChild
  split
  · rename_i h
    simp [put, Array.modify, Array.modifyM, h]
  · rename_i h
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt h)]
    rfl

theorem write_self (t : Node α) (i : Nat) (x : α) : (t.write i x).get? i = some x := by
  cases t
  rw [write, modifyChild_eq]
  split
  · rw [get?]; simp [*, put_self]
  · rw [get?]; simp only [*, ↓reduceIte, put_self, Option.bind_some]
    exact write_self _ _ _
termination_by i
decreasing_by omega

theorem write_other {t : Node α} {i j : Nat} (h : t.get? j = some y) (hne : j ≠ i) (x : α) :
    (t.write i x).get? j = some y := by
  cases t with
  | mk xs cs =>
    rw [get?] at h
    rw [write, modifyChild_eq]
    split <;> rw [get?] <;> split at h <;> simp only [*, ↓reduceIte]
    · exact put_other h hne _
    · obtain ⟨c,hc,hc'⟩ := Option.bind_eq_some_iff.mp h
      by_cases he : j % 32 = i % 32
      · rw [he, put_self, ← he, hc]
        exact write_other hc' (by omega) _
      · rw [put_other hc he]; exact hc'
termination_by i
decreasing_by omega

theorem trim_lt {t : Node α} {i j : Nat} (h : t.get? j = some y) (hlt : j < i) : (t.trim i).get? j = some y := by
  cases t with
  | mk xs cs =>
    rw [get?] at h
    rw [trim]
    split
    · have h' : j < 32 := by omega
      simp only [h', ↓reduceIte] at h
      rw [get?]
      simp only [h', ↓reduceIte]
      split
      · rw [Array.getElem?_pop, ite_eq_left (by simp_all)]
        exact h
      · exact h
    · rw [get?]
      split at h
      · simp [*]
      · obtain ⟨c,hc,hc'⟩ := Option.bind_eq_some_iff.mp h
        rw [ite_eq_right (by omega), Array.getElem?_modify, hc]
        split
        · exact trim_lt hc' (by omega)
        · exact hc'
termination_by i
decreasing_by omega

end Node

def Models (a : PArray α) (xs : List α) :=
  a.size = xs.length ∧ ∀ {i x}, xs[i]? = some x → a.root.get? i = some x

namespace Models
variable {a : PArray α} {xs : List α}

theorem empty : Models (PArray.empty : PArray α) [] := ⟨rfl, by simp⟩

theorem replicate (n : Nat) (x : α) : Models (PArray.replicate n x) (List.replicate n x) := by
  refine ⟨by simp [PArray.replicate], ?_⟩
  intro i y h
  rw [List.getElem?_replicate] at h
  split at h <;> try contradiction
  cases h
  exact Node.get_replicate (by assumption) _

theorem read (h : Models a xs) (i : Nat) : a.get? i = xs[i]? := by
  have hs := h.1
  unfold get?
  split
  · rw [List.getElem?_eq_getElem (by omega)]
    exact h.2 (List.getElem?_eq_getElem _)
  · exact (List.getElem?_eq_none (by omega)).symm

theorem push (h : Models a xs) (x : α) : Models (a.push x) (xs ++ [x]) := by
  have hs := h.1
  refine ⟨by simp [PArray.push, h.1], ?_⟩
  intro i y hy
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at hy
    exact Node.write_other (h.2 hy) (by omega) _
  · have hl := (List.getElem?_eq_some_iff.mp hy).choose
    simp at hl
    have e : i = xs.length := by omega
    subst i
    simp at hy
    subst y
    simp only [PArray.push, h.1, Node.write_self]

theorem set (h : Models a xs) (i : Nat) (x : α) : Models (a.set i x) (xs.set i x) := by
  have hs := h.1
  unfold PArray.set
  split
  · refine ⟨by simp [h.1], ?_⟩
    intro j y hy
    rw [List.getElem?_set] at hy
    split at hy
    · split at hy <;> simp_all [Node.write_self]
    · exact Node.write_other (h.2 hy) (by omega) _
  · rwa [List.set_eq_of_length_le (by omega)]

theorem pop (h : Models a xs) : Models a.pop xs.dropLast := by
  have hs := h.1
  unfold PArray.pop
  split
  · rw [show xs.dropLast = [] from List.eq_nil_of_length_eq_zero (by simp; omega)]
    exact empty
  · refine ⟨by simp [h.1], ?_⟩
    intro j y hy
    rw [List.getElem?_dropLast] at hy
    split at hy <;> try contradiction
    exact Node.trim_lt (h.2 hy) (by omega)

end Models
end Lean.Kernel.Nbe.PArray

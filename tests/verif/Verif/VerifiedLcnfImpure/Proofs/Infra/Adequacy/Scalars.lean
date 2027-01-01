module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs

/-! Facts about scalar areas and `usize` slots under in-place updates. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

theorem ScalarArea.read?_write_self (m : ScalarArea) (off : Nat) (v : ScalarVal) (t : ScalarTy)
    : (m.write off v).read? off t = if h : v.1 = t then some (h ▸ v.2) else none := by
  simp [ScalarArea.write, ScalarArea.read?]

theorem ScalarsRefine.write
    {ps hs : ScalarArea} (h : ScalarsRefine ps hs) (off : Nat) (v : ScalarVal)
    : ScalarsRefine (ps.write off v) (hs.write off v) := by
  refine ⟨by simp [h.1], fun off' t b hb => ?_⟩
  by_cases ho : off' = off
  · subst ho; rw [ScalarArea.read?_write_self] at hb ⊢; exact hb
  · unfold ScalarArea.read? ScalarArea.write at hb ⊢
    simp only [ho, ↓ reduceIte] at hb ⊢
    cases hp : ps.entries off' with
    | none => simp [hp] at hb
    | some w =>
      rw [hp] at hb
      simp only at hb
      split at hb
      · rename_i hov
        rcases w with ⟨t', w⟩
        split at hb
        · rename_i htt
          subst htt
          have hread : ps.read? off' t' = some w := by simp [ScalarArea.read?, hp]
          have hhs := h.2 off' t' w hread
          unfold ScalarArea.read? at hhs
          cases hq : hs.entries off' with
          | none => simp [hq] at hhs
          | some w' =>
            rw [hq] at hhs
            rcases w' with ⟨t'', w'⟩
            simp only at hhs
            split at hhs
            · grind
            · cases hhs
        · cases hb
      · simp at hb

theorem USizesRefine.set
    {ps hs : List (Option USizeVal)} (h : USizesRefine ps hs) (k : Nat) (u : USizeVal)
    : USizesRefine (ps.set k (some u)) (hs.set k (some u)) := by
  refine ⟨by simp [h.1], fun i w hw => ?_⟩
  by_cases hik : i = k
  · subst hik
    have : i < hs.length := by
      rw [← h.1]
      rcases Nat.lt_or_ge i ps.length with hlt | hge
      · exact hlt
      · simp [Nat.not_lt.2 hge] at hw
    rw [List.getElem?_set_self (by rw [h.1]; exact this)] at hw
    rw [List.getElem?_set_self this]
    exact hw
  · rw [List.getElem?_set_ne (Ne.symm hik)] at hw ⊢
    exact h.2 i w hw

end Lean.Compiler.LCNF.Sem

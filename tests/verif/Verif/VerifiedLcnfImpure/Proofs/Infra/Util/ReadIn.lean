module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
import all Lean.Compiler.LCNF.Basic

/-!
Structural facts about `Code.ReadIn`, as for `Code.LiveIn`: it is monotone in the reads of the join
points, it only depends on the join points the code jumps to, and every variable it reads is free in
the code or read by such a join point. `Code.LiveIn` is contained in it.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

mutual

theorem Code.ReadIn.mono {JL JL' : FVarId → FVarId → Prop} (hJ : ∀ j y, JL' j y → JL j y)
    : ∀ (c : Code .impure) (y : FVarId), Code.ReadIn JL' c y → Code.ReadIn JL c y
  | .let decl k, y, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (And.imp_right (Code.ReadIn.mono hJ k y))
  | .letValues ps _ args k _, y, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (And.imp_right (Code.ReadIn.mono hJ k y))
  | .jp ⟨j, _, ps, _, b⟩ k, y, h => by
    exact Code.ReadIn.mono (jpReads_le hJ (Code.ReadIn.mono hJ b)) k y h
  | .jmp j as, y, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_left (hJ j y)
  | .cases ⟨_, _, d, ⟨alts⟩⟩, y, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (Alts.ReadIn.mono hJ alts y)
  | .return x, y, h =>
    h
  | .returnValues _ _, _, h =>
    h
  | .unreach _, _, h =>
    h
  | .sset x _ _ _ _ k _, y, h
  | .uset x _ _ k _, y, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (Or.imp_right (Code.ReadIn.mono hJ k y))
  | .oset .., _, h
  | .setTag .., _, h
  | .inc .., _, h
  | .dec .., _, h
  | .del .., _, h
  | .fun .., _, h => by
    simp only [Code.ReadIn] at h

theorem Alts.ReadIn.mono {JL JL' : FVarId → FVarId → Prop} (hJ : ∀ j y, JL' j y → JL j y)
    : ∀ (alts : List (Alt .impure)) (y : FVarId), Alts.ReadIn JL' alts y → Alts.ReadIn JL alts y
  | [], _, h => h
  | .ctorAlt _ k _ :: alts, y, h
  | .default k :: alts, y, h
  | .alt _ _ k _ :: alts, y, h => by
    simp only [Alts.ReadIn] at h ⊢
    exact h.imp (Code.ReadIn.mono hJ k y) (Alts.ReadIn.mono hJ alts y)

end

mutual

/-- A variable that code reads is free in it or read by a join point that it jumps to. -/
theorem Code.ReadIn.fv_or {JL : FVarId → FVarId → Prop}
    : ∀ (c : Code .impure) (y : FVarId),
      Code.ReadIn JL c y → Code.fv c y ∨ ∃ j, Code.jfv c j ∧ JL j y
  | .let decl k, y, h => by
    simp only [Code.ReadIn] at h
    simp only [Code.fv, Code.jfv]
    rcases h with h | ⟨hne, h⟩
    · exact .inl (.inl h)
    · exact (Code.ReadIn.fv_or k y h).imp (fun h => .inr ⟨hne, h⟩) id
  | .letValues ps _ args k _, y, h => by
    simp only [Code.ReadIn] at h
    simp only [Code.fv, Code.jfv]
    rcases h with h | ⟨hnp, h⟩
    · exact .inl (.inl h)
    · exact (Code.ReadIn.fv_or k y h).imp (fun h => .inr ⟨hnp, h⟩) id
  | .jp ⟨j, _, ps, _, b⟩ k, y, h => by
    simp only [Code.ReadIn] at h
    simp only [Code.fv, Code.jfv]
    rcases Code.ReadIn.fv_or k y h with h | ⟨j', hj', h⟩
    · exact .inl (.inr h)
    · by_cases hj : j' = j
      · simp only [hj, ↓ reduceIte] at h
        rcases Code.ReadIn.fv_or b y h.1 with h' | ⟨j'', hj'', h'⟩
        · exact .inl (.inl ⟨h.2, h'⟩)
        · exact .inr ⟨j'', .inl hj'', h'⟩
      · simp only [hj, ↓ reduceIte] at h
        exact .inr ⟨j', .inr ⟨hj, hj'⟩, h⟩
  | .jmp j as, y, h => by
    simp only [Code.ReadIn] at h
    simp only [Code.fv, Code.jfv]
    rcases h with h | h
    · exact .inr ⟨j, rfl, h⟩
    · exact .inl h
  | .cases ⟨_, _, d, ⟨alts⟩⟩, y, h => by
    simp only [Code.ReadIn] at h
    simp only [Code.fv, Code.jfv]
    rcases h with h | h
    · exact .inl (.inl h)
    · exact (Alts.ReadIn.fv_or alts y h).imp .inr id
  | .return x, y, h =>
    .inl h
  | .returnValues _ _, _, h =>
    .inl h
  | .unreach _, _, h =>
    h.elim
  | .sset x _ _ z _ k _, y, h
  | .uset x _ z k _, y, h => by
    simp only [Code.ReadIn] at h
    simp only [Code.fv, Code.jfv]
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact (Code.ReadIn.fv_or k y h).imp (fun h => .inr (.inr h)) id
  | .oset .., _, h
  | .setTag .., _, h
  | .inc .., _, h
  | .dec .., _, h
  | .del .., _, h
  | .fun .., _, h => by
    simp only [Code.ReadIn] at h

theorem Alts.ReadIn.fv_or {JL : FVarId → FVarId → Prop}
    : ∀ (alts : List (Alt .impure)) (y : FVarId),
      Alts.ReadIn JL alts y → Alts.fv alts y ∨ ∃ j, Alts.jfv alts j ∧ JL j y
  | [], _, h => h.elim
  | .ctorAlt _ k _ :: alts, y, h
  | .default k :: alts, y, h
  | .alt _ _ k _ :: alts, y, h => by
    simp only [Alts.ReadIn] at h
    simp only [Alts.fv, Alts.jfv]
    rcases h with h | h
    · exact (Code.ReadIn.fv_or k y h).imp .inl fun ⟨j, hj, h⟩ => ⟨j, .inl hj, h⟩
    · exact (Alts.ReadIn.fv_or alts y h).imp .inr fun ⟨j, hj, h⟩ => ⟨j, .inr hj, h⟩

end

mutual

/-- `Code.ReadIn` only depends on the join points that the code jumps to. -/
theorem Code.ReadIn.congr {JL JL' : FVarId → FVarId → Prop}
    : ∀ (c : Code .impure),
      (∀ j, Code.jfv c j → ∀ z, JL j z → JL' j z) → ∀ y, Code.ReadIn JL c y → Code.ReadIn JL' c y
  | .let decl k, hJ, y, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (And.imp_right (Code.ReadIn.congr k (fun j hj => hJ j hj) y))
  | .letValues ps _ args k _, hJ, y, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (And.imp_right (Code.ReadIn.congr k (fun j hj => hJ j hj) y))
  | .jp ⟨j, _, ps, _, b⟩ k, hJ, y, h => by
    simp only [Code.ReadIn] at h ⊢
    refine Code.ReadIn.congr k (fun j' hj' z hz => ?_) y h
    by_cases hj : j' = j
    · simp only [hj, ↓ reduceIte] at hz ⊢
      exact ⟨Code.ReadIn.congr b (fun j'' hj'' => hJ j'' (.inl hj'')) z hz.1, hz.2⟩
    · simp only [hj, ↓ reduceIte] at hz ⊢
      exact hJ j' (.inr ⟨hj, hj'⟩) z hz
  | .jmp j as, hJ, y, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_left (hJ j rfl y)
  | .cases ⟨_, _, d, ⟨alts⟩⟩, hJ, y, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (Alts.ReadIn.congr alts hJ y)
  | .return x, _, y, h =>
    h
  | .returnValues _ _, _, _, h =>
    h
  | .unreach _, _, _, h =>
    h
  | .sset x _ _ _ _ k _, hJ, y, h
  | .uset x _ _ k _, hJ, y, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (Or.imp_right (Code.ReadIn.congr k hJ y))
  | .oset .., _, _, h
  | .setTag .., _, _, h
  | .inc .., _, _, h
  | .dec .., _, _, h
  | .del .., _, _, h
  | .fun .., _, _, h => by
    simp only [Code.ReadIn] at h

theorem Alts.ReadIn.congr {JL JL' : FVarId → FVarId → Prop}
    : ∀ (alts : List (Alt .impure)),
      (∀ j, Alts.jfv alts j → ∀ z, JL j z → JL' j z)
        → ∀ y, Alts.ReadIn JL alts y → Alts.ReadIn JL' alts y
  | [], _, _, h => h
  | .ctorAlt _ k _ :: alts, hJ, y, h
  | .default k :: alts, hJ, y, h
  | .alt _ _ k _ :: alts, hJ, y, h => by
    simp only [Alts.ReadIn] at h ⊢
    exact h.imp (Code.ReadIn.congr k (fun j hj => hJ j (.inl hj)) y)
      (Alts.ReadIn.congr alts (fun j hj => hJ j (.inr hj)) y)

end

theorem Alts.readIn_iff (JL : FVarId → FVarId → Prop) (alts : List (Alt .impure)) (y : FVarId)
    : Alts.ReadIn JL alts y ↔ ∃ a ∈ alts, Code.ReadIn JL a.getCode y := by
  induction alts with
  | nil => simp [Alts.ReadIn]
  | cons a alts ih => cases a <;> simp [Alts.ReadIn, Alt.getCode, ih]

theorem Code.readIn_cases (JL : FVarId → FVarId → Prop) (cs : Cases .impure) (y : FVarId)
    : Code.ReadIn JL (.cases cs) y ↔ y = cs.discr ∨ ∃ a ∈ cs.alts, Code.ReadIn JL a.getCode y := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.ReadIn, Alts.readIn_iff, Cases.alts, Cases.discr, List.mem_toArray]

mutual

theorem Code.LiveIn.readIn {JL JL' : FVarId → FVarId → Prop} (hJ : ∀ j y, JL j y → JL' j y)
    : ∀ (c : Code .impure) (y : FVarId), Code.LiveIn JL c y → Code.ReadIn JL' c y
  | .let decl k, y, h => by
    simp only [Code.LiveIn, Code.ReadIn] at h ⊢
    exact h.imp_right (And.imp_right (Code.LiveIn.readIn hJ k y))
  | .letValues ps _ args k _, y, h => by
    simp only [Code.LiveIn, Code.ReadIn] at h ⊢
    exact h.imp_right (And.imp_right (Code.LiveIn.readIn hJ k y))
  | .jp ⟨j, _, ps, _, b⟩ k, y, h => by
    simp only [Code.LiveIn, Code.ReadIn] at h ⊢
    refine Code.LiveIn.readIn (fun j' z hz => ?_) k y h
    by_cases hj : j' = j
    · simp only [hj, ↓ reduceIte] at hz ⊢
      exact ⟨Code.LiveIn.readIn hJ b z hz.1, hz.2⟩
    · simp only [hj, ↓ reduceIte] at hz ⊢
      exact hJ j' z hz
  | .jmp j as, y, h => by
    simp only [Code.LiveIn, Code.ReadIn] at h ⊢
    exact h.imp_left (hJ j y)
  | .cases ⟨_, _, d, ⟨alts⟩⟩, y, h => by
    simp only [Code.LiveIn, Code.ReadIn] at h ⊢
    exact h.imp_right (Alts.LiveIn.readIn hJ alts y)
  | .return x, y, h =>
    h
  | .returnValues _ _, _, h =>
    h
  | .unreach _, _, h =>
    h
  | .sset x _ _ _ _ k _, y, h
  | .uset x _ _ k _, y, h => by
    simp only [Code.LiveIn, Code.ReadIn] at h ⊢
    exact h.imp_right (fun h => .inr (Code.LiveIn.readIn hJ k y h))
  | .oset .., _, h
  | .setTag .., _, h
  | .inc .., _, h
  | .dec .., _, h
  | .del .., _, h
  | .fun .., _, h => by
    simp only [Code.LiveIn] at h

theorem Alts.LiveIn.readIn {JL JL' : FVarId → FVarId → Prop} (hJ : ∀ j y, JL j y → JL' j y)
    : ∀ (alts : List (Alt .impure)) (y : FVarId), Alts.LiveIn JL alts y → Alts.ReadIn JL' alts y
  | [], _, h => h
  | .ctorAlt _ k _ :: alts, y, h
  | .default k :: alts, y, h
  | .alt _ _ k _ :: alts, y, h => by
    simp only [Alts.LiveIn, Alts.ReadIn] at h ⊢
    exact h.imp (Code.LiveIn.readIn hJ k y) (Alts.LiveIn.readIn hJ alts y)

end

mutual

/-- `Code.ResetsDead` is antitone in the reads of the join points that the code jumps to. -/
theorem Code.ResetsDead.mono {JL JL' : FVarId → FVarId → Prop}
    : ∀ (c : Code .impure),
      (∀ j, Code.jfv c j → ∀ z, JL' j z → JL j z) → Code.ResetsDead JL c → Code.ResetsDead JL' c
  | .let decl k, hJ, h => by
    simp only [Code.ResetsDead] at h ⊢
    exact ⟨
      fun n y hh hv hr => h.1 n y hh hv (Code.ReadIn.congr k (fun j hj => hJ j hj) y hr),
      Code.ResetsDead.mono k (fun j hj => hJ j hj) h.2
    ⟩
  | .jp ⟨j, _, ps, _, b⟩ k, hJ, h => by
    simp only [Code.ResetsDead] at h ⊢
    refine ⟨
      Code.ResetsDead.mono b (fun j' hj' => hJ j' (.inl hj')) h.1,
      Code.ResetsDead.mono k (fun j' hj' z hz => ?_) h.2
    ⟩
    by_cases hj : j' = j
    · simp only [hj, ↓ reduceIte] at hz ⊢
      exact ⟨Code.ReadIn.congr b (fun j'' hj'' => hJ j'' (.inl hj'')) z hz.1, hz.2⟩
    · simp only [hj, ↓ reduceIte] at hz ⊢
      exact hJ j' (.inr ⟨hj, hj'⟩) z hz
  | .cases ⟨_, _, d, ⟨alts⟩⟩, hJ, h => by
    simp only [Code.ResetsDead] at h ⊢
    exact Alts.ResetsDead.mono alts hJ h
  | .sset x _ _ _ _ k _, hJ, h
  | .uset x _ _ k _, hJ, h
  | .oset _ _ _ k _, hJ, h
  | .setTag _ _ k _, hJ, h
  | .inc _ _ _ _ k _, hJ, h
  | .dec _ _ _ _ _ k _, hJ, h
  | .del _ k _, hJ, h
  | .letValues _ _ _ k _, hJ, h => by
    simp only [Code.ResetsDead] at h ⊢
    exact Code.ResetsDead.mono k (fun j hj => hJ j (by simpa [Code.jfv] using hj)) h
  | .return .., _, _
  | .returnValues .., _, _
  | .unreach .., _, _
  | .jmp .., _, _
  | .fun .., _, _ =>
    trivial

theorem Alts.ResetsDead.mono {JL JL' : FVarId → FVarId → Prop}
    : ∀ (alts : List (Alt .impure)),
      (∀ j, Alts.jfv alts j → ∀ z, JL' j z → JL j z) → Alts.ResetsDead JL alts
        → Alts.ResetsDead JL' alts
  | [], _, h => h
  | .ctorAlt _ k _ :: alts, hJ, h
  | .default k :: alts, hJ, h
  | .alt _ _ k _ :: alts, hJ, h => by
    simp only [Alts.ResetsDead] at h ⊢
    exact ⟨
      Code.ResetsDead.mono k (fun j hj => hJ j (.inl hj)) h.1,
      Alts.ResetsDead.mono alts (fun j hj => hJ j (.inr hj)) h.2
    ⟩

end

theorem Code.ReadIn.congr_iff
    {JL JL' : FVarId → FVarId → Prop} (h : ∀ j z, JL j z ↔ JL' j z) {c : Code .impure} {y : FVarId}
    : Code.ReadIn JL c y ↔ Code.ReadIn JL' c y :=
  ⟨Code.ReadIn.congr c (fun j _ z => (h j z).1) y, Code.ReadIn.congr c (fun j _ z => (h j z).2) y⟩

theorem Alts.resetsDead_iff (JL : FVarId → FVarId → Prop) (alts : List (Alt .impure))
    : Alts.ResetsDead JL alts ↔ ∀ a ∈ alts, Code.ResetsDead JL a.getCode := by
  induction alts with
  | nil => simp [Alts.ResetsDead]
  | cons a alts ih => cases a <;> simp [Alts.ResetsDead, Alt.getCode, ih]

theorem Code.resetsDead_cases (JL : FVarId → FVarId → Prop) (cs : Cases .impure)
    : Code.ResetsDead JL (.cases cs) ↔ ∀ a ∈ cs.alts, Code.ResetsDead JL a.getCode := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.ResetsDead, Alts.resetsDead_iff, Cases.alts, List.mem_toArray]

mutual

theorem Code.resetsDead_of_letValuesNoMemory {JL : FVarId → FVarId → Prop}
    : ∀ {c : Code .impure}, Code.LetValuesNoMemory c → Code.ResetsDead JL c
  | .let decl k, h => ⟨
    fun _ _ _ hv => by have : LetValue.NoMemory decl.value := h.1; rw [hv] at this; exact this.elim,
    Code.resetsDead_of_letValuesNoMemory (c := k) h.2
  ⟩
  | .jp ⟨_, _, _, _, b⟩ k, h => ⟨
    Code.resetsDead_of_letValuesNoMemory (c := b) h.2.1,
    Code.resetsDead_of_letValuesNoMemory (c := k) h.2.2
  ⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.resetsDead_of_letValuesNoMemory (alts := alts) h.2
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h
  | .letValues _ _ _ k _, h =>
    Code.resetsDead_of_letValuesNoMemory (c := k) h.2
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.resetsDead_of_letValuesNoMemory {JL : FVarId → FVarId → Prop}
    : ∀ {alts : List (Alt .impure)}, Alts.LetValuesNoMemory alts → Alts.ResetsDead JL alts
  | [], _ => trivial
  | .ctorAlt _ k _ :: alts, h
  | .default k :: alts, h
  | .alt _ _ k _ :: alts, h => ⟨
    Code.resetsDead_of_letValuesNoMemory (c := k) h.1,
    Alts.resetsDead_of_letValuesNoMemory (alts := alts) h.2
  ⟩

end

/-- Code without `reset`s keeps its `reset` targets dead. -/
theorem Decl.resetsDead_of_preRC {decl : Decl .impure} (h : Decl.PreRC decl)
    : Decl.ResetsDead decl := by
  rw [Decl.preRC_iff] at h
  unfold Decl.ResetsDead
  rcases hv : decl.value with c | e <;> rw [hv] at h
  · exact Code.resetsDead_of_letValuesNoMemory h.2
  · trivial

end Lean.Compiler.LCNF.Sem

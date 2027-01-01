module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Typed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ReadIn
import all Lean.Compiler.LCNF.Basic

/-!
`elimDeadVars` keeps the `reset` targets dead (`Code.ResetsDead`): its output reads fewer variables,
also counting the values that `sset` and `uset` store.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ElimDeadSpec

open Sem

/--
The output of `elimDead` reads fewer variables, counting stored values, given join point
environments that do not read its binders.
-/
theorem Code.ED.readIn
    {c : Code .impure} {s : Used} {c' : Code .impure} {s' : Used} (h : Code.ED c s c' s')
    : ∀ {JL JL' : FVarId → FVarId → Prop},
      Code.Hygienic c → Code.NoRC c → (∀ j z, JL' j z → z ∉ Code.binders c)
        → (∀ j z, JL' j z → JL j z)
        → ∀ y, Code.ReadIn JL' c' y → Code.ReadIn JL c y := by
  induction h using
    Code.ED.rec
      (motive_2 := fun alts _ alts' _ _ =>
        ∀ {JL JL' : FVarId → FVarId → Prop},
          (∀ a ∈ alts, Code.Hygienic a.getCode) → Alts.NoRC alts
            → (∀ j z, JL' j z → z ∉ Alts.binders alts) → (∀ j z, JL' j z → JL j z)
            → ∀ y, Alts.ReadIn JL' alts' y → Alts.ReadIn JL alts y) with
  | letKeep _ _ ih =>
    intro JL JL' hyg hrc hb hJ y h
    exact h.imp id fun ⟨hne, h⟩ =>
      ⟨hne, ih hyg.let_cont hrc.2 (fun j z hz hm => hb j z hz (List.mem_cons_of_mem _ hm)) hJ y h⟩
  | letDrop hk hu _ ih =>
    intro JL JL' hyg hrc hb hJ y h
    refine .inr
      ⟨?_, ih hyg.let_cont hrc.2 (fun j z hz hm => hb j z hz (List.mem_cons_of_mem _ hm)) hJ y h⟩
    rintro rfl
    rcases Code.ReadIn.fv_or _ _ h with h' | ⟨j, -, h'⟩
    · simp [hk.fv_used h'] at hu
    · exact hb j _ h' List.mem_cons_self
  | @jpKeep j _ ps _ b _ _ _ _ b' _ _ _ _ ihk ihb =>
    intro JL JL' hyg hrc hb hJ y h
    have hygb := hyg.jp_value (decl := ⟨j, _, ps, _, b⟩)
    have hbb : ∀ j' z, JL' j' z → z ∉ Code.binders b := fun j' z hz hm =>
      hb j' z hz (binders_jp_value hm)
    refine ihk hyg.jp_cont hrc.2.2
      (JL' := fun j' z =>
        if j' = j then
          Code.ReadIn JL' b' z ∧ z ∉ ps.toList.map (fun p : Param .impure => p.fvarId)
        else
          JL' j' z)
      (fun j' z hz hm => ?_)
      (fun j' z hz => ?_)
      y h
    · by_cases hj : j' = j
      · simp only [hj, ↓ reduceIte] at hz
        rcases Code.ReadIn.fv_or _ z hz.1 with hf | ⟨j'', -, hz'⟩
        · exact hyg.2 z (.inl ((Code.fv_jp _ _ _).2 (.inl ⟨hz.2, (Code.ED.fv ‹_›) z hf⟩)))
            (binders_jp_cont hm)
        · exact hb j'' z hz' (binders_jp_cont hm)
      · simp only [hj, ↓ reduceIte] at hz
        exact hb j' z hz (binders_jp_cont hm)
    · exact jpReads_le hJ (ihb hygb hrc.2.1 hbb hJ) j' z hz
  | @jpDrop j _ ps _ b _ _ _ _ hk hu ih =>
    intro JL JL' hyg hrc hb hJ y h
    have h' : Code.ReadIn (fun j' z => j' ≠ j ∧ JL' j' z) _ y :=
      Code.ReadIn.congr _
        (fun j' hj' z hz => ⟨fun he => by simp [he ▸ hk.jfv_used hj'] at hu, hz⟩)
        y h
    exact ih hyg.jp_cont hrc.2.2
      (fun j' z hz hm => hb j' z hz.2 (binders_jp_cont hm))
      (fun j' z hz => by simp only [hz.1, ↓ reduceIte]; exact hJ j' z hz.2)
      y h'
  | letValues _ ih =>
    intro JL JL' hyg hrc hb hJ y h
    exact h.imp id fun ⟨hn, h⟩ =>
      ⟨hn, ih hyg.letValues_cont hrc.2 (fun j z hz hm => hb j z hz (by simp [Code.binders, hm])) hJ y h⟩
  | returnValues =>
    exact fun _ _ _ _ _ h => h
  | cases _ ih =>
    intro JL JL' hyg hrc hb hJ y h
    exact h.imp id (ih (Alts.Hygienic.cases hyg) hrc.2 hb hJ y)
  | jmp =>
    exact fun _ _ _ hJ _ h => h.imp (hJ _ _) id
  | usetKeep _ _ ih | ssetKeep _ _ ih =>
    exact fun hyg hrc hb hJ y h =>
      h.imp id
        (Or.imp_right (ih (hyg.cont rfl (fun _ h => .inr (.inr h)) fun _ h => h) hrc.2 hb hJ y))
  | usetDrop _ _ ih | ssetDrop _ _ ih =>
    exact fun hyg hrc hb hJ y h =>
      .inr (.inr (ih (hyg.cont rfl (fun _ h => .inr (.inr h)) fun _ h => h) hrc.2 hb hJ y h))
  | osetKeep | osetDrop | setTag | inc | dec | del =>
    exact fun _ hrc => nomatch hrc.root
  | ctor _ _ ihk iha | default _ _ ihk iha =>
    rename_i JL JL' hyg hrc hb hJ y h
    exact h.imp
      (ihk (hyg _ List.mem_cons_self) hrc.1
        (fun j z hz hm => hb j z hz (List.mem_append_left _ hm))
        hJ y)
      (iha
        (fun a ha => hyg a (List.mem_cons_of_mem _ ha))
        hrc.2
        (fun j z hz hm => hb j z hz (List.mem_append_right _ hm))
        hJ y)
  | nil => rename_i h; exact h.elim
  | _ => exact fun _ _ _ _ _ h => h

/-- The `reset` targets of the output of `elimDead` are not read afterwards either. -/
theorem Code.ED.resetsDead
    {c : Code .impure} {s : Used} {c' : Code .impure} {s' : Used} (h : Code.ED c s c' s')
    : ∀ {JL JL' : FVarId → FVarId → Prop},
      Code.Hygienic c → Code.NoRC c → (∀ j z, JL' j z → z ∉ Code.binders c)
        → (∀ j z, JL' j z → JL j z) → Code.ResetsDead JL c
        → Code.ResetsDead JL' c' := by
  induction h using
    Code.ED.rec
      (motive_2 := fun alts _ alts' _ _ =>
        ∀ {JL JL' : FVarId → FVarId → Prop},
          (∀ a ∈ alts, Code.Hygienic a.getCode) → Alts.NoRC alts
            → (∀ j z, JL' j z → z ∉ Alts.binders alts) → (∀ j z, JL' j z → JL j z)
            → Alts.ResetsDead JL alts
            → Alts.ResetsDead JL' alts') with
  | letKeep hk _ ih =>
    intro JL JL' hyg hrc hb hJ h
    have hb' : ∀ j z, JL' j z → z ∉ Code.binders _ := fun j z hz hm =>
      hb j z hz (List.mem_cons_of_mem _ hm)
    simp only [Code.ResetsDead] at h ⊢
    exact ⟨
      fun n y hh hv hr => h.1 n y hh hv (hk.readIn hyg.let_cont hrc.2 hb' hJ y hr),
      ih hyg.let_cont hrc.2 hb' hJ h.2
    ⟩
  | letDrop _ _ _ ih =>
    intro JL JL' hyg hrc hb hJ h
    exact ih hyg.let_cont hrc.2 (fun j z hz hm => hb j z hz (List.mem_cons_of_mem _ hm)) hJ h.2
  | @jpKeep j _ ps _ b _ _ _ _ b' _ _ _ hbd ihk ihb =>
    intro JL JL' hyg hrc hb hJ h
    have hygb := hyg.jp_value (decl := ⟨j, _, ps, _, b⟩)
    have hbb : ∀ j' z, JL' j' z → z ∉ Code.binders b := fun j' z hz hm =>
      hb j' z hz (binders_jp_value hm)
    simp only [Code.ResetsDead] at h ⊢
    refine ⟨
      ihb hygb hrc.2.1 hbb hJ h.1,
      ihk hyg.jp_cont hrc.2.2
        (JL' := fun j' z =>
          if j' = j then
            Code.ReadIn JL' b' z ∧ z ∉ ps.toList.map (fun p : Param .impure => p.fvarId)
          else
            JL' j' z)
        (fun j' z hz hm => ?_)
        (fun j' z hz => ?_)
        h.2
    ⟩
    · by_cases hj : j' = j
      · simp only [hj, ↓ reduceIte] at hz
        rcases Code.ReadIn.fv_or _ z hz.1 with hf | ⟨j'', -, hz'⟩
        · exact hyg.2 z (.inl ((Code.fv_jp _ _ _).2 (.inl ⟨hz.2, hbd.fv z hf⟩)))
            (binders_jp_cont hm)
        · exact hb j'' z hz' (binders_jp_cont hm)
      · simp only [hj, ↓ reduceIte] at hz
        exact hb j' z hz (binders_jp_cont hm)
    · exact jpReads_le hJ (hbd.readIn hygb hrc.2.1 hbb hJ) j' z hz
  | @jpDrop j _ ps _ b _ _ _ _ hk hu ih =>
    intro JL JL' hyg hrc hb hJ h
    simp only [Code.ResetsDead] at h
    refine Code.ResetsDead.mono _
      (fun j' hj' z hz => ?_)
      (ih hyg.jp_cont hrc.2.2
        (JL' := fun j' z => j' ≠ j ∧ JL' j' z)
        (fun j' z hz hm => hb j' z hz.2 (binders_jp_cont hm))
        (fun j' z hz => by simp only [hz.1, ↓ reduceIte]; exact hJ j' z hz.2)
        h.2)
    exact ⟨fun he => by simp [he ▸ hk.jfv_used hj'] at hu, hz⟩
  | letValues _ ih =>
    exact fun hyg hrc hb hJ h =>
      ih hyg.letValues_cont hrc.2 (fun j z hz hm => hb j z hz (by simp [Code.binders, hm])) hJ h
  | returnValues =>
    exact fun _ _ _ _ _ => trivial
  | cases _ ih =>
    exact fun hyg hrc hb hJ h => ih (Alts.Hygienic.cases hyg) hrc.2 hb hJ h
  | usetKeep _ _ ih | ssetKeep _ _ ih | usetDrop _ _ ih | ssetDrop _ _ ih =>
    exact fun hyg hrc hb hJ h =>
      ih (hyg.cont rfl (fun _ h => .inr (.inr h)) fun _ h => h) hrc.2 hb hJ h
  | osetKeep | osetDrop | setTag | inc | dec | del =>
    exact fun _ hrc => nomatch hrc.root
  | ctor _ _ ihk iha | default _ _ ihk iha =>
    rename_i JL JL' hyg hrc hb hJ h
    exact ⟨
      ihk (hyg _ List.mem_cons_self) hrc.1
        (fun j z hz hm => hb j z hz (List.mem_append_left _ hm))
        hJ h.1,
      iha
        (fun a ha => hyg a (List.mem_cons_of_mem _ ha))
        hrc.2
        (fun j z hz hm => hb j z hz (List.mem_append_right _ hm))
        hJ h.2
    ⟩
  | nil => rename_i h; exact h
  | _ => exact fun _ _ _ _ _ => trivial

/-- `elimDeadVars` keeps the `reset` targets dead. -/
theorem Decl.elimDeadVars_resetsDead
    {decl : Decl .impure}
    (hwf : Decl.WF decl) (hrc : ∀ c, decl.value = .code c → Code.NoRC c) (h : Decl.ResetsDead decl)
    : Decl.ResetsDead (ElimDeadSpec.Decl.elimDeadVars decl) := by
  unfold Decl.ResetsDead at h ⊢
  simp only [ElimDeadSpec.Decl.elimDeadVars]
  cases hd : decl.value with
  | code c =>
    simp only [hd] at h
    simp only [DeclValue.mapCode]
    exact (Code.ed_elimDead c _).resetsDead (hwf.hygienic hd) (hrc c hd)
      (fun _ _ h => h.elim)
      (fun _ _ h => h)
      h
  | extern e => simp [DeclValue.mapCode]

end Lean.Compiler.LCNF.ElimDeadSpec

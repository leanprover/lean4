module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Syn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ReadIn
import all Lean.Compiler.LCNF.Basic

/-!
`simpCase` keeps the `reset` targets dead (`Code.ResetsDead`): its output reads fewer variables,
also counting the values that `sset` and `uset` store, and the code of every remaining alternative
is the code of an alternative of the input.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.SimpCaseSpec

open Sem

theorem simplifyCases_readIn
    {JL : FVarId → FVarId → Prop}
    (c : Cases .impure)
    {y : FVarId} (h : Code.ReadIn JL (simplifyCases c) y)
    : Code.ReadIn JL (.cases c) y := by
  rw [Code.readIn_cases]
  rcases simplifyCases_cases c with he | ⟨a, ha, he⟩ | he <;> rw [he] at h
  · simp [Code.ReadIn] at h
  · obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
    exact .inr ⟨a', ha', he' ▸ h⟩
  · rw [Code.readIn_cases, Cases.discr_updateAlts, Cases.alts_updateAlts] at h
    rcases h with h | ⟨a, ha, h⟩
    · exact .inl h
    · obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
      exact .inr ⟨a', ha', he' ▸ h⟩

/-- The code that `simpCase` produces reads fewer variables. -/
theorem Code.SC.readIn {c c' : Code .impure} (h : Code.SC c c')
    : ∀ {JL JL' : FVarId → FVarId → Prop},
      (∀ j y, JL' j y → JL j y) → ∀ y, Code.ReadIn JL' c' y → Code.ReadIn JL c y := by
  induction h using
    Code.SC.rec
      (motive_2 := fun as as' _ =>
        ∀ {JL JL' : FVarId → FVarId → Prop},
          (∀ j y, JL' j y → JL j y) → ∀ y, Alts.ReadIn JL' as' y → Alts.ReadIn JL as y) with
  | cases _ ih => exact fun hJ y h => (simplifyCases_readIn _ h).imp id (ih hJ y)
  | jp _ _ ihb ihk => exact fun hJ y h => ihk (jpReads_le hJ (ihb hJ)) y h
  | let_ _ ih | letValues _ ih => exact fun hJ y h => h.imp_right (And.imp_right (ih hJ y))
  | uset _ ih | sset _ ih => exact fun hJ y h => h.imp_right (Or.imp_right (ih hJ y))
  | oset | setTag | inc | dec | del => exact fun _ _ h => h.elim
  | ret | returnValues | jmp | unreach => exact fun hJ y h => Code.ReadIn.mono hJ _ y h
  | nil => rename_i h; exact h
  | ctor _ _ ihk iha | default _ _ ihk iha => rename_i hJ y h; exact h.imp (ihk hJ y) (iha hJ y)

theorem simplifyCases_resetsDead
    {JL : FVarId → FVarId → Prop} (c : Cases .impure) (h : Code.ResetsDead JL (.cases c))
    : Code.ResetsDead JL (simplifyCases c) :=
  simplifyCases_prop ⟨fun cs => Code.resetsDead_cases JL cs, fun _ => trivial⟩ c h

/-- `simpCase` keeps the `reset` targets dead. -/
theorem Code.SC.resetsDead {c c' : Code .impure} (h : Code.SC c c')
    : ∀ {JL JL' : FVarId → FVarId → Prop},
      (∀ j y, JL' j y → JL j y) → Code.ResetsDead JL c → Code.ResetsDead JL' c' := by
  induction h using
    Code.SC.rec
      (motive_2 := fun as as' _ =>
        ∀ {JL JL' : FVarId → FVarId → Prop},
          (∀ j y, JL' j y → JL j y) → Alts.ResetsDead JL as → Alts.ResetsDead JL' as') with
  | cases _ ih => exact fun hJ h => simplifyCases_resetsDead _ (ih hJ h)
  | jp hb _ ihb ihk => exact fun hJ h => ⟨ihb hJ h.1, ihk (jpReads_le hJ (hb.readIn hJ)) h.2⟩
  | let_ hk ih =>
    exact fun hJ h => ⟨fun n y hh hv hr => h.1 n y hh hv (hk.readIn hJ y hr), ih hJ h.2⟩
  | letValues _ ih | oset _ ih | uset _ ih | sset _ ih | setTag _ ih | inc _ ih | dec _ ih | del _ ih =>
    exact fun hJ h => ih hJ h
  | ret | returnValues | jmp | unreach => exact fun _ _ => True.intro
  | nil => exact True.intro
  | ctor _ _ ihk iha | default _ _ ihk iha => rename_i hJ h; exact ⟨ihk hJ h.1, iha hJ h.2⟩

theorem Decl.simpCase_resetsDead {decl : Decl .impure} (h : Decl.ResetsDead decl)
    : Decl.ResetsDead (SimpCaseSpec.Decl.simpCase decl) := by
  unfold Decl.ResetsDead Decl.simpCase at *
  rcases hv : decl.value with c | e <;> rw [hv] at h <;> simp only [DeclValue.mapCode]
  exact (Code.sc_simpCase c).resetsDead (fun _ _ h => h) h

end Lean.Compiler.LCNF.SimpCaseSpec

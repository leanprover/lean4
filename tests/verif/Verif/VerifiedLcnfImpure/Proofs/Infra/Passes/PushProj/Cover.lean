module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Code
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Syn

/-!
`pushProj` keeps `Code.CtorsCovered`, also under the renaming of internalization.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec

open Sem InternalizeSpec Refine

/-! ## Coverage under renaming -/

theorem Code.Renames.setsAfter
    (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    {x : FVarId} (hs : Code.SetsFollow (some x) c₁)
    : Code.setsAfter (σ x) c₂ = Code.setsAfter x c₁ := by
  induction h using Code.Renames.induction <;> grind [coverage]

theorem Code.Renames.ctors
    (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    {o : Option FVarId} (hs : Code.SetsFollow o c₁)
    (hc : Code.CtorsCovered c₁)
    : Code.CtorsCovered c₂ := by
  induction h using Code.Renames.induction generalizing o with
  | let_ σ d₁ k₁ d₂ k₂ _ _ _ hv hk ih =>
    rw [Code.setsFollow_let] at hs
    rw [Code.ctorsCovered_let] at hc ⊢
    refine ⟨?_, ih hs hc.2⟩
    have h0 := hc.1
    revert h0 hs
    rw [hv]
    cases d₁.value <;> simp only [LetValue.rename] <;> first | (intro; intro; trivial) | skip
    rename_i info as hh
    intro hs h0
    simp only [LetValue.setsTarget] at hs
    have := Code.Renames.setsAfter k₁ k₂ _ hk hs
    rw [Ren.set_same] at this
    unfold ObjSetsCover at h0 ⊢
    rw [this]
    exact h0
  | _ =>
    grind [coverage, Code.setsFollow_jp, Code.ctorsCovered_jp, Code.setsFollow_cases,
      Code.ctorsCovered_cases]

/-- `pushProj` keeps `Decl.CtorsCovered`. -/
theorem Rel.cover
    {sinkPaps : Bool} {d d' : Decl .impure}
    (hwf : Decl.WF d) (htc : Decl.TypesClosed d) (hr : Rel sinkPaps d d') (hsf : Decl.SetsFollow d)
    : Decl.CtorsCovered d → Decl.CtorsCovered d' := by
  unfold Decl.CtorsCovered
  unfold Decl.SetsFollow at hsf
  rcases hv : d.value with c | e
  · rw [hv] at hsf
    obtain ⟨c', hv', hr'⟩ := hr.code (Decl.value_pushProj_code hv)
    rw [hv']
    have href := Code.pushProj_preserves (sinkPaps := sinkPaps) (hwf.hygienic hv) (htc.code hv)
    exact fun hc => Code.Renames.ctors _ _ _ hr' (href.follow _ hsf) (href.ctors _ hsf hc)
  · rw [hr.extern (Decl.value_pushProj_extern hv)]
    exact id

end Lean.Compiler.LCNF.PushProjSpec

module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.UnboxResults.Pass
import all Lean.Compiler.LCNF.Basic

/-!
Well-formedness preservation for `unboxResults`: from `Code.UR` / `Decl.UR`, proves binder
uniqueness (`Nodup`), free-variable and join-point-variable closedness (`Code.fv`, `Code.jfv`),
`Code.CasesWF`, `Decl.WF`, and `Decls.WF`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.UnboxResultsSpec

open Sem InternalizeSpec ImpureType

/-! ## Helper lemmas on `zeroCtorSizes` and `Alts.UR` -/

theorem fv_zeroCtorSizes {y : FVarId} : ∀ {alts : List (Alt .impure)},
    Alts.fv (zeroCtorSizes alts) y ↔ Alts.fv alts y
  | [] => Iff.rfl
  | .ctorAlt _ _ _ :: alts => by simp [zeroCtorSizes, Alts.fv, fv_zeroCtorSizes]
  | .default _ :: alts => by simp [zeroCtorSizes, Alts.fv, fv_zeroCtorSizes]
  | .alt _ _ _ hh :: _ => nomatch hh

theorem jfv_zeroCtorSizes {j : FVarId} : ∀ {alts : List (Alt .impure)},
    Alts.jfv (zeroCtorSizes alts) j ↔ Alts.jfv alts j
  | [] => Iff.rfl
  | .ctorAlt _ _ _ :: alts => by simp [zeroCtorSizes, Alts.jfv, jfv_zeroCtorSizes]
  | .default _ :: alts => by simp [zeroCtorSizes, Alts.jfv, jfv_zeroCtorSizes]
  | .alt _ _ _ hh :: _ => nomatch hh

theorem ctorIdx?_zeroCtorSizes : ∀ alts : List (Alt .impure),
    (zeroCtorSizes alts).filterMap Alt.ctorIdx? = alts.filterMap Alt.ctorIdx?
  | [] => rfl
  | .ctorAlt _ _ _ :: alts => by simp [zeroCtorSizes, Alt.ctorIdx?, ctorIdx?_zeroCtorSizes alts]
  | .default _ :: alts => by simp [zeroCtorSizes, List.filterMap_cons, Alt.ctorIdx?, ctorIdx?_zeroCtorSizes alts]
  | .alt _ _ _ hh :: _ => nomatch hh

theorem defaults_zeroCtorSizes (p : Alt .impure → Bool)
    (hctor : ∀ i k hh, p (.ctorAlt i k hh) = false) (hdef : ∀ k, p (.default k) = true)
    : ∀ alts : List (Alt .impure),
      ((zeroCtorSizes alts).filter p).length = (alts.filter p).length
  | [] => rfl
  | .ctorAlt _ _ _ :: alts => by simp [zeroCtorSizes, hctor, defaults_zeroCtorSizes p hctor hdef alts]
  | .default _ :: alts => by simp [zeroCtorSizes, hdef, defaults_zeroCtorSizes p hctor hdef alts]
  | .alt _ _ _ hh :: _ => nomatch hh

theorem casesWF_zeroCtorSizes : ∀ {alts : List (Alt .impure)},
    Alts.CasesWF (zeroCtorSizes alts) ↔ Alts.CasesWF alts
  | [] => Iff.rfl
  | .ctorAlt _ _ _ :: alts => by simp [zeroCtorSizes, Alts.all_cons, Alt.getCode, casesWF_zeroCtorSizes]
  | .default _ :: alts => by simp [zeroCtorSizes, Alts.all_cons, Alt.getCode, casesWF_zeroCtorSizes]
  | .alt _ _ _ hh :: _ => nomatch hh

theorem Alts.UR.ctorIdx?_eq
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {as as' : List (Alt .impure)}
    (h : Alts.UR rls result? calls res σ g g' as as')
    : as'.filterMap Alt.ctorIdx? = as.filterMap Alt.ctorIdx? := by
  induction h using Alts.UR.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | nil => rfl
  | ctor _ _ _ iha => simp [Alt.ctorIdx?, iha]
  | default _ _ _ iha => simp [List.filterMap_cons, Alt.ctorIdx?, iha]
  | _ => trivial

theorem Alts.UR.defaults_eq
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {as as' : List (Alt .impure)}
    (p : Alt .impure → Bool)
    (hctor : ∀ i k hh, p (.ctorAlt i k hh) = false) (hdef : ∀ k, p (.default k) = true)
    (h : Alts.UR rls result? calls res σ g g' as as')
    : (as'.filter p).length = (as.filter p).length := by
  induction h using Alts.UR.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | nil => rfl
  | ctor _ _ _ iha => simp [hctor, iha]
  | default _ _ _ iha => simp [hdef, iha]
  | _ => trivial

theorem Alts.UR.binders_sub
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {as as' : List (Alt .impure)}
    (h : Alts.UR rls result? calls res σ g g' as as')
    : ∀ x ∈ Alts.binders as', x ∈ Alts.binders as ∨ GenRange g g' x := by
  induction h using Alts.UR.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | nil => intro _ hx; cases hx
  | ctor hk has _ iha | default hk has _ iha =>
    intro x hx
    rw [Alts.binders_cons, Alt.getCode, List.mem_append] at hx ⊢
    rcases hx with hxk | hxa
    · exact (hk.binders_sub x hxk).imp .inl fun hgr => hgr.of_le (NGLe.refl _) has.ngle.2
    · exact (iha x hxa).imp .inr fun hgr => hgr.of_le hk.ngle (Nat.le_refl _)
  | _ => trivial

/-! ## Binder uniqueness -/

theorem Code.UR.binders_nodup
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c')
    (hnd : (Code.binders c).Nodup) (hng : NGFresh g (Code.binders c))
    : (Code.binders c').Nodup := by
  induction h using Code.UR.rec
      (motive_2 := fun _ _ g g' as as' _ =>
        (Alts.binders as).Nodup → NGFresh g (Alts.binders as) → (Alts.binders as').Nodup) with
  | ctorRet => simp [Code.binders]
  | @fapUnbox _ _ g g₁ g' decl _ _ k _ ps k' _ _ _ _ _ _ _ _ hfr _ hk ih =>
    simp only [Code.binders, List.nodup_cons] at hnd
    have hng_k : NGFresh g (Code.binders k) := hng.sub fun _ hx => List.mem_cons_of_mem _ hx
    rw [Code.binders, List.nodup_append]
    refine ⟨hfr.2.2.1, ih hnd.2 (hng_k.mono hfr.ngle), fun a ha b hb he => ?_⟩
    subst he
    have hgr := hfr.genRange ha
    rcases hk.binders_sub a hb with hk' | hgr'
    · exact hng_k.not_genFrom hk' hgr.genFrom
    · exact hgr.not_gen hgr'
  | oprojDrop _ _ _ _ _ ih =>
    simp only [Code.binders, List.nodup_cons] at hnd
    exact ih hnd.2 (hng.sub fun _ hx => List.mem_cons_of_mem _ hx)
  | @letKeep _ _ g g' decl k k' _ _ hk ih =>
    simp only [Code.binders, List.nodup_cons] at hnd ⊢
    have hng_k : NGFresh g (Code.binders k) := hng.sub fun _ hx => List.mem_cons_of_mem _ hx
    refine ⟨fun hm => ?_, ih hnd.2 hng_k⟩
    rcases hk.binders_sub decl.fvarId hm with hk' | hgr
    · exact hnd.1 hk'
    · exact hng.not_genFrom List.mem_cons_self hgr.genFrom
  | retUnbox | retKeep | jmp | unreach => exact List.nodup_nil
  | nil => exact List.nodup_nil
  | casesUnbox _ _ _ ih =>
    simpa [Code.binders, binders_zeroCtorSizes] using ih hnd hng
  | casesKeep _ _ ih => exact ih hnd hng
  | @jp _ _ g g₁ g' j bn ps ty b b' k k' hb hk ihb ihk =>
    simp only [Code.binders, List.nodup_append, List.nodup_cons] at hnd ⊢
    obtain ⟨⟨⟨hjP, hndP⟩, hndB, hPB⟩, hndK, hBK⟩ := hnd
    have hng_b : NGFresh g (Code.binders b) := hng.sub fun _ hx => by simp [Code.binders, hx]
    have hng_k : NGFresh g (Code.binders k) := hng.sub fun _ hx => by simp [Code.binders, hx]
    refine ⟨⟨⟨hjP, hndP⟩, ihb hndB hng_b, fun a ha b₁ hb₁ he => ?_⟩,
      ihk hndK (hng_k.mono hb.ngle), fun a ha c₁ hc₁ he => ?_⟩
    · subst he
      rcases hb.binders_sub a hb₁ with hb'' | hgr
      · exact hPB a ha a hb'' rfl
      · exact hng.not_genFrom (by rw [Code.binders, List.mem_append, List.mem_append]; exact .inl (.inl ha)) hgr.genFrom
    · subst he
      rcases List.mem_append.1 ha with hjp | hb₁
      · rcases hk.binders_sub a hc₁ with hk' | hgr
        · exact hBK a (List.mem_append_left _ hjp) a hk' rfl
        · exact hng.not_genRange hb.ngle (by rw [Code.binders, List.mem_append, List.mem_append]; exact .inl (.inl hjp)) hgr
      · rcases hb.binders_sub a hb₁ with hb'' | hgr₁ <;> rcases hk.binders_sub a hc₁ with hk' | hgr₂
        · exact hBK a (List.mem_append_right _ hb'') a hk' rfl
        · exact hng.not_genRange hb.ngle (by simp [Code.binders, hb'']) hgr₂
        · exact hng_k.not_genFrom hk' hgr₁.genFrom
        · exact hgr₁.not_gen hgr₂
  | uset _ _ _ ih | sset _ _ _ ih => exact ih hnd hng
  | @ctor _ _ g g₁ g' info k k' hh as as' hk has ihk iha
  | @default _ _ g g₁ g' k k' as as' hk has ihk iha =>
    rename_i hndA hngA
    rw [Alts.binders_cons, Alt.getCode, List.nodup_append] at hndA ⊢
    have hng_k : NGFresh g (Code.binders k) := hngA.sub fun _ hx => by simp [Alts.binders_cons, Alt.getCode, hx]
    have hng_as : NGFresh g (Alts.binders as) := hngA.sub fun _ hx => by simp [Alts.binders_cons, Alt.getCode, hx]
    refine ⟨ihk hndA.1 hng_k, iha hndA.2.1 (hng_as.mono hk.ngle), fun a ha b hb he => ?_⟩
    subst he
    rcases hk.binders_sub a ha with hk' | hgr₁ <;> rcases has.binders_sub a hb with has' | hgr₂
    · exact hndA.2.2 a hk' a has' rfl
    · exact hngA.not_genRange hk.ngle (by simp [Alts.binders_cons, Alt.getCode, hk']) hgr₂
    · exact hng_as.not_genFrom has' hgr₁.genFrom
    · exact hgr₁.not_gen hgr₂

/-! ## Free variables and join point variables -/

theorem Code.UR.jfv_sub
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c')
    : ∀ j, Code.jfv c' j → Code.jfv c j := by
  induction h using Code.UR.rec
      (motive_2 := fun _ _ _ _ as as' _ => ∀ j, Alts.jfv as' j → Alts.jfv as j) with
  | ctorRet | retUnbox | retKeep | unreach => intro _ hj; simp [Code.jfv] at hj
  | fapUnbox _ _ _ _ _ _ _ _ _ _ ih | oprojDrop _ _ _ _ _ ih | letKeep _ _ _ ih
  | uset _ _ _ ih | sset _ _ _ ih | casesKeep _ _ ih => exact ih
  | casesUnbox _ _ _ ih => intro j hj; exact ih j (jfv_zeroCtorSizes.1 hj)
  | jp _ _ ihb ihk =>
    intro j hj
    rcases hj with hb | ⟨hne, hk⟩
    · exact .inl (ihb j hb)
    · exact .inr ⟨hne, ihk j hk⟩
  | jmp => intro _ hj; exact hj
  | nil => rename_i j hj; exact hj
  | ctor _ _ ihk iha | default _ _ ihk iha =>
    rename_i j hj
    rcases hj with hk | ha
    · exact .inl (ihk j hk)
    · exact .inr (iha j ha)

/-- Free variables of `c'` satisfy any predicate `P` holding on `ran(res)` and `σ` applied to `Code.fv c`. -/
theorem Code.UR.fv_prop
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c')
    (hnd : (Code.binders c).Nodup)
    (hsz : ∀ x rl ps, res x = some (rl, ps) → ps.size = rl.numObjs + 1)
    (hσ_bind : ∀ x ∈ Code.binders c, σ x = x)
    (P : FVarId → Prop)
    (hresP : ∀ x rl ps p, res x = some (rl, ps) → p ∈ ps.toList → P p.fvarId)
    (hσP : ∀ x, Code.fv c x → res x = none → P (σ x))
    : ∀ y, Code.fv c' y → P y := by
  induction h using Code.UR.rec
      (motive_2 := fun res σ _ _ as as' _ =>
        (Alts.binders as).Nodup →
        (∀ x rl ps, res x = some (rl, ps) → ps.size = rl.numObjs + 1) →
        (∀ x ∈ Alts.binders as, σ x = x) →
        ∀ P : FVarId → Prop,
          (∀ x rl ps p, res x = some (rl, ps) → p ∈ ps.toList → P p.fvarId) →
          (∀ x, Alts.fv as x → res x = none → P (σ x)) →
          ∀ y, Alts.fv as' y → P y)
      generalizing P with
  | @ctorRet res σ _ _ decl i args k _ tag _ hv _ _ _ _ htag_val _ hno =>
    intro y hy
    simp only [Code.fv, htag_val, LetValue.fv, false_or, Array.mem_push, mem_map_substArg_iff] at hy
    rcases hy with ⟨hne, ⟨x, hx, rfl⟩ | heq⟩
    · exact hσP x (.inl (by rw [hv]; exact hx)) (hno x hx)
    · cases heq; exact absurd rfl hne
  | @fapUnbox res σ _ _ _ decl f args k layout ps k' _ hv _ _ _ _ hps_ty _ _ hno _ ih =>
    intro y hy
    simp only [Code.binders, List.nodup_cons] at hnd
    simp only [Code.fv, mem_map_substArg_iff] at hy
    rcases hy with ⟨x, hx, rfl⟩ | ⟨hnp, hyk⟩
    · exact hσP x (.inl (by rw [hv]; exact hx)) (hno x hx)
    · have hps_sz : ps.size = layout.numObjs + 1 := by
        have := congrArg List.length hps_ty
        simp only [List.length_map, Array.length_toList] at this
        rw [this, resultLayout_types_size]
      have hres' := ih hnd.2
        (fun x rl ps' hx => by
          by_cases he : x = decl.fvarId
          · subst he; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hx
            rcases hx with ⟨rfl, rfl⟩; exact hps_sz
          · simp only [he, ↓reduceIte] at hx; exact hsz x rl ps' hx)
        (fun x hx => hσ_bind x (List.mem_cons_of_mem _ hx))
        (fun z => P z ∨ z ∈ ps.toList.map (·.fvarId))
        (fun x rl ps' p hx hp => by
          by_cases he : x = decl.fvarId
          · subst he; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hx
            rcases hx with ⟨rfl, rfl⟩; exact .inr (List.mem_map_of_mem hp)
          · simp only [he, ↓reduceIte] at hx; exact .inl (hresP x rl ps' p hx hp))
        (fun x hx hnone => by
          by_cases he : x = decl.fvarId
          · subst he; simp at hnone
          · simp only [he, ↓reduceIte] at hnone
            exact .inl (hσP x (.inr ⟨he, hx⟩) hnone))
        y hyk
      exact hres'.resolve_right hnp
  | @oprojDrop res σ _ _ decl i x k layout ps k' _ _ hres_x hi hsize _ ih =>
    intro y hy
    simp only [Code.binders, List.nodup_cons] at hnd
    have hpi_mem : ps[i]! ∈ ps.toList := by
      have hi' : i < ps.size := by omega
      rw [getElem!_pos ps i hi']
      exact Array.getElem_mem_toList hi'
    refine ih hnd.2 hsz (fun z hz => by
        have hne : z ≠ decl.fvarId := fun he => hnd.1 (he ▸ hz)
        simp only [hne, ↓reduceIte]
        exact hσ_bind z (List.mem_cons_of_mem _ hz))
      P hresP (fun z hz hnone => ?_) y hy
    by_cases he : z = decl.fvarId
    · subst he; simp only [↓reduceIte]; exact hresP x layout ps ps[i]! hres_x hpi_mem
    · simp only [he, ↓reduceIte]; exact hσP z (.inr ⟨he, hz⟩) hnone
  | @letKeep res σ _ _ decl k k' _ hno _ ih =>
    intro y hy
    simp only [Code.binders, List.nodup_cons] at hnd
    simp only [Code.fv, fv_substLetValue_iff] at hy
    rcases hy with ⟨x, hx, rfl⟩ | ⟨hne, hyk⟩
    · exact hσP x (.inl hx) (hno x hx)
    · have hres' := ih hnd.2 hsz (fun z hz => hσ_bind z (List.mem_cons_of_mem _ hz))
        (fun z => P z ∨ z = decl.fvarId)
        (fun x rl ps p hx hp => .inl (hresP x rl ps p hx hp))
        (fun z hz hnone => by
          by_cases he : z = decl.fvarId
          · subst he; rw [hσ_bind decl.fvarId List.mem_cons_self]; exact .inr rfl
          · exact .inl (hσP z (.inr ⟨he, hz⟩) hnone))
        y hyk
      exact hres'.resolve_right hne
  | @retUnbox res σ _ x layout ps hres_x _ =>
    intro y hy
    simp only [Code.fv, Array.mem_map] at hy
    obtain ⟨p, hp, heq⟩ := hy
    cases heq
    exact hresP x layout ps p hres_x (Array.mem_def.1 hp)
  | @retKeep res σ _ x hno =>
    intro y hy
    simp only [Code.fv] at hy
    subst hy
    exact hσP x rfl hno
  | @casesUnbox res σ _ _ tn rt d alts alts' layout ps hres_d _ _ ih =>
    intro y hy
    simp only [Code.fv] at hy
    rcases hy with rfl | hy
    · have hps_sz := hsz d layout ps hres_d
      have hbt : ps.back! = ps[ps.size - 1]'(by omega) := by
        simp [Array.back!, getElem!_pos ps (ps.size - 1) (by omega)]
      have hback_mem : ps.back! ∈ ps.toList := by
        rw [hbt]; exact Array.getElem_mem_toList (by omega)
      exact hresP d layout ps ps.back! hres_d hback_mem
    · exact ih hnd hsz hσ_bind P hresP (fun x hx => hσP x (.inr hx)) y (fv_zeroCtorSizes.1 hy)
  | @casesKeep res σ _ _ tn rt d alts alts' hno _ ih =>
    intro y hy
    simp only [Code.fv] at hy
    rcases hy with rfl | hy
    · exact hσP d (.inl rfl) hno
    · exact ih hnd hsz hσ_bind P hresP (fun x hx => hσP x (.inr hx)) y hy
  | @jp res σ _ _ _ j bn ps ty b b' k k' _ _ ihb ihk =>
    intro y hy
    simp only [Code.binders, List.nodup_append, List.nodup_cons] at hnd
    obtain ⟨⟨⟨_, _⟩, hndB, _⟩, hndK, _⟩ := hnd
    rcases hy with ⟨hnp, hyb⟩ | hyk
    · have hres' := ihb hndB hsz (fun z hz => hσ_bind z (by simp [Code.binders, hz]))
        (fun z => P z ∨ z ∈ ps.toList.map (·.fvarId))
        (fun x rl ps' p hx hp => .inl (hresP x rl ps' p hx hp))
        (fun z hz hnone => by
          by_cases hp : z ∈ ps.toList.map (·.fvarId)
          · rw [hσ_bind z (by simp [Code.binders, hp])]; exact .inr hp
          · exact .inl (hσP z (.inl ⟨hp, hz⟩) hnone))
        y hyb
      exact hres'.resolve_right hnp
    · exact ihk hndK hsz (fun z hz => hσ_bind z (by simp [Code.binders, hz]))
        P hresP (fun z hz => hσP z (.inr hz)) y hyk
  | @uset res σ _ _ x _ y _ _ _ hx hy _ ih =>
    intro z hz
    rcases hz with rfl | rfl | hzk
    · exact hσP x (.inl rfl) hx
    · exact hσP y (.inr (.inl rfl)) hy
    · exact ih hnd hsz hσ_bind P hresP (fun w hw => hσP w (.inr (.inr hw))) z hzk
  | @sset res σ _ _ x _ _ y _ _ _ _ hx hy _ ih =>
    intro z hz
    rcases hz with rfl | rfl | hzk
    · exact hσP x (.inl rfl) hx
    · exact hσP y (.inr (.inl rfl)) hy
    · exact ih hnd hsz hσ_bind P hresP (fun w hw => hσP w (.inr (.inr hw))) z hzk
  | @jmp res σ _ j args hno =>
    intro y hy
    simp only [Code.fv, mem_map_substArg_iff] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hσP x hx (hno x hx)
  | unreach => intro _ hy; exact hy.elim
  | nil => rename_i hndA hszA hσA P hresP hσP y hy; exact hy.elim
  | ctor _ _ ihk iha | default _ _ ihk iha =>
    rename_i hndA hszA hσA P hresP hσP y hy
    rw [Alts.binders_cons, Alt.getCode, List.nodup_append] at hndA
    rcases hy with hyk | hya
    · exact ihk hndA.1 hszA (fun z hz => hσA z (by simp [Alts.binders_cons, Alt.getCode, hz]))
        P hresP (fun z hz => hσP z (.inl hz)) y hyk
    · exact iha hndA.2.1 hszA (fun z hz => hσA z (by simp [Alts.binders_cons, Alt.getCode, hz]))
        P hresP (fun z hz => hσP z (.inr hz)) y hya

theorem Code.UR.fv_top
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls (fun _ => none) id g g' c c')
    (hnd : (Code.binders c).Nodup)
    : ∀ y, Code.fv c' y → Code.fv c y :=
  h.fv_prop hnd (by simp) (fun _ _ => rfl) (Code.fv c) (by simp) (fun _ hx _ => hx)

/-! ## Well-formed `cases` -/

theorem Code.UR.casesWF
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c') (hwf : Code.CasesWF c)
    : Code.CasesWF c' := by
  induction h using Code.UR.rec
      (motive_2 := fun _ _ _ _ as as' _ => Alts.CasesWF as → Alts.CasesWF as') with
  | ctorRet | retUnbox | retKeep | jmp | unreach => trivial
  | fapUnbox _ _ _ _ _ _ _ _ _ _ ih => exact ⟨trivial, ih hwf.2⟩
  | oprojDrop _ _ _ _ _ ih => exact ih hwf.2
  | letKeep _ _ _ ih => exact ⟨trivial, ih hwf.2⟩
  | @casesUnbox _ _ _ _ tn rt d alts alts' _ ps _ _ halts ih =>
    have hhead := (Head.casesWF_cases tn rt d alts).1 hwf.1
    refine ⟨(Head.casesWF_cases ``UInt8 rt ps.back!.fvarId (zeroCtorSizes alts')).2 ⟨?_, ?_⟩,
      casesWF_zeroCtorSizes.2 (ih hwf.2)⟩
    · simp only [CtorsNodup, ctorIdx?_zeroCtorSizes, halts.ctorIdx?_eq]
      exact hhead.1
    · unfold DefaultsAtMostOne
      rw [defaults_zeroCtorSizes _ (fun _ _ _ => rfl) (fun _ => rfl),
          halts.defaults_eq _ (fun _ _ _ => rfl) (fun _ => rfl)]
      exact hhead.2
  | @casesKeep _ _ _ _ tn rt d alts alts' _ halts ih =>
    have hhead := (Head.casesWF_cases tn rt d alts).1 hwf.1
    refine ⟨(Head.casesWF_cases tn rt (σ d) alts').2 ⟨?_, ?_⟩, ih hwf.2⟩
    · simp only [CtorsNodup, halts.ctorIdx?_eq]; exact hhead.1
    · unfold DefaultsAtMostOne
      rw [halts.defaults_eq _ (fun _ _ _ => rfl) (fun _ => rfl)]
      exact hhead.2
  | jp _ _ ihb ihk => exact ⟨trivial, ihb hwf.2.1, ihk hwf.2.2⟩
  | uset _ _ _ ih | sset _ _ _ ih => exact ⟨trivial, ih hwf.2⟩
  | nil => trivial
  | ctor _ _ ihk iha | default _ _ ihk iha =>
    rename_i hwfA
    exact ⟨ihk hwfA.1, iha hwfA.2⟩

/-! ## Declaration-level and array-level well-formedness -/

theorem Decl.UR.wf
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d') (hwf : Decl.WF d) (hng : NGenFresh g d)
    : Decl.WF d' := by
  have hp_eq : Decl.paramIds d' = Decl.paramIds d := by
    unfold Decl.paramIds; rw [h.params_eq]
  rcases hd' : d'.value with c' | e'
  · obtain ⟨c, calls, g₁, g₂, hd, hle₁, hle₂, hur⟩ := h.code_right hd'
    have hnd_d := hwf.uniqueBinders
    unfold Decl.UniqueBinders at hnd_d
    rw [hd] at hnd_d
    dsimp only at hnd_d
    rw [List.nodup_append] at hnd_d
    have hng_c : NGFresh g₁ (Code.binders c) :=
      (NGFresh.sub (L := Decl.vars d) hng fun x hx => by simp [Decl.vars, hd, hx]).mono hle₁
    have hnd_c' : (Code.binders c').Nodup :=
      hur.elim (fun hr => hr.binders_nodup hnd_d.2.1 hng_c) (fun hr => hr.binders_nodup hnd_d.2.1 hng_c)
    have hsub_c' : ∀ x ∈ Code.binders c', x ∈ Code.binders c ∨ GenRange g₁ g₂ x :=
      hur.elim (fun hr => hr.binders_sub) (fun hr => hr.binders_sub)
    refine ⟨?_, ?_, ?_⟩
    · unfold Decl.UniqueBinders
      rw [hd', hp_eq]
      dsimp only
      rw [List.nodup_append]
      refine ⟨hnd_d.1, hnd_c', fun a ha b hb he => ?_⟩
      subst he
      rcases hsub_c' a hb with hc | hgr
      · exact hnd_d.2.2 a ha a hc rfl
      · exact NGenFresh.not_genRange hng hle₁ (by simp [Decl.vars, ha]) hgr
    · have hcl := hwf.closed
      unfold Decl.Closed at hcl ⊢
      rw [hd] at hcl; rw [hd', hp_eq]
      refine ⟨fun y hy => hcl.1 y (hur.elim (fun hr => hr.fv_top hnd_d.2.1 y hy)
          (fun hr => hr.fv_top hnd_d.2.1 y hy)),
        fun j hj => hcl.2 j (hur.elim (fun hr => hr.jfv_sub j hj) (fun hr => hr.jfv_sub j hj))⟩
    · have hcwf := hwf.casesWF
      unfold Decl.CasesWF Decl.AllH Decl.All at hcwf ⊢
      rw [hd] at hcwf; rw [hd']
      exact hur.elim (fun hr => hr.casesWF hcwf) (fun hr => hr.casesWF hcwf)
  · rcases hd : d.value with c | e
    · obtain ⟨c', _, _, _, hv', _⟩ := h.code c hd
      rw [hd'] at hv'; cases hv'
    · refine ⟨?_, ?_, ?_⟩
      · have hnd_d := hwf.uniqueBinders
        unfold Decl.UniqueBinders at hnd_d ⊢
        rw [hd] at hnd_d; rw [hd', hp_eq]; exact hnd_d
      · unfold Decl.Closed; rw [hd']; trivial
      · unfold Decl.CasesWF Decl.AllH Decl.All; rw [hd']; trivial

private theorem listRel_map_name {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator}
    : ∀ {xs ys : List (Decl .impure)},
      AlphaEqv.ListRel (fun d d' => Decl.UR rls g g' d d') xs ys →
      ys.map (·.name) = xs.map (·.name)
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨hr, hrs⟩ => by simp [hr.name_eq, listRel_map_name hrs]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem decls_ur_wf
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator}
    {ds ds' : Array (Decl .impure)}
    (hwf : Decls.WF ds) (hng : ∀ d ∈ ds, NGenFresh g d)
    (hrel : AlphaEqv.ListRel (fun d d' => Decl.UR rls g g' d d') ds.toList ds'.toList)
    : Decls.WF ds' := by
  refine ⟨?_, fun d' hd' => ?_⟩
  · rw [listRel_map_name hrel]
    exact hwf.namesNodup
  · obtain ⟨d, hd, hr⟩ := AlphaEqv.ListRel.exists_of_mem_right hrel (Array.mem_toList_iff.2 hd')
    have hd_arr : d ∈ ds := Array.mem_toList_iff.1 hd
    exact hr.wf (hwf.decls d hd_arr) (hng d hd_arr)

end Lean.Compiler.LCNF.UnboxResultsSpec

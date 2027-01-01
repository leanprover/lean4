module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.UnboxResults.WF
public import Lean.Compiler.LCNF.Semantics.ToImpureOk
import all Lean.Compiler.LCNF.Basic
import all Lean.Expr

/-!
Syntactic invariant preservation for `unboxResults`: from `Code.UR` / `Decl.UR`, proves `Decl.PreRC`,
`Code.Refs`, `Decl.ImpureTypesKnown`, `Decl.CasesImpureTypesKnown`, `Decl.CasesOk CasesObjTy`,
`Decl.CtorArity` and `Decl.CtorsCovered`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.UnboxResultsSpec

open Sem InternalizeSpec ImpureType

/-! ## Helper lemmas on `ImpureType` and `zeroCtorSizes` -/

theorem knownImpureTy_tobject : KnownImpureTy ImpureType.tobject := by
  simp [KnownImpureTy, ImpureType.tobject]

theorem knownImpureTy_uint8 : KnownImpureTy ImpureType.uint8 := by
  simp [KnownImpureTy, ImpureType.uint8, ScalarTy.ofExpr?]

theorem knownImpureTy_mkConst_uint8 : KnownImpureTy (mkConst ``UInt8) := by
  simpa [mkConst, ImpureType.uint8] using knownImpureTy_uint8

theorem resultLayout_types_known (rl : ResultLayout)
    : ∀ ty ∈ rl.types.toList, KnownImpureTy ty := by
  intro ty hty
  simp only [ResultLayout.types, Array.toList_push, Array.toList_replicate,
    List.mem_append, List.mem_replicate, List.mem_singleton] at hty
  rcases hty with ⟨_, rfl⟩ | rfl
  · exact knownImpureTy_tobject
  · exact knownImpureTy_uint8

theorem allH_zeroCtorSizes {P : Head → Prop} : ∀ {alts : List (Alt .impure)},
    Alts.AllH P (zeroCtorSizes alts) ↔ Alts.AllH P alts
  | [] => Iff.rfl
  | .ctorAlt _ _ _ :: alts => by simp [zeroCtorSizes, Alts.all_cons, Alt.getCode, allH_zeroCtorSizes]
  | .default _ :: alts => by simp [zeroCtorSizes, Alts.all_cons, Alt.getCode, allH_zeroCtorSizes]
  | .alt _ _ _ hh :: _ => nomatch hh

theorem refs_zeroCtorSizes {f : Name} : ∀ {alts : List (Alt .impure)},
    Alts.Refs (zeroCtorSizes alts) f ↔ Alts.Refs alts f
  | [] => Iff.rfl
  | .ctorAlt _ _ _ :: alts => by simp [zeroCtorSizes, Alts.Refs, refs_zeroCtorSizes]
  | .default _ :: alts => by simp [zeroCtorSizes, Alts.Refs, refs_zeroCtorSizes]
  | .alt _ _ _ hh :: _ => nomatch hh

theorem ctorsCovered_zeroCtorSizes : ∀ {alts : List (Alt .impure)},
    Alts.CtorsCovered (zeroCtorSizes alts) ↔ Alts.CtorsCovered alts
  | [] => Iff.rfl
  | .ctorAlt _ _ _ :: alts => by simp [zeroCtorSizes, Alts.CtorsCovered, ctorsCovered_zeroCtorSizes]
  | .default _ :: alts => by simp [zeroCtorSizes, Alts.CtorsCovered, ctorsCovered_zeroCtorSizes]
  | .alt _ _ _ hh :: _ => nomatch hh

theorem hasLet_zeroCtorSizes {P : LetValue .impure → Prop} : ∀ {alts : List (Alt .impure)},
    Alts.HasLet P (zeroCtorSizes alts) ↔ Alts.HasLet P alts
  | [] => Iff.rfl
  | .ctorAlt _ _ _ :: alts => by simp [zeroCtorSizes, Alts.HasLet, hasLet_zeroCtorSizes]
  | .default _ :: alts => by simp [zeroCtorSizes, Alts.HasLet, hasLet_zeroCtorSizes]
  | .alt _ _ _ hh :: _ => nomatch hh

/-! ## `PreRC` (`NoRC` and `LetValuesNoMemory`) -/

theorem letValue_noMemory_subst (σ : FVarId → FVarId) {v : LetValue .impure}
    (h : LetValue.NoMemory v) : LetValue.NoMemory (substLetValue σ v) := by
  cases v with
  | proj _ _ _ hh | const _ _ _ hh => nomatch hh
  | _ => simp_all [substLetValue, LetValue.NoMemory]

theorem Code.UR.preRC
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c')
    (hpre : Code.NoRC c ∧ Code.LetValuesNoMemory c)
    : Code.NoRC c' ∧ Code.LetValuesNoMemory c' := by
  induction h using Code.UR.rec
      (motive_2 := fun _ _ _ _ as as' _ =>
        (Alts.AllH Head.NoRC as ∧ Alts.AllH Head.LetValuesNoMemory as) →
        Alts.AllH Head.NoRC as' ∧ Alts.AllH Head.LetValuesNoMemory as') with
  | ctorRet _ _ _ _ _ htag_val _ _ =>
    exact ⟨⟨trivial, trivial⟩, ⟨by simp [Head.LetValuesNoMemory, htag_val, LetValue.NoMemory], trivial⟩⟩
  | fapUnbox _ _ _ _ _ _ _ _ _ _ ih =>
    have ⟨h1, h2⟩ := ih ⟨hpre.1.2, hpre.2.2⟩
    exact ⟨⟨trivial, h1⟩, ⟨trivial, h2⟩⟩
  | oprojDrop _ _ _ _ _ ih => exact ih ⟨hpre.1.2, hpre.2.2⟩
  | letKeep _ _ _ ih =>
    have ⟨h1, h2⟩ := ih ⟨hpre.1.2, hpre.2.2⟩
    exact ⟨⟨trivial, h1⟩, ⟨letValue_noMemory_subst _ hpre.2.1, h2⟩⟩
  | retUnbox | retKeep | jmp | unreach => exact ⟨trivial, trivial⟩
  | casesUnbox _ _ _ ih =>
    have ⟨h1, h2⟩ := ih ⟨hpre.1.2, hpre.2.2⟩
    exact ⟨⟨trivial, allH_zeroCtorSizes.2 h1⟩, ⟨trivial, allH_zeroCtorSizes.2 h2⟩⟩
  | casesKeep _ _ ih =>
    have ⟨h1, h2⟩ := ih ⟨hpre.1.2, hpre.2.2⟩
    exact ⟨⟨trivial, h1⟩, ⟨trivial, h2⟩⟩
  | jp _ _ ihb ihk =>
    have ⟨hb1, hb2⟩ := ihb ⟨hpre.1.2.1, hpre.2.2.1⟩
    have ⟨hk1, hk2⟩ := ihk ⟨hpre.1.2.2, hpre.2.2.2⟩
    exact ⟨⟨trivial, hb1, hk1⟩, ⟨trivial, hb2, hk2⟩⟩
  | uset _ _ _ ih | sset _ _ _ ih =>
    have ⟨h1, h2⟩ := ih ⟨hpre.1.2, hpre.2.2⟩
    exact ⟨⟨trivial, h1⟩, ⟨trivial, h2⟩⟩
  | nil => exact ⟨trivial, trivial⟩
  | ctor _ _ ihk iha | default _ _ ihk iha =>
    rename_i hpreA
    have ⟨hk1', hk2'⟩ := ihk ⟨hpreA.1.1, hpreA.2.1⟩
    have ⟨ha1', ha2'⟩ := iha ⟨hpreA.1.2, hpreA.2.2⟩
    exact ⟨⟨hk1', ha1'⟩, ⟨hk2', ha2'⟩⟩

theorem Decl.UR.preRC
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d') (hpre : Decl.PreRC d) : Decl.PreRC d' := by
  rw [Decl.preRC_iff] at hpre ⊢
  rcases hd' : d'.value with c' | e'
  · obtain ⟨c, _, _, _, hd, _, _, hur⟩ := h.code_right hd'
    rw [hd] at hpre
    exact hur.elim (fun hr => hr.preRC hpre) (fun hr => hr.preRC hpre)
  · trivial

/-! ## Referenced function names (`Code.Refs`) -/

theorem Code.UR.refs
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c') {f : Name}
    (hr : Code.Refs c' f) : Code.Refs c f := by
  induction h using Code.UR.rec
      (motive_2 := fun _ _ _ _ as as' _ => Alts.Refs as' f → Alts.Refs as f) with
  | ctorRet _ _ _ _ _ htag_val _ _ =>
    simp [Code.Refs, htag_val] at hr
  | fapUnbox hv _ _ _ _ _ _ _ _ _ ih =>
    rcases hr with rfl | hr
    · exact .inl ⟨_, .inl hv⟩
    · exact .inr (ih hr)
  | oprojDrop _ _ _ _ _ ih => exact .inr (ih hr)
  | @letKeep _ _ _ _ decl _ _ _ _ _ ih =>
    rcases hr with ⟨as, hf | hp⟩ | hr
    · cases hv : decl.value with
      | fap g args _ =>
        simp only [hv, substLetValue, LetValue.fap.injEq] at hf
        exact .inl ⟨args, .inl (by rw [hv, hf.1])⟩
      | proj _ _ _ hh | const _ _ _ hh => nomatch hh
      | _ => simp [hv, substLetValue] at hf
    · cases hv : decl.value with
      | pap g args _ =>
        simp only [hv, substLetValue, LetValue.pap.injEq] at hp
        exact .inl ⟨args, .inr (by rw [hv, hp.1])⟩
      | proj _ _ _ hh | const _ _ _ hh => nomatch hh
      | _ => simp [hv, substLetValue] at hp
    · exact .inr (ih hr)
  | retUnbox | retKeep | jmp | unreach => exact hr.elim
  | casesUnbox _ _ _ ih => exact ih (refs_zeroCtorSizes.1 hr)
  | casesKeep _ _ ih => exact ih hr
  | jp _ _ ihb ihk => exact hr.imp ihb ihk
  | uset _ _ _ ih | sset _ _ _ ih => exact ih hr
  | nil => rename_i hrA; exact hrA
  | ctor _ _ ihk iha | default _ _ ihk iha => rename_i hrA; exact hrA.imp ihk iha

/-! ## `ImpureTypesKnown`, `CasesImpureTypesKnown`, `CtorArity`, `CasesObjTy` -/

theorem letValue_impureTypesKnown_subst (σ : FVarId → FVarId) {v : LetValue .impure}
    (h : LetValue.ImpureTypesKnown v) : LetValue.ImpureTypesKnown (substLetValue σ v) := by
  cases v with
  | proj _ _ _ hh | const _ _ _ hh => nomatch hh
  | _ => simp_all [substLetValue, LetValue.ImpureTypesKnown]

theorem Code.UR.impureTypesKnown
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c')
    (hk : Code.ImpureTypesKnown c) : Code.ImpureTypesKnown c' := by
  induction h using Code.UR.rec
      (motive_2 := fun _ _ _ _ as as' _ => Alts.ImpureTypesKnown as → Alts.ImpureTypesKnown as') with
  | ctorRet _ _ _ _ htag_ty htag_val _ _ =>
    exact ⟨⟨htag_ty ▸ knownImpureTy_uint8, by simp [htag_val, LetValue.ImpureTypesKnown]⟩, trivial⟩
  | fapUnbox _ _ _ _ _ hps_ty _ _ _ _ ih =>
    refine ⟨fun p hp => resultLayout_types_known _ p.type (hps_ty ▸ List.mem_map_of_mem hp), ih hk.2⟩
  | oprojDrop _ _ _ _ _ ih => exact ih hk.2
  | letKeep _ _ _ ih =>
    exact ⟨⟨hk.1.1, letValue_impureTypesKnown_subst _ hk.1.2⟩, ih hk.2⟩
  | retUnbox | retKeep | jmp => trivial
  | unreach => exact hk
  | casesUnbox _ _ _ ih => exact ⟨hk.1, allH_zeroCtorSizes.2 (ih hk.2)⟩
  | casesKeep _ _ ih => exact ⟨hk.1, ih hk.2⟩
  | jp _ _ ihb ihk => exact ⟨hk.1, ihb hk.2.1, ihk hk.2.2⟩
  | uset _ _ _ ih => exact ⟨trivial, ih hk.2⟩
  | sset _ _ _ ih => exact ⟨hk.1, ih hk.2⟩
  | nil => trivial
  | ctor _ _ ihk iha | default _ _ ihk iha => rename_i hkA; exact ⟨ihk hkA.1, iha hkA.2⟩

theorem Code.UR.casesImpureTypesKnown
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c')
    (hk : Code.CasesImpureTypesKnown c) : Code.CasesImpureTypesKnown c' := by
  induction h using Code.UR.rec
      (motive_2 := fun _ _ _ _ as as' _ =>
        Alts.AllH Head.CasesImpureTypesKnown as → Alts.AllH Head.CasesImpureTypesKnown as') with
  | ctorRet => exact ⟨trivial, trivial⟩
  | fapUnbox _ _ _ _ _ _ _ _ _ _ ih | letKeep _ _ _ ih
  | uset _ _ _ ih | sset _ _ _ ih => exact ⟨trivial, ih hk.2⟩
  | oprojDrop _ _ _ _ _ ih => exact ih hk.2
  | retUnbox | retKeep | jmp | unreach => trivial
  | casesUnbox _ _ _ ih =>
    exact ⟨knownImpureTy_mkConst_uint8, allH_zeroCtorSizes.2 (ih hk.2)⟩
  | casesKeep _ _ ih => exact ⟨hk.1, ih hk.2⟩
  | jp _ _ ihb ihk => exact ⟨trivial, ihb hk.2.1, ihk hk.2.2⟩
  | nil => trivial
  | ctor _ _ ihk iha | default _ _ ihk iha => rename_i hkA; exact ⟨ihk hkA.1, iha hkA.2⟩

theorem Code.UR.ctorArity
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c')
    (ha : Code.CtorArity c) : Code.CtorArity c' := by
  induction h using Code.UR.rec
      (motive_2 := fun _ _ _ _ as as' _ => Alts.CtorArity as → Alts.CtorArity as') with
  | @ctorRet _ _ _ _ _ _ _ _ _ tag _ _ _ _ _ _ htag_val _ _ =>
    refine ⟨fun _ _ _ heq => ?_, trivial⟩
    rw [htag_val] at heq; cases heq
  | fapUnbox _ _ _ _ _ _ _ _ _ _ ih | uset _ _ _ ih | sset _ _ _ ih => exact ⟨trivial, ih ha.2⟩
  | oprojDrop _ _ _ _ _ ih => exact ih ha.2
  | @letKeep _ _ _ _ decl _ _ _ _ _ ih =>
    refine ⟨fun info as hh heq => ?_, ih ha.2⟩
    cases hv : decl.value with
    | ctor info' as' hh' =>
      simp only [hv, substLetValue, LetValue.ctor.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simpa using ha.1 info' as' hh' hv
    | proj _ _ _ hh' | const _ _ _ hh' => nomatch hh'
    | _ => simp [hv, substLetValue] at heq
  | retUnbox | retKeep | jmp | unreach => trivial
  | casesUnbox _ _ _ ih => exact ⟨trivial, allH_zeroCtorSizes.2 (ih ha.2)⟩
  | casesKeep _ _ ih => exact ⟨trivial, ih ha.2⟩
  | jp _ _ ihb ihk => exact ⟨trivial, ihb ha.2.1, ihk ha.2.2⟩
  | nil => trivial
  | ctor _ _ ihk iha | default _ _ ihk iha => rename_i haA; exact ⟨ihk haA.1, iha haA.2⟩

theorem Alts.UR.info?_eq
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {as as' : List (Alt .impure)}
    (h : Alts.UR rls result? calls res σ g g' as as')
    : as'.map Alt.info? = as.map Alt.info? := by
  induction h using Alts.UR.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | nil => rfl
  | ctor _ _ _ iha => simp [Alt.info?, iha]
  | default _ _ _ iha => simp [Alt.info?, iha]
  | _ => trivial

theorem info?_zeroCtorSizes : ∀ alts : List (Alt .impure),
    (zeroCtorSizes alts).map Alt.info?
      = (alts.map Alt.info?).map (Option.map fun info => { info with size := 0 })
  | [] => rfl
  | .ctorAlt _ _ _ :: alts => by simp [zeroCtorSizes, Alt.info?, info?_zeroCtorSizes alts]
  | .default _ :: alts => by simp [zeroCtorSizes, Alt.info?, info?_zeroCtorSizes alts]
  | .alt _ _ _ hh :: _ => nomatch hh

theorem mem_alts_of_info? {alts : List (Alt .impure)} {info : CtorInfo}
    (h : some info ∈ alts.map Alt.info?)
    : ∃ k hh, Alt.ctorAlt info k hh ∈ alts := by
  induction alts with
  | nil => simp at h
  | cons a alts ih =>
    rcases List.mem_cons.1 h with heq | hmem
    · cases a with
      | ctorAlt info' k hh =>
        simp only [Alt.info?, Option.some.injEq] at heq
        subst heq; exact ⟨k, hh, List.mem_cons_self⟩
      | default _ => simp [Alt.info?] at heq
      | alt _ _ _ hh => nomatch hh
    · obtain ⟨k, hh, hm⟩ := ih hmem
      exact ⟨k, hh, List.mem_cons_of_mem _ hm⟩

theorem Code.UR.casesObjTy
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c')
    (hres_rls : ∀ x rl ps, res x = some (rl, ps) → ∃ (f : Name), rls[f]? = some rl)
    (hctorOk : Code.AllH (Head.ResultLayoutsCtorOk rls) c)
    (hobj : Code.CasesOk CasesObjTy c)
    : Code.CasesOk CasesObjTy c' := by
  induction h using Code.UR.rec
      (motive_2 := fun res _ _ _ as as' _ =>
        (∀ x rl ps, res x = some (rl, ps) → ∃ (f : Name), rls[f]? = some rl) →
        Alts.AllH (Head.ResultLayoutsCtorOk rls) as →
        Alts.AllH (Head.CasesOk CasesObjTy) as →
        Alts.AllH (Head.CasesOk CasesObjTy) as') with
  | ctorRet => exact ⟨trivial, trivial⟩
  | @fapUnbox _ _ _ _ _ decl f _ _ layout _ _ _ _ _ hrl _ _ _ _ _ _ _ ih =>
    refine ⟨trivial, ih (fun x rl ps hx => ?_) hctorOk.2 hobj.2⟩
    by_cases he : x = decl.fvarId
    · subst he; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hx
      exact ⟨f, hx.1 ▸ hrl⟩
    · simp only [he, ↓reduceIte] at hx; exact hres_rls x rl ps hx
  | oprojDrop _ _ _ _ _ ih => exact ih hres_rls hctorOk.2 hobj.2
  | letKeep _ _ _ ih | uset _ _ _ ih | sset _ _ _ ih => exact ⟨trivial, ih hres_rls hctorOk.2 hobj.2⟩
  | retUnbox | retKeep | jmp | unreach => trivial
  | @casesUnbox _ _ _ _ tn rt d alts alts' layout ps hres_d hctors halts ih =>
    refine ⟨fun info hmem => ?_, allH_zeroCtorSizes.2 (ih hres_rls hctorOk.2 hobj.2)⟩
    change some info ∈ (zeroCtorSizes alts').map Alt.info? at hmem
    rw [info?_zeroCtorSizes, halts.info?_eq, List.mem_map] at hmem
    obtain ⟨o, ho, heq⟩ := hmem
    cases o with
    | none => simp at heq
    | some info₀ =>
      simp only [Option.map_some, Option.some.injEq] at heq
      subst heq
      refine ⟨fun href => ?_, Nat.zero_le _⟩
      obtain ⟨k, hh, hmem_alt⟩ := mem_alts_of_info? ho
      obtain ⟨f, hrf⟩ := hres_rls d layout ps hres_d
      obtain ⟨_, hus, hss⟩ := hctorOk.1 info₀ ho f layout hrf (hctors info₀ k hh hmem_alt)
      simp [CtorInfo.isRef, hus, hss] at href
  | @casesKeep _ _ _ _ tn rt d alts alts' _ halts ih =>
    refine ⟨fun info hmem => hobj.1 info (by change some info ∈ alts'.map Alt.info? at hmem; rwa [halts.info?_eq] at hmem), ih hres_rls hctorOk.2 hobj.2⟩
  | jp _ _ ihb ihk => exact ⟨trivial, ihb hres_rls hctorOk.2.1 hobj.2.1, ihk hres_rls hctorOk.2.2 hobj.2.2⟩
  | nil => trivial
  | ctor _ _ ihk iha | default _ _ ihk iha =>
    rename_i hrr hcA hoA
    exact ⟨ihk hrr hcA.1 hoA.1, iha hrr hcA.2 hoA.2⟩

/-! ## `CtorsCovered` via `SetsFollow` -/

theorem Code.UR.setsAfter_eq_nil_of_none
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c')
    (hsf : Code.SetsFollow none c) (r : FVarId)
    : Code.setsAfter r c' = ([], []) := by
  induction h using Code.UR.rec (motive_2 := fun _ _ _ _ _ _ _ => True) with
  | oprojDrop hv _ _ _ _ ih =>
    simp only [Code.SetsFollow, hv, LetValue.setsTarget] at hsf
    exact ih hsf
  | uset | sset => cases hsf.1
  | nil | ctor | default => trivial
  | _ => rfl

theorem Code.UR.setsAfter_eq
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c')
    {r : FVarId} (hsf : Code.SetsFollow (some r) c) (hσr : σ r = r)
    : Code.setsAfter r c' = Code.setsAfter r c := by
  induction h using Code.UR.rec (motive_2 := fun _ _ _ _ _ _ _ => True) with
  | uset _ _ _ ih =>
    obtain ⟨heq, hsf'⟩ := hsf
    cases heq
    simp only [Code.setsAfter, hσr, ↓reduceIte]
    rw [ih hsf' hσr]
  | sset _ _ _ ih =>
    obtain ⟨heq, hsf'⟩ := hsf
    cases heq
    simp only [Code.setsAfter, hσr, ↓reduceIte]
    rw [ih hsf' hσr]
  | oprojDrop hv _ _ _ hk _ =>
    simp only [Code.SetsFollow, hv, LetValue.setsTarget] at hsf
    exact hk.setsAfter_eq_nil_of_none hsf r
  | nil | ctor | default => trivial
  | _ => rfl

theorem Code.UR.ctorsCovered
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c')
    (hnd : (Code.binders c).Nodup)
    (hσ_bind : ∀ x ∈ Code.binders c, σ x = x)
    {o : Option FVarId} (hsf : Code.SetsFollow o c)
    (hcov : Code.CtorsCovered c)
    : Code.CtorsCovered c' := by
  induction h using Code.UR.rec
      (motive_2 := fun _ σ _ _ as as' _ =>
        (Alts.binders as).Nodup →
        (∀ x ∈ Alts.binders as, σ x = x) →
        Alts.SetsFollow as →
        Alts.CtorsCovered as →
        Alts.CtorsCovered as')
      generalizing o with
  | ctorRet _ _ _ _ _ htag_val _ _ =>
    exact ⟨by simp [htag_val], trivial⟩
  | fapUnbox _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [Code.binders, List.nodup_cons] at hnd
    exact ih hnd.2 (fun z hz => hσ_bind z (List.mem_cons_of_mem _ hz)) hsf hcov.2
  | @oprojDrop _ _ _ _ decl _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [Code.binders, List.nodup_cons] at hnd
    exact ih hnd.2 (fun z hz => by
      have hne : z ≠ decl.fvarId := fun he => hnd.1 (he ▸ hz)
      simp only [hne, ↓reduceIte]
      exact hσ_bind z (List.mem_cons_of_mem _ hz)) hsf hcov.2
  | @letKeep _ σ _ _ decl k k' _ _ hk ih =>
    simp only [Code.binders, List.nodup_cons] at hnd
    refine ⟨?_, ih hnd.2 (fun z hz => hσ_bind z (List.mem_cons_of_mem _ hz)) hsf hcov.2⟩
    cases hv : decl.value with
    | ctor info args hh =>
      simp only [substLetValue]
      have hsf_k : Code.SetsFollow (some decl.fvarId) k := by
        simpa [Code.SetsFollow, hv, LetValue.setsTarget] using hsf
      have hcov_d : ObjSetsCover decl.fvarId info k := by
        simpa [Code.CtorsCovered, hv] using hcov.1
      unfold ObjSetsCover at hcov_d ⊢
      rw [hk.setsAfter_eq hsf_k (hσ_bind decl.fvarId List.mem_cons_self)]
      exact hcov_d
    | proj _ _ _ hh | const _ _ _ hh => nomatch hh
    | _ => simp [substLetValue]
  | retUnbox | retKeep | jmp | unreach => trivial
  | casesUnbox _ _ _ ih => exact ctorsCovered_zeroCtorSizes.2 (ih hnd hσ_bind hsf hcov)
  | casesKeep _ _ ih => exact ih hnd hσ_bind hsf hcov
  | jp _ _ ihb ihk =>
    simp only [Code.binders, List.nodup_append, List.nodup_cons] at hnd
    exact ⟨ihb hnd.1.2.1 (fun z hz => hσ_bind z (by simp [Code.binders, hz])) hsf.1 hcov.1,
           ihk hnd.2.1 (fun z hz => hσ_bind z (by simp [Code.binders, hz])) hsf.2 hcov.2⟩
  | uset _ _ _ ih | sset _ _ _ ih => exact ih hnd hσ_bind hsf.2 hcov
  | nil => trivial
  | ctor _ _ ihk iha | default _ _ ihk iha =>
    rename_i hndA hσA hsfA hcovA
    rw [Alts.binders_cons, Alt.getCode, List.nodup_append] at hndA
    exact ⟨ihk hndA.1 (fun z hz => hσA z (by simp [Alts.binders_cons, Alt.getCode, hz])) hsfA.1 hcovA.1,
           iha hndA.2.1 (fun z hz => hσA z (by simp [Alts.binders_cons, Alt.getCode, hz])) hsfA.2 hcovA.2⟩

/-! ## Declaration-level wrappers -/

theorem Decl.UR.refs
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d') {c' : Code .impure} (hv : d'.value = .code c')
    {f : Name} (hf : Code.Refs c' f)
    : ∃ c, d.value = .code c ∧ Code.Refs c f := by
  obtain ⟨c, _, _, _, hd, _, _, hur⟩ := h.code_right hv
  exact ⟨c, hd, hur.elim (fun hr => hr.refs hf) (fun hr => hr.refs hf)⟩

theorem Decl.UR.impureTypesKnown
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d') (hk : Decl.ImpureTypesKnown d) : Decl.ImpureTypesKnown d' := by
  refine ⟨h.type_eq ▸ hk.1, h.params_eq ▸ hk.2.1, ?_⟩
  have h2 := hk.2.2
  unfold Decl.AllH Decl.All at h2 ⊢
  rcases hd' : d'.value with c' | e'
  · obtain ⟨c, _, _, _, hd, _, _, hur⟩ := h.code_right hd'
    rw [hd] at h2
    exact hur.elim (fun hr => hr.impureTypesKnown h2) (fun hr => hr.impureTypesKnown h2)
  · trivial

theorem Decl.UR.casesImpureTypesKnown
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d') (hk : Decl.CasesImpureTypesKnown d)
    : Decl.CasesImpureTypesKnown d' := by
  unfold Decl.CasesImpureTypesKnown Decl.AllH Decl.All at hk ⊢
  rcases hd' : d'.value with c' | e'
  · obtain ⟨c, _, _, _, hd, _, _, hur⟩ := h.code_right hd'
    rw [hd] at hk
    exact hur.elim (fun hr => hr.casesImpureTypesKnown hk) (fun hr => hr.casesImpureTypesKnown hk)
  · trivial

theorem Decl.UR.ctorArity
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d') (ha : Decl.CtorArity d) : Decl.CtorArity d' := by
  unfold Decl.CtorArity Decl.AllH Decl.All at ha ⊢
  rcases hd' : d'.value with c' | e'
  · obtain ⟨c, _, _, _, hd, _, _, hur⟩ := h.code_right hd'
    rw [hd] at ha
    exact hur.elim (fun hr => hr.ctorArity ha) (fun hr => hr.ctorArity ha)
  · trivial

theorem Decl.UR.casesObjTy
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d')
    (hctorOk : Decl.ResultLayoutsCtorOk rls d) (hobj : Decl.CasesOk CasesObjTy d)
    : Decl.CasesOk CasesObjTy d' := by
  unfold Decl.ResultLayoutsCtorOk Decl.AllH Decl.All at hctorOk
  unfold Decl.CasesOk Decl.AllH Decl.All at hobj ⊢
  rcases hd' : d'.value with c' | e'
  · obtain ⟨c, _, _, _, hd, _, _, hur⟩ := h.code_right hd'
    rw [hd] at hctorOk hobj
    exact hur.elim (fun hr => hr.casesObjTy (by simp) hctorOk hobj)
      (fun hr => hr.casesObjTy (by simp) hctorOk hobj)
  · trivial

theorem Decl.UR.ctorsCovered
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d') (hwf : Decl.WF d)
    (hsf : Decl.SetsFollow d) (hcov : Decl.CtorsCovered d)
    : Decl.CtorsCovered d' := by
  unfold Decl.SetsFollow at hsf
  unfold Decl.CtorsCovered at hcov ⊢
  rcases hd' : d'.value with c' | e'
  · obtain ⟨c, _, _, _, hd, _, _, hur⟩ := h.code_right hd'
    rw [hd] at hsf hcov
    have hnd := (hwf.hygienic hd).1
    exact hur.elim (fun hr => hr.ctorsCovered hnd (fun _ _ => rfl) hsf hcov)
      (fun hr => hr.ctorsCovered hnd (fun _ _ => rfl) hsf hcov)
  · trivial

end Lean.Compiler.LCNF.UnboxResultsSpec


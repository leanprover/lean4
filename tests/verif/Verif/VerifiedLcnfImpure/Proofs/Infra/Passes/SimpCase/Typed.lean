module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
import all Lean.Compiler.LCNF.Basic

/-!
`simpCase` preserves the typing before `explicitBoxing` and establishes that every `cases` has an
alternative (`ImpureStage.casesNonempty`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.SimpCaseSpec

open Sem

theorem simplifyCases_cases' (c : Cases .impure)
    : simplifyCases c = .unreach c.resultType
      ∨ (∃ a ∈ simplifiedAlts c, simplifyCases c = a.getCode)
      ∨ (simplifyCases c = .cases (c.updateAlts (simplifiedAlts c))
        ∧ (simplifiedAlts c).size ≠ 0) := by
  grind [simplifyCases]

/-! ## Liveness -/

theorem simplifyCases_liveIn
    {JL : FVarId → FVarId → Prop}
    (c : Cases .impure)
    {y : FVarId} (h : Code.LiveIn JL (simplifyCases c) y)
    : Code.LiveIn JL (.cases c) y := by
  rw [Code.liveIn_cases]
  rcases simplifyCases_cases c with he | ⟨a, ha, he⟩ | he <;> rw [he] at h
  · simp [Code.LiveIn] at h
  · obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
    exact .inr ⟨a', ha', he' ▸ h⟩
  · rw [Code.liveIn_cases, Cases.discr_updateAlts, Cases.alts_updateAlts] at h
    rcases h with h | ⟨a, ha, h⟩
    · exact .inl h
    · obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
      exact .inr ⟨a', ha', he' ▸ h⟩

/-- The code that `simpCase` produces reads fewer variables. -/
theorem Code.SC.liveIn {c c' : Code .impure} (h : Code.SC c c')
    : ∀ {JL JL' : FVarId → FVarId → Prop},
      (∀ j y, JL' j y → JL j y) → ∀ y, Code.LiveIn JL' c' y → Code.LiveIn JL c y := by
  induction h using
    Code.SC.rec
      (motive_2 := fun as as' _ =>
        ∀ {JL JL' : FVarId → FVarId → Prop},
          (∀ j y, JL' j y → JL j y) → ∀ y, Alts.LiveIn JL' as' y → Alts.LiveIn JL as y) with
  | cases _ ih => exact fun hJ y h => (simplifyCases_liveIn _ h).imp id (ih hJ y)
  | jp _ _ ihb ihk => exact fun hJ y h => ihk (jpReads_le hJ (ihb hJ)) y h
  | let_ _ ih | letValues _ ih => exact fun hJ y h => h.imp_right (And.imp_right (ih hJ y))
  | uset _ ih | sset _ ih => exact fun hJ y h => h.imp_right (ih hJ y)
  | oset | setTag | inc | dec | del => exact fun _ _ h => h.elim
  | ret | returnValues | jmp | unreach => exact fun hJ y h => Code.LiveIn.mono hJ _ y h
  | nil => rename_i h; exact h
  | ctor _ _ ihk iha | default _ _ ihk iha => rename_i hJ y h; exact h.imp (ihk hJ y) (iha hJ y)

/-! ## `let` values -/

theorem simplifyCases_hasLet
    {p : LetValue .impure → Prop} (c : Cases .impure) (h : Code.HasLet p (simplifyCases c))
    : Code.HasLet p (.cases c) := by
  rw [Code.hasLet_cases]
  rcases simplifyCases_cases c with he | ⟨a, ha, he⟩ | he <;> rw [he] at h
  · simp [Code.HasLet] at h
  · obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
    exact ⟨a', ha', he' ▸ h⟩
  · rw [Code.hasLet_cases, Cases.alts_updateAlts] at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
    exact ⟨a', ha', he' ▸ h⟩

theorem Code.SC.hasLet {p : LetValue .impure → Prop} {c c' : Code .impure} (h : Code.SC c c')
    : Code.HasLet p c' → Code.HasLet p c := by
  induction h using
    Code.SC.rec (motive_2 := fun as as' _ => Alts.HasLet p as' → Alts.HasLet p as) with
  | cases _ ih => exact fun h => ih (simplifyCases_hasLet _ h)
  | _ => grind [Code.HasLet, Alts.HasLet]

theorem Alts.SC.hasLet {p : LetValue .impure → Prop}
    : ∀ {as as' : List (Alt .impure)}, Alts.SC as as' → Alts.HasLet p as' → Alts.HasLet p as
  | _, _, .nil => id
  | _, _, .ctor hk ha
  | _, _, .default hk ha => fun h =>
    h.imp hk.hasLet ha.hasLet

theorem Alts.SC.resetTarget
    {as as' : List (Alt .impure)} (h : Alts.SC as as')
    {a : Alt .impure} (ha : a ∈ as')
    {y : FVarId} (hr : Code.ResetTarget a.getCode y)
    : Alts.ResetTarget as y := by
  rw [Alts.resetTarget_iff_hasLet]
  exact h.hasLet ((Alts.hasLet_iff _ _).2 ⟨a, ha, (Code.resetTarget_iff_hasLet _ _).1 hr⟩)

/-! ## Typing -/

section Typed

variable {st : ImpureStage} {S : Sigs} {R R' : FVarId → Prop} {retTy : Expr}
  {rl? : Option ResultLayout}

theorem simplifyCases_impureTypedInv
    (hb : st.borrows = false)
    {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop}
    (cs : Cases .impure)
    {d : FVarId} (hdis : cs.discr = d)
    {i : KInfo} (hd : K d = some i) (hk : i.kind ≠ .token) (hig : ¬ IsIgnoredTy i.ty)
    (hsc : CasesTyAgree i.ty (mkConst cs.typeName))
    (hte : ¬ IsIgnoredTy (mkConst cs.typeName))
    (h : ∀ a ∈ cs.alts,
      Alt.ImpureTypedInv st S R retTy rl? JK K (fun _ => False) d (! CastsDiscr i.ty cs.typeName) a)
    (hr : i.kind = .persistent → ∀ a ∈ cs.alts, ¬ Code.ResetTarget a.getCode d)
    : Code.ImpureTypedInv st S R retTy rl? JK K E (simplifyCases cs) := by
  have hcode
      : ∀ a ∈ simplifiedAlts cs, Code.ImpureTypedInv st S R retTy rl? JK K (fun _ => False) a.getCode := by
    intro a ha
    rcases simplifiedAlts_mem' ha with ha | ⟨a', ha', rfl⟩
    · exact Alt.ImpureTypedInv.getCode hb (h a ha) hd hk fun hp => hr hp a ha
    · exact Alt.ImpureTypedInv.getCode (a := a') hb (h a' ha') hd hk fun hp => hr hp a' ha'
  rcases simplifyCases_cases' cs with he | ⟨a, ha, he⟩ | ⟨he, hsz⟩ <;> rw [he]
  · simp [Code.ImpureTypedInv]
  · exact Code.ImpureTypedInv.mono
      (Z := fun _ => False)
      hb (Sigs.SameTypes.refl S) _ (hcode a ha) (KCtx.Le.refl _ _) (JPreCtx.Le.refl _)
      (fun _ h => h.elim)
      (fun _ h => h.elim)
  · rw [Code.impureTypedInv_cases, Cases.alts_updateAlts, Cases.discr_updateAlts]
    rw [hdis]
    have htn : (cs.updateAlts (simplifiedAlts cs)).typeName = cs.typeName := by cases cs; rfl
    rw [htn]
    refine ⟨
      fun _ hn => hsz (by simpa using congrArg List.length hn),
      i,
      hd,
      hk,
      hig,
      hsc,
      hte,
      fun a ha => ?_
    ⟩
    rcases simplifiedAlts_mem' ha with ha | ⟨a', ha', rfl⟩
    · exact h a ha
    · exact hcode (.default a'.getCode) ha

/--
`simpCase` preserves the typing in a weaker context that may forget refinements, with join points
that read fewer variables, and establishes that every `cases` has an alternative. The constants of
the weaker context are not reset, so that forgetting the refinement of one keeps the code typed.
-/
theorem Code.SC.impureTypedInv {c c' : Code .impure} (h : Code.SC c c')
    : ∀ {JK JK' : JPreCtx} {K K' : KCtx} {E Z : FVarId → Prop},
      Code.ImpureTypedInv st S R retTy rl? JK K E c → KCtx.Le Z K K' true → JPreCtx.Le JK JK'
        → (∀ x, Z x → ¬ Code.fv c x)
        → (∀ y i', K' y = some i' → i'.kind = .persistent → ¬ Code.ResetTarget c y)
        → Code.ImpureTypedInv ⟨true, false⟩ S R' retTy rl? JK' K' E c' := by
  induction h using
    Code.SC.rec
      (motive_2 := fun as as' _ =>
        AltsRel
          (fun _ k k' =>
            ∀ {JK JK' : JPreCtx} {K K' : KCtx} {E Z : FVarId → Prop},
              Code.ImpureTypedInv st S R retTy rl? JK K E k → KCtx.Le Z K K' true → JPreCtx.Le JK JK'
                → (∀ x, Z x → ¬ Code.fv k x)
                → (∀ y i', K' y = some i' → i'.kind = .persistent → ¬ Code.ResetTarget k y)
                → Code.ImpureTypedInv ⟨true, false⟩ S R' retTy rl? JK' K' E k')
          as as') with
  | @cases tn rt d alts alts' hsc ih =>
    intro JK JK' K K' E Z h hK hJ hz hP
    obtain ⟨-, i, hi, hk, hig, hsc', hte, halts⟩ := (Code.impureTypedInv_cases _).1 h
    obtain ⟨i', hi', hle⟩ := hK.get hi fun hzd => hz _ hzd ((Code.fv_cases _ _).2 (.inl rfl))
    refine simplifyCases_impureTypedInv rfl _ rfl hi' (hle.kind_ne_token hk) (hle.1 ▸ hig)
      (hle.1 ▸ hsc') hte
      (fun a' ha' => ?_)
      fun hp a' ha' hr => hP d i' hi' hp (hsc.resetTarget (Array.mem_def.1 ha') hr)
    obtain ⟨a, ha, hr⟩ := ih.exists_altRel_of_mem_right (Array.mem_def.1 ha')
    have hza : ∀ x, Z x → ¬ Code.fv a.getCode x := fun x hzx hf =>
      hz x hzx ((Code.fv_cases _ _).2 (.inr ⟨a, Array.mem_def.2 ha, hf⟩))
    have hPa
        : ∀ y,
          Code.ResetTarget a.getCode y
            → Code.ResetTarget (.cases ⟨tn, rt, d, ⟨alts⟩⟩) y := fun y hy => by
      rw [Code.resetTarget_iff_hasLet, Code.hasLet_cases]
      exact ⟨a, Array.mem_def.2 ha, (Code.resetTarget_iff_hasLet _ _).1 hy⟩
    have ha := halts a (Array.mem_def.2 ha)
    rw [hle.1]
    match a, a', hr with
    | .ctorAlt info k _, .ctorAlt _ _ _, ⟨rfl, hr⟩ =>
      simp only [Alt.ImpureTypedInv, Cases.typeName_mk, Cases.discr_mk] at ha ⊢
      refine hr ha ?_ hJ hza fun y i'' hy hp hrt => ?_
      · cases (! CastsDiscr i.ty tn)
        · exact hK
        · exact hK.refine _ info
      · have hy' : ∃ j, K' y = some j ∧ j.kind = .persistent := by
          revert hy
          cases (! CastsDiscr i.ty tn)
          · exact fun hy => ⟨i'', hy, hp⟩
          · exact fun hy => KCtx.persistent_of_refine hy hp
        obtain ⟨j, hj, hjp⟩ := hy'
        exact hP y j hj hjp (hPa y hrt)
    | .default _, .default _, hr =>
      exact hr ha hK hJ hza fun y j hj hjp hrt => hP y j hj hjp (hPa y hrt)
    | .ctorAlt .., .default _, hr
    | .default _, .ctorAlt .., hr =>
      nomatch hr
    | .alt _ _ _ h, _, _
    | _, .alt _ _ _ h, _ =>
      nomatch h
  | @jp j _ ps _ _ _ _ _ hbb _ ihb ihk =>
    intro JK JK' K K' E Z h hK hJ hz hP
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hj, hps, hnd, hb', hk⟩ := h
    exact ⟨
      (hJ j).1.1 hj,
      fun p hp => ⟨hK.get_none (hps p hp).1, (hps p hp).2⟩,
      hnd,
      ihb hb' (hK.bindParams ps.toList) hJ
        (fun y hy hf => hz y hy.1 (.inl ⟨hy.2, hf⟩))
        fun y i' hy hp hrt => hP y i' (KCtx.persistent_of_bindParams hy hp) hp (.inl hrt),
      ihk hk hK (hJ.set j rfl fun y hy => ⟨hbb.liveIn hJ.live y hy.1, hy.2⟩)
        (fun y hy hf => hz y hy (.inr hf))
        fun y i' hy hp hrt => hP y i' hy hp (.inr hrt)
    ⟩
  | let_ hkk ih =>
    intro JK JK' K K' E Z h hK hJ hz hP
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hx, hty, hv, hres, hreu, hcst, hk⟩ := h
    exact ⟨
      hK.get_none hx,
      hty,
      hv.monoU' rfl (Sigs.SameTypes.refl S) hK
        (fun x hx hzx => hz x hzx (.inl hx))
        fun n y hh he ⟨_, i', _, hi', _, hp⟩ => hP y i' hi' hp (.inl ⟨n, hh, he⟩),
      fun n y hh he hl => hres n y hh he (hkk.liveIn hJ.live y hl),
      fun w info u as hh he hl => hreu w info u as hh he (hkk.liveIn hJ.live w hl),
      fun hp hr => hcst hp (by rw [Code.resetTarget_iff_hasLet] at hr ⊢; exact hkk.hasLet hr),
      ih hk (hK.bind _ _ _ _ _ _) hJ
        (fun y hy hf => hz y hy.1 (.inr ⟨hy.2, hf⟩))
        fun y i' hy hp hrt => by
          rcases KCtx.persistent_of_bind hy hp with ⟨rfl, hk'⟩ | ⟨-, hy'⟩
          · exact hcst hk' hrt
          · exact hP y i' hy' hp (.inr hrt)
    ⟩
  | @letValues ps f as _ _ _ _ ih =>
    intro JK JK' K K' E Z h hK hJ hz hP
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hps, hnd, hrl, hbd, has, ⟨fps, hfps, hsz, hfit⟩, hk⟩ := h
    refine ⟨
      fun p hp => ⟨hK.get_none (hps p hp).1, (hps p hp).2⟩,
      hnd,
      hrl,
      hbd,
      has,
      ⟨fps, hfps, hsz, hfit.mono hK rfl fun x hx hzx => hz x hzx (.inl (Array.mem_def.2 hx))⟩,
      ih hk (hK.bindParams ps.toList) hJ
        (fun y hy hf => hz y hy.1 (.inr ⟨hy.2, hf⟩))
        fun y i' hy hp hrt => hP y i' (KCtx.persistent_of_bindParams hy hp) hp hrt
    ⟩
  | @jmp j as =>
    intro JK JK' K K' E Z h hK hJ hz _
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨jp, hjp, hsz, hfit, -⟩ := h
    obtain ⟨jp', hjp', hps⟩ := hJ.get hjp
    exact ⟨
      jp',
      hjp',
      hps ▸ hsz,
      hfit.mono hK (by rw [hps]) fun x hx hzx => hz x hzx (Array.mem_def.2 hx),
      by simp
    ⟩
  | @ret x =>
    intro JK JK' K K' E Z h hK hJ hz _
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨i, hi, hk, hig, hsc⟩ := h
    obtain ⟨i', hi', hle⟩ := hK.get hi (fun hzx => hz x hzx rfl)
    exact ⟨i', hi', hle.kind_ne_token hk, hle.1 ▸ hig, hle.1 ▸ hsc⟩
  | @returnValues as _ =>
    intro JK JK' K K' E Z h hK hJ hz _
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨rl, objs, t, hrl, hpos, has, hlen, hobjs, it, hit, hkt, hty⟩ := h
    have htmem : .fvar t ∈ as := by rw [Array.mem_def, has]; simp
    obtain ⟨it', hit', hle⟩ := hK.get hit (fun hzt => hz t hzt htmem)
    refine ⟨
      rl, objs, t, hrl, hpos, has, hlen,
      fun a ha => (hobjs a ha).mono hK fun x hx hzx =>
        hz x hzx (by simp only [Code.fv]; rw [Array.mem_def, has]; exact List.mem_append_left _ (hx ▸ ha)),
      it', hit', hle.kind_ne_token hkt, hle.1.trans hty
    ⟩
  | unreach =>
    intros; simp [Code.ImpureTypedInv]
  | @sset x _ _ y _ _ _ _ _ ih =>
    intro JK JK' K K' E Z h hK hJ hz hP
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hex, hne, hx, hy, hsc, hty, hidx, hoff, hk⟩ := h
    exact ⟨
      hex,
      hne,
      kind_obj_mono hK hx (fun h => hz x h (.inl rfl)),
      hy.mono hK (fun z hz' => by cases hz'; exact fun h => hz y h (.inr (.inl rfl))),
      scalarsAgree_mono hK hsc (fun h => hz y h (.inr (.inl rfl))),
      hty,
      hidx,
      hoff,
      ih hk hK hJ (fun z hz' hf => hz z hz' (.inr (.inr hf))) hP
    ⟩
  | @uset x _ y _ _ _ _ ih =>
    intro JK JK' K K' E Z h hK hJ hz hP
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hex, hne, hx, hy, hsc, hidx, hk⟩ := h
    exact ⟨
      hex,
      hne,
      kind_obj_mono hK hx (fun h => hz x h (.inl rfl)),
      hy.mono hK (fun z hz' => by cases hz'; exact fun h => hz y h (.inr (.inl rfl))),
      scalarsAgree_mono hK hsc (fun h => hz y h (.inr (.inl rfl))),
      hidx,
      ih hk hK hJ (fun z hz' hf => hz z hz' (.inr (.inr hf))) hP
    ⟩
  | oset | setTag | inc | dec | del => intro _ _ _ _ _ _ h; simp only [Code.ImpureTypedInv] at h
  | nil => trivial
  | ctor _ _ ihk iha => exact ⟨⟨rfl, ihk⟩, iha⟩
  | default _ _ ihk iha => exact ⟨ihk, iha⟩

end Typed

/-- `simpCase` preserves the typing and removes `cases` without alternatives. -/
theorem Decl.simpCase_impureTypedInv
    {st : ImpureStage} {S : Sigs} {decl : Decl .impure} (h : Decl.ImpureTypedInv st S decl)
    : Decl.ImpureTypedInv ⟨true, false⟩ S (SimpCaseSpec.Decl.simpCase decl) := by
  obtain ⟨hps, hv⟩ := h
  refine ⟨hps, ?_⟩
  simp only [SimpCaseSpec.Decl.simpCase]
  cases hd : decl.value with
  | code c =>
    simp only [hd] at hv
    simp only [DeclValue.mapCode]
    exact (Code.sc_simpCase c).impureTypedInv hv (KCtx.Le.refl (fun _ => False) _) (JPreCtx.Le.refl _)
      (fun _ h => h.elim)
      fun y i hy hp => absurd (KCtx.persistent_of_bindParams hy hp) (by simp)
  | extern e => simp [DeclValue.mapCode]

end Lean.Compiler.LCNF.SimpCaseSpec

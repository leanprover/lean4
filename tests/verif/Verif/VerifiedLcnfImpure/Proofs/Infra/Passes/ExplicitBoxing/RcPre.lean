module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.RcPreElimDead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.SemMain
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.TypesOut
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types
import all Lean.Expr

/-!
The output of `explicitBoxing` satisfies the precondition of `explicitRc` (`explicitBoxing_rcPre`):
the output declarations (`outDecl_rcPre`), the auxiliary declarations (`auxDecl_rcPre`) and the
boxed versions (`boxedVersion_rcPre`). The store keeps the signatures of all names that had one
before the pass, since the new names are not saved before (`BoxingNamesUnsaved`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem ImpureType

/-! ## Names and the store -/

theorem not_derivableName {n : Name} (h : ∀ f fB, (f, fB) ∈ borrowedVariants → n ≠ f)
    : ¬ DerivableName n := fun ⟨b, hb, he, hbv⟩ =>
  let ⟨bv, hbv⟩ := Option.isSome_iff_exists.1 hbv
  h _ _ (mem_borrowedVariants.2 ⟨b, hb, bv, hbv, rfl, rfl⟩) he.symm

theorem builtin_saved
    {sigs : Std.HashMap Name (Signature .impure)} (h : BorrowedSigsAgree sigs)
    {n : Name} (hn : sigs[n]? = none)
    : ∀ f fB, (f, fB) ∈ borrowedVariants → n ≠ f ∧ n ≠ fB := by
  grind [BorrowedSigsAgree, borrowedVariants]

section Store

variable
  {env : Environment} {S T : Std.HashMap Name (Signature .impure)}
  {R : Std.HashMap Name ResultLayout}
  {cache : List (AuxDeclCacheKey × Name)} {decls : Array (Decl .impure)}
  {auxs : List (List (Decl .impure))} {outs boxeds : List (Decl .impure)}
  {decls' : Array (Decl .impure)} {B : Name → Prop}

/-- The new declarations are named like declarations that the pass creates. -/
theorem news_form
    (hs : Shape env B S R cache decls auxs outs boxeds decls') (hfr : NamesFresh decls auxs boxeds)
    (hunsavedRL : ∀ d ∈ decls,
      R[mkBoxedName d.name]? = none
        ∧ ∀ i, R[d.name ++ (`_boxed_const).appendIndexAfter i]? = none)
    : ∀ d ∈ auxs.flatten ++ boxeds,
      (∃ src ∈ decls.toList, ∃ i, d.name = src.name ++ (`_boxed_const).appendIndexAfter i)
        ∨ ∃ src ∈ decls.toList, d.name = mkBoxedName src.name := by
  obtain ⟨Aux, hrel, -, hauxs, -, hbox, -⟩ := hs
  intro d hd
  rcases List.mem_append.1 hd with hd | hd
  · obtain ⟨as, has, hd'⟩ := List.mem_flatten.1 hd
    exact .inl (hfr.auxNames as has d hd')
  · obtain ⟨o, ho, hbv⟩ := hbox.exists_of_mem_right hd
    obtain ⟨hopre, hreq⟩ := List.mem_filter.1 ho
    rcases mem_pre hopre with ⟨as, has, hoa⟩ | hout
    · obtain ⟨v, t₁, t₂, -, hbd, -⟩ := hauxs as has o hoa
      obtain ⟨src, hsrc, i, hn⟩ := hfr.auxNames as has o hoa
      have hrl0 : R[o.name]? = none := hn ▸ (hunsavedRL src (by simpa using hsrc)).2 i
      exact absurd hbd.1 (RequiresBoxedVersion.params_ne hreq hrl0)
    · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout
      exact .inr ⟨d₁, hd₁, by rw [hbv.name, hr.name_eq]⟩

theorem news_unsaved
    (hs : Shape env B S R cache decls auxs outs boxeds decls') (hfr : NamesFresh decls auxs boxeds)
    (hunsavedRL : ∀ d ∈ decls,
      R[mkBoxedName d.name]? = none
        ∧ ∀ i, R[d.name ++ (`_boxed_const).appendIndexAfter i]? = none)
    (hu : BoxingNamesUnsaved decls S)
    : ∀ d ∈ auxs.flatten ++ boxeds, S[d.name]? = none := by
  intro d hd
  rcases news_form hs hfr hunsavedRL d hd with ⟨src, hsrc, i, he⟩ | ⟨src, hsrc, he⟩
  · rw [he]; exact (hu src (by simpa using hsrc)).2 i
  · rw [he]; exact (hu src (by simpa using hsrc)).1

theorem news_form'
    (hs : Shape env B S R cache decls auxs outs boxeds decls') (hfr : NamesFresh decls auxs boxeds)
    (hunsavedRL : ∀ d ∈ decls,
      R[mkBoxedName d.name]? = none
        ∧ ∀ i, R[d.name ++ (`_boxed_const).appendIndexAfter i]? = none)
    : ∀ d ∈ auxs.flatten ++ boxeds, BoxingNameForm d.name := by
  intro d hd
  rcases news_form hs hfr hunsavedRL d hd with ⟨src, -, i, he⟩ | ⟨src, -, he⟩
  · exact .inr ⟨src.name, i, he⟩
  · exact .inl ⟨src.name, he⟩

theorem frame_saved
    {s' : CompilerM.State} {impureDecls : Std.HashMap Name (Decl .impure)}
    (hs : Shape env B S R cache decls auxs outs boxeds decls') (hfr : NamesFresh decls auxs boxeds)
    (hunsavedRL : ∀ d ∈ decls,
      R[mkBoxedName d.name]? = none
        ∧ ∀ i, R[d.name ++ (`_boxed_const).appendIndexAfter i]? = none)
    (hu : BoxingNamesUnsaved decls S) (hsv : Saved S impureDecls (auxs.flatten ++ boxeds) s')
    {n : Name} (hn : (S[n]?).isSome)
    : s'.impureSigs[n]? = S[n]? :=
  hsv.sigsFrame n fun d hd he => by rw [← he, news_unsaved hs hfr hunsavedRL hu d hd] at hn; cases hn

theorem frame_form
    {s' : CompilerM.State} {impureDecls : Std.HashMap Name (Decl .impure)}
    (hs : Shape env B S R cache decls auxs outs boxeds decls') (hfr : NamesFresh decls auxs boxeds)
    (hunsavedRL : ∀ d ∈ decls,
      R[mkBoxedName d.name]? = none
        ∧ ∀ i, R[d.name ++ (`_boxed_const).appendIndexAfter i]? = none)
    (hsv : Saved S impureDecls (auxs.flatten ++ boxeds) s')
    {n : Name} (hn : ¬ BoxingNameForm n)
    : s'.impureSigs[n]? = S[n]? :=
  hsv.sigsFrame n fun d hd he => hn (he ▸ news_form' hs hfr hunsavedRL d hd)

theorem new_saved
    {s' : CompilerM.State} {impureDecls : Std.HashMap Name (Decl .impure)}
    (hfr : NamesFresh decls auxs boxeds) (hsv : Saved S impureDecls (auxs.flatten ++ boxeds) s')
    {d : Decl .impure} (hd : d ∈ auxs.flatten ++ boxeds)
    : s'.impureSigs[d.name]? = some d.toSignature := by
  obtain ⟨d', hd', hn, hS, -⟩ := hsv.saved d hd
  have hnd : ((auxs.flatten ++ boxeds).map (·.name)).Nodup := by simpa [newNames] using hfr.nodup
  rw [nodup_name_eq hnd hd hd' hn] at hS
  exact hS

theorem new_savedDecl
    {s' : CompilerM.State} {impureDecls : Std.HashMap Name (Decl .impure)}
    (hfr : NamesFresh decls auxs boxeds) (hsv : Saved S impureDecls (auxs.flatten ++ boxeds) s')
    {d : Decl .impure} (hd : d ∈ auxs.flatten ++ boxeds)
    : s'.impureDecls[d.name]? = some d := by
  obtain ⟨d', hd', hn, -, hD⟩ := hsv.saved d hd
  rwa [List.eq_of_nodup_map hfr.nodup hd' hd hn] at hD

/--
The pass saves no signature that needs a boxed version: the new declarations are boxed versions or
auxiliary declarations without parameters.
-/
theorem needsBoxed_saved
    (E : Environment)
    {s' : CompilerM.State} {impureDecls : Std.HashMap Name (Decl .impure)}
    (hs : Shape env B S R cache decls auxs outs boxeds decls') (hfr : NamesFresh decls auxs boxeds)
    (hunsavedRL : ∀ d ∈ decls,
      R[mkBoxedName d.name]? = none
        ∧ ∀ i, R[d.name ++ (`_boxed_const).appendIndexAfter i]? = none)
    (hu : BoxingNamesUnsaved decls S) (hsv : Saved S impureDecls (auxs.flatten ++ boxeds) s')
    (hrl : s'.resultLayouts = R)
    (hboxeds : ∀ b ∈ boxeds, IsBoxedName b.name)
    : NeedsBoxed E s'.sigs = NeedsBoxed E (mkSigs S R) := by
  funext f
  by_cases hf : ∀ d ∈ auxs.flatten ++ boxeds, d.name ≠ f
  · simp only [NeedsBoxed, CompilerM.StateModel.sigs, mkSigs, hsv.sigsFrame f hf, hrl]; rfl
  obtain ⟨d, hd, rfl⟩ : ∃ d ∈ auxs.flatten ++ boxeds, d.name = f := by simpa using hf
  have hS := news_unsaved hs hfr hunsavedRL hu d hd
  rcases List.mem_append.1 hd with ha | hb
  · obtain ⟨-, -, -, hauxs, -⟩ := hs
    obtain ⟨as, has, hda⟩ := List.mem_flatten.1 ha
    obtain ⟨v, t₁, t₂, -, ⟨hps, -⟩, -⟩ := hauxs as has d hda
    obtain ⟨src, hsrc, i, hn⟩ := hfr.auxNames as has d hda
    have hrl0 : R[d.name]? = none := hn ▸ (hunsavedRL src (by simpa using hsrc)).2 i
    simp only [NeedsBoxed, CompilerM.StateModel.sigs, mkSigs, new_saved hfr hsv hd, hS, hrl, hrl0,
      Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false, and_false,
      eq_iff_iff, iff_false]
    exact fun h => RequiresBoxedVersion.params_ne h.2 rfl hps
  · simp [NeedsBoxed, hboxeds d hb]

end Store

/-! ## The `let`s of the input -/

theorem Code.ImpureTypedInv.letDecl
    {st : ImpureStage} {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {c : Code .impure} {JK : JPreCtx}
    {K : KCtx} {E : FVarId → Prop} (h : Code.ImpureTypedInv st S R retTy rl? JK K E c)
    : ∀ ld ∈ Code.letDecls c, ∃ K', LetValue.ImpureTypedInv st S K' ld.type ld.value :=
  Code.AllH.letDecls
    (H := fun
      | .let ld => ∃ K', LetValue.ImpureTypedInv st S K' ld.type ld.value
      | _ => True)
    (h.allH
      (fun K _ hv => ⟨K, hv⟩)
      fun i _ hi => by cases i <;> first | trivial | exact (hi _ rfl).elim)

mutual

theorem Code.letDecls_refs
    : ∀ {c : Code .impure} {ld : LetDecl .impure},
      ld ∈ Code.letDecls c → ∀ {f as h}, ld.value = .fap f as h → Code.Refs c f
  | .let decl k, ld, hld, f, as, h, he => by
    rcases List.mem_cons.1 hld with rfl | hld
    · exact .inl ⟨as, .inl he⟩
    · exact .inr (Code.letDecls_refs (c := k) hld he)
  | .letValues _ _ _ k _, _, hld, _, _, _, he =>
    .inr (Code.letDecls_refs (c := k) hld he)
  | .jp ⟨_, _, _, _, b⟩ k, _, hld, _, _, _, he =>
    (List.mem_append.1 hld).imp (Code.letDecls_refs (c := b) · he)
      (Code.letDecls_refs (c := k) · he)
  | .cases ⟨_, _, _, ⟨alts⟩⟩, _, hld, _, _, _, he =>
    Alts.letDecls_refs (alts := alts) hld he
  | .oset _ _ _ k _, _, hld, _, _, _, he
  | .uset _ _ _ k _, _, hld, _, _, _, he
  | .sset _ _ _ _ _ k _, _, hld, _, _, _, he
  | .setTag _ _ k _, _, hld, _, _, _, he
  | .inc _ _ _ _ k _, _, hld, _, _, _, he
  | .dec _ _ _ _ _ k _, _, hld, _, _, _, he
  | .del _ k _, _, hld, _, _, _, he =>
    Code.letDecls_refs (c := k) hld he
  | .jmp .., _, hld, _, _, _, _
  | .return .., _, hld, _, _, _, _
  | .returnValues .., _, hld, _, _, _, _
  | .unreach .., _, hld, _, _, _, _
  | .fun .., _, hld, _, _, _, _ =>
    nomatch hld

theorem Alts.letDecls_refs
    : ∀ {alts : List (Alt .impure)} {ld : LetDecl .impure},
      ld ∈ Alts.letDecls alts → ∀ {f as h}, ld.value = .fap f as h → Alts.Refs alts f
  | [], _, hld, _, _, _, _ => nomatch hld
  | .ctorAlt _ k _ :: alts, _, hld, _, _, _, he
  | .default k :: alts, _, hld, _, _, _, he
  | .alt _ _ k _ :: alts, _, hld, _, _, _, he =>
    (List.mem_append.1 hld).imp (Code.letDecls_refs (c := k) · he)
      (Alts.letDecls_refs (alts := alts) · he)

end

/-! ## Auxiliary declarations -/

theorem auxDecl_rcPre
    {S₀ T : Std.HashMap Name (Signature .impure)} {RL : Std.HashMap Name ResultLayout}
    {st : ImpureStage} {v : LetValue .impure}
    {t₁ t₂ : Expr} {d : Decl .impure} (hcv : IsConst v) (hbd : BoxConstDecl v t₁ t₂ d)
    (he : TypesEqv t₁ t₂ = false) (hs : t₂.isScalar = false) (hk₂ : KnownImpureTy t₂)
    {ty : Expr}
    (ht₁ : t₁ = correctType S₀ ty v) (hlt : ∃ K, LetValue.ImpureTypedInv st (mkSigs S₀ RL) K ty v)
    (hfr : ∀ f h, v = .fap f #[] h → T[f]? = S₀[f]?)
    : Decl.RcPre (mkSigs T RL) d := by
  obtain ⟨hp, hdt, c, hc, hcode⟩ := hbd
  have ho₂ : IsObjTy t₂ := hk₂.isObjTy_iff_isScalar.2 hs
  have hs₁ : ¬ IsObjTy t₁ := (typesEqv_false he).resolve_right (· ho₂)
  unfold Decl.RcPre
  rw [hc, hp]
  match c, hcode with
  | .let ⟨x₁', _, t₁'', v'⟩ (.let ⟨x₂', _, t₂', .box t₁' x₁⟩ (.return x₂)),
      ⟨hv', hy, hz, hne, he₁, he₂, hty⟩ =>
    subst hv' hy hz hty
    have hs₁' : ¬ IsObjTy t₁' := fun h => hs₁ (isObjTy_of_beq he₁ h)
    have ho₂' : IsObjTy t₂' := (isObjTy_iff_of_beq he₂).2 ho₂
    obtain ⟨K, hlt⟩ := hlt
    have hv : LetValue.RcPre (mkSigs T RL) (fun _ => none) t₁' v' := by
      cases v' with
      | lit l =>
        show ScalarTy.ofExpr? t₁' = l.scalarTy?
        rw [ofExpr?_of_beq he₁, ht₁]
        cases l <;> simp only [correctType]
          <;> first | exact hlt | rfl | (split <;> first | exact hlt | rfl)
      | fap f as =>
        have has : as = #[] := hcv
        subst has
        obtain ⟨hd, ⟨rt, hrt, -⟩, hnd, -⟩ := hlt
        have hnd := hnd rfl
        cases hS : S₀[f]? with
        | none => simp [Sigs.ret, mkSigs, hS] at hrt
        | some sig =>
          have hT : T[f]? = some sig := (hfr f _ rfl).trans hS
          have ht₁' : t₁ = sig.type := by rw [ht₁]; simp [correctType, hS]
          exact ⟨
            hd,
            sig.type,
            by simp [Sigs.ret, mkSigs, hT],
            ht₁' ▸ (isObjTy_iff_of_beq he₁).symm,
            fun hi => ignored_of_beq' he₁ (ht₁' ▸ hi),
            fun _ => hnd,
            fun h => absurd rfl h
          ⟩
      | _ => exact absurd hcv id
    have hrc : ∀ n y h, v' ≠ .reset n y h := fun n y h he => by
      cases v' <;> first | exact hcv.elim | cases he
    have hru : ∀ w info u as h, v' ≠ .reuse w info u as h := fun w info u as h he => by
      cases v' <;> first | exact hcv.elim | cases he
    refine ⟨
      rfl,
      hv,
      fun n y h he => absurd he (hrc n y h),
      fun w info u as h he => absurd he (hru w info u as h),
      by simp [KCtx.bind, KCtx.set, KCtx.bindParams, hne],
      ⟨ho₂', hs₁', _, KCtx.bind_self _ _ _ _ _ _, ?_, rfl⟩,
      (fun _ _ _ h => nomatch h),
      (fun _ _ _ _ _ h => nomatch h),
      ?_
    ⟩
    · simp [isPossibleRef_of_not_isObjTy hs₁']
    · refine ⟨_, KCtx.bind_self _ _ _ _ _ _, by simp only; split <;> simp [LetValue.rcKind], ?_⟩
      exact (isObjTy_iff_of_beq he₂).trans (isObjTy_iff_of_beq hdt).symm

/-! ## Boxed versions -/

theorem isObjTy_boxed (e : Expr) : IsObjTy e.boxed :=
  (KnownImpureTy.boxed e).isObjTy_iff.2 (Expr.boxed_ofExpr? e)

theorem boxed_argObj (e : Expr) : e.boxed.isPossibleRef ∨ e.boxed = tagged ∨ e.boxed = void := by
  unfold ImpureType.Lean.Expr.boxed
  split <;> first | exact .inl rfl | exact .inr (.inl rfl)

theorem KCtx.bindParams_mem {K : KCtx}
    : ∀ {ps : List (Param .impure)},
      (ps.map (·.fvarId)).Nodup
        → ∀ p ∈ ps, ∃ inf, K.bindParams ps p.fvarId = some inf ∧ inf.ty = p.type ∧ inf.kind ≠ .token
  | [], _, _, hp => nomatch hp
  | q :: ps, hnd, p, hp => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [KCtx.bindParams, KCtx.bindParams_not_mem (by simpa using hnd.1), KCtx.bind_self]
      exact ⟨_, rfl, rfl, by split <;> simp⟩
    · exact KCtx.bindParams_mem (K := K.bind q.fvarId q.type .obj none q.borrow) hnd.2 p hp

theorem KCtx.bindParams_some {K : KCtx} {z : FVarId} {inf : KInfo}
    : ∀ {ps : List (Param .impure)},
      K.bindParams ps z = some inf → K z = some inf ∨ ∃ p ∈ ps, p.fvarId = z ∧ inf.ty = p.type
  | [], h => .inl h
  | q :: ps, h => by
    rcases KCtx.bindParams_some (K := K.bind q.fvarId q.type .obj none q.borrow) (ps := ps) h with
      h | ⟨p, hp, he, ht⟩
    · by_cases he : z = q.fvarId
      · subst he
        rw [KCtx.bind_self] at h
        cases h
        exact .inr ⟨q, List.mem_cons_self, rfl, rfl⟩
      · rw [KCtx.bind_ne _ _ _ _ _ he] at h; exact .inl h
    · exact .inr ⟨p, .tail _ hp, he, ht⟩

theorem BoxedCode.rcPre
    {T : Std.HashMap Name (Signature .impure)} {RL : Std.HashMap Name ResultLayout}
    {f : Name} {ps qs : Array (Param .impure)}
    {rt : Expr} {rl? : Option ResultLayout} {R : FVarId → Prop}
    (hT : Sigs.ret (mkSigs T RL) f = some rt ∧ Sigs.params (mkSigs T RL) f = some qs)
    (hder : borrowedDerived f = none) (hq : qs ≠ #[])
    (hpb : ∀ (i : Nat) (h₁ : i < ps.size) (h₂ : i < qs.size), ps[i].type = qs[i].type.boxed)
    (hpnd : (ps.toList.map (·.fvarId)).Nodup) (hrk : KnownImpureTy rt)
    (hqk : ∀ (i : Nat) (h : i < qs.size), KnownImpureTy qs[i].type)
    : ∀ {σ : CastVars} {c : Code .impure} {K : KCtx} {E : FVarId → Prop},
      BoxedCode f ps qs rt σ c
        → (∀ (i : Nat) (h : i < ps.size), ∃ inf,
          K ps[i].fvarId = some inf ∧ inf.ty = ps[i].type ∧ inf.kind ≠ .token)
        → (∀ u p,
          σ u = some p
            → ∀ (i : Nat) (h₁ : i < ps.size) (h₂ : i < qs.size),
              ps[i].fvarId = p → ∃ inf, K u = some inf ∧ inf.ty = qs[i].type ∧ inf.kind ≠ .token)
        → (∀ z inf, K z = some inf → ¬ IsIgnoredTy inf.ty) → (∀ z, K z ≠ none → z ∉ Code.binders c)
        → (Code.binders c).Nodup
        → Code.RcPre (mkSigs T RL) R rt.boxed rl? (fun _ => none) K E c := by
  intro σ c K E h
  induction h generalizing K E with
  | @unbox σ u bn type p c hi hc ih =>
    intro hK hσ hign hfr hnd
    obtain ⟨i, h₁, h₂, hp, htype, hsc⟩ := hi
    simp only [Code.binders, List.nodup_cons] at hnd
    have hu : K u = none := fresh_none hfr (by simp [Code.binders])
    obtain ⟨inf, hinf, hty, hk⟩ := hK i h₁
    have hsc' : ¬ IsObjTy type := fun h => by
      rw [htype] at h; rw [isScalar_eq_false_of_isObjTy h] at hsc; cases hsc
    refine ⟨
      hu,
      ⟨
        hsc',
        KCtx.toRc_live (hp ▸ hinf) hk,
        KCtx.toRc_argObj (hp ▸ hinf) (by rw [hty, hpb i h₁ h₂]; exact boxed_argObj _)
      ⟩,
      (fun _ _ _ h => nomatch h),
      (fun _ _ _ _ _ h => nomatch h),
      ih
        (fun i' h' => ?_)
        (fun u' p' hs i' h₁' h₂' he => ?_)
        (fun z inf' hz => ?_)
        (fresh_bind hfr (fun z hz => by simp [Code.binders, hz]) hnd.1) hnd.2
    ⟩
    · obtain ⟨inf', h', ht', hk'⟩ := hK i' h'
      have hne : ps[i'].fvarId ≠ u := fun he => by rw [he, hu] at h'; cases h'
      exact ⟨inf', by rw [KCtx.bind_ne _ _ _ _ _ hne]; exact h', ht', hk'⟩
    · by_cases he' : u' = u
      · subst he'
        simp only [CastVars.set, ↓ reduceIte, Option.some.injEq] at hs
        subst hs
        have hii : i' = i :=
          (hpnd.getElem_inj (hi := by simpa using h₁') (hj := by simpa using h₁)).1
            (by simp [he, hp])
        subst hii
        refine ⟨_, KCtx.bind_self _ _ _ _ _ _, htype, ?_⟩
        simp only
        split <;> simp [LetValue.rcKind]
      · simp only [CastVars.set, he', ↓ reduceIte] at hs
        obtain ⟨inf', h', ht', hk'⟩ := hσ u' p' hs i' h₁' h₂' he
        exact ⟨inf', by rw [KCtx.bind_ne _ _ _ _ _ he']; exact h', ht', hk'⟩
    · by_cases he : z = u
      · subst he
        rw [KCtx.bind_self] at hz
        cases hz
        intro hI
        simp only at hI
        exact hsc' (by rcases hI with h | h <;> simp [h, IsObjTy])
      · rw [KCtx.bind_ne _ _ _ _ _ he] at hz; exact hign z inf' hz
  | @call σ res bn type args tail hsz hqs hargs htype htail =>
    intro hK hσ hign hfr hnd
    rw [htype]
    simp only [Code.binders, List.nodup_cons] at hnd
    have hres : K res = none := fresh_none hfr (by simp [Code.binders])
    have harg
        : ∀ (i : Nat) (h₁ : i < args.size) (h₂ : i < qs.size), ∃ y inf,
          args[i] = .fvar y ∧ K y = some inf ∧ inf.kind ≠ .token
            ∧ (IsObjTy inf.ty ↔ IsObjTy qs[i].type) ∧ ¬ IsIgnoredTy inf.ty := by
      intro i h₁ h₂
      have h₀ : i < ps.size := hsz ▸ h₁
      rcases hargs i h₀ h₁ h₂ with ⟨ha, hsc⟩ | ⟨u, ha, hs, hsc⟩
      · obtain ⟨inf, hinf, hty, hk⟩ := hK i h₀
        refine ⟨_, inf, ha, hinf, hk, ?_, hign _ _ hinf⟩
        rw [hty, hpb i h₀ h₂]
        exact iff_of_true (isObjTy_boxed _) ((hqk i h₂).isObjTy_iff_isScalar.2 hsc)
      · obtain ⟨inf, hinf, hty, hk⟩ := hσ u _ hs i h₀ h₂ rfl
        exact ⟨u, inf, ha, hinf, hk, by rw [hty], hign _ _ hinf⟩
    have hne : args ≠ #[] := fun he =>
      hq (by rw [← Array.size_eq_zero_iff] at he ⊢; rw [hqs, ← hsz, he])
    refine ⟨
      hres,
      ⟨
        hder,
        rt,
        hT.1,
        Iff.rfl,
        id,
        fun h => absurd h hne,
        fun _ => ⟨qs, hT.2, by rw [hqs, hsz], ?_, ?_⟩
      ⟩,
      (fun _ _ _ h => nomatch h),
      (fun _ _ _ _ _ h => nomatch h),
      ?_
    ⟩
    · refine ArgsFit.of_getElem fun i h₁ h₂ => ?_
      simp only [Array.length_toList] at h₁ h₂
      obtain ⟨y, inf, ha, hinf, -, ho, hi⟩ := harg i h₂ h₁
      simp only [Array.getElem_toList, ha]
      exact KCtx.toRc_argFits hinf ho (fun h => absurd h hi)
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      simp only [Array.length_toList] at hi
      obtain ⟨y, inf, ha, hinf, hk, -⟩ := harg i hi (by rw [hqs, ← hsz]; exact hi)
      simp only [Array.getElem_toList, ha]
      exact KCtx.toRc_live hinf hk
    · have hk0 : LetValue.rcKind (.fap f args) ≠ .token := by
        rcases args with ⟨_ | _⟩ <;> simp [LetValue.rcKind]
      have hkres
          : (if rt.isPossibleRef then LetValue.rcKind (.fap f args) else RcKind.nonref)
            ≠ .token := by
        split
        · exact hk0
        · simp
      unfold BoxedTail at htail
      split at htail
      · obtain ⟨rfl, hsc⟩ := htail
        exact ⟨
          _,
          KCtx.bind_self _ _ _ _ _ _,
          hkres,
          iff_of_true (hrk.isObjTy_iff_isScalar.2 hsc) (isObjTy_boxed rt)
        ⟩
      · next r _ t ty x y =>
          obtain ⟨hx, hy, ht, hty, hsc⟩ := htail
          rw [hx, hy, ht, hty]
          rw [hy] at hnd hfr
          simp only [Code.binders, List.mem_cons, List.not_mem_nil, or_false] at hnd
          have hsc' : ¬ IsObjTy rt := fun h => by
            rw [isScalar_eq_false_of_isObjTy h] at hsc; cases hsc
          refine ⟨
            by
              rw [KCtx.bind_ne _ _ _ _ _ (Ne.symm hnd.1)]
              exact fresh_none hfr (by simp [Code.binders]),
            ⟨isObjTy_boxed rt, hsc', _, KCtx.bind_self _ _ _ _ _ _, hkres, rfl⟩,
            (fun _ _ _ h => nomatch h),
            (fun _ _ _ _ _ h => nomatch h),
            _,
            KCtx.bind_self _ _ _ _ _ _,
            by split <;> simp [LetValue.rcKind],
            Iff.rfl
          ⟩
      · exact htail.elim

theorem boxedVersion_rcPre
    {T : Std.HashMap Name (Signature .impure)} {RL : Std.HashMap Name ResultLayout}
    {o b : Decl .impure}
    (hb : IsBoxedVersion o b) (hT : T[o.name]? = some o.toSignature)
    (hder : borrowedDerived o.name = none) (hq : o.params ≠ #[]) (hrk : KnownImpureTy o.type)
    (hqk : ∀ p ∈ o.params.toList, KnownImpureTy p.type)
    : Decl.RcPre (mkSigs T RL) b := by
  obtain ⟨c, hc, hcode | ⟨i, h₁, h₂, -, rfl⟩⟩ := hb.body
  · have hu := hb.uniqueBinders
    unfold Decl.UniqueBinders at hu
    rw [hc] at hu
    obtain ⟨hpn, hbn, hdisj⟩ := List.nodup_append.1 hu
    unfold Decl.RcPre
    rw [hc, hb.type]
    refine hcode.rcPre ⟨by simp [Sigs.ret, mkSigs, hT], by simp [Sigs.params, mkSigs, hT]⟩ hder hq
      (fun i h₁ h₂ => (hb.paramTypes i h₁ h₂).1)
      hpn hrk
      (fun i h => hqk _ (Array.getElem_mem_toList h))
      (fun i h => ?_)
      (fun _ _ h => nomatch h)
      (fun z inf hz => ?_)
      (fun z hz hm => ?_)
      hbn
    · exact KCtx.bindParams_mem hpn _ (Array.getElem_mem_toList h)
    · rcases KCtx.bindParams_some hz with hz | ⟨p, hp, -, ht⟩
      · cases hz
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
        simp only [Array.length_toList] at hi
        rw [ht, Array.getElem_toList, (hb.paramTypes i hi (hb.params ▸ hi)).1]
        exact Expr.boxed_not_ignored _
    · cases hK : KCtx.bindParams (fun _ => none) b.params.toList z with
      | none => exact hz hK
      | some inf =>
        rcases KCtx.bindParams_some hK with hz' | ⟨p, hp, he, -⟩
        · cases hz'
        · exact hdisj z (he ▸ List.mem_map_of_mem hp) z hm rfl
  · have hu := hb.uniqueBinders
    unfold Decl.UniqueBinders at hu
    rw [hc] at hu
    have hpn : (b.params.toList.map (·.fvarId)).Nodup := (List.nodup_append.1 hu).1
    unfold Decl.RcPre
    rw [hc, hb.type]
    obtain ⟨inf, hinf, hty, hnt⟩ := KCtx.bindParams_mem hpn _ (Array.getElem_mem_toList h₁)
    refine ⟨inf, hinf, hnt, ?_⟩
    rw [hty, (hb.paramTypes i h₁ h₂).1]
    exact iff_of_true (isObjTy_boxed _) (isObjTy_boxed _)

/-! ## Output declarations -/

theorem outDecl_rcPre
    {B : Name → Prop} {Aux : AuxName} {S₀ T : Std.HashMap Name (Signature .impure)}
    {RL : Std.HashMap Name ResultLayout}
    (G : GHyps B Aux S₀ T RL)
    {d₁ d₂ : Decl .impure}
    (hr : Rel B Aux S₀ RL d₁ d₂) (hwf : Decl.WF d₁)
    (hS₀d : (S₀[d₁.name]?).isSome) (hTd : (T[d₁.name]?).isSome)
    (hty : Decl.ImpureTypedInv ⟨true, true⟩ (mkSigs S₀ RL) d₁)
    (hdead : Decl.ResetsDead d₁) (hcok : Decl.CasesOk CasesObjTy d₁)
    (hex : Decl.ExpectsKnown S₀ RL d₁)
    (hrefs : ∀ c, d₁.value = .code c → ∀ f, Code.Refs c f → T[f]? = S₀[f]? ∧ ¬ IsBoxedName f)
    : Decl.RcPre (mkSigs T RL) d₂ := by
  obtain ⟨mid, hm, hv, hu, rfl⟩ := hr
  have hcl := hwf.closed
  have hnm : mid.name = d₁.name := congrArg (·.name) hm
  have hpar : mid.params = d₁.params := congrArg (·.params) hm
  have htyp : mid.type = d₁.type := congrArg (·.type) hm
  unfold Decl.UniqueBinders at hu
  unfold Decl.Closed at hcl
  unfold DeclValue.Box at hv
  unfold Decl.RcPre
  simp only [ElimDeadSpec.Decl.value_elimDeadVars]
  have hn2 : (ElimDeadSpec.Decl.elimDeadVars mid).name = d₁.name := hnm
  have hp2 : (ElimDeadSpec.Decl.elimDeadVars mid).params = d₁.params := hpar
  have ht2 : (ElimDeadSpec.Decl.elimDeadVars mid).type = d₁.type := htyp
  obtain ⟨sgT, hsgT⟩ := Option.isSome_iff_exists.1 hTd
  have hrlT : (mkSigs T RL).resultLayout d₁.name = RL[d₁.name]? := by
    simp [Sigs.resultLayout, mkSigs, hsgT]
  rw [hn2, hp2, ht2, hrlT]
  rcases hv₁ : d₁.value with c₁ | e₁ <;> rcases hv₂ : mid.value with c₂ | e₂
    <;> simp only [hv₁, hv₂, DeclValue.mapCode] at hv hu hcl ⊢
  · simp only [Decl.paramIds, hpar] at hu hcl
    obtain ⟨hpn, hbn, hdisj⟩ := List.nodup_append.1 hu
    have P1 := Decl.box_rcPreW G hv₁ hS₀d hv hty hdead hcok hex (hrefs c₁ hv₁) hu
    have hyg : Code.Hygienic c₂ := ⟨
      hbn,
      fun x hx hm => by
        rcases hx with hx | hx
        · rcases hv.fv x hx with hx | hx
          · exact hdisj x (hcl.1 x hx) x hm rfl
          · exact hx rfl
        · exact hcl.2 x (hv.jfv x hx)
    ⟩
    refine Code.ED.rcPre (R := Code.ResetTarget c₁)
      (fun x h => hv.resetTarget x ((ElimDeadSpec.Code.ed_elimDead c₂ _).resetTarget x h))
      (ElimDeadSpec.Code.ed_elimDead c₂ _) P1 hyg
      (InternalizeSpec.Code.Hygienic.kindsSep c₂ hyg)
      (fun _ h => by cases h)
      (fun _ => id)
      (KCtx.ObjTy.empty.bindParams _)
      (fun _ h => h.elim)
      ?_
    exact {
      kdom := fun x i'' h => ⟨i'', h, InfoRel.refl _ _ _⟩
      kout := fun x i h _ => by rw [h]; simp
      jdom := fun _ _ h => nomatch h
      jout := fun _ _ h => nomatch h
      jhyg := fun _ _ h => by obtain ⟨_, h, _⟩ := h; cases h
      excl := fun _ h => h.elim
    }
  all_goals first | trivial | exact hv.elim

end Lean.Compiler.LCNF.ExplicitBoxingSpec

namespace Lean.Compiler.LCNF

open Sem ExplicitBoxingSpec ImpureType

/--
The output of `explicitBoxing` satisfies the precondition of `explicitRc` (`Decl.RcPre`), its join
points are recorded in the local context, and the facts about the impure declaration store and the
auxiliary declaration cache that this needs hold again afterwards, if the input is typed
(`Decl.ImpureTypedInv`).
-/
theorem explicitBoxing_rcPre
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hrun : ExplicitBoxingSpec.Runs decls ctx s decls' s') (hwf : Decls.WF decls)
    (hvd : VarsDisjoint decls) (hnames : BoxingNamesFree decls)
    (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    (hextra : ∀ decl ∈ decls, Decl.ExtraTypesClosed decl) (hphase : ctx.phase = .impure)
    (hs : ∀ decl ∈ decls, ExplicitBoxingSpec.Pre decl s) (hl : LCtx.TypesClosed s.lctx)
    (hsig : SigsTypesClosed s.impureSigs)
    (hsn : ∀ (f : Name) (sig : Signature .impure), s.impureSigs[f]? = some sig → sig.name = f)
    (htyped : ∀ decl ∈ decls, Decl.ImpureTypedInv ⟨true, true⟩ s.sigs decl)
    (hcases : ∀ decl ∈ decls, Decl.CasesOk CasesObjTy decl)
    (hdead : ∀ decl ∈ decls, Decl.ResetsDead decl) (hderived : DerivedParamsObj s.impureSigs)
    (hsaved : ∀ decl ∈ decls, s.impureSigs[decl.name]? = some decl.toSignature)
    (hborrowed : BorrowedSigsAgree s.impureSigs)
    (hborrowedNames : ∀ decl ∈ decls, ∀ f fB, (f, fB) ∈ borrowedVariants → decl.name ≠ fB)
    (hcache : AuxCacheSound s.impureSigs s.auxDeclCache)
    (hunsaved : BoxingNamesUnsaved decls s.impureSigs)
    (hunsavedRL : ∀ decl ∈ decls,
      s.resultLayouts[mkBoxedName decl.name]? = none
        ∧ ∀ i, s.resultLayouts[decl.name ++ (`_boxed_const).appendIndexAfter i]? = none)
    (hnullRL : ∀ (f : Name) (sg : Signature .impure),
      s.impureSigs[f]? = some sg → sg.params.isEmpty → s.resultLayouts[f]? = none)
    (hborrow : ∀ f fB, (f, fB) ∈ borrowedVariants → NeedsBoxed s.env s.sigs fB)
    (hex : BoxedSigsExist s.env s.impureSigs s'.impureSigs s.resultLayouts s'.resultLayouts)
    (hsk : SigImpureTypesKnown s.impureSigs)
    (hbi : BuiltinSigsAgree s.impureSigs) (htk : ∀ decl ∈ decls, Decl.ImpureTypesKnown decl)
    (hctk : ∀ decl ∈ decls, Decl.CasesImpureTypesKnown decl)
    : (∀ decl ∈ decls', Decl.RcPre s'.sigs decl) ∧ s'.sigs.Agrees decls'
      ∧ (∀ decl ∈ decls', Decl.JpsInLCtx s'.lctx decl) ∧ BorrowedSigsAgree s'.impureSigs
      ∧ BuiltinSigsAgree s'.impureSigs ∧ AuxCacheSound s'.impureSigs s'.auxDeclCache := by
  obtain ⟨auxs, outs, boxeds, hshape, hfresh, hjps, hcext, hsv, -, hrl⟩ :=
    explicitBoxing_run_shape hrun hwf hvd
      (fun decl hd => Decl.ImpureTypedInv.preBoxing (htyped decl hd))
      hnames htc hextra hphase hs hl hsig hsn
  have hsigs' : s'.sigs = mkSigs s'.impureSigs s.resultLayouts := by
    funext f; simp only [CompilerM.StateModel.sigs, mkSigs, hrl]; rfl
  have hframe : ∀ {n : Name}, (s.impureSigs[n]?).isSome → s'.impureSigs[n]? = s.impureSigs[n]? :=
    fun hn => frame_saved hshape hfresh hunsavedRL hunsaved hsv hn
  have hform : ∀ {n : Name}, ¬ BoxingNameForm n → s'.impureSigs[n]? = s.impureSigs[n]? := fun hn =>
    frame_form hshape hfresh hunsavedRL hsv hn
  have hnewb
      : ∀ d ∈ auxs.flatten ++ boxeds, ∀ f fB,
        (f, fB) ∈ borrowedVariants → d.name ≠ f ∧ d.name ≠ fB := fun d hd =>
    builtin_saved hborrowed (news_unsaved hshape hfresh hunsavedRL hunsaved d hd)
  have hrefs
      : ∀ d ∈ decls, ∀ c,
        d.value = .code c
          → ∀ f, Code.Refs c f → s'.impureSigs[f]? = s.impureSigs[f]? ∧ ¬ IsBoxedName f :=
    fun d hd c hc f hf =>
      ⟨hform ((hnames d hd).2.2 c hc f hf), not_isBoxedName ((hnames d hd).2.2 c hc f hf)⟩
  have hexk : ∀ d ∈ decls, Decl.ExpectsKnown s.impureSigs s.resultLayouts d := fun d hd =>
    Decl.expectsKnown_of_impureTypedInv hsk (by simp [hsaved d hd]) (htyped d hd) (htk d hd)
      (hctk d hd)
  obtain ⟨Aux, hrel, hlen, hauxs, hAux, hbox, hdecls'⟩ := hshape
  have G : GHyps (BoxedRequired s.env s.sigs) Aux s.impureSigs s'.impureSigs s.resultLayouts := by
    refine ⟨fun a v t₁ U hA => ?_, hderived, fun f hB hT => ?_, fun f hB hn => ?_⟩
    rotate_left
    · refine ⟨borrowedDerived_none fun g fB h he => hB (he ▸ (hborrow g fB h).2), ?_⟩
      intro ps hps hpos
      simp only [Sigs.params, mkSigs, hT] at hps
      cases hsg : s.impureSigs[f]? with
      | none => simp [hsg] at hps
      | some sg =>
        simp only [hsg, Option.map_some, Option.some.injEq] at hps
        subst hps
        have hreq : RequiresBoxedVersion s.env ⟨sg, s.resultLayouts[f]?⟩ = false := by
          cases hr : RequiresBoxedVersion s.env ⟨sg, s.resultLayouts[f]?⟩
          · rfl
          · exact (hB ⟨⟨sg, s.resultLayouts[f]?⟩, by simp [CompilerM.StateModel.sigs, hsg], hr⟩).elim
        simp only [RequiresBoxedVersion, hpos, decide_true, Bool.true_and, Bool.or_eq_false_iff,
            Array.any_eq_false]
          at hreq
        obtain ⟨⟨⟨⟨hsc, hps⟩, -⟩, -⟩, hrlf⟩ := hreq
        have hrlf' : s.resultLayouts[f]? = none :=
          Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 hrlf)
        have hp : ∀ p ∈ sg.params.toList, IsObjTy p.type ∧ p.borrow = false := fun p hp => by
          have hkp := (hsk f sg hsg).2 p hp
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
          have := hps i (by simpa using hi)
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at this
          exact ⟨hkp.isObjTy_iff.2 (Expr.isScalar_eq_false this.1.1), by simpa using this.1.2⟩
        refine ⟨
          ⟨⟨sg.params, by simp [Sigs.params, mkSigs, hT, hsg], fun p hp' => (hp p hp').1⟩, ?_⟩,
          fun p hp' => (hp p hp').2
        ⟩
        exact ⟨
          sg.type,
          by simp [Sigs.ret, mkSigs, hT, hsg],
          (hsk f sg hsg).1.isObjTy_iff.2 (Expr.isScalar_eq_false hsc),
          by simp [Sigs.resultLayout, mkSigs, hT, hsg, hrlf']
        ⟩
    · obtain ⟨sg, hsg, -⟩ := id hB
      simp only [CompilerM.StateModel.sigs] at hsg
      cases hS : s.impureSigs[f]? with
      | none => simp [hS] at hsg
      | some sg₀ =>
        simp only [hS, Option.some.injEq] at hsg
        obtain ⟨sg', hsg', hbo, hrl'⟩ := hex f sg₀ ⟨hn, hB⟩ hS
        rw [hrl] at hrl'
        refine ⟨by simp [borrowedDerived, builtins, mkBoxedName], ?_⟩
        intro ps hps _
        simp only [Sigs.params, mkSigs, hsg', Option.map_some, Option.some.injEq] at hps
        subst hps
        have hp : ∀ p ∈ sg'.params.toList, IsObjTy p.type ∧ p.borrow = false := fun p hp => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
          simp only [Array.length_toList] at hi
          have := hbo.params i hi (hbo.arity ▸ hi)
          simp only [Array.getElem_toList, this.1, this.2, and_true]
          exact isObjTy_boxed _
        refine ⟨
          ⟨⟨sg'.params, by simp [Sigs.params, mkSigs, hsg'], fun p hp' => (hp p hp').1⟩, ?_⟩,
          fun p hp' => (hp p hp').2
        ⟩
        exact ⟨sg'.type, by simp [Sigs.ret, mkSigs, hsg'], by rw [hbo.type]; exact isObjTy_boxed _,
          by simp [Sigs.resultLayout, mkSigs, hsg', hrl']⟩
    rcases hAux a v t₁ U hA with ⟨as, has, d, hd, rfl, hbd⟩ | ⟨d, hmem, hbd⟩
    · have hdm : d ∈ auxs.flatten ++ boxeds :=
        List.mem_append_left _ (List.mem_flatten.2 ⟨as, has, hd⟩)
      have hb := hnewb d hdm
      exact ⟨
        borrowedDerived_none fun f fB h => (hb f fB h).2,
        not_derivableName fun f fB h => (hb f fB h).1,
        d.toSignature,
        new_saved hfresh hsv hdm,
        ofExpr?_of_beq hbd.2.1,
        ignored_of_beq hbd.2.1,
        fun hU => KnownImpureTy.of_beq hU hbd.2.1
      ⟩
    · obtain ⟨hb, sig, hsg, -, hsc, hig⟩ := hcache d a hmem
      exact ⟨
        borrowedDerived_none fun f fB h => (hb f fB h).2,
        not_derivableName fun f fB h => (hb f fB h).1,
        sig,
        by rw [hframe (by rw [hsg]; rfl), hsg],
        hsc.trans (ofExpr?_of_beq hbd.2.1),
        fun h => ignored_of_beq hbd.2.1 (hig h),
        fun _ => (hsk a sig hsg).1
      ⟩
  refine ⟨
    fun decl hd => ?_,
    fun decl hd => ?_,
    hjps,
    fun f fB hf => ?_,
    fun b hb f hf => ?_,
    fun d n hmem => ?_
  ⟩
  · rw [hsigs']
    have hd' : decl ∈ decls'.toList := by simpa using hd
    rw [hdecls', List.mem_append] at hd'
    rcases hd' with hpre' | hb
    · rcases mem_pre hpre' with ⟨as, has, hda⟩ | hout
      · obtain ⟨v, t₁, t₂, hcv, hbd, he, hsc, hkn, src, hsrc, c, ld, hsv', hld, hldv, ht₁⟩ :=
          hauxs as has decl hda
        have hsrc' : src ∈ decls := by simpa using hsrc
        have hty := htyped src hsrc'
        unfold Decl.ImpureTypedInv at hty
        rw [hsv'] at hty
        obtain ⟨K, hlt⟩ := Code.ImpureTypedInv.letDecl hty.2 ld hld
        rw [hldv] at hlt
        exact auxDecl_rcPre hcv hbd he hsc (hkn hexk) ht₁ ⟨K, hlt⟩ fun f h hf =>
          (hrefs src hsrc' c hsv' f (Code.letDecls_refs hld (hldv.trans hf))).1
      · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout
        have hd₁' : d₁ ∈ decls := by simpa using hd₁
        have hS₀d : (s.impureSigs[d₁.name]?).isSome := by simp [hsaved d₁ hd₁']
        have hTd : (s'.impureSigs[d₁.name]?).isSome := by
          rw [hframe hS₀d]; exact hS₀d
        exact outDecl_rcPre G hr (hwf.decls d₁ hd₁') hS₀d hTd (htyped d₁ hd₁') (hdead d₁ hd₁')
          (hcases d₁ hd₁') (hexk d₁ hd₁') (hrefs d₁ hd₁')
    · obtain ⟨o, ho, hbv⟩ := hbox.exists_of_mem_right hb
      obtain ⟨hopre, hreq⟩ := List.mem_filter.1 ho
      rcases mem_pre hopre with ⟨as, has, hoa⟩ | hout
      · obtain ⟨v, t₁, t₂, -, hbd, -⟩ := hauxs as has o hoa
        obtain ⟨src, hsrc, i, hn⟩ := hfresh.auxNames as has o hoa
        have hrl0 : s.resultLayouts[o.name]? = none :=
          hn ▸ (hunsavedRL src (by simpa using hsrc)).2 i
        exact absurd hbd.1 (RequiresBoxedVersion.params_ne hreq hrl0)
      · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout
        have hd₁' : d₁ ∈ decls := by simpa using hd₁
        have hsg := hr.toSignature_eq
        have hn : o.name = d₁.name := congrArg (·.name) hsg
        have ht : o.type = d₁.type := congrArg (·.type) hsg
        have hT : s'.impureSigs[o.name]? = some o.toSignature := by
          rw [hn, hsg, hframe (by rw [hsaved d₁ hd₁']; rfl), hsaved d₁ hd₁']
        have hps : o.params = d₁.params := congrArg (·.params) hsg
        have hne_params : o.params ≠ #[] := by
          intro hp0
          have hrl0 : s.resultLayouts[o.name]? = none :=
            hnullRL o.name o.toSignature (by rw [hn, hsg]; exact hsaved d₁ hd₁') (by simp [hp0])
          exact RequiresBoxedVersion.params_ne hreq hrl0 hp0
        exact boxedVersion_rcPre hbv hT
          (borrowedDerived_none fun f fB h => hn ▸ hborrowedNames d₁ hd₁' f fB h)
          hne_params (ht ▸ (htk d₁ hd₁').1)
          (hps ▸ (htk d₁ hd₁').2.1)
  · have hd' : decl ∈ decls'.toList := by simpa using hd
    rw [hdecls', List.mem_append] at hd'
    have hnew
        : decl ∈ auxs.flatten ++ boxeds
          → s'.impureSigs[decl.name]? = some decl.toSignature
            ∧ ∀ f fB, (f, fB) ∈ borrowedVariants → decl.name ≠ fB := fun hm =>
      ⟨new_saved hfresh hsv hm, fun f fB h => (hnewb decl hm f fB h).2⟩
    have key
        : s'.impureSigs[decl.name]? = some decl.toSignature
          ∧ ∀ f fB, (f, fB) ∈ borrowedVariants → decl.name ≠ fB := by
      rcases hd' with hpre' | hb
      · rcases mem_pre hpre' with ⟨as, has, hda⟩ | hout
        · exact hnew (List.mem_append_left _ (List.mem_flatten.2 ⟨as, has, hda⟩))
        · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout
          have hd₁' : d₁ ∈ decls := by simpa using hd₁
          have hsg := hr.toSignature_eq
          have hn : decl.name = d₁.name := congrArg (·.name) hsg
          refine ⟨by rw [hn, hsg, hframe (by rw [hsaved d₁ hd₁']; rfl), hsaved d₁ hd₁'], ?_⟩
          exact fun f fB h => hn ▸ hborrowedNames d₁ hd₁' f fB h
      · exact hnew (List.mem_append_right _ hb)
    simp [Sigs.params, Sigs.ret, CompilerM.StateModel.sigs, key.1, borrowedDerived_none key.2]
  · obtain ⟨sig, sigB, h₁, h₂, h₃, h₄⟩ := hborrowed f fB hf
    exact ⟨
      sig,
      sigB,
      by rw [hframe (by rw [h₁]; rfl), h₁],
      by rw [hframe (by rw [h₂]; rfl), h₂],
      h₃,
      h₄
    ⟩
  · obtain ⟨sig, hs, hok⟩ := hbi b hb f hf
    exact ⟨sig, by rw [hframe (by rw [hs]; rfl), hs], hok⟩
  · obtain ⟨new, hnew, hnewall⟩ := hcext
    rw [hnew] at hmem
    rcases List.mem_append.1 hmem with hm | hm
    · obtain ⟨d', v, t₁, t₂, he1, -, hbd', as, has, a, ha, hname, hbda⟩ := hnewall _ hm
      simp only [AuxDeclCacheKeyModel.mk.injEq, heq_eq_eq, true_and] at he1
      subst he1
      simp only at hname
      subst hname
      have ham : a ∈ auxs.flatten ++ boxeds :=
        List.mem_append_left _ (List.mem_flatten.2 ⟨as, has, ha⟩)
      have hb := hnewb a ham
      exact ⟨
        fun f fB h => hb f fB h,
        a.toSignature,
        new_saved hfresh hsv ham,
        (congrArg Array.size hbda.1).trans (congrArg Array.size hbd'.1).symm,
        (ofExpr?_of_beq hbda.2.1).trans (ofExpr?_of_beq hbd'.2.1).symm,
        fun h => ignored_of_beq' hbd'.2.1 (ignored_of_beq hbda.2.1 h)
      ⟩
    · obtain ⟨hb, sig, hsg, hps, hsc, hig⟩ := hcache d n hm
      exact ⟨hb, sig, by rw [hframe (by rw [hsg]; rfl), hsg], hps, hsc, hig⟩

end Lean.Compiler.LCNF

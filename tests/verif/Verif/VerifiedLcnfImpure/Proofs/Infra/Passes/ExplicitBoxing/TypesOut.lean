module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.SynOut
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Spec
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The types of the output of `explicitBoxing` are types of impure LCNF if those of the input and of
the signatures are, and the `cases` of the input are on types of impure LCNF
(`Shape.impureTypesKnown`). Typed input expects only such types
(`Decl.expectsKnown_of_impureTypedInv`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem ImpureType

theorem KnownImpureTy.boxed (e : Expr) : KnownImpureTy e.boxed := by
  unfold Lean.Expr.boxed
  split
  all_goals first | exact .inl rfl | exact .inr (.inr (.inl rfl)) | exact .inr (.inl rfl)

theorem KnownImpureTy.usize : KnownImpureTy ImpureType.usize := .inr (.inr (.inr (.inr (.inr rfl))))

theorem KnownImpureTy.of_correctType
    {S : Std.HashMap Name (Signature .impure)} (hS : SigImpureTypesKnown S)
    {t : Expr} (ht : KnownImpureTy t)
    (v : LetValue .impure)
    : KnownImpureTy (correctType S t v) := by
  unfold correctType
  split
  all_goals
    first
    | exact ht
    | exact .inl rfl
    | exact KnownImpureTy.usize
    | exact .inr (.inr (.inl rfl))
    | exact KnownImpureTy.ctorInfo _
    | (
        split <;> first
          | exact ht
          | exact .inr (.inr (.inl rfl))
          | (rename_i sig hs; exact (hS _ sig hs).1)
      )

theorem getElem!_mem_params {ps : Array (Param .impure)} {i : Nat} (hi : i < ps.size)
    : ps[i]! ∈ ps.toList := by
  rw [getElem!_pos ps i hi]; exact Array.mem_toList_iff.2 (Array.getElem_mem hi)

theorem ResultLayout.types_knownImpureTy (rl : ResultLayout) {i : Nat} (hi : i < rl.types.size)
    : KnownImpureTy (rl.types[i]!) := by
  rw [getElem!_pos rl.types i hi]
  have hi' : i < ((Array.replicate rl.numObjs tobject).push uint8).size := hi
  change KnownImpureTy ((Array.replicate rl.numObjs tobject).push uint8)[i]
  rw [Array.getElem_push]
  split
  · rw [Array.getElem_replicate]; exact KnownImpureTy.tobject
  · exact .inr (.inr (.inr (.inr (.inr rfl))))

section
variable {st : ImpureStage} {R : FVarId → Prop} {rt : Expr} {rl? : Option ResultLayout}

/--
The type that the first instruction of typed code expects of a variable is a type of impure LCNF.
-/
theorem Code.HeadExpects.knownImpureTy
    {S : Std.HashMap Name (Signature .impure)} {RL : Std.HashMap Name ResultLayout}
    {retTy : Expr} {Λ : JpParams} {JK : JPreCtx}
    {K : KCtx} {E : FVarId → Prop} {c : Code .impure} {x : FVarId} {U : Expr}
    (hh : Code.HeadExpects S retTy rl? Λ c x U)
    (ht : Code.ImpureTypedInv st (mkSigs S RL) R rt rl? JK K E c)
    (hS : SigImpureTypesKnown S) (hrt : KnownImpureTy retTy)
    (hΛ : ∀ j ps,
      Λ j = some ps
        → (∀ p ∈ ps.toList, KnownImpureTy p.type) ∧ ∀ jp, JK j = some jp → jp.params = ps)
    (htk : Code.ImpureTypesKnown c) (hct : Code.CasesImpureTypesKnown c)
    : KnownImpureTy U := by
  cases c with
  | «let» decl k =>
    simp only [Code.HeadExpects] at hh
    split at hh
    · rename_i f as h hv
      obtain ⟨sig, i, hs, hi, rfl⟩ := hh
      have hlt : i < as.size := (Array.getElem?_eq_some_iff.1 hi).1
      have hl := ht.2.2.1
      rw [hv] at hl
      obtain ⟨ps, hps, hsz, -⟩ := hl.2.2.2.2
      simp only [Sigs.params, mkSigs, hs, Option.map_some, Option.some.injEq] at hps
      subst hps
      exact (hS f sig hs).2 _ (getElem!_mem_params (by omega))
    all_goals first | exact hh.elim | (rw [hh.2]; exact KnownImpureTy.tobject)
  | letValues _ f as _ _ =>
    obtain ⟨sig, i, hs, hi, rfl⟩ := hh
    have hlt : i < as.size := (Array.getElem?_eq_some_iff.1 hi).1
    obtain ⟨ps, hps, hsz, -⟩ := ht.2.2.2.2.2.1
    simp only [Sigs.params, mkSigs, hs, Option.map_some, Option.some.injEq] at hps
    subst hps
    exact (hS f sig hs).2 _ (getElem!_mem_params (by omega))
  | cases cs =>
    rcases cs with ⟨tn, _, d, ⟨alts⟩⟩
    obtain ⟨-, rfl⟩ := hh
    exact hct.1
  | «return» y =>
    obtain ⟨-, rfl⟩ := hh; exact hrt
  | returnValues as _ =>
    obtain ⟨rl, i, hrl, hi, rfl⟩ := hh
    obtain ⟨rl', objs, t, hrl', -, has, hlen, -⟩ := ht
    rw [hrl] at hrl'
    cases hrl'
    have hlt : i < as.size := (Array.getElem?_eq_some_iff.1 hi).1
    have hsz : as.size = rl.types.size := by
      have := congrArg List.length has
      simp [ResultLayout.types, hlen] at this ⊢
      exact this
    exact ResultLayout.types_knownImpureTy rl (hsz ▸ hlt)
  | jmp j as =>
    obtain ⟨ps, i, hj, hi, rfl⟩ := hh
    have hlt : i < as.size := (Array.getElem?_eq_some_iff.1 hi).1
    obtain ⟨jp, hjp, hsz, -⟩ := ht
    have hp := hΛ j ps hj
    rw [hp.2 jp hjp] at hsz
    exact hp.1 _ (getElem!_mem_params (by omega))
  | sset _ _ _ _ ty _ _ => obtain ⟨-, rfl⟩ := hh; exact htk.1
  | uset => obtain ⟨-, rfl⟩ := hh; exact KnownImpureTy.usize
  | _ => exact hh.elim

theorem JpParams.set_known
    {Λ : JpParams} {JK JK' : JPreCtx} {j : FVarId} {ps : Array (Param .impure)}
    (hps : ∀ p ∈ ps.toList, KnownImpureTy p.type) (hj : ∀ jp, JK' j = some jp → jp.params = ps)
    (hne : ∀ j', j' ≠ j → JK' j' = JK j')
    (hΛ : ∀ j ps,
      Λ j = some ps
        → (∀ p ∈ ps.toList, KnownImpureTy p.type) ∧ ∀ jp, JK j = some jp → jp.params = ps)
    : ∀ j' ps',
      Λ.set j ps j' = some ps'
        → (∀ p ∈ ps'.toList, KnownImpureTy p.type) ∧ ∀ jp, JK' j' = some jp → jp.params = ps' := by
  grind [JpParams.set]

mutual

/-- Typed code whose types are types of impure LCNF expects only such types of its variables. -/
theorem Code.expectsKnown_of_impureTypedInv
    {S : Std.HashMap Name (Signature .impure)} {RL : Std.HashMap Name ResultLayout} {retTy : Expr}
    (hS : SigImpureTypesKnown S) (hrt : KnownImpureTy retTy)
    : ∀ {c : Code .impure} {Λ : JpParams} {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop},
      Code.ImpureTypedInv st (mkSigs S RL) R rt rl? JK K E c
        → (∀ j ps,
          Λ j = some ps
            → (∀ p ∈ ps.toList, KnownImpureTy p.type) ∧ ∀ jp, JK j = some jp → jp.params = ps)
        → Code.ImpureTypesKnown c → Code.CasesImpureTypesKnown c
        → Code.ExpectsKnown S retTy rl? Λ c
  | .let _ k, _, _, _, _, ht, hΛ, htk, hct => ⟨
    fun _ _ hh => hh.knownImpureTy ht hS hrt hΛ htk hct,
    Code.expectsKnown_of_impureTypedInv hS hrt ht.2.2.2.2.2.2 hΛ htk.2 hct.2
  ⟩
  | .letValues _ _ _ k _, _, _, _, _, ht, hΛ, htk, hct => ⟨
    fun _ _ hh => hh.knownImpureTy ht hS hrt hΛ htk hct,
    Code.expectsKnown_of_impureTypedInv hS hrt ht.2.2.2.2.2.2 hΛ htk.2 hct.2
  ⟩
  | .jp ⟨j, _, ps, _, b⟩ k, _, _, _, _, ht, hΛ, htk, hct => ⟨
    Code.expectsKnown_of_impureTypedInv hS hrt ht.2.2.2.1
      (JpParams.set_known htk.1.2
        (fun jp hjp => by rw [ht.1] at hjp; cases hjp)
        (fun _ _ => rfl)
        hΛ)
      htk.2.1 hct.2.1,
    Code.expectsKnown_of_impureTypedInv hS hrt ht.2.2.2.2
      (JpParams.set_known htk.1.2
        (fun jp hjp => by simp [JPreCtx.set] at hjp; rw [← hjp])
        (fun j' he => by simp [JPreCtx.set, he])
        hΛ)
      htk.2.2 hct.2.2
  ⟩
  | .cases ⟨_, _, _, ⟨_⟩⟩, _, _, _, _, ht, hΛ, htk, hct => ⟨
    fun _ _ hh => hh.knownImpureTy ht hS hrt hΛ htk hct,
    by
      obtain ⟨-, i, -, -, -, -, -, hta⟩ := ht
      exact Alts.expectsKnown_of_impureTypedInv hS hrt hta hΛ htk.2 hct.2
  ⟩
  | .sset .., _, _, _, _, ht, hΛ, htk, hct => ⟨
    fun _ _ hh => hh.knownImpureTy ht hS hrt hΛ htk hct,
    Code.expectsKnown_of_impureTypedInv hS hrt ht.2.2.2.2.2.2.2.2 hΛ htk.2 hct.2
  ⟩
  | .uset .., _, _, _, _, ht, hΛ, htk, hct => ⟨
    fun _ _ hh => hh.knownImpureTy ht hS hrt hΛ htk hct,
    Code.expectsKnown_of_impureTypedInv hS hrt ht.2.2.2.2.2.2 hΛ htk.2 hct.2
  ⟩
  | .return _, _, _, _, _, ht, hΛ, htk, hct
  | .returnValues .., _, _, _, _, ht, hΛ, htk, hct
  | .jmp .., _, _, _, _, ht, hΛ, htk, hct => fun _ _ hh =>
    hh.knownImpureTy ht hS hrt hΛ htk hct
  | .unreach _, _, _, _, _, _, _, _, _ =>
    trivial
  | .oset .., _, _, _, _, ht, _, _, _
  | .setTag .., _, _, _, _, ht, _, _, _
  | .inc .., _, _, _, _, ht, _, _, _
  | .dec .., _, _, _, _, ht, _, _, _
  | .del .., _, _, _, _, ht, _, _, _
  | .fun .., _, _, _, _, ht, _, _, _ =>
    ht.elim

theorem Alts.expectsKnown_of_impureTypedInv
    {S : Std.HashMap Name (Signature .impure)} {RL : Std.HashMap Name ResultLayout} {retTy : Expr}
    (hS : SigImpureTypesKnown S) (hrt : KnownImpureTy retTy)
    : ∀ {alts : List (Alt .impure)} {Λ : JpParams} {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop}
        {d : FVarId} {rf : Bool},
      Alts.ImpureTypedInv st (mkSigs S RL) R rt rl? JK K E d rf alts
        → (∀ j ps,
          Λ j = some ps
            → (∀ p ∈ ps.toList, KnownImpureTy p.type) ∧ ∀ jp, JK j = some jp → jp.params = ps)
        → Alts.ImpureTypesKnown alts → Alts.CasesImpureTypesKnown alts
        → Alts.ExpectsKnown S retTy rl? Λ alts
  | [], _, _, _, _, _, _, _, _, _, _ => trivial
  | .ctorAlt .. :: _, _, _, _, _, _, _, ht, hΛ, htk, hct => ⟨
    Code.expectsKnown_of_impureTypedInv hS hrt ht.1 hΛ htk.1 hct.1,
    Alts.expectsKnown_of_impureTypedInv hS hrt ht.2 hΛ htk.2 hct.2
  ⟩
  | .default .. :: _, _, _, _, _, _, _, ht, hΛ, htk, hct => ⟨
    Code.expectsKnown_of_impureTypedInv hS hrt ht.1 hΛ htk.1 hct.1,
    Alts.expectsKnown_of_impureTypedInv hS hrt ht.2 hΛ htk.2 hct.2
  ⟩
  | .alt .. :: _, _, _, _, _, _, _, ht, _, _, _ => ht.elim

end

theorem Decl.expectsKnown_of_impureTypedInv
    {S : Std.HashMap Name (Signature .impure)} {RL : Std.HashMap Name ResultLayout}
    {d : Decl .impure}
    (hS : SigImpureTypesKnown S) (hsaved : (S[d.name]?).isSome)
    (ht : Decl.ImpureTypedInv st (mkSigs S RL) d)
    (htk : Decl.ImpureTypesKnown d) (hct : Decl.CasesImpureTypesKnown d)
    : Decl.ExpectsKnown S RL d := by
  unfold Decl.ImpureTypedInv at ht
  unfold Decl.CasesImpureTypesKnown Decl.AllH Decl.All at hct
  obtain ⟨hk₁, -, hk₃⟩ := htk
  unfold Decl.AllH Decl.All at hk₃
  unfold Decl.ExpectsKnown
  obtain ⟨sig, hsig⟩ := Option.isSome_iff_exists.1 hsaved
  have hrl : (mkSigs S RL).resultLayout d.name = RL[d.name]? := by
    simp [Sigs.resultLayout, mkSigs, hsig]
  split
  · rename_i c hv
    rw [hv, hrl] at ht
    rw [hv] at hct hk₃
    exact Code.expectsKnown_of_impureTypedInv hS hk₁ ht.2 (fun _ _ h => by cases h) hk₃ hct
  · trivial

end

section
variable
  {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)}
  {RL : Std.HashMap Name ResultLayout} {retTy : Expr} {rl? : Option ResultLayout}
  {st : ImpureStage} {R : FVarId → Prop} {rt : Expr}

theorem TyCtx.set_known
    {Θ : TyCtx} (hΘ : ∀ x t, Θ x = some t → KnownImpureTy t)
    {y : FVarId} {T : Expr} (hT : KnownImpureTy T)
    : ∀ x t, Θ.set y T x = some t → KnownImpureTy t := by
  intro x t h
  unfold TyCtx.set at h
  split at h
  · cases h; exact hT
  · exact hΘ x t h

theorem TyCtx.bindParams_known
    : ∀ {Θ : TyCtx} {ps : List (Param .impure)},
      (∀ x t, Θ x = some t → KnownImpureTy t) → (∀ p ∈ ps, KnownImpureTy p.type)
        → ∀ x t, Θ.bindParams ps x = some t → KnownImpureTy t
  | _, [], hΘ, _ => hΘ
  | Θ, p :: _, hΘ, hp =>
    TyCtx.bindParams_known (Θ := Θ.set p.fvarId p.type) (TyCtx.set_known hΘ (hp p (.head _)))
      fun q hq => hp q (List.mem_cons_of_mem _ hq)

theorem Cast.impureTypesKnown
    {Γ : Binds} {Θ : TyCtx} {x : FVarId} {U : Expr} {w : LetValue .impure}
    (hc : Cast Aux Γ Θ x U w) (hΘ : ∀ x t, Θ x = some t → KnownImpureTy t)
    : LetValue.ImpureTypesKnown w := by
  cases hc with
  | box ty h => exact hΘ x ty h
  | unbox => trivial
  | aux => trivial

theorem LetValue.Box.impureTypesKnown
    {Θ : TyCtx} {σ : CastVars} {v v' : LetValue .impure} (hv : LetValue.Box B S Θ σ v v')
    : LetValue.ImpureTypesKnown v' := by
  cases hv <;> trivial

mutual

theorem Code.Box.impureTypesKnown
    : ∀ {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure},
      Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂
        → ∀ {JK K E},
          Code.ImpureTypedInv st (mkSigs S RL) R rt rl? JK K E c₁ → SigImpureTypesKnown S
            → KnownImpureTy retTy
            → (∀ x t, Θ x = some t → KnownImpureTy t)
            → (∀ j ps,
              Λ j = some ps
                → (∀ p ∈ ps.toList, KnownImpureTy p.type) ∧ ∀ jp, JK j = some jp → jp.params = ps)
            → Code.ImpureTypesKnown c₁ → Code.CasesImpureTypesKnown c₁
            → Code.ImpureTypesKnown c₂
  | _, _, _, _, _, _, .cast _ _ _ _ _ hh hc hk, _, _, _, ht, hS, hrt, hΘ, hΛ, htk, hct => by
    have hT := hh.knownImpureTy ht hS hrt hΛ htk hct
    exact ⟨
      ⟨hT, hc.impureTypesKnown hΘ⟩,
      Code.Box.impureTypesKnown hk ht hS hrt (TyCtx.set_known hΘ hT) hΛ htk hct
    ⟩
  | _, _, _, _, _, _, @Code.Box.let _ _ _ _ _ _ _ _ _ _ _ _ t' v _ _ _ hv ht' _ hk, _, _, _, ht, hS,
      hrt, hΘ, hΛ, htk, hct => by
    have hT : KnownImpureTy t' := by rw [ht']; exact KnownImpureTy.of_correctType hS htk.1.1 v
    exact ⟨
      ⟨hT, hv.impureTypesKnown⟩,
      Code.Box.impureTypesKnown hk ht.2.2.2.2.2.2 hS hrt (TyCtx.set_known hΘ hT) hΛ htk.2 hct.2
    ⟩
  | _, _, _, _, _, _, @Code.Box.letCast _ _ _ _ _ _ _ _ _ _ _ _ t' f as _ _ _ _ _ hv ht' _ hk, _, _,
      _, ht, hS, hrt, hΘ, hΛ, htk, hct => by
    have hT : KnownImpureTy t' := by rw [ht']; exact KnownImpureTy.of_correctType hS htk.1.1 _
    exact ⟨
      ⟨KnownImpureTy.tobject, hv.impureTypesKnown⟩,
      ⟨hT, trivial⟩,
      Code.Box.impureTypesKnown hk ht.2.2.2.2.2.2 hS hrt
        (TyCtx.set_known (TyCtx.set_known hΘ KnownImpureTy.tobject) hT) hΛ htk.2 hct.2
    ⟩
  | _, _, _, _, _, _, .letValues ps _ _ _ _ hk, _, _, _, ht, hS, hrt, hΘ, hΛ, htk, hct =>
    ⟨htk.1, Code.Box.impureTypesKnown hk ht.2.2.2.2.2.2 hS hrt
      (TyCtx.bindParams_known hΘ htk.1) hΛ htk.2 hct.2⟩
  | _, _, _, _, _, _, .jp j _ ps _ hb hk, JK, _, _, ht, hS, hrt, hΘ, hΛ, htk, hct => by
    have hps : ∀ p ∈ ps.toList, KnownImpureTy p.type := htk.1.2
    refine ⟨
      ⟨hrt, hps⟩,
      Code.Box.impureTypesKnown hb ht.2.2.2.1 hS hrt (TyCtx.bindParams_known hΘ hps) ?_ htk.2.1
        hct.2.1,
      Code.Box.impureTypesKnown hk ht.2.2.2.2 hS hrt hΘ ?_ htk.2.2 hct.2.2
    ⟩
    · intro j' ps' hj'
      simp only [JpParams.set] at hj'
      split at hj'
      · cases hj'
        rename_i he
        subst he
        exact ⟨hps, fun jp hjp => by rw [ht.1] at hjp; cases hjp⟩
      · exact hΛ j' ps' hj'
    · intro j' ps' hj'
      simp only [JpParams.set] at hj'
      split at hj'
      · cases hj'
        rename_i he
        subst he
        exact ⟨hps, fun jp hjp => by simp [JPreCtx.set] at hjp; rw [← hjp]⟩
      · rename_i hne
        refine ⟨(hΛ j' ps' hj').1, fun jp hjp => ?_⟩
        simp only [JPreCtx.set, hne, ↓ reduceIte] at hjp
        exact (hΛ j' ps' hj').2 jp hjp
  | _, _, _, _, _, _, .cases _ _ _ _ _ ha, _, _, _, ht, hS, hrt, hΘ, hΛ, htk, hct => by
    obtain ⟨-, i, -, -, -, -, -, hta⟩ := ht
    exact ⟨hrt, Alts.Box.impureTypesKnown ha hta hS hrt hΘ hΛ htk.2 hct.2⟩
  | _, _, _, _, _, _, .sset _ _ _ _ _ _ _ hk, _, _, _, ht, hS, hrt, hΘ, hΛ, htk, hct =>
    ⟨htk.1, Code.Box.impureTypesKnown hk ht.2.2.2.2.2.2.2.2 hS hrt hΘ hΛ htk.2 hct.2⟩
  | _, _, _, _, _, _, .uset _ _ _ _ _ hk, _, _, _, ht, hS, hrt, hΘ, hΛ, htk, hct => by
    exact ⟨trivial, Code.Box.impureTypesKnown hk ht.2.2.2.2.2.2 hS hrt hΘ hΛ htk.2 hct.2⟩
  | _, _, _, _, _, _, .return .., _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, _, .returnValues .., _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, _, .jmp .., _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, _, .unreach .., _, _, _, _, _, hrt, _, _, _, _ => hrt

theorem Alts.Box.impureTypesKnown
    : ∀ {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {alts₁ alts₂ : List (Alt .impure)},
      Alts.Box B Aux S retTy rl? Γ σ Λ Θ alts₁ alts₂
        → ∀ {JK K E d rf},
          Alts.ImpureTypedInv st (mkSigs S RL) R rt rl? JK K E d rf alts₁ → SigImpureTypesKnown S
            → KnownImpureTy retTy → (∀ x t, Θ x = some t → KnownImpureTy t)
            → (∀ j ps,
              Λ j = some ps
                → (∀ p ∈ ps.toList, KnownImpureTy p.type) ∧ ∀ jp, JK j = some jp → jp.params = ps)
            → Alts.ImpureTypesKnown alts₁ → Alts.CasesImpureTypesKnown alts₁
            → Alts.ImpureTypesKnown alts₂
  | _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, _, .ctorAlt _ hk ha, _, _, _, _, _, ht, hS, hrt, hΘ, hΛ, htk, hct => ⟨
    Code.Box.impureTypesKnown hk ht.1 hS hrt hΘ hΛ htk.1 hct.1,
    Alts.Box.impureTypesKnown ha ht.2 hS hrt hΘ hΛ htk.2 hct.2
  ⟩
  | _, _, _, _, _, _, .default hk ha, _, _, _, _, _, ht, hS, hrt, hΘ, hΛ, htk, hct => ⟨
    Code.Box.impureTypesKnown hk ht.1 hS hrt hΘ hΛ htk.1 hct.1,
    Alts.Box.impureTypesKnown ha ht.2 hS hrt hΘ hΛ htk.2 hct.2
  ⟩

end

end

/-! ## Declarations -/

theorem KnownImpureTy.of_beq {t t' : Expr} (h : KnownImpureTy t) (he : (t' == t) = true)
    : KnownImpureTy t' :=
  h.eq_of_beq he ▸ h

theorem BoxConstDecl.impureTypesKnown
    {v : LetValue .impure} {t₁ t₂ : Expr} {d : Decl .impure}
    (h : BoxConstDecl v t₁ t₂ d) (hv : IsConst v) (h₁ : KnownImpureTy t₁) (h₂ : KnownImpureTy t₂)
    : Decl.ImpureTypesKnown d := by
  obtain ⟨hp, ht, c, hc, hcode⟩ := h
  refine ⟨KnownImpureTy.of_beq h₂ ht, by simp [hp], Decl.all_iff.2 fun c' hc' => ?_⟩
  rw [hc] at hc'
  cases hc'
  unfold BoxConstCode at hcode
  split at hcode
  · obtain ⟨hv', -, -, -, he₁, he₂, rfl⟩ := hcode
    have hk : LetValue.ImpureTypesKnown v := by cases v <;> first | trivial | exact hv.elim
    exact ⟨
      ⟨KnownImpureTy.of_beq h₁ he₁, hv' ▸ hk⟩,
      ⟨KnownImpureTy.of_beq h₂ he₂, KnownImpureTy.of_beq h₁ he₁⟩,
      trivial
    ⟩
  · exact hcode.elim

theorem boxedTail_impureTypesKnown
    {rt : Expr} {res : FVarId} {c : Code .impure} (h : BoxedTail rt res c) (hrt : KnownImpureTy rt)
    : Code.ImpureTypesKnown c := by
  unfold BoxedTail at h
  split at h
  · trivial
  · obtain ⟨-, -, rfl, rfl, -⟩ := h
    exact ⟨⟨KnownImpureTy.boxed _, hrt⟩, trivial⟩
  · exact h.elim

theorem boxedCode_impureTypesKnown
    {f : Name} {ps qs : Array (Param .impure)} {rt : Expr}
    (hq : ∀ q ∈ qs.toList, KnownImpureTy q.type) (hrt : KnownImpureTy rt)
    : ∀ {σ : CastVars} {c : Code .impure}, BoxedCode f ps qs rt σ c → Code.ImpureTypesKnown c
  | _, _, .unbox _ _ _ _ hi hk => by
    obtain ⟨i, h₁, h₂, -, rfl, -⟩ := hi
    exact ⟨
      ⟨hq _ (Array.mem_toList_iff.2 (Array.getElem_mem h₂)), trivial⟩,
      boxedCode_impureTypesKnown hq hrt hk
    ⟩
  | _, _, .call _ _ _ _ _ _ _ he ht => by
    subst he; exact ⟨⟨hrt, trivial⟩, boxedTail_impureTypesKnown ht hrt⟩

theorem IsBoxedVersion.impureTypesKnown
    {d b : Decl .impure} (h : IsBoxedVersion d b) (hd : Decl.ImpureTypesKnown d)
    : Decl.ImpureTypesKnown b := by
  obtain ⟨c, hv, hc⟩ := h.body
  refine ⟨by rw [h.type]; exact KnownImpureTy.boxed _, fun p hp => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    simp only [Array.length_toList] at hi
    rw [Array.getElem_toList, (h.paramTypes i hi (by rw [← h.params]; exact hi)).1]
    exact KnownImpureTy.boxed _
  · exact Decl.all_iff.2 fun c' hc' => by
      rw [hv] at hc'; cases hc'
      rcases hc with hc | ⟨_, _, _, _, rfl⟩
      · exact boxedCode_impureTypesKnown hd.2.1 hd.1 hc
      · exact trivial

/-- The types of the output declarations of `explicitBoxing` are types of impure LCNF. -/
theorem Shape.impureTypesKnown
    {env : Environment} {B : Name → Prop} {S : Std.HashMap Name (Signature .impure)}
    {RL : Std.HashMap Name ResultLayout}
    {cache : List (AuxDeclCacheKey × Name)} {decls : Array (Decl .impure)}
    {auxs : List (List (Decl .impure))} {outs boxeds : List (Decl .impure)}
    {decls' : Array (Decl .impure)} (hshape : Shape env B S RL cache decls auxs outs boxeds decls')
    {st : ImpureStage}
    (hS : SigImpureTypesKnown S) (hsaved : ∀ d ∈ decls, (S[d.name]?).isSome)
    (hty : ∀ d ∈ decls, Decl.ImpureTypedInv st (mkSigs S RL) d)
    (htk : ∀ d ∈ decls, Decl.ImpureTypesKnown d) (hct : ∀ d ∈ decls, Decl.CasesImpureTypesKnown d)
    : ∀ d ∈ decls', Decl.ImpureTypesKnown d := by
  obtain ⟨Aux, hrel, hlen, hauxs, -, hboxv, hdecls'⟩ := hshape
  have haux : ∀ as ∈ auxs, ∀ d ∈ as, Decl.ImpureTypesKnown d := by
    intro as has d hd
    obtain ⟨v, t₁, t₂, hv, hb, -, -, hkn, src, hsrc, c, ld, hsv, hld, -, rfl⟩ := hauxs as has d hd
    have hsrc' : src ∈ decls := by simpa using hsrc
    have hk := (htk src hsrc').2.2.code hsv
    exact hb.impureTypesKnown hv
      (KnownImpureTy.of_correctType hS (Code.AllH.letDecls hk ld hld).1 v)
      (hkn fun d hd =>
        Decl.expectsKnown_of_impureTypedInv hS (hsaved d hd) (hty d hd) (htk d hd) (hct d hd))
  have hout : ∀ d' ∈ outs, Decl.ImpureTypesKnown d' := by
    intro d' hd'
    obtain ⟨d, hd, hr⟩ := hrel.exists_of_mem_right hd'
    have hd₀ : d ∈ decls := by simpa using hd
    obtain ⟨mid, hmid, hb, -, rfl⟩ := hr
    refine ElimDeadSpec.Decl.elimDeadVars_impureTypesKnown ?_
    have ht := hty d hd₀
    have hk := htk d hd₀
    have hc := hct d hd₀
    unfold Decl.ImpureTypedInv at ht
    unfold Decl.CasesImpureTypesKnown Decl.AllH Decl.All at hc
    obtain ⟨sig, hsig⟩ := Option.isSome_iff_exists.1 (hsaved d hd₀)
    have hrl : (mkSigs S RL).resultLayout d.name = RL[d.name]? := by
      simp [Sigs.resultLayout, mkSigs, hsig]
    rw [hmid]
    refine ⟨hk.1, hk.2.1, ?_⟩
    obtain ⟨hk₁, hk₂, hk₃⟩ := hk
    unfold Decl.AllH Decl.All at hk₃ ⊢
    cases hv : d.value with
    | extern e =>
      rw [hv] at hb
      cases hm : mid.value with
      | code => rw [hm] at hb; exact hb.elim
      | extern => first | trivial | simp
    | code c₁ =>
      rw [hv, hrl] at ht
      rw [hv] at hb hc hk₃
      cases hm : mid.value with
      | extern => rw [hm] at hb; exact hb.elim
      | code c₂ =>
        rw [hm] at hb
        simp only
        refine Code.Box.impureTypesKnown hb ht.2 hS hk₁
          (TyCtx.bindParams_known (fun _ _ h => by cases h) hk₂)
          (fun _ _ h => by cases h)
          hk₃ hc
  have hpre
      : ∀ d ∈ (List.zipWith (fun as d => as ++ [d]) auxs outs).flatten,
        Decl.ImpureTypesKnown d := by
    intro d hd
    rcases (perm_pre hlen).mem_iff.1 hd |> List.mem_append.1 with hda | hdo
    · obtain ⟨as, has, hda⟩ := List.mem_flatten.1 hda
      exact haux as has d hda
    · exact hout d hdo
  intro d hd
  have hd'' : d ∈ decls'.toList := by simpa using hd
  rw [hdecls'] at hd''
  rcases List.mem_append.1 hd'' with hp | hb
  · exact hpre d hp
  · obtain ⟨d₀, hd₀, hbv⟩ := hboxv.exists_of_mem_right hb
    exact hbv.impureTypesKnown (hpre d₀ (List.mem_filter.1 hd₀).1)

end Lean.Compiler.LCNF.ExplicitBoxingSpec

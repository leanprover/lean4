module

public import Verif.VerifiedLcnfImpure.Proofs.Statements.Assumptions
public import Lean.Compiler.LCNF.Semantics.ToImpureOk
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Main
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
Helper lemmas for the proof that the output of `explicitBoxing` satisfies the precondition of
`explicitRc` (`RcPre.lean`).

The assumptions on the state before the pass that the proof needs beyond the ones of
`explicitBoxing_correct`, `AuxCacheSound` and `BoxingNamesUnsaved`, are in
`Semantics/EndToEnd.lean`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-! ## Types -/

section
open ExplicitBoxingSpec

theorem isScalar_iff (e : Expr) : e.isScalar = true ↔ (ScalarTy.ofExpr? e).isSome := by
  unfold ImpureType.Lean.Expr.isScalar ScalarTy.ofExpr?
  split <;> simp_all

theorem eq_of_ofExpr?
    {e e' : Expr} {t : ScalarTy}
    (h : ScalarTy.ofExpr? e = some t) (h' : ScalarTy.ofExpr? e' = some t)
    : e = e' := by
  unfold ScalarTy.ofExpr? at h h'
  split at h <;> split at h' <;> first | rfl | (cases h; cases h') | cases h | cases h'

theorem knownImpureTy_argObj {t : Expr} (hk : KnownImpureTy t) (ho : IsObjTy t) (hi : t ≠ erased)
    : t.isPossibleRef ∨ t = tagged ∨ t = void := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | h
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact absurd rfl hi
  · obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 h
    exact absurd ho (not_isObjTy_of_scalar h)

theorem ofExpr?_of_beq {a b : Expr} (h : (a == b) = true)
    : ScalarTy.ofExpr? a = ScalarTy.ofExpr? b :=
  exprEqvSpec.scalarTy a b h

theorem ignored_of_beq {a b : Expr} (h : (a == b) = true) (hi : IsIgnoredTy a) : IsIgnoredTy b := by
  unfold IsIgnoredTy at hi ⊢
  rcases hi with rfl | rfl
  · exact .inl (exprBEq_const _ _ _ h)
  · exact .inr (exprBEq_const _ _ _ h)

theorem ignored_of_beq' {a b : Expr} (h : (a == b) = true) (hi : IsIgnoredTy b)
    : IsIgnoredTy a := by
  rw [exprBEq_symm] at h; exact ignored_of_beq h hi

theorem isObjTy_of_beq {a b : Expr} (h : (a == b) = true) (ha : IsObjTy a) : IsObjTy b := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rw [exprBEq_const _ _ _ h]
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr rfl)))

theorem isObjTy_iff_of_beq {a b : Expr} (h : (a == b) = true) : IsObjTy a ↔ IsObjTy b :=
  ⟨isObjTy_of_beq h, isObjTy_of_beq (by rw [exprBEq_symm]; exact h)⟩

/-- A type that is `==` to an LCNF impure type is that type. -/
theorem KnownImpureTy.eq_of_beq {t t' : Expr} (h : KnownImpureTy t) (he : (t' == t) = true)
    : t' = t := by
  have hc : ∃ n us, t = .const n us := by
    rcases h with rfl | rfl | rfl | rfl | rfl | h
    any_goals exact ⟨_, _, rfl⟩
    unfold ScalarTy.ofExpr? at h
    split at h <;> first | exact ⟨_, _, rfl⟩ | simp at h
  obtain ⟨n, us, rfl⟩ := hc
  rw [exprBEq_symm] at he
  exact exprBEq_const _ _ _ he

theorem KnownImpureTy.isObjTy_iff_isScalar {ty : Expr} (h : KnownImpureTy ty)
    : IsObjTy ty ↔ ty.isScalar = false := by
  rw [h.isObjTy_iff, ← Option.not_isSome_iff_eq_none, ← isScalar_iff]
  simp

theorem typesEqv_isObjTy
    {a b : Expr} (h : TypesEqv a b = true) (ha : KnownImpureTy a) (hb : KnownImpureTy b)
    : (IsObjTy a ↔ IsObjTy b) := by
  simp only [TypesEqv, Bool.and_eq_true, beq_iff_eq] at h
  rw [ha.isObjTy_iff_isScalar, hb.isObjTy_iff_isScalar, h.1]

theorem typesEqv_eq {a b : Expr} (h : TypesEqv a b = true) (hb : KnownImpureTy b) (ho : ¬ IsObjTy b)
    : a = b := by
  simp only [TypesEqv, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  rw [hb.isObjTy_iff_isScalar, Bool.not_eq_false] at ho
  rcases h with ⟨h1, h2 | h2⟩
  · rw [h1, ho] at h2; cases h2
  · rw [exprBEq_symm] at h2
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((isScalar_iff b).1 ho)
    obtain ⟨n, rfl⟩ := ScalarTy.ofExpr?_eq_some ht
    exact exprBEq_const _ _ _ h2

theorem typesEqv_obj {a b : Expr} (ha : IsObjTy a) (hb : IsObjTy b) : TypesEqv a b = true := by
  simp [TypesEqv, isScalar_eq_false_of_isObjTy ha, isScalar_eq_false_of_isObjTy hb]

theorem typesEqv_false {a b : Expr} (h : TypesEqv a b = false) : ¬ IsObjTy a ∨ ¬ IsObjTy b := by
  by_cases ha : IsObjTy a
  · by_cases hb : IsObjTy b
    · rw [typesEqv_obj ha hb] at h; cases h
    · exact .inr hb
  · exact .inl ha

theorem typesEqv_scalar
    {a b : Expr} (ha : KnownImpureTy a) (hb : KnownImpureTy b) (hao : ¬ IsObjTy a)
    (hbo : ¬ IsObjTy b) (hs : ScalarsAgree a b)
    : TypesEqv a b = true := by
  obtain ⟨t, ht⟩ := ha.scalar_of_not_isObjTy hao
  obtain ⟨t', ht'⟩ := hb.scalar_of_not_isObjTy hbo
  cases hs t t' ht ht'
  rw [eq_of_ofExpr? ht ht']
  simp [TypesEqv, exprBEq_refl]

theorem effTy_eq (sigs : Std.HashMap Name (Signature .impure)) (rls : Std.HashMap Name ResultLayout)
    (t : Expr) (v : LetValue .impure)
    : LetValue.effTy (mkSigs sigs rls) t v = correctType sigs t v := by
  cases v with
  | fap f as => simp only [LetValue.effTy, correctType, Sigs.ret, mkSigs]; cases sigs[f]? <;> rfl
  | lit l => cases l <;> rfl
  | _ => rfl

end

/-! ## Typing contexts -/

namespace KCtx

theorem toRc_some {K : KCtx} {x : FVarId} {i : KInfo} (h : K x = some i)
    : ∃ vi,
      K.toRc x = some vi ∧ vi.ty = i.ty ∧ vi.ctor? = i.ctor? ∧ (vi.IsLive ↔ i.kind ≠ .token) := by
  refine ⟨_, by unfold KCtx.toRc; rw [h]; rfl, rfl, rfl, ?_⟩
  simp only [VarInfo.IsLive]
  cases i.kind <;> simp

theorem toRc_live {K : KCtx} {x : FVarId} {i : KInfo} (h : K x = some i) (hk : i.kind ≠ .token)
    : K.toRc.Live x := by
  obtain ⟨vi, hv, -, -, hl⟩ := toRc_some h
  exact ⟨vi, hv, hl.2 hk⟩

theorem toRc_argObj
    {K : KCtx} {x : FVarId} {i : KInfo}
    (h : K x = some i) (ho : i.ty.isPossibleRef ∨ i.ty = tagged ∨ i.ty = void)
    : K.toRc.ArgObj (.fvar x) := by
  obtain ⟨vi, hv, ht, -, -⟩ := toRc_some h
  exact ⟨vi, hv, by simp only [VarInfo.IsObj, ht]; exact ho⟩

theorem toRc_argFits
    {K : KCtx} {x : FVarId} {i : KInfo} {T : Expr} (h : K x = some i)
    (ho : IsObjTy i.ty ↔ IsObjTy T) (hi : IsIgnoredTy i.ty → IsIgnoredTy T ∨ T = tobject)
    : Sem.ArgFits K.toRc (.fvar x) T := by
  obtain ⟨vi, hv, ht, -, -⟩ := toRc_some h
  exact ⟨vi, hv, ht ▸ ho, ht ▸ hi⟩

theorem refine_nonref
    {K : KCtx} {d : FVarId} {i : KInfo} (info : CtorInfo) (h : K d = some i) (hk : i.kind = .nonref)
    : K.refine d info = K := by
  unfold KCtx.refine
  rw [h]
  simp only [hk]

end KCtx

theorem ArgsFit.of_getElem {Γ : RcCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      (∀ (i : Nat) (h₁ : i < ps.length) (h₂ : i < as.length), ArgFits Γ as[i] ps[i].type)
        → ArgsFit Γ ps as
  | [], _, _ => by simp [ArgsFit]
  | _ :: _, [], _ => by simp [ArgsFit]
  | p :: ps, a :: as, h => ⟨
    h 0 (by simp) (by simp),
    ArgsFit.of_getElem fun i h₁ h₂ => h (i + 1) (by simpa using h₁) (by simpa using h₂)
  ⟩

theorem KCtx.ArgsFit.getElem {K : KCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      K.ArgsFit ps as
        → ∀ (i : Nat) (h₁ : i < ps.length) (h₂ : i < as.length), K.ArgFits as[i] ps[i].type
  | [], _, _, _, h₁, _ => by simp at h₁
  | _ :: _, [], _, _, _, h₂ => by simp at h₂
  | p :: ps, a :: as, h, 0, _, _ => h.1
  | p :: ps, a :: as, h, i + 1, h₁, h₂ =>
    KCtx.ArgsFit.getElem h.2 i (by simpa using h₁) (by simpa using h₂)

theorem BorrowArgsUnowned.of_getElem {K : KCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      (∀ (i : Nat) (h₁ : i < ps.length) (h₂ : i < as.length),
          ps[i].borrow
            → ∀ x, as[i] = .fvar x → ∃ inf, K x = some inf ∧ (inf.kind = .nonref ∨ inf.unowned))
        → BorrowArgsUnowned K ps as
  | [], _, _ => by simp [BorrowArgsUnowned]
  | _ :: _, [], _ => by simp [BorrowArgsUnowned]
  | p :: ps, a :: as, h => ⟨
    h 0 (by simp) (by simp),
    BorrowArgsUnowned.of_getElem fun i h₁ h₂ => h (i + 1) (by simpa using h₁) (by simpa using h₂)
  ⟩

theorem BorrowArgsUnowned.getElem {K : KCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      BorrowArgsUnowned K ps as
        → ∀ (i : Nat) (h₁ : i < ps.length) (h₂ : i < as.length),
          ps[i].borrow
            → ∀ x, as[i] = .fvar x → ∃ inf, K x = some inf ∧ (inf.kind = .nonref ∨ inf.unowned)
  | [], _, _, _, h₁, _ => by simp at h₁
  | _ :: _, [], _, _, _, h₂ => by simp at h₂
  | p :: ps, a :: as, h, 0, _, _ => h.1
  | p :: ps, a :: as, h, i + 1, h₁, h₂ =>
    BorrowArgsUnowned.getElem h.2 i (by simpa using h₁) (by simpa using h₂)

theorem BorrowArgsNoBox.getElem {K : KCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      BorrowArgsNoBox K ps as
        → ∀ (i : Nat) (h₁ : i < ps.length) (h₂ : i < as.length),
          ps[i].borrow
            → ∀ x, as[i] = .fvar x → ∃ inf, K x = some inf ∧ inf.ty.isScalar = ps[i].type.isScalar
  | [], _, _, _, h₁, _ => by simp at h₁
  | _ :: _, [], _, _, _, h₂ => by simp at h₂
  | p :: ps, a :: as, h, 0, _, _ => h.1
  | p :: ps, a :: as, h, i + 1, h₁, h₂ =>
    BorrowArgsNoBox.getElem h.2 i (by simpa using h₁) (by simpa using h₂)

end Lean.Compiler.LCNF.Sem

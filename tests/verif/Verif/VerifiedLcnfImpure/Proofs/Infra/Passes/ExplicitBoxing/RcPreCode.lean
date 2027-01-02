module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.RcPreDefs
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CasesTypes
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types
import all Lean.Expr

/-!
The body of an output declaration of `explicitBoxing` before `elimDeadVars` satisfies the
precondition of `explicitRc` without the condition that every join point is jumped to
(`Decl.box_rcPreW`), if the input is typed (`Code.ImpureTypedInv`).

The invariant `Inv` relates the typing context of the input to the one of the output along
`Code.Box` (`Code.Box.sim`): input variables have the same kind, type and constructor, and are kept
alive from outside of the function in the output whenever they are in the input; cast variables
have the type they are cast to. The output does not read tokens or out-of-scope variables that the
input does not read (`TokLive`), and reads only what the input reads or stores
(`Code.Box.readIn`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem ImpureType

/-! ## Reads of the input and the output -/

variable {Θ : TyCtx} {σ : CastVars} {K K' : KCtx} {y x : FVarId} {v : LetValue .impure}

theorem Code.HeadReads.readIn
    {c : Code .impure} {x : FVarId} (JL : FVarId → FVarId → Prop) (h : Code.HeadReads c x)
    : Code.ReadIn JL c x := by
  match c, h with
  | .let _ _, h => exact .inl h
  | .letValues _ _ _ _ _, h => exact .inl h
  | .cases ⟨_, _, _, ⟨_⟩⟩, h => exact .inl h
  | .return _, h => exact h
  | .returnValues _ _, h => exact h
  | .jmp _ _, h => exact .inr h
  | .sset _ _ _ _ _ _ _, h => exact .inr (.inl h)
  | .uset _ _ _ _ _, h => exact .inr (.inl h)

mutual

/-- The output reads only variables that the input reads, or cast variables. -/
theorem Code.Box.readIn
    {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)} {retTy : Expr}
    {rl? : Option ResultLayout}
    {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure}
    : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂
      → ∀ {JL JL' : FVarId → FVarId → Prop},
        (∀ j y, JL' j y → JL j y) → ∀ z, σ z = none → Code.LiveIn JL' c₂ z → Code.ReadIn JL c₁ z
  | .cast y _ _ x _ hr hc hk, JL, _, hJ, z, hz, h => by
    rcases h with h | ⟨hne, h⟩
    · rw [Cast.fv hc h]; exact (Code.HeadExpects.headReads hr).readIn JL
    · exact Code.Box.readIn hk hJ z (by simp [CastVars.set, hne, hz]) h
  | .let _ _ _ _ _ _ hv _ _ hk, _, _, hJ, z, hz, h => by
    rcases h with h | ⟨hne, h⟩
    · exact .inl ((hv.fv h).resolve_right (by simp [hz]))
    · exact .inr ⟨hne, Code.Box.readIn hk hJ z rfl h⟩
  | .letCast _ _ _ _ _ _ _ _ _ hv _ _ hk, _, _, hJ, z, hz, h => by
    rcases h with h | ⟨hne, h | ⟨hne', h⟩⟩
    · exact .inl ((hv.fv h).resolve_right (by simp [hz]))
    · exact absurd h hne
    · exact .inr ⟨hne', Code.Box.readIn hk hJ z rfl h⟩
  | .letValues _ _ _ _ ha hk, _, _, hJ, z, hz, h => by
    rcases h with h | ⟨hmem, h⟩
    · exact .inl ((ArgsRel.fv ha.argsRel h).resolve_right (by simp [hz]))
    · exact .inr ⟨hmem, Code.Box.readIn hk hJ z rfl h⟩
  | .jp j _ ps _ hb hk, _, _, hJ, z, _, h => by
    refine Code.Box.readIn hk (fun j' y hy => ?_) z rfl h
    by_cases hj : j' = j
    · simp only [hj, ↓ reduceIte] at hy ⊢
      exact ⟨Code.Box.readIn hb hJ y rfl hy.1, hy.2⟩
    · simp only [hj, ↓ reduceIte] at hy ⊢
      exact hJ j' y hy
  | .cases _ _ _ _ hd ha, _, _, hJ, z, hz, h => by
    rcases h with rfl | h
    · rcases hd.varRel with h | h
      · exact .inl h
      · rw [hz] at h; cases h
    · exact .inr (Alts.Box.readIn ha hJ z rfl h)
  | .sset _ _ _ _ _ _ _ hk, _, _, hJ, z, _, h
  | .uset _ _ _ _ _ hk, _, _, hJ, z, _, h => by
    rcases h with h | h
    · exact .inl h
    · exact .inr (.inr (Code.Box.readIn hk hJ z rfl h))
  | .return _ _ hr, _, _, _, z, hz, h => by
    subst h
    rcases hr.varRel with h | h
    · exact h
    · rw [hz] at h; cases h
  | .returnValues _ _ ha, _, _, _, z, hz, h =>
    (ArgsRel.fv ha.argsRel h).resolve_right (by simp [hz])
  | .jmp _ _ _ ha, _, _, hJ, z, hz, h => by
    rcases h with h | h
    · exact .inl (hJ _ _ h)
    · exact .inr ((ArgsRel.fv ha.argsRel h).resolve_right (by simp [hz]))
  | .unreach _, _, _, _, _, _, h => h.elim

theorem Alts.Box.readIn
    {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)} {retTy : Expr}
    {rl? : Option ResultLayout}
    {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {alts₁ alts₂ : List (Alt .impure)}
    : Alts.Box B Aux S retTy rl? Γ σ Λ Θ alts₁ alts₂
      → ∀ {JL JL' : FVarId → FVarId → Prop},
        (∀ j y, JL' j y → JL j y)
          → ∀ z, σ z = none → Alts.LiveIn JL' alts₂ z → Alts.ReadIn JL alts₁ z
  | .nil, _, _, _, _, _, h => h.elim
  | .ctorAlt _ hk ha, _, _, hJ, z, hz, h
  | .default hk ha, _, _, hJ, z, hz, h => by
    rcases h with h | h
    · exact .inl (Code.Box.readIn hk hJ z hz h)
    · exact .inr (Alts.Box.readIn ha hJ z hz h)

end

/-! ## The invariant -/

/-- The information about `x` in the context of the output agrees with the one of the input. -/
def InfoRel (R : FVarId → Prop) (x : FVarId) (i i' : KInfo) : Prop :=
  i'.kind = i.kind ∧ i'.ty = i.ty ∧ i'.ctor? = i.ctor? ∧ (i.unowned → i'.unowned)
    ∧ (R x → i.kind = .obj → i'.unowned → i.unowned)

theorem InfoRel.refl (R : FVarId → Prop) (x : FVarId) (i : KInfo) : InfoRel R x i i :=
  ⟨rfl, rfl, rfl, id, fun _ _ => id⟩

/-- Facts about the store after the pass that the simulation relies on. -/
structure GHyps (B : Name → Prop) (Aux : AuxName) (S₀ T : Std.HashMap Name (Signature .impure))
    (RL : Std.HashMap Name ResultLayout)
    : Prop where
  aux
    : ∀ a v t₁ U,
      Aux a v t₁ U
        → borrowedDerived a = none ∧ ¬ DerivableName a
          ∧ ∃ sig,
            T[a]? = some sig ∧ ScalarTy.ofExpr? sig.type = ScalarTy.ofExpr? U
              ∧ (IsIgnoredTy sig.type → IsIgnoredTy U) ∧ (KnownImpureTy U → KnownImpureTy sig.type)
  derived : DerivedParamsObj S₀
  /-- The functions of closures have the boxed convention. -/
  pap : ∀ f, ¬ B f → T[f]? = S₀[f]? → Sigs.BoxedConv (mkSigs T RL) f
  papBoxed : ∀ f, B f → ¬ IsBoxedName f → Sigs.BoxedConv (mkSigs T RL) (mkBoxedName f)

/--
The invariant of the simulation between the typing `K`, `JK` of the input and the precondition
`K'`, `JK'` of the output, where `JL` are the variables that the join points of the input read.
-/
structure Inv
    (R : FVarId → Prop) (Θ : TyCtx) (σ : CastVars) (Λ : JpParams) (JK JK' : JPreCtx)
    (JL : FVarId → FVarId → Prop) (K K' : KCtx)
    : Prop where
  kRel : ∀ x i, K x = some i → ∃ i', K' x = some i' ∧ InfoRel R x i i'
  ty : ∀ x i, K x = some i → Θ x = some i.ty
  known : ∀ x i, K x = some i → KnownImpureTy i.ty
  nonref : ∀ x i, K x = some i → i.ty.isPossibleRef = false → i.kind = .nonref
  cast
    : ∀ y x,
      σ y = some x
        → K y = none ∧ (∃ i, K x = some i)
          ∧ ∃ T i' tx,
            Θ y = some T ∧ K' y = some i' ∧ i'.ty = T ∧ i'.kind ≠ .token ∧ Θ x = some tx
              ∧ TypesEqv tx T = false
  jk : ∀ j jp, JK j = some jp → ∃ jp', JK' j = some jp' ∧ jp'.params = jp.params
  jkNone : ∀ j, JK j = none → JK' j = none
  jl : ∀ j z, JK'.live j z → JL j z
  jtok : ∀ j z, (K z = none ∨ ∃ i, K z = some i ∧ i.kind = .token) → JK'.live j z → JK.live j z
  lam : ∀ j jp, JK j = some jp → Λ j = some jp.params

section Reads

variable
  {R : FVarId → Prop} {Θ : TyCtx} {σ : CastVars} {Λ : JpParams} {JK JK' : JPreCtx}
  {JL : FVarId → FVarId → Prop} {K K' : KCtx}

variable {T : Expr} {x y : FVarId} {i : KInfo}

theorem ExpectVar.cases'
    (inv : Inv R Θ σ Λ JK JK' JL K K') (h : ExpectVar Θ σ T x y) (hx : K x = some i)
    : (y = x ∧ TypesEqv i.ty T = true)
      ∨ (∃ i', K' y = some i' ∧ i'.ty = T ∧ i'.kind ≠ .token ∧ TypesEqv i.ty T = false) := by
  rcases h with ⟨rfl, tx, htx, he⟩ | ⟨hs, hT⟩
  · rw [inv.ty _ _ hx] at htx
    cases htx
    exact .inl ⟨rfl, he⟩
  · obtain ⟨-, -, T', i', tx, hT', hK', hty, hk, htx, he⟩ := inv.cast y x hs
    rw [hT] at hT'
    cases hT'
    rw [inv.ty _ _ hx] at htx
    cases htx
    exact .inr ⟨i', hK', hty, hk, he⟩

/-- A read of `x` where the type `T` is expected. -/
theorem ExpectVar.fits
    (inv : Inv R Θ σ Λ JK JK' JL K K') (h : ExpectVar Θ σ T x y) (hx : K x = some i)
    (hT : KnownImpureTy T) (hk : i.kind ≠ .token)
    : ∃ i',
      K' y = some i' ∧ i'.kind ≠ .token ∧ (IsObjTy i'.ty ↔ IsObjTy T) ∧ (i'.ty = i.ty ∨ i'.ty = T)
        ∧ (¬ IsObjTy T → i'.ty = T) := by
  rcases h.cases' inv hx with ⟨rfl, he⟩ | ⟨i', hK', hty, hk', -⟩
  · obtain ⟨i', hK', hr⟩ := inv.kRel _ _ hx
    refine ⟨
      i',
      hK',
      hr.1 ▸ hk,
      hr.2.1 ▸ typesEqv_isObjTy he (inv.known _ _ hx) hT,
      .inl hr.2.1,
      fun hT' => ?_
    ⟩
    rw [hr.2.1]
    exact typesEqv_eq he hT hT'
  · subst hty
    exact ⟨i', hK', hk', Iff.rfl, .inr rfl, fun _ => rfl⟩

theorem ExpectVar.fits'
    (inv : Inv R Θ σ Λ JK JK' JL K K') (h : ExpectVar Θ σ T x y) (hx : K x = some i)
    (hT : KnownImpureTy T) (hk : i.kind ≠ .token)
    (hign : IsIgnoredTy i.ty → IsIgnoredTy T ∨ T = tobject)
    : ArgFits K'.toRc (.fvar y) T ∧ K'.toRc.Live y := by
  obtain ⟨i', hK', hk', ho, hi, -⟩ := h.fits inv hx hT hk
  refine ⟨KCtx.toRc_argFits hK' ho fun hI => ?_, KCtx.toRc_live hK' hk'⟩
  rcases hi with hi | hi
  · exact hign (hi ▸ hI)
  · exact .inl (hi ▸ hI)

/-- A read of `x` where an object is expected. -/
theorem ExpectVar.obj
    (inv : Inv R Θ σ Λ JK JK' JL K K')
    {x y : FVarId} {i : KInfo}
    (h : ExpectVar Θ σ tobject x y) (hx : K x = some i) (hk : i.kind ≠ .token) (hi : i.ty ≠ erased)
    : K'.toRc.ArgObj (.fvar y) ∧ K'.toRc.Live y := by
  rcases h.cases' inv hx with ⟨rfl, he⟩ | ⟨i', hK', hty, hk', -⟩
  · obtain ⟨i', hK', hr⟩ := inv.kRel _ _ hx
    have ho : IsObjTy i.ty :=
      (typesEqv_isObjTy he (inv.known _ _ hx) KnownImpureTy.tobject).2 (by simp [IsObjTy])
    refine ⟨KCtx.toRc_argObj hK' ?_, KCtx.toRc_live hK' (hr.1 ▸ hk)⟩
    rw [hr.2.1]
    exact knownImpureTy_argObj (inv.known _ _ hx) ho hi
  · exact ⟨KCtx.toRc_argObj hK' (.inl (by rw [hty]; rfl)), KCtx.toRc_live hK' hk'⟩

theorem ExpectArg.fits
    (inv : Inv R Θ σ Λ JK JK' JL K K')
    {a₁ a₂ : Arg .impure}
    (h : ExpectArg Θ σ T a₁ a₂) (ha : K.ArgFits a₁ T) (hT : ∀ x, a₁ = .fvar x → KnownImpureTy T)
    : ArgFits K'.toRc a₂ T ∧ K'.toRc.ArgLive a₂ := by
  match a₁, a₂, h, ha with
  | .fvar _, .fvar _, h, ⟨_, hx, hk, hi, _⟩ => exact ExpectVar.fits' inv h hx (hT _ rfl) hk hi
  | .erased, .erased, _, ha => exact ⟨ha, trivial⟩

theorem ExpectArg.obj
    (inv : Inv R Θ σ Λ JK JK' JL K K')
    {a₁ a₂ : Arg .impure} (h : ExpectArg Θ σ tobject a₁ a₂) (ha : K.ArgOk a₁)
    : K'.toRc.ArgObj a₂ ∧ K'.toRc.ArgLive a₂ := by
  match a₁, a₂, h, ha with
  | .fvar _, .fvar _, h, ⟨_, hx, hk, hi⟩ => exact ExpectVar.obj inv h hx hk hi
  | .erased, .erased, _, _ => exact ⟨trivial, trivial⟩

theorem ExpectVar.noCast
    (inv : Inv R Θ σ Λ JK JK' JL K K') (h : ExpectVar Θ σ T x y) (hx : K x = some i)
    (he : TypesEqv i.ty T = true)
    : y = x := by
  rcases h.cases' inv hx with ⟨rfl, -⟩ | ⟨-, -, -, -, he'⟩
  · rfl
  · rw [he] at he'; cases he'

end Reads

theorem ArgsExpect.forall_mem
    {tf : Nat → Expr} {as₁ as₂ : Array (Arg .impure)} (h : ArgsExpect Θ σ tf as₁ as₂)
    {Q₁ Q₂ : Arg .impure → Prop}
    (hq : ∀ (i : Nat) (h₁ : i < as₁.size) (h₂ : i < as₂.size),
      ExpectArg Θ σ (tf i) as₁[i] as₂[i] → Q₁ as₁[i] → Q₂ as₂[i])
    (h₁ : ∀ a ∈ as₁.toList, Q₁ a)
    : ∀ a ∈ as₂.toList, Q₂ a := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  have hi₂ : i < as₂.size := by simpa using hi
  have hi₁ : i < as₁.size := h.1 ▸ hi₂
  simp only [Array.getElem_toList]
  exact hq i hi₁ hi₂ (h.2 i hi₁ hi₂) (h₁ _ (Array.getElem_mem_toList hi₁))

theorem ArgsExpect.argsFit
    {R : FVarId → Prop} {Λ : JpParams} {JK JK' : JPreCtx} {JL : FVarId → FVarId → Prop}
    (inv : Inv R Θ σ Λ JK JK' JL K K')
    {ps : Array (Param .impure)} {as₁ as₂ : Array (Arg .impure)}
    (h : ArgsExpect Θ σ (fun i => ps[i]!.type) as₁ as₂) (hsz : ps.size = as₁.size)
    (hf : K.ArgsFit ps.toList as₁.toList)
    (hkn : ∀ (k : Nat) (x : FVarId), as₁[k]? = some (Arg.fvar x) → KnownImpureTy (ps[k]!).type)
    : ArgsFit K'.toRc ps.toList as₂.toList ∧ ∀ a ∈ as₂.toList, K'.toRc.ArgLive a := by
  have key
      : ∀ (i : Nat) (h₁ : i < as₁.size) (h₂ : i < as₂.size) (hp : i < ps.size),
        ArgFits K'.toRc as₂[i] ps[i].type ∧ K'.toRc.ArgLive as₂[i] := by
    intro i h₁ h₂ hp
    have he := h.2 i h₁ h₂
    have hkn' := hkn i
    simp only [getElem!_pos ps i hp, Array.getElem?_eq_getElem h₁, Option.some.injEq] at he hkn'
    have hf' := hf.getElem i (by simpa using hp) (by simpa using h₁)
    simp only [Array.getElem_toList] at hf'
    exact ExpectArg.fits inv he hf' hkn'
  refine ⟨ArgsFit.of_getElem fun i h₁ h₂ => ?_, fun a ha => ?_⟩
  · grind
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    simp only [Array.length_toList] at hi
    simp only [Array.getElem_toList]
    exact (key i (h.1 ▸ hi) hi (hsz ▸ h.1 ▸ hi)).2

/-! ## Derived values -/

theorem fapDerivedArgs_congr
    {f : Name} {as₁ as₂ : Array (Arg .impure)}
    (h : ∀ k, (∃ b ∈ builtins, ∃ bv, b.borrowed? = some bv ∧ b.name = f ∧ k ∈ bv.derived) →
      as₂[k]? = as₁[k]?)
    : fapDerivedArgs? f as₂ = fapDerivedArgs? f as₁ := by
  by_cases hf : DerivableName f
  · obtain ⟨b, hb, rfl, hbv⟩ := hf
    obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.1 hbv
    rw [fapDerivedArgs?_builtin hb hbv, fapDerivedArgs?_builtin hb hbv]
    congr 1
    have hl : ∀ k ∈ bv.derived, as₂[k]? = as₁[k]? := fun k hk => h k ⟨b, hb, bv, hbv, rfl, hk⟩
    revert hl
    induction bv.derived with
    | nil => intro _; rfl
    | cons k l ih =>
      intro hl
      rw [List.filterMap_cons, List.filterMap_cons, ih fun k' hk' => hl k' (List.mem_cons_of_mem _ hk')]
      rw [getElem!_def, getElem!_def, hl k List.mem_cons_self]
  · rw [fapDerivedArgs?_none hf, fapDerivedArgs?_none hf]

theorem derived_borrowed {f : Name} {k : Nat}
    (h : ∃ b ∈ builtins, ∃ bv, b.borrowed? = some bv ∧ b.name = f ∧ k ∈ bv.derived)
    : ∃ fB, (f, fB) ∈ borrowedVariants ∧ k ∈ (borrowedDerived fB).getD [] := by
  obtain ⟨b, hb, bv, hbv, rfl, hk⟩ := h
  exact
    ⟨bv.name, mem_borrowedVariants.2 ⟨b, hb, bv, hbv, rfl, rfl⟩,
      by simp [borrowedDerived_builtin hb hbv, hk]⟩

theorem KCtx.refParents_congr
    {K₁ K₂ : KCtx} {ys : List FVarId} (h : ∀ y ∈ ys, (K₁ y).map (·.kind) = (K₂ y).map (·.kind))
    : K₁.refParents ys = K₂.refParents ys := by
  grind [KCtx.refParents, List.filter_congr]

theorem KCtx.ArgsFit.bound
    {ps : Array (Param .impure)} {as : Array (Arg .impure)}
    (h : K.ArgsFit ps.toList as.toList) (hsz : ps.size = as.size)
    {k : Nat} (hk : as[k]? = some (.fvar y))
    : ∃ i, K y = some i ∧ i.kind ≠ .token := by
  obtain ⟨hk', he⟩ := Array.getElem?_eq_some_iff.1 hk
  have := h.getElem k (by simpa [hsz] using hk') (by simpa using hk')
  simp only [Array.getElem_toList, he] at this
  obtain ⟨i, hi, hk, -⟩ := this
  exact ⟨i, hi, hk⟩

/-! ## Let values -/

section Let

variable
  {B : Name → Prop} {Aux : AuxName} {S₀ T : Std.HashMap Name (Signature .impure)}
  {RL : Std.HashMap Name ResultLayout}
  {R : FVarId → Prop} {Θ : TyCtx} {σ : CastVars} {Λ : JpParams} {JK JK' : JPreCtx}
  {JL : FVarId → FVarId → Prop} {K K' : KCtx}

variable
  {as₁ as₂ : Array (Arg .impure)} {v v' : LetValue .impure} {f : Name} {sig : Signature .impure}
  {x : FVarId}

theorem ArgsExpect.size_eq_zero
    {Θ : TyCtx} {σ : CastVars} {tf : Nat → Expr} (h : ArgsExpect Θ σ tf as₁ as₂)
    : as₂ = #[] ↔ as₁ = #[] := by
  rw [← Array.size_eq_zero_iff, ← Array.size_eq_zero_iff, h.1]

theorem LetValue.Box.rcKind_eq (h : LetValue.Box B S₀ Θ σ v v')
    : LetValue.rcKind v' = LetValue.rcKind v := by
  cases h with
  | @fap f sig as₁ as₂ hS ha =>
    have := ha.size_eq_zero
    rcases as₁ with ⟨_ | _⟩ <;> rcases as₂ with ⟨_ | _⟩ <;> simp_all [LetValue.rcKind]
  | _ => rfl

theorem LetValue.Box.ctor?_eq (h : LetValue.Box B S₀ Θ σ v v')
    : LetValue.ctor? v' = LetValue.ctor? v := by
  cases h <;> rfl

theorem fap_derivedArgs_eq
    (inv : Inv R Θ σ Λ JK JK' JL K K') (G : GHyps B Aux S₀ T RL) (hS : S₀[f]? = some sig)
    (ha : ArgsExpect Θ σ (fun i => sig.params[i]!.type) as₁ as₂)
    (hsz : as₁ ≠ #[] → sig.params.size = as₁.size)
    (hbound : ∀ (k : Nat) (y : FVarId), as₁[k]? = some (Arg.fvar y) → ∃ i, K y = some i)
    (hobj : ∀ y ∈ (fapDerivedArgs? f as₁).getD [], ∀ i, K y = some i → i.ty.isScalar = false)
    : fapDerivedArgs? f as₂ = fapDerivedArgs? f as₁ := by
  refine fapDerivedArgs_congr fun k hk' => ?_
  by_cases hk₁ : k < as₁.size
  · have hk₂ : k < as₂.size := ha.1 ▸ hk₁
    have he := ha.2 k hk₁ hk₂
    rw [Array.getElem?_eq_getElem hk₁, Array.getElem?_eq_getElem hk₂]
    have hne : as₁ ≠ #[] := fun h => by simp [h] at hk₁
    have hlt : k < sig.params.size := hsz hne ▸ hk₁
    match h₁ : as₁[k], h₂ : as₂[k], he with
    | .fvar x, .fvar y, he =>
      have hx₁ : as₁[k]? = some (.fvar x) := by rw [Array.getElem?_eq_getElem hk₁, h₁]
      obtain ⟨i, hx⟩ := hbound k x hx₁
      have ho :=
        (inv.known _ _ hx).isObjTy_iff_isScalar.2 (hobj x (mem_fapDerivedArgs.2 ⟨k, hk', hx₁⟩) i hx)
      obtain ⟨fB, hfB, hkB⟩ := derived_borrowed hk'
      have hp := (G.derived f fB hfB sig hS k hkB hlt).1
      simp only [getElem!_pos sig.params k hlt] at he
      rw [ExpectVar.noCast inv he hx (typesEqv_obj ho hp)]
    | .erased, .erased, _ =>
      rfl
    | .fvar _, .erased, he
    | .erased, .fvar _, he =>
      exact he.elim
  · have hk₂ : ¬ k < as₂.size := ha.1 ▸ hk₁
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hk₁),
      Array.getElem?_eq_none (Nat.le_of_not_lt hk₂)]

theorem argsFit_bound
    {K : KCtx} {as : Array (Arg .impure)}
    (h : as ≠ #[]
      → ∃ ps, Sigs.params (mkSigs S₀ RL) f = some ps ∧ ps.size = as.size ∧ K.ArgsFit ps.toList as.toList)
    : ∀ (k : Nat) (y : FVarId),
      as[k]? = some (Arg.fvar y) → ∃ i, K y = some i ∧ i.kind ≠ .token := by
  intro k y hk
  have hne : as ≠ #[] := fun he => by simp [he] at hk
  obtain ⟨ps, -, hsz, hf⟩ := h hne
  exact KCtx.ArgsFit.bound hf hsz hk

theorem params_eq
    {ps : Array (Param .impure)} (hS : S₀[f]? = some sig) (h : Sigs.params (mkSigs S₀ RL) f = some ps)
    : ps = sig.params := by
  grind [Sigs.params, Option.some.injEq]

/-- The value bound by a `let` of the output is kept alive from outside if the input one is. -/
theorem LetValue.Box.unowned
    (inv : Inv R Θ σ Λ JK JK' JL K K') (G : GHyps B Aux S₀ T RL)
    {t : Expr}
    (hv : LetValue.Box B S₀ Θ σ v v') (hty : LetValue.ImpureTypedInv ⟨true, true⟩ (mkSigs S₀ RL) K t v)
    (h : LetValue.UnownedImpure R K x v)
    : LetValue.Unowned R K' x v' := by
  obtain ⟨h | ⟨hR, ys, hys, hun⟩, hobj⟩ := h
  · obtain ⟨f, hh, rfl⟩ := h
    cases hv with
    | @fap _ sig _ as₂ hS ha =>
      have : as₂ = #[] := ha.size_eq_zero.2 rfl
      subst this
      exact .inl ⟨f, _, rfl⟩
  · right
    have hpar : LetValue.derivedArgs? v' = some ys ∧ ∀ y ∈ ys, ∃ i, K y = some i := by
      cases hv with
      | oproj i y =>
        refine ⟨hys, fun z hz => ?_⟩
        simp only [LetValue.derivedArgs?, Option.some.injEq] at hys
        subst hys
        simp only [List.mem_singleton] at hz
        subst hz
        obtain ⟨⟨i, hi, -⟩, -⟩ := hty.2
        exact ⟨i, hi⟩
      | @fap f sig as₁ as₂ hS ha =>
        obtain ⟨-, -, -, -, hps⟩ := hty
        have hb := argsFit_bound fun _ => hps
        have hsz : as₁ ≠ #[] → sig.params.size = as₁.size := fun hne => by
          obtain ⟨ps, hps', hsz, -⟩ := hps
          rw [← params_eq hS hps', hsz]
        have hb' : ∀ (k : Nat) (y : FVarId), as₁[k]? = some (Arg.fvar y) → ∃ i, K y = some i :=
          fun k y hk => (hb k y hk).imp fun _ h => h.1
        simp only [LetValue.derivedArgs?] at hys ⊢
        refine ⟨?_, fun y hy => ?_⟩
        · rw [fap_derivedArgs_eq inv G hS ha hsz hb' fun y hy i hi =>
            hobj ys (by simpa [LetValue.derivedArgs?] using hys) y (by rw [hys] at hy; exact hy) i
              hi]
          exact hys
        · obtain ⟨k, -, hk⟩ := mem_fapDerivedArgs.1 (by rw [hys]; exact hy)
          exact hb' k y hk
      | _ => simp [LetValue.derivedArgs?] at hys
    obtain ⟨hys', hb⟩ := hpar
    have hrp : K'.refParents ys = K.refParents ys :=
      KCtx.refParents_congr fun y hy => by
        obtain ⟨i, hi⟩ := hb y hy
        obtain ⟨i', hi', hr⟩ := inv.kRel _ _ hi
        rw [hi, hi']
        simp [hr.1]
    refine ⟨hR, ys, hys', fun y hy => ?_⟩
    rw [hrp] at hy
    obtain ⟨i, hi, hu⟩ := hun y hy
    obtain ⟨i', hi', hr⟩ := inv.kRel _ _ hi
    exact ⟨i', hi', hr.2.2.2.1 hu⟩

theorem LetValue.Box.not_unowned
    (hv : LetValue.Box B S₀ Θ σ v v') (hR : R x) (hk : LetValue.rcKind v = .obj)
    : ¬ LetValue.Unowned R K' x v' := by
  rintro (⟨f, h, rfl⟩ | ⟨hR', -⟩)
  · cases hv with
    | @fap _ sig as₁ _ hS ha =>
      have : as₁ = #[] := ha.size_eq_zero.1 rfl
      subst this
      simp [LetValue.rcKind] at hk
  · exact hR' hR

theorem ctorInfo_type_obj (info : CtorInfo) : IsObjTy info.type := by
  unfold CtorInfo.type; split <;> simp [IsObjTy]

/-- The output of a `let` value satisfies the typing conditions of `explicitRc`'s precondition. -/
theorem LetValue.Box.rcPre
    (inv : Inv R Θ σ Λ JK JK' JL K K') (G : GHyps B Aux S₀ T RL)
    {t : Expr}
    (hv : LetValue.Box B S₀ Θ σ v v') (hty : LetValue.ImpureTypedInv ⟨true, true⟩ (mkSigs S₀ RL) K t v)
    (hfr : ∀ f as h, v = .fap f as h → T[f]? = S₀[f]?)
    (hpr : ∀ f as h, v = .pap f as h → T[f]? = S₀[f]? ∧ ¬ IsBoxedName f)
    (hfv : ∀ f as, v = .fvar f as → (correctType S₀ t v).isScalar = false)
    (hR : ∀ n y h, v = .reset n y h → R y) (hkt : KnownImpureTy t)
    (hkn : ∀ f as h,
      v = .fap f as h
        → ∀ (sig : Signature .impure) (k : Nat) (x : FVarId),
          S₀[f]? = some sig → as[k]? = some (Arg.fvar x) → KnownImpureTy (sig.params[k]!).type)
    : LetValue.RcPre (mkSigs T RL) K' (correctType S₀ t v) v' := by
  have proj : ∀ {y}, K.Projectable y → K'.IsRef y ∨ K'.NonPtr y := fun ⟨i, hi, hk, ho, hig⟩ => by
    obtain ⟨i', hi', hr⟩ := inv.kRel _ _ hi
    rw [← hr.1] at hk
    rw [← hr.2.1] at ho hig
    cases hk' : i'.kind with
    | obj | persistent => exact .inl ⟨i', hi', by simp [hk']⟩
    | nonref => exact .inr ⟨i', hi', hk', ho, hig⟩
    | token => exact absurd hk' hk
  cases hv with
  | lit l =>
    cases l <;> simp only [correctType]
      <;> first | exact hty | rfl | (split <;> first | exact hty | rfl)
  | erased =>
    simp [correctType, LetValue.RcPre, IsObjTy]
  | sproj n off y =>
    exact ⟨hty.1, proj hty.2.1⟩
  | uproj i y =>
    exact ⟨rfl, proj hty.2.1⟩
  | oproj i y =>
    exact ⟨hty.1, proj hty.2.1⟩
  | reset n y =>
    obtain ⟨ht, ⟨i, hi, hk, hu⟩ | ⟨i, hi, hk, hrest⟩⟩ := hty
    · obtain ⟨i', hi', hr⟩ := inv.kRel _ _ hi
      exact ⟨ht, .inl ⟨i', hi', hr.1 ▸ hk, fun h => hu rfl (hr.2.2.2.2 (hR n y _ rfl) hk h)⟩⟩
    · obtain ⟨i', hi', hr⟩ := inv.kRel _ _ hi
      exact ⟨ht, .inr ⟨i', hi', hr.1 ▸ hk, hr.2.1 ▸ hrest⟩⟩
  | @fap f sig as₁ as₂ hS ha =>
    obtain ⟨hd, -, hnil, -, hps⟩ := hty
    have hT : T[f]? = some sig := (hfr f as₁ _ rfl).trans hS
    simp only [correctType, hS]
    refine ⟨
      hd,
      sig.type,
      by simp [Sigs.ret, mkSigs, hT],
      Iff.rfl,
      id,
      fun h => hnil (ha.size_eq_zero.1 h),
      fun hne => ?_
    ⟩
    have hne₁ : as₁ ≠ #[] := fun h => hne (ha.size_eq_zero.2 h)
    obtain ⟨ps, hps', hpsz, hf⟩ := hps
    rw [params_eq hS hps'] at hpsz hf
    refine ⟨sig.params, by simp [Sigs.params, mkSigs, hT], hpsz.trans ha.1.symm, ?_⟩
    exact ArgsExpect.argsFit inv ha hpsz hf fun k x hk => hkn f as₁ _ rfl sig k x hS hk
  | pap f hB ha =>
    refine ⟨by simp [correctType, IsObjTy], G.pap f hB (hpr f _ _ rfl).1, ?_⟩
    exact ha.forall_mem (fun _ _ _ he hok => ExpectArg.obj inv he hok) hty
  | papBoxed f hB ha =>
    refine ⟨by simp [correctType, IsObjTy], G.papBoxed f hB (hpr f _ _ rfl).2, ?_⟩
    exact ha.forall_mem (fun _ _ _ he hok => ExpectArg.obj inv he hok) hty
  | ctor info ha =>
    refine ⟨
      ctorInfo_type_obj info,
      ha.forall_mem (fun _ _ _ he hok => ExpectArg.obj inv he hok) hty.2.1,
      hty.2.2.1,
      hty.2.2.2,
      fun h => ?_
    ⟩
    show (CtorInfo.type info).isPossibleRef = false
    unfold CtorInfo.type
    simp only [h, Bool.false_eq_true, ↓ reduceIte]
    rfl
  | reuse w info u ha =>
    obtain ⟨ho, ⟨i, hi, hk⟩, hr, hc, hsize, has⟩ := hty
    obtain ⟨i', hi', hrel⟩ := inv.kRel _ _ hi
    exact ⟨
      (by rw [ho]; simp [IsObjTy] : IsObjTy t),
      ⟨i', hi', hrel.1 ▸ hk⟩,
      hr,
      hc,
      hsize,
      ha.forall_mem (fun _ _ _ he hok => ExpectArg.obj inv he hok) has
    ⟩
  | fvar f ha =>
    obtain ⟨⟨i, hi, hk, hig⟩, ⟨i₀, hi₀, ho⟩, has⟩ := hty
    rw [hi] at hi₀
    cases hi₀
    obtain ⟨i', hi', hr⟩ := inv.kRel _ _ hi
    refine ⟨
      hkt.isObjTy_iff_isScalar.2 (hfv f _ rfl),
      KCtx.toRc_argObj hi' ?_,
      KCtx.toRc_live hi' (hr.1 ▸ hk),
      ha.forall_mem (fun _ _ _ he hok => ExpectArg.obj inv he hok) has
    ⟩
    rw [hr.2.1]
    exact knownImpureTy_argObj (inv.known _ _ hi) ho hig

/-- A cast satisfies the typing conditions of `explicitRc`'s precondition. -/
theorem Cast.rcPre
    (inv : Inv R Θ σ Λ JK JK' JL K K') (G : GHyps B Aux S₀ T RL)
    {Γ : Binds} {U : Expr} {w : LetValue .impure} {i : KInfo}
    (hc : Cast Aux Γ Θ x U w) (hx : K x = some i) (hk : i.kind ≠ .token) (hU : KnownImpureTy U)
    (hign : i.ty = erased → IsObjTy U) (hsa : ScalarsAgree i.ty U)
    : LetValue.RcPre (mkSigs T RL) K' U w := by
  obtain ⟨i', hi', hr⟩ := inv.kRel _ _ hx
  cases hc with
  | box ty hΘ he hs =>
    rw [inv.ty _ _ hx] at hΘ
    cases hΘ
    have hUo : IsObjTy U := hU.isObjTy_iff_isScalar.2 hs
    exact ⟨hUo, (typesEqv_false he).resolve_right (· hUo), i', hi', hr.1 ▸ hk, hr.2.1⟩
  | unbox tx hΘ he hs =>
    rw [inv.ty _ _ hx] at hΘ
    cases hΘ
    have hUo : ¬ IsObjTy U := fun h => by rw [isScalar_eq_false_of_isObjTy h] at hs; cases hs
    have hobj : IsObjTy i.ty :=
      Classical.byContradiction fun h => by
        rw [typesEqv_scalar (inv.known _ _ hx) hU h hUo hsa] at he; cases he
    exact ⟨
      hUo,
      KCtx.toRc_live hi' (hr.1 ▸ hk),
      KCtx.toRc_argObj hi' (hr.2.1 ▸ knownImpureTy_argObj (inv.known _ _ hx) hobj (hUo ∘ hign))
    ⟩
  | aux a v t₁ hΓ hcv hΘ hA he hs =>
    obtain ⟨hd, hnd, sig, hsig, hsc, hig, hks⟩ := G.aux a v t₁ U hA
    exact ⟨
      hd,
      sig.type,
      by simp [Sigs.ret, mkSigs, hsig],
      by rw [(hks hU).isObjTy_iff, hU.isObjTy_iff, hsc],
      hig,
      fun _ => hnd,
      fun h => absurd rfl h
    ⟩

end Let

/-! ## The invariant under extensions of the contexts -/

theorem KCtx.refine_some
    {d z : FVarId} {info : CtorInfo} {i₂ : KInfo} (h : K.refine d info z = some i₂)
    : ∃ i₁, K z = some i₁ ∧ i₂.ty = i₁.ty ∧ (i₂.kind = i₁.kind ∨ i₂.kind = .nonref) := by
  by_cases hz : z = d
  · subst hz
    rw [KCtx.refine_eq] at h
    cases hd : K z with
    | none => rw [hd] at h; simp only at h; rw [hd] at h; cases h
    | some i =>
      rw [hd] at h
      simp only at h
      split at h
      · rw [hd] at h; cases h; exact ⟨i₂, rfl, rfl, .inl rfl⟩
      · grind [KCtx.set, KInfo.refine, Option.some.injEq]
  · grind [KCtx.refine_ne]

theorem JPreCtx.live_set (JK : JPreCtx) (j : FVarId) (jp : JPre)
    : (JK.set j jp).live = fun j' y => if j' = j then jp.live y else JK.live j' y := by
  grind [JPreCtx.live, JPreCtx.set]

section InvLemmas

variable
  {R : FVarId → Prop} {Θ : TyCtx} {σ : CastVars} {Λ : JpParams} {JK JK' : JPreCtx}
  {JL : FVarId → FVarId → Prop} {K K' : KCtx}

theorem Inv.bind
    (inv : Inv R Θ σ Λ JK JK' JL K K')
    {x : FVarId} {t : Expr} {k : RcKind} {c : Option CtorInfo} {u u' : Prop}
    (hx : K x = none) (hu : u → u')
    (hu' : R x → (if t.isPossibleRef then k else .nonref) = .obj → u' → u) (hkt : KnownImpureTy t)
    : Inv R (Θ.set x t) (fun _ => none) Λ JK JK' JL (K.bind x t k c u) (K'.bind x t k c u') where
  kRel z i hz := by
    by_cases he : z = x
    · subst he
      rw [KCtx.bind_self] at hz
      cases hz
      exact ⟨_, KCtx.bind_self _ _ _ _ _ _, rfl, rfl, rfl, hu, hu'⟩
    · rw [KCtx.bind_ne _ _ _ _ _ he] at hz ⊢
      exact inv.kRel z i hz
  ty z i hz := by by_cases he : z = x <;> grind [KCtx.bind_self, KCtx.bind_ne, TyCtx.set, inv.ty]
  known z i hz := by by_cases he : z = x <;> grind [KCtx.bind_self, KCtx.bind_ne, inv.known]
  nonref z i hz hp := by by_cases he : z = x <;> grind [KCtx.bind_self, KCtx.bind_ne, inv.nonref]
  cast _ _ h := nomatch h
  jk := inv.jk
  jkNone := inv.jkNone
  jl := inv.jl
  jtok j z hz hl := by
    by_cases he : z = x
    · exact inv.jtok j z (.inl (he ▸ hx)) hl
    · exact inv.jtok j z (by rwa [KCtx.bind_ne _ _ _ _ _ he] at hz) hl
  lam := inv.lam

/-- Binding a variable of the output only. -/
theorem Inv.bindOut
    (inv : Inv R Θ σ Λ JK JK' JL K K')
    {c : FVarId} {t : Expr} {k : RcKind} {ci : Option CtorInfo} {u : Prop}
    (hc : K c = none) (hc' : K' c = none)
    : Inv R (Θ.set c t) σ Λ JK JK' JL K (K'.bind c t k ci u) where
  kRel z i hz := by
    have he : z ≠ c := fun he => by subst he; rw [hc] at hz; cases hz
    rw [KCtx.bind_ne _ _ _ _ _ he]
    exact inv.kRel z i hz
  ty z i hz := by
    have he : z ≠ c := fun he => by subst he; rw [hc] at hz; cases hz
    simp only [TyCtx.set, he, ↓ reduceIte]
    exact inv.ty z i hz
  known := inv.known
  nonref := inv.nonref
  cast y x h := by
    obtain ⟨hK, ⟨i, hx⟩, T', i', tx, hT, hK', hrest⟩ := inv.cast y x h
    have hy : y ≠ c := fun he => by subst he; rw [hc'] at hK'; cases hK'
    have hxc : x ≠ c := fun he => by subst he; rw [hc] at hx; cases hx
    exact ⟨
      hK,
      ⟨i, hx⟩,
      T',
      i',
      tx,
      by simp [TyCtx.set, hy, hT],
      by rw [KCtx.bind_ne _ _ _ _ _ hy, hK'],
      hrest.1,
      hrest.2.1,
      by simp [TyCtx.set, hxc, hrest.2.2.1],
      hrest.2.2.2
    ⟩
  jk := inv.jk
  jkNone := inv.jkNone
  jl := inv.jl
  jtok := inv.jtok
  lam := inv.lam

theorem Inv.dropσ (inv : Inv R Θ σ Λ JK JK' JL K K') : Inv R Θ (fun _ => none) Λ JK JK' JL K K' := {
  inv with
  cast := fun _ _ h => nomatch h
}

theorem Inv.bindParams
    : ∀ {ps : List (Param .impure)} {Θ : TyCtx} {K K' : KCtx},
      Inv R Θ (fun _ => none) Λ JK JK' JL K K'
        → (∀ p ∈ ps, K p.fvarId = none ∧ KnownImpureTy p.type) → (ps.map (·.fvarId)).Nodup
        → Inv R (Θ.bindParams ps) (fun _ => none) Λ JK JK' JL (K.bindParams ps) (K'.bindParams ps)
  | [], _, _, _, inv, _, _ => inv
  | p :: ps, Θ, K, K', inv, hps, hnd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hp := hps p List.mem_cons_self
    refine Inv.bindParams (ps := ps) (inv.bind (k := .obj) (c := none) hp.1 id (fun _ _ => id) hp.2)
      (fun q hq => ⟨?_, (hps q (.tail _ hq)).2⟩)
      hnd.2
    have hne : q.fvarId ≠ p.fvarId := fun he => hnd.1 ⟨q, hq, he⟩
    rw [KCtx.bind_ne _ _ _ _ _ hne]
    exact (hps q (.tail _ hq)).1

theorem Inv.setΛ
    (inv : Inv R Θ σ Λ JK JK' JL K K') {j : FVarId} (hj : JK j = none) (ps : Array (Param .impure))
    : Inv R Θ σ (Λ.set j ps) JK JK' JL K K' := {
  inv with
  lam := fun j' jp h => by
    have hne : j' ≠ j := fun he => by subst he; rw [hj] at h; cases h
    simp only [JpParams.set, hne, ↓ reduceIte]
    exact inv.lam j' jp h
}

theorem Inv.setJ
    (inv : Inv R Θ (fun _ => none) Λ JK JK' JL K K')
    {j : FVarId} {ps : Array (Param .impure)} {L L' Lr : FVarId → Prop} (hL : ∀ z, L' z → Lr z)
    (hT : ∀ z, (K z = none ∨ ∃ i, K z = some i ∧ i.kind = .token) → L' z → L z)
    : Inv R Θ
      (fun _ => none)
      (Λ.set j ps) (JK.set j ⟨ps, L⟩) (JK'.set j ⟨ps, L'⟩)
      (fun j' y => if j' = j then Lr y else JL j' y)
      K K' where
  kRel := inv.kRel
  ty := inv.ty
  known := inv.known
  nonref := inv.nonref
  cast _ _ h := nomatch h
  jk j' jp h := by by_cases he : j' = j <;> grind [JPreCtx.set, inv.jk]
  jkNone j' h := by by_cases he : j' = j <;> grind [JPreCtx.set, inv.jkNone]
  jl j' z h := by by_cases he : j' = j <;> grind [JPreCtx.live_set, inv.jl]
  jtok j' z hz h := by by_cases he : j' = j <;> grind [JPreCtx.live_set, inv.jtok]
  lam j' jp h := by by_cases he : j' = j <;> grind [JPreCtx.set, JpParams.set, inv.lam]

theorem Inv.refine
    (inv : Inv R Θ (fun _ => none) Λ JK JK' JL K K')
    {d : FVarId} {i i' : KInfo} (hi : K d = some i) (hi' : K' d = some i') (hr : InfoRel R d i i')
    (info : CtorInfo)
    : Inv R Θ (fun _ => none) Λ JK JK' JL (K.refine d info) (K'.refine d info) where
  kRel z i₂ hz := by
    by_cases he : z = d
    · subst he
      rw [KCtx.refine_eq, hi] at hz
      rw [KCtx.refine_eq, hi']
      simp only [KInfo.refine, hr.1] at hz ⊢
      by_cases hn : i.kind = .nonref
      · grind
      · simp only [hn, ↓ reduceIte, KCtx.set, Option.some.injEq] at hz ⊢
        subst hz
        refine
          ⟨_, rfl, ?_, hr.2.1, by simp only [hr.2.2.1], hr.2.2.2.1, fun hR hk => hr.2.2.2.2 hR ?_⟩
        · simp only
        · simp only at hk; split at hk <;> simp_all
    · rw [KCtx.refine_ne info he] at hz
      rw [KCtx.refine_ne info he]
      exact inv.kRel z i₂ hz
  ty z i₂ hz := by
    obtain ⟨i₁, h₁, ht, -⟩ := KCtx.refine_some hz
    rw [ht]
    exact inv.ty z i₁ h₁
  known z i₂ hz := by
    obtain ⟨i₁, h₁, ht, -⟩ := KCtx.refine_some hz
    rw [ht]
    exact inv.known z i₁ h₁
  nonref z i₂ hz hp := by
    obtain ⟨i₁, h₁, ht, hk⟩ := KCtx.refine_some hz
    rw [ht] at hp
    rcases hk with hk | hk
    · rw [hk]; exact inv.nonref z i₁ h₁ hp
    · exact hk
  cast _ _ h := nomatch h
  jk := inv.jk
  jkNone := inv.jkNone
  jl := inv.jl
  jtok j z hz h := by
    refine inv.jtok j z ?_ h
    rcases hz with hz | ⟨i₂, hz, hk⟩
    · exact .inl (KCtx.refine_none.1 hz)
    · obtain ⟨i₁, h₁, -, hk'⟩ := KCtx.refine_some hz
      rcases hk' with hk' | hk'
      · exact .inr ⟨i₁, h₁, hk' ▸ hk⟩
      · rw [hk] at hk'; cases hk'
  lam := inv.lam

/-- Refining a cast of the discriminant, a variable of the output only. -/
theorem Inv.refineOut
    (inv : Inv R Θ (fun _ => none) Λ JK JK' JL K K')
    {d : FVarId} (hd : K d = none)
    (info : CtorInfo)
    : Inv R Θ (fun _ => none) Λ JK JK' JL K (K'.refine d info) := {
  inv with
  kRel := fun z i hz => by
    have he : z ≠ d := fun he => by subst he; rw [hd] at hz; cases hz
    rw [KCtx.refine_ne info he]
    exact inv.kRel z i hz
  cast := fun _ _ h => nomatch h
}

end InvLemmas

/-! ## Casts and heads -/

/-- `c` starts with an in-place update. -/
def Code.IsStore : Code .impure → Prop
  | .sset .. | .uset .. => True
  | _ => False

/-- `c` starts with an in-place update or a `reset`, which keep the exclusive objects. -/
def Code.ExclKept : Code .impure → Prop
  | .sset .. | .uset .. => True
  | .let decl _ => ∃ n y h, decl.value = .reset n y h
  | _ => False

theorem Code.ExclKept.isStore
    {S : Std.HashMap Name (Signature .impure)} {retTy : Expr} {rl? : Option ResultLayout}
    {Λ : JpParams} {c : Code .impure}
    {U : Expr} (hs : Code.ExclKept c) (hr : Code.HeadExpects S retTy rl? Λ c x U)
    : Code.IsStore c := by
  match c, hs, hr with
  | .sset .., _, _
  | .uset .., _, _ =>
    trivial
  | .let decl _, ⟨n, y, h, hv⟩, hr => simp only [Code.HeadExpects, hv] at hr

theorem nextExclImpure_unique {E : FVarId → Prop} (hu : ∀ z z', E z → E z' → z = z')
    : ∀ z z', LetValue.nextExclImpure E x v z → LetValue.nextExclImpure E x v z' → z = z' := by
  grind [LetValue.nextExclImpure]

theorem Cast.facts
    {Aux : AuxName} {Γ : Binds} {U : Expr} {w : LetValue .impure} (hc : Cast Aux Γ Θ x U w)
    : LetValue.rcKind w ≠ .token ∧ LetValue.ctor? w = none
      ∧ (∃ tx, Θ x = some tx ∧ TypesEqv tx U = false) ∧ (U.isScalar = true → w = .unbox x)
      ∧ (∀ n y h, w ≠ .reset n y h) ∧ (∀ w' info u as h, w ≠ .reuse w' info u as h) := by
  cases hc <;> refine ⟨
    by simp [LetValue.rcKind],
    rfl,
    ⟨_, ‹_›, ‹_›⟩,
    fun h => ?_,
    (fun _ _ _ h => nomatch h),
    fun _ _ _ _ _ h => nomatch h
  ⟩
  all_goals first | rfl | (rename_i hs; rw [hs] at h; cases h)

theorem Inv.addCast
    {R : FVarId → Prop} {Λ : JpParams} {JK JK' : JPreCtx} {JL : FVarId → FVarId → Prop}
    (inv : Inv R Θ σ Λ JK JK' JL K K')
    {Aux : AuxName} {Γ : Binds} {U : Expr} {w : LetValue .impure} (hc : Cast Aux Γ Θ x U w)
    (hy : K' y = none) (hyK : K y = none) (hx : ∃ i, K x = some i) (u : Prop)
    : Inv R (Θ.set y U) (σ.set y x) Λ JK JK' JL K
      (K'.bind y U (LetValue.rcKind w) (LetValue.ctor? w) u) where
  kRel z i hz := by
    have he : z ≠ y := fun he => by subst he; rw [hyK] at hz; cases hz
    rw [KCtx.bind_ne _ _ _ _ _ he]
    exact inv.kRel z i hz
  ty z i hz := by
    have he : z ≠ y := fun he => by subst he; rw [hyK] at hz; cases hz
    simp only [TyCtx.set, he, ↓ reduceIte]
    exact inv.ty z i hz
  known := inv.known
  nonref := inv.nonref
  cast y' x' h := by
    obtain ⟨hk, -, ⟨tx, htx, he⟩, -⟩ := hc.facts
    have hxy : x ≠ y := fun e => by subst e; obtain ⟨i, hi⟩ := hx; rw [hyK] at hi; cases hi
    by_cases hy' : y' = y
    · subst hy'
      simp only [CastVars.set, ↓ reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨
        hyK,
        hx,
        U,
        _,
        tx,
        by simp [TyCtx.set],
        KCtx.bind_self _ _ _ _ _ _,
        rfl,
        ?_,
        by simp [TyCtx.set, hxy, htx],
        he
      ⟩
      simp only
      split <;> simp [hk]
    · simp only [CastVars.set, hy', ↓ reduceIte] at h
      obtain ⟨hK, hx', T', i', tx', hT, hK', hrest⟩ := inv.cast y' x' h
      have hxy' : x' ≠ y := fun e => by subst e; obtain ⟨i, hi⟩ := hx'; rw [hyK] at hi; cases hi
      refine ⟨
        hK,
        hx',
        T',
        i',
        tx',
        by simp [TyCtx.set, hy', hT],
        by rw [KCtx.bind_ne _ _ _ _ _ hy', hK'],
        hrest.1,
        hrest.2.1,
        by simp [TyCtx.set, hxy', hrest.2.2.1],
        hrest.2.2.2
      ⟩
  jk := inv.jk
  jkNone := inv.jkNone
  jl := inv.jl
  jtok := inv.jtok
  lam := inv.lam

theorem usize_scalar : ¬ IsObjTy usize := not_isObjTy_of_scalar (t := .usize) rfl

theorem isObjTy_of_fits
    {t U : Expr} (h : IsIgnoredTy t → IsIgnoredTy U ∨ U = tobject) (he : t = erased)
    : IsObjTy U := by
  rcases h (.inl he) with (h | h) | h <;> simp [h, IsObjTy]

/--
The type facts of the input at a variable that the first instruction reads where it expects `U`.
-/
theorem headExpects_typed
    {S₀ : Std.HashMap Name (Signature .impure)} {RL : Std.HashMap Name ResultLayout}
    {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout} {Λ : JpParams}
    {JK JK' : JPreCtx} {JL : FVarId → FVarId → Prop} {E : FVarId → Prop} {c : Code .impure}
    {U : Expr} (inv : Inv R Θ σ Λ JK JK' JL K K')
    (hty : Code.ImpureTypedInv ⟨true, true⟩ (mkSigs S₀ RL) R retTy rl? JK K E c)
    (h : Code.HeadExpects S₀ retTy rl? Λ c x U)
    : ∃ i,
      K x = some i ∧ i.kind ≠ .token ∧ (i.ty = erased → IsObjTy U) ∧ ScalarsAgree i.ty U
        ∧ (Code.IsStore c → ¬ IsObjTy U) := by
  have argOk
      : ∀ {as : Array (Arg .impure)},
        (∀ a ∈ as.toList, K.ArgOk a) → Arg.fvar x ∈ as → U = tobject
          → ∃ i,
            K x = some i ∧ i.kind ≠ .token ∧ (i.ty = erased → IsObjTy U)
              ∧ ScalarsAgree i.ty U := fun has hm hU => by
    obtain ⟨i, hi, hk, -⟩ := has _ (Array.mem_toList_iff.2 hm)
    subst hU
    exact ⟨i, hi, hk, fun _ => by simp [IsObjTy], fun _ _ _ h => by cases h⟩
  match c, hty, h with
  | .let ⟨_, _, _, v⟩ _, hty, h =>
    obtain ⟨-, -, hv, -⟩ := hty
    simp only [Code.HeadExpects] at h
    cases v with
    | fap f as =>
      obtain ⟨sig, k, hS, hk, rfl⟩ := h
      obtain ⟨-, -, -, -, hps⟩ := hv
      have hne : as ≠ #[] := fun he => by simp [he] at hk
      obtain ⟨ps, hps', hsz, hf⟩ := hps
      have hps₀ : ps = sig.params := by
        simp only [Sigs.params, mkSigs, hS, Option.map_some, Option.some.injEq] at hps'; exact hps'.symm
      subst hps₀
      obtain ⟨hk₁, hk₂⟩ := Array.getElem?_eq_some_iff.1 hk
      have := hf.getElem k (by simpa [hsz] using hk₁) (by simpa using hk₁)
      simp only [Array.getElem_toList, hk₂] at this
      obtain ⟨i, hi, hki, hig, hsa, -⟩ := this
      rw [getElem!_pos sig.params k (hsz ▸ hk₁)]
      exact ⟨i, hi, hki, isObjTy_of_fits hig, hsa, fun h => h.elim⟩
    | ctor _ as =>
      exact (argOk hv.2.1 h.1 h.2).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun h => h.elim⟩
    | reuse _ _ _ as =>
      exact (argOk hv.2.2.2.2.2 h.1 h.2).imp fun _ h =>
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun h => h.elim⟩
    | pap _ as =>
      exact (argOk hv h.1 h.2).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun h => h.elim⟩
    | fvar _ as =>
      exact (argOk hv.2.2 h.1 h.2).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun h => h.elim⟩
    | _ => exact h.elim
  | .letValues _ f as _ _, hty, h =>
    obtain ⟨sig, k, hS, hk, rfl⟩ := h
    obtain ⟨-, -, -, -, -, ⟨ps, hps', hsz, hf⟩, -⟩ := hty
    have hps₀ : ps = sig.params := by
      simp only [Sigs.params, mkSigs, hS, Option.map_some, Option.some.injEq] at hps'; exact hps'.symm
    subst hps₀
    obtain ⟨hk₁, hk₂⟩ := Array.getElem?_eq_some_iff.1 hk
    have := hf.getElem k (by simpa [hsz] using hk₁) (by simpa using hk₁)
    simp only [Array.getElem_toList, hk₂] at this
    obtain ⟨i, hi, hki, hig, hsa, -⟩ := this
    rw [getElem!_pos sig.params k (hsz ▸ hk₁)]
    exact ⟨i, hi, hki, isObjTy_of_fits hig, hsa, fun h => h.elim⟩
  | .cases ⟨_, _, _, ⟨_⟩⟩, hty, h =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, i, hi, hk, hig, hsa, -⟩ := hty
    exact ⟨i, hi, hk, fun h => absurd (.inl h) hig, hsa.1, fun h => h.elim⟩
  | .return _, hty, h =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨i, hi, hk, hig, hsa⟩ := hty
    exact ⟨i, hi, hk, isObjTy_of_fits hig, hsa, fun h => h.elim⟩
  | .returnValues as _, hty, h =>
    obtain ⟨rl, k, hrl, hk, rfl⟩ := h
    obtain ⟨rl', objs, t, hrl', -, has, hlen, hobjs, it, hit, hkt, htyt⟩ := hty
    rw [hrl] at hrl'; cases hrl'
    obtain ⟨hk₁, hk₂⟩ := Array.getElem?_eq_some_iff.1 hk
    have haslen : as.size = rl.numObjs + 1 := by
      have := congrArg List.length has
      simpa [hlen] using this
    by_cases hlt : k < rl.numObjs
    · have hmem : Arg.fvar x ∈ objs := by
        have h1 : as.toList[k]'(by simpa using hk₁) = Arg.fvar x := by simpa using hk₂
        rw [← h1]
        have hget : as.toList[k]'(by simpa using hk₁) = objs[k]'(by omega) := by
          simp [has, List.getElem_append_left (by omega : k < objs.length)]
        rw [hget]
        exact List.getElem_mem _
      obtain ⟨i, hi, hki, -⟩ := hobjs _ hmem
      have htyk : rl.types[k]! = tobject := by
        rw [getElem!_pos rl.types k (by simp [ResultLayout.types]; omega)]
        unfold ResultLayout.types
        rw [Array.getElem_push_lt (by rw [Array.size_replicate]; exact hlt), Array.getElem_replicate]
      rw [htyk]
      exact ⟨i, hi, hki, (fun _ => by simp [IsObjTy]), (fun _ _ _ h => by cases h), fun h => h.elim⟩
    · have hkeq : k = rl.numObjs := by omega
      subst hkeq
      have hx : x = t := by
        have h1 : as.toList[rl.numObjs]'(by simpa using hk₁) = Arg.fvar x := by simpa using hk₂
        have h2 : as.toList[rl.numObjs]'(by simpa using hk₁) = Arg.fvar t := by
          simp [has, hlen]
        exact Arg.fvar.inj (h1.symm.trans h2)
      subst hx
      have htyk : rl.types[rl.numObjs]! = uint8 := by
        rw [getElem!_pos rl.types rl.numObjs (by simp [ResultLayout.types])]
        unfold ResultLayout.types
        rw [Array.getElem_push]; simp
      rw [htyk]
      exact ⟨it, hit, hkt, (fun h => by rw [htyt] at h; cases h),
        (fun s₁ s₂ h₁ h₂ => by rw [htyt] at h₁; rw [h₁] at h₂; exact Option.some.inj h₂),
        fun h => h.elim⟩
  | .jmp _ as, hty, h =>
    obtain ⟨ps, k, hΛ, hk, rfl⟩ := h
    obtain ⟨jp, hjp, hsz, hf, -⟩ := hty
    rw [inv.lam _ _ hjp] at hΛ
    cases hΛ
    obtain ⟨hk₁, hk₂⟩ := Array.getElem?_eq_some_iff.1 hk
    have := hf.getElem k (by simpa [hsz] using hk₁) (by simpa using hk₁)
    simp only [Array.getElem_toList, hk₂] at this
    obtain ⟨i, hi, hki, hig, hsa, -⟩ := this
    rw [getElem!_pos jp.params k (hsz ▸ hk₁)]
    exact ⟨i, hi, hki, isObjTy_of_fits hig, hsa, fun h => h.elim⟩
  | .sset _ _ _ _ _ _ _, hty, h =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, -, -, ⟨i, hi, hk, hne⟩, ⟨i', hi', hsa⟩, hob, -⟩ := hty
    rw [hi] at hi'
    cases hi'
    exact ⟨i, hi, hk, fun h => absurd h hne, hsa, fun _ => hob⟩
  | .uset _ _ _ _ _, hty, h =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, -, -, ⟨i, hi, hk, hne⟩, ⟨i', hi', hsa⟩, -⟩ := hty
    rw [hi] at hi'
    cases hi'
    exact ⟨i, hi, hk, fun h => absurd h hne, hsa, fun _ h => usize_scalar h⟩

/-! ## Small facts -/

theorem LetValue.Box.reset_inv
    {B : Name → Prop} {S : Std.HashMap Name (Signature .impure)} {v' : LetValue .impure}
    (hv : LetValue.Box B S Θ σ v v')
    {n : Nat} {h : Purity.impure = .impure} (he : v' = .reset n y h)
    : v = .reset n y h := by
  cases hv <;> cases he; rfl

theorem LetValue.Box.reuse_inv
    {B : Name → Prop} {S : Std.HashMap Name (Signature .impure)} {v' : LetValue .impure}
    (hv : LetValue.Box B S Θ σ v v')
    {w : FVarId} {info : CtorInfo} {u : Bool} {as : Array (Arg .impure)}
    {h : Purity.impure = .impure} (he : v' = .reuse w info u as h)
    : ∃ as₁, v = .reuse w info u as₁ h := by
  cases hv <;> cases he; exact ⟨_, rfl⟩

theorem LetValue.Box.alloc
    {B : Name → Prop} {S : Std.HashMap Name (Signature .impure)} {v' : LetValue .impure}
    (hv : LetValue.Box B S Θ σ v v')
    (h : (∃ info as h, v = .ctor info as h) ∨ ∃ w info u as h, v = .reuse w info u as h)
    : (∃ info as h, v' = .ctor info as h) ∨ ∃ w info u as h, v' = .reuse w info u as h := by
  rcases h with ⟨info, as, hh, rfl⟩ | ⟨w, info, u, as, hh, rfl⟩
  · cases hv; exact .inl ⟨_, _, _, rfl⟩
  · cases hv; exact .inr ⟨_, _, _, _, _, rfl⟩

theorem effTy_known
    {S₀ : Std.HashMap Name (Signature .impure)} {RL : Std.HashMap Name ResultLayout} {t : Expr}
    (hkt : KnownImpureTy t) (hlt : LetValue.ImpureTypedInv ⟨true, true⟩ (mkSigs S₀ RL) K t v)
    : KnownImpureTy (correctType S₀ t v) := by
  cases v with
  | fap f as =>
    obtain ⟨-, ⟨rt, hrt, hk⟩, -⟩ := hlt
    simp only [correctType]
    cases hS : S₀[f]? with
    | none => exact hkt
    | some sig =>
      simp only [Sigs.ret, mkSigs, hS, Option.map_some, Option.some.injEq] at hrt
      show KnownImpureTy sig.type
      exact hrt ▸ hk
  | pap =>
    exact .inl rfl
  | uproj =>
    exact .inr (.inr (.inr (.inr (.inr rfl))))
  | erased =>
    exact .inr (.inr (.inl rfl))
  | lit l =>
    cases l <;> simp only [correctType] <;> first | exact hkt | exact .inl rfl | skip
    split
    · exact hkt
    · exact .inr (.inr (.inl rfl))
  | ctor info =>
    simp only [correctType, CtorInfo.type]
    split
    · exact .inl rfl
    · exact .inr (.inr (.inl rfl))
  | _ => exact hkt

theorem fresh_none {l : List FVarId} (hf : ∀ z, K' z ≠ none → z ∉ l) (hx : x ∈ l) : K' x = none :=
  Classical.byContradiction fun h => hf x h hx

theorem fresh_bind
    {L l : List FVarId} (hf : ∀ z, K' z ≠ none → z ∉ L) (hl : ∀ z ∈ l, z ∈ L) (hx : x ∉ l)
    {t : Expr} {k : RcKind} {c : Option CtorInfo} {u : Prop}
    : ∀ z, K'.bind x t k c u z ≠ none → z ∉ l := by
  grind [KCtx.bind_ne]

theorem fresh_sub {L l : List FVarId} (hf : ∀ z, K' z ≠ none → z ∉ L) (hl : ∀ z ∈ l, z ∈ L)
    : ∀ z, K' z ≠ none → z ∉ l := fun z hz hm =>
  hf z hz (hl z hm)

theorem jfresh_sub
    {JK' : JPreCtx} {L l : List FVarId} (hf : ∀ j, JK' j ≠ none → j ∉ L) (hl : ∀ z ∈ l, z ∈ L)
    : ∀ j, JK' j ≠ none → j ∉ l := fun z hz hm =>
  hf z hz (hl z hm)

theorem not_unowned_of_none
    {R : FVarId → Prop} (hv : LetValue.derivedArgs? v = none) (hf : ∀ f h, v ≠ .fap f #[] h)
    : ¬ LetValue.Unowned R K x v := by
  grind [LetValue.Unowned]

/-! ## The simulation -/

section Sim

variable
  {B : Name → Prop} {Aux : AuxName} {S₀ T : Std.HashMap Name (Signature .impure)}
  {RL : Std.HashMap Name ResultLayout}
  {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}

/-- The hypotheses of the simulation of `c₂`, related to `c₁` by `Code.Box`. -/
structure SimH
    (S₀ T : Std.HashMap Name (Signature .impure)) (RL : Std.HashMap Name ResultLayout)
    (R : FVarId → Prop) (retTy : Expr) (rl? : Option ResultLayout) (Θ : TyCtx)
    (σ : CastVars) (Λ : JpParams) (JK JK' : JPreCtx) (JL : FVarId → FVarId → Prop) (K K' : KCtx)
    (E E' : FVarId → Prop) (c₁ c₂ : Code .impure)
    : Prop where
  typed : Code.ImpureTypedInv ⟨true, true⟩ (mkSigs S₀ RL) R retTy rl? JK K E c₁
  expects : Code.ExpectsKnown S₀ retTy rl? Λ c₁
  dead : Code.ResetsDead JL c₁
  casesOk : Code.CasesOk CasesObjTy c₁
  refs : ∀ f, Code.Refs c₁ f → T[f]? = S₀[f]? ∧ ¬ IsBoxedName f
  resets : ∀ y, Code.ResetTarget c₁ y → R y
  inv : Inv R Θ σ Λ JK JK' JL K K'
  nodup : (Code.binders c₂).Nodup
  fresh : ∀ z, K' z ≠ none → z ∉ Code.binders c₂
  jfresh : ∀ j, JK' j ≠ none → j ∉ Code.binders c₂
  excl : Code.ExclKept c₁ → ∀ z, E z → E' z
  exclU : ∀ z z', E z → E z' → z = z'

/-- The hypotheses of the simulation of alternatives of a `cases` on `d`, read as `d'`. -/
structure AltsSimH
    (S₀ T : Std.HashMap Name (Signature .impure)) (RL : Std.HashMap Name ResultLayout)
    (R : FVarId → Prop) (retTy : Expr) (rl? : Option ResultLayout) (Θ : TyCtx)
    (Λ : JpParams) (JK JK' : JPreCtx) (JL : FVarId → FVarId → Prop) (K K' : KCtx) (d d' : FVarId)
    (i i' : KInfo) (rf : Bool) (tn : Name) (alts₁ alts₂ : List (Alt .impure))
    : Prop where
  typed : Alts.ImpureTypedInv ⟨true, true⟩ (mkSigs S₀ RL) R retTy rl? JK K (fun _ => False) d rf alts₁
  expects : Alts.ExpectsKnown S₀ retTy rl? Λ alts₁
  dead : Alts.ResetsDead JL alts₁
  casesOk : Alts.CasesOk CasesObjTy tn alts₁
  refs : ∀ f, Alts.Refs alts₁ f → T[f]? = S₀[f]? ∧ ¬ IsBoxedName f
  resets : ∀ y, Alts.ResetTarget alts₁ y → R y
  inv : Inv R Θ (fun _ => none) Λ JK JK' JL K K'
  nodup : (Alts.binders alts₂).Nodup
  fresh : ∀ z, K' z ≠ none → z ∉ Alts.binders alts₂
  jfresh : ∀ j, JK' j ≠ none → j ∉ Alts.binders alts₂
  hd : K d = some i
  hdk : i.kind ≠ .token
  hd' : K' d' = some i'
  discr : (d' = d ∧ InfoRel R d i i' ∧ rf = true) ∨ (K d' = none ∧ (rf = true → i.kind = .nonref))

/--
No input variable that is out of scope or a token is read by the output unless the input reads it.
-/
def TokLive (JK JK' : JPreCtx) (K : KCtx) (σ : CastVars) (c₁ c₂ : Code .impure) : Prop :=
  ∀ z,
    σ z = none → (K z = none ∨ ∃ i, K z = some i ∧ i.kind = .token) → Code.LiveIn JK'.live c₂ z
      → Code.LiveIn JK.live c₁ z

def AltsTokLive (JK JK' : JPreCtx) (K : KCtx) (alts₁ alts₂ : List (Alt .impure)) : Prop :=
  ∀ z,
    (K z = none ∨ ∃ i, K z = some i ∧ i.kind = .token) → Alts.LiveIn JK'.live alts₂ z
      → Alts.LiveIn JK.live alts₁ z

theorem Alts.Box.ne_nil
    {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {alts₁ alts₂ : List (Alt .impure)}
    (h : Alts.Box B Aux S₀ retTy rl? Γ σ Λ Θ alts₁ alts₂) (hne : alts₁ ≠ [])
    : alts₂ ≠ [] := by
  cases h with
  | nil => exact absurd rfl hne
  | ctorAlt => simp
  | default => simp

theorem castsDiscr_false {a : Expr} {tn : Name} (h : TypesEqv a (mkConst tn) = true)
    : CastsDiscr a tn = false := by
  have h₁ := isScalar_iff a
  have h₂ := isScalar_iff (mkConst tn)
  simp only [TypesEqv, CastsDiscr] at h ⊢
  cases ha : a.isScalar <;> cases hb : (mkConst tn).isScalar <;> simp_all

/-- A discriminant that is cast but not to an object is a scalar. -/
theorem scalar_of_castsDiscr
    {a : Expr} {tn : Name} (he : TypesEqv a (mkConst tn) = false) (hc : CastsDiscr a tn = false)
    : a.isScalar = true := by
  have h₁ := isScalar_iff a
  have h₂ := isScalar_iff (mkConst tn)
  simp only [TypesEqv, CastsDiscr] at he hc
  cases ha : a.isScalar <;> cases hb : (mkConst tn).isScalar <;> simp_all

theorem store_excl
    {S : Std.HashMap Name (Signature .impure)} {RL : Std.HashMap Name ResultLayout}
    {retTy : Expr} {rl? : Option ResultLayout} {Λ : JpParams} {JK : JPreCtx}
    {K : KCtx} {E : FVarId → Prop} {c : Code .impure} {x : FVarId} {U : Expr}
    (hs : Code.IsStore c) (hr : Code.HeadExpects S retTy rl? Λ c x U)
    (hty : Code.ImpureTypedInv ⟨true, true⟩ (mkSigs S RL) R retTy rl? JK K E c)
    (hu : ∀ z z', E z → E z' → z = z')
    : ∀ z, E z → z ≠ x := by
  match c, hs, hr, hty with
  | .sset _ _ _ _ _ _ _, _, hr, hty
  | .uset _ _ _ _ _, _, hr, hty =>
    intro z hz he
    exact hty.2.1 (hr.1.symm.trans (he.symm.trans (hu z _ hz hty.1)))

theorem tokOk_bind
    {K : KCtx} {x z : FVarId} {t : Expr} {k : RcKind} {c : Option CtorInfo} {u : Prop}
    (hne : z ≠ x) (h : K z = none ∨ ∃ i, K z = some i ∧ i.kind = .token)
    : K.bind x t k c u z = none ∨ ∃ i, K.bind x t k c u z = some i ∧ i.kind = .token := by
  rwa [KCtx.bind_ne _ _ _ _ _ hne]

mutual

theorem Code.Box.sim (G : GHyps B Aux S₀ T RL)
    : ∀ {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure},
      Code.Box B Aux S₀ retTy rl? Γ σ Λ Θ c₁ c₂
        → ∀ {JK JK' : JPreCtx} {JL : FVarId → FVarId → Prop} {K K' : KCtx} {E E' : FVarId → Prop},
          SimH S₀ T RL R retTy rl? Θ σ Λ JK JK' JL K K' E E' c₁ c₂
            → Code.RcPreW (mkSigs T RL) R retTy rl? JK' K' E' c₂ ∧ TokLive JK JK' K σ c₁ c₂
  | _, σ, Λ, Θ, c₁, _, .cast y bn type x w hr hc hk, JK, JK', JL, K, K', E, E', h => by
    obtain ⟨i, hx, hki, hign, hsa, hst⟩ := headExpects_typed h.inv h.typed hr
    have hUk : KnownImpureTy type := h.expects.head x type hr
    have hn := h.nodup
    simp only [Code.binders, List.nodup_cons] at hn
    have hy' : K' y = none := fresh_none h.fresh (by simp [Code.binders])
    have hyK : K y = none := by
      cases hK : K y with
      | none => rfl
      | some i₀ => obtain ⟨_, h', -⟩ := h.inv.kRel _ _ hK; rw [hy'] at h'; cases h'
    obtain ⟨-, -, -, hun, hnr, hnu⟩ := hc.facts
    obtain ⟨ihr, ihl⟩ :=
      Code.Box.sim G hk (JK := JK) (JK' := JK') (JL := JL) (K := K)
        (K' := K'.bind y type (LetValue.rcKind w) (LetValue.ctor? w) (LetValue.Unowned R K' y w))
        (E := E) (E' := LetValue.nextExcl E' y w)
        {
          typed := h.typed
          expects := h.expects
          dead := h.dead
          casesOk := h.casesOk
          refs := h.refs
          resets := h.resets
          inv := h.inv.addCast hc hy' hyK ⟨i, hx⟩ _
          nodup := hn.2
          fresh := fresh_bind h.fresh (fun z hz => by simp [Code.binders, hz]) hn.1
          jfresh := jfresh_sub h.jfresh (fun z hz => by simp [Code.binders, hz])
          excl := fun hs z hz => by
            have hs' := hs.isStore hr
            have hU : type.isScalar = true := by simpa using mt hUk.isObjTy_iff_isScalar.2 (hst hs')
            have hw := hun hU
            subst hw
            exact .inl ⟨fun h => h, h.excl hs z hz, store_excl hs' hr h.typed h.exclU z hz⟩
          exclU := h.exclU
        }
    refine ⟨
      ⟨
        hy',
        Cast.rcPre h.inv G hc hx hki hUk hign hsa,
        fun n z hh he => absurd he (hnr n z hh),
        fun w' info u as hh he => absurd he (hnu w' info u as hh),
        ihr
      ⟩,
      ?_
    ⟩
    intro z hz hzK hl
    rcases hl with hl | ⟨hne, hl⟩
    · rw [Cast.fv hc hl] at hzK
      rcases hzK with hzK | ⟨i₀, hzK, hk₀⟩ <;> rw [hx] at hzK <;> cases hzK
      exact absurd hk₀ hki
    · exact ihl z (by simp [CastVars.set, hne, hz]) hzK hl
  | _, σ, Λ, Θ, .let _ k₁, .let _ k₂, .let x bn t t' v v' hv ht' hfv hk, JK, JK', JL, K, K', E, E',
      h => by
    obtain ⟨hK, hkt, hlt, -, hreu, -, hk₁⟩ := h.typed
    subst ht'
    have hn := h.nodup
    simp only [Code.binders, List.nodup_cons] at hn
    have hx' : K' x = none := fresh_none h.fresh (by simp [Code.binders])
    rw [effTy_eq _ RL] at hk₁
    have h' : SimH S₀ T RL R retTy rl? (Θ.set x (correctType S₀ t v))
        (fun _ => none)
        Λ JK JK' JL
        (K.bind x (correctType S₀ t v) (LetValue.rcKind v) (LetValue.ctor? v)
          (LetValue.UnownedImpure R K x v))
        (K'.bind x (correctType S₀ t v) (LetValue.rcKind v) (LetValue.ctor? v)
          (LetValue.Unowned R K' x v'))
        (LetValue.nextExclImpure E x v) (LetValue.nextExcl E' x v') k₁ k₂ := {
      typed := hk₁
      expects := h.expects.2
      dead := h.dead.2
      casesOk := h.casesOk.2
      refs := fun f hf => h.refs f (.inr hf)
      resets := fun y hy => h.resets y (.inr hy)
      inv :=
        h.inv.bind hK (hv.unowned h.inv G hlt)
          (fun hR hk hu =>
            absurd hu (hv.not_unowned hR (by split at hk <;> first | exact hk | cases hk)))
          (effTy_known hkt hlt)
      nodup := hn.2
      fresh := fresh_bind h.fresh (fun z hz => by simp [Code.binders, hz]) hn.1
      jfresh := jfresh_sub h.jfresh (fun z hz => by simp [Code.binders, hz])
      excl := fun _ z hz => by
        rcases hz with hz | ⟨n, z₀, hh, rfl, hE, hne⟩
        · exact .inr ⟨hz.1, hv.alloc hz.2⟩
        · cases hv
          exact .inl ⟨fun h => h, h.excl ⟨n, z₀, hh, rfl⟩ z hE, hne⟩
      exclU := nextExclImpure_unique h.exclU
    }
    obtain ⟨ihr, ihl⟩ := Code.Box.sim G hk h'
    have hreuse : ∀ w info u as hh, v' = .reuse w info u as hh → ¬ Code.LiveIn JK'.live k₂ w := by
      intro w info u as hh he hl
      obtain ⟨as₁, he₁⟩ := hv.reuse_inv he
      have hlt' := hlt
      rw [he₁] at hlt'
      obtain ⟨-, ⟨i₀, hi₀, hk₀⟩, -⟩ := hlt'
      have hwx : w ≠ x := fun e => by subst e; rw [hK] at hi₀; cases hi₀
      exact hreu w info u as₁ hh he₁
        (ihl w rfl (.inr ⟨i₀, by rw [KCtx.bind_ne _ _ _ _ _ hwx]; exact hi₀, hk₀⟩) hl)
    refine ⟨
      ⟨
        hx',
        hv.rcPre h.inv G hlt
          (fun f as hh he => (h.refs f (.inl ⟨as, .inl he⟩)).1)
          (fun f as hh he => h.refs f (.inl ⟨as, .inr he⟩))
          hfv
          (fun n y hh he => h.resets y (.inl ⟨n, hh, he⟩))
          hkt
          (fun f as hh he sig k y hS hk =>
            h.expects.1 y _ (by simp only [Code.HeadExpects, he]; exact ⟨sig, k, hS, hk, rfl⟩)),
        fun n y hh he hl =>
          h.dead.1 n y hh (hv.reset_inv he) (Code.Box.readIn hk h.inv.jl y rfl hl),
        hreuse,
        by rw [hv.rcKind_eq, hv.ctor?_eq]; exact ihr
      ⟩,
      ?_
    ⟩
    intro z hz hzK hl
    rcases hl with hl | ⟨hne, hl⟩
    · exact .inl ((hv.fv hl).resolve_right (by simp [hz]))
    · exact .inr ⟨hne, ihl z rfl (tokOk_bind hne hzK) hl⟩
  | _, σ, Λ, Θ, .let _ k₁, .let _ (.let _ k₂), .letCast x bn t t' f as c bn' v' hv ht' hsc hk, JK,
      JK', JL, K, K', E, E', h => by
    obtain ⟨hK, hkt, hlt, -, -, -, hk₁⟩ := h.typed
    subst ht'
    obtain ⟨as₂, rfl⟩ : ∃ as₂, v' = .fvar f as₂ := by cases hv; exact ⟨_, rfl⟩
    have hn := h.nodup
    simp only [Code.binders, List.nodup_cons, List.mem_cons, not_or] at hn
    have hc' : K' c = none := fresh_none h.fresh (by simp [Code.binders])
    have hx' : K' x = none := fresh_none h.fresh (by simp [Code.binders])
    have hcK : K c = none := by
      cases hK' : K c with
      | none => rfl
      | some i₀ => obtain ⟨_, h', -⟩ := h.inv.kRel _ _ hK'; rw [hc'] at h'; cases h'
    have inv₁ :=
      h.inv.bindOut (t := tobject) (k := .obj) (ci := none)
        (u := LetValue.Unowned R K' c (.fvar f as₂)) hcK hc'
    have nu
        : ∀ {K₀ : KCtx} {z : FVarId} {v₀ : LetValue .impure},
          LetValue.derivedArgs? v₀ = none → (∀ g hh, v₀ ≠ .fap g #[] hh)
            → ¬ LetValue.Unowned R K₀ z v₀ := fun h₁ h₂ =>
      not_unowned_of_none h₁ h₂
    have h' : SimH S₀ T RL R retTy rl? ((Θ.set c tobject).set x (t'))
        (fun _ => none)
        Λ JK JK' JL (K.bind x (t') .obj none (LetValue.UnownedImpure R K x (.fvar f as)))
        ((K'.bind c tobject .obj none (LetValue.Unowned R K' c (.fvar f as₂))).bind x (t') .obj none
          (LetValue.Unowned R (K'.bind c tobject .obj none (LetValue.Unowned R K' c (.fvar f as₂)))
            x (.unbox c)))
        (LetValue.nextExclImpure E x (.fvar f as))
        (LetValue.nextExcl (LetValue.nextExcl E' c (.fvar f as₂)) x (.unbox c)) k₁ k₂ := {
      typed := hk₁
      expects := h.expects.2
      dead := h.dead.2
      casesOk := h.casesOk.2
      refs := fun f hf => h.refs f (.inr hf)
      resets := fun y hy => h.resets y (.inr hy)
      inv :=
        inv₁.bind hK
          (fun hu => absurd hu.1 (nu rfl fun _ _ h => nomatch h))
          (fun _ _ hu => absurd hu (nu rfl fun _ _ h => nomatch h))
          (effTy_known hkt hlt)
      nodup := hn.2.2
      fresh :=
        fresh_bind (l := Code.binders k₂)
          (fresh_bind (l := x :: Code.binders k₂) h.fresh
            (fun z hz => by simp [Code.binders, hz])
            (by simp [hn.1.1, hn.1.2]))
          (fun z hz => by simp [hz])
          hn.2.1
      jfresh := jfresh_sub h.jfresh (fun z hz => by simp [Code.binders, hz])
      excl := fun _ z hz => by
        rcases hz with ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩⟩ | ⟨_, _, _, h, -⟩ <;> cases h
      exclU := nextExclImpure_unique h.exclU
    }
    obtain ⟨ihr, ihl⟩ := Code.Box.sim G hk h'
    have hcx : x ≠ c := fun e => hn.1.1 e.symm
    refine ⟨
      ⟨
        hc',
        hv.rcPre (t := tobject) h.inv G hlt
          (fun _ _ _ h => nomatch h)
          (fun _ _ _ h => nomatch h)
          (fun _ _ _ => rfl)
          (fun _ _ _ h => nomatch h)
          KnownImpureTy.tobject
          (fun _ _ _ h => nomatch h),
        (fun _ _ _ h => nomatch h),
        (fun _ _ _ _ _ h => nomatch h),
        by rw [KCtx.bind_ne _ _ _ _ _ hcx]; exact hx',
        ⟨fun h => ?_, ?_, ?_⟩,
        (fun _ _ _ h => nomatch h),
        (fun _ _ _ _ _ h => nomatch h),
        ihr
      ⟩,
      ?_
    ⟩
    · rw [isScalar_eq_false_of_isObjTy h] at hsc; cases hsc
    · exact KCtx.toRc_live (KCtx.bind_self _ _ _ _ _ _) (by split <;> simp [LetValue.rcKind])
    · exact KCtx.toRc_argObj (KCtx.bind_self _ _ _ _ _ _) (.inl rfl)
    · intro z hz hzK hl
      rcases hl with hl | ⟨hne, hl | ⟨hne', hl⟩⟩
      · exact .inl ((hv.fv hl).resolve_right (by simp [hz]))
      · exact absurd hl hne
      · exact .inr ⟨hne', ihl z rfl (tokOk_bind hne' hzK) hl⟩
  | _, σ, Λ, Θ, .letValues _ _ as₁ k₁ _, .letValues _ _ as₂ k₂ _, .letValues ps f sig hS ha hk,
      JK, JK', JL, K, K', E, E', h => by
    obtain ⟨hps, hnd, ⟨rl, hrl, hpos, htypes⟩, hbd, hne, ⟨fps, hfps, hsz, hf⟩, hk₁⟩ := h.typed
    have hn' : (ps.toList.map (·.fvarId) ++ Code.binders k₂).Nodup := h.nodup
    rw [List.nodup_append] at hn'
    obtain ⟨-, hk2, hd1⟩ := hn'
    have hT : T[f]? = some sig := (h.refs f (.inl rfl)).1.trans hS
    have hfps₀ : fps = sig.params := params_eq hS hfps
    have hrlT : (mkSigs T RL).resultLayout f = some rl := by
      simp only [Sigs.resultLayout, mkSigs, hT]
      simp only [Sigs.resultLayout, mkSigs, hS] at hrl
      exact hrl
    have hkn : ∀ (k : Nat) (x : FVarId),
        as₁[k]? = some (Arg.fvar x) → KnownImpureTy (sig.params[k]!).type := fun k x hk =>
      h.expects.1 x _ ⟨sig, k, hS, hk, rfl⟩
    obtain ⟨hfit, hlive⟩ := ArgsExpect.argsFit h.inv ha (hfps₀ ▸ hsz) (hfps₀ ▸ hf) hkn
    have h' : SimH S₀ T RL R retTy rl? (Θ.bindParams ps.toList)
        (fun _ => none) Λ JK JK' JL (K.bindParams ps.toList) (K'.bindParams ps.toList)
        (fun _ => False) (fun _ => False) k₁ k₂ := {
      typed := hk₁
      expects := h.expects.2
      dead := h.dead
      casesOk := h.casesOk.2
      refs := fun g hg => h.refs g (.inr hg)
      resets := h.resets
      inv := h.inv.dropσ.bindParams (fun p hp => ⟨(hps p hp).1, (hps p hp).2.2⟩) hnd
      nodup := hk2
      fresh := fun z hz hm => by
        by_cases hp : z ∈ ps.toList.map (·.fvarId)
        · exact hd1 z hp z hm rfl
        · rw [KCtx.bindParams_not_mem hp] at hz
          exact h.fresh z hz (by simp [Code.binders, hm])
      jfresh := jfresh_sub h.jfresh (fun z hz => by simp [Code.binders, hz])
      excl := fun _ _ h => h.elim
      exclU := fun _ _ h => h.elim
    }
    obtain ⟨ihr, ihl⟩ := Code.Box.sim G hk h'
    refine ⟨
      ⟨
        fun p hp => ⟨fresh_none h.fresh (by simp [Code.binders, List.mem_map_of_mem hp]), (hps p hp).2.1⟩,
        hnd,
        ⟨rl, hrlT, hpos, htypes⟩,
        hbd,
        fun h0 => hne (ha.size_eq_zero.1 h0),
        ⟨sig.params, by simp [Sigs.params, mkSigs, hT], (hfps₀ ▸ hsz).trans ha.1.symm, hfit, hlive⟩,
        ihr
      ⟩,
      ?_
    ⟩
    intro z hz hzK hl
    rcases hl with hl | ⟨hmem, hl⟩
    · exact .inl ((ArgsRel.fv ha.argsRel hl).resolve_right (by simp [hz]))
    · exact .inr ⟨hmem, ihl z rfl (by rwa [KCtx.bindParams_not_mem hmem]) hl⟩
  | _, σ, Λ, Θ, .jp ⟨_, _, _, _, b₁⟩ k₁, .jp ⟨_, _, _, _, b₂⟩ k₂, .jp j bn ps t hb hk, JK, JK', JL,
      K, K', E, E', h => by
    obtain ⟨hj, hps, hnd, hb₁, hk₁⟩ := h.typed
    have hn' : ((j :: ps.toList.map (·.fvarId)) ++ Code.binders b₂ ++ Code.binders k₂).Nodup :=
      h.nodup
    rw [List.nodup_append, List.nodup_append] at hn'
    obtain ⟨⟨-, hb2, hd1⟩, hk2, hd2⟩ := hn'
    have hbody : SimH S₀ T RL R retTy rl? (Θ.bindParams ps.toList)
        (fun _ => none)
        (Λ.set j ps) JK JK' JL (K.bindParams ps.toList) (K'.bindParams ps.toList)
        (fun _ => False)
        (fun _ => False)
        b₁ b₂ := {
      typed := hb₁
      expects := h.expects.1
      dead := h.dead.1
      casesOk := h.casesOk.2.1
      refs := fun f hf => h.refs f (.inl hf)
      resets := fun y hy => h.resets y (.inl hy)
      inv := (h.inv.dropσ.bindParams hps hnd).setΛ hj ps
      nodup := hb2
      fresh := fun z hz hm => by
        by_cases hp : z ∈ ps.toList.map (·.fvarId)
        · exact hd1 z (List.mem_cons_of_mem _ hp) z hm rfl
        · rw [KCtx.bindParams_not_mem hp] at hz
          exact h.fresh z hz (by simp [Code.binders, hm])
      jfresh := jfresh_sub h.jfresh (fun z hz => by simp [Code.binders, hz])
      excl := fun _ _ h => h.elim
      exclU := fun _ _ h => h.elim
    }
    obtain ⟨rb, lb⟩ := Code.Box.sim G hb hbody
    have hcont : SimH S₀ T RL R retTy rl? Θ
        (fun _ => none)
        (Λ.set j ps)
        (JK.set j ⟨ps, fun x => Code.LiveIn JK.live b₁ x ∧ x ∉ ps.toList.map (·.fvarId)⟩)
        (JK'.set j ⟨ps, fun x => Code.LiveIn JK'.live b₂ x ∧ x ∉ ps.toList.map (·.fvarId)⟩)
        (fun j' y => if j' = j then Code.ReadIn JL b₁ y ∧ y ∉ ps.toList.map (·.fvarId) else JL j' y)
        K K'
        (fun _ => False)
        (fun _ => False)
        k₁ k₂ := {
      typed := hk₁
      expects := h.expects.2
      dead := h.dead.2
      casesOk := h.casesOk.2.2
      refs := fun f hf => h.refs f (.inr hf)
      resets := fun y hy => h.resets y (.inr hy)
      inv :=
        h.inv.dropσ.setJ
          (fun z hz => ⟨Code.Box.readIn hb h.inv.jl z rfl hz.1, hz.2⟩)
          (fun z hz hl => ⟨lb z rfl (by rwa [KCtx.bindParams_not_mem hl.2]) hl.1, hl.2⟩)
      nodup := hk2
      fresh := fresh_sub h.fresh (fun z hz => by simp [Code.binders, hz])
      jfresh := fun j' hj' hm => by
        by_cases he : j' = j
        · subst he; exact hd2 j' (by simp) j' hm rfl
        · simp only [JPreCtx.set, he, ↓ reduceIte] at hj'
          exact h.jfresh j' hj' (by simp [Code.binders, hm])
      excl := fun _ _ h => h.elim
      exclU := fun _ _ h => h.elim
    }
    obtain ⟨rk, lk⟩ := Code.Box.sim G hk hcont
    refine ⟨
      ⟨
        h.inv.jkNone j hj,
        fun p hp =>
          fresh_none h.fresh
            (show p.fvarId
                ∈ (j :: ps.toList.map (·.fvarId)) ++ Code.binders b₂ ++ Code.binders k₂ from
              List.mem_append_left _
                (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp)))),
        hnd,
        trivial,
        rb,
        rk
      ⟩,
      ?_
    ⟩
    intro z hz hzK hl
    have := lk z rfl hzK (by rw [JPreCtx.live_set]; exact hl)
    rw [JPreCtx.live_set] at this
    exact this
  | _, σ, Λ, Θ, .cases ⟨_, _, _, ⟨alts₁⟩⟩, .cases ⟨_, _, _, ⟨alts₂⟩⟩, .cases tn rt d d' hd ha, JK,
      JK', JL, K, K', E, E', h => by
    obtain ⟨hne, i, hi, hki, hig, hsa, htn, halts⟩ := h.typed
    have key
        : ∃ i',
          K' d' = some i' ∧ i'.kind ≠ .token ∧ ¬ IsIgnoredTy i'.ty
            ∧ (IsObjTy (mkConst tn) → IsObjTy i'.ty)
            ∧ ((d' = d ∧ InfoRel R d i i' ∧ (! CastsDiscr i.ty tn) = true)
              ∨ (σ d' ≠ none ∧ K d' = none
                ∧ ((! CastsDiscr i.ty tn) = true → i.kind = .nonref))) := by
      rcases hd with ⟨rfl, tx, htx, he⟩ | ⟨hs, hT⟩
      · rw [h.inv.ty _ _ hi] at htx
        cases htx
        obtain ⟨i', hi', hr⟩ := h.inv.kRel _ _ hi
        exact ⟨i', hi', hr.1 ▸ hki, hr.2.1 ▸ hig, fun ho => hr.2.1 ▸ hsa.2 ho,
          .inl ⟨rfl, hr, by simp [castsDiscr_false he]⟩⟩
      · obtain ⟨hdK, -, T', i', tx, hT', hK', hty, hk', htx, he⟩ := h.inv.cast d' d hs
        rw [hT] at hT'
        cases hT'
        rw [h.inv.ty _ _ hi] at htx
        cases htx
        refine ⟨i', hK', hk', fun hI => htn (hty ▸ hI), fun ho => hty ▸ ho,
          .inr ⟨by simp [hs], hdK, fun hrf => ?_⟩⟩
        refine h.inv.nonref _ _ hi (isPossibleRef_of_not_isObjTy fun ho => ?_)
        have := scalar_of_castsDiscr he (by simpa using hrf)
        rw [isScalar_eq_false_of_isObjTy ho] at this
        cases this
    obtain ⟨i', hi', hk', hig', hobj, hsc⟩ := key
    have hn := h.nodup
    have hA : AltsSimH S₀ T RL R retTy rl? Θ Λ JK JK' JL K K' d d' i i' (! CastsDiscr i.ty tn) tn alts₁
        alts₂ := {
      typed := halts
      expects := h.expects.2
      dead := h.dead
      casesOk := (Code.casesOk_cases_mk ..).1 h.casesOk
      refs := h.refs
      resets := h.resets
      inv := h.inv.dropσ
      nodup := hn
      fresh := h.fresh
      jfresh := h.jfresh
      hd := hi
      hdk := hki
      hd' := hi'
      discr := hsc.imp id fun h => h.2
    }
    obtain ⟨ra, la⟩ := Alts.Box.sim G ha hA
    refine ⟨⟨ha.ne_nil (hne rfl), i', hi', hk', hig', ra, fun info hm hr =>
      hobj ((h.casesOk.1 info (ha.infos ▸ hm)).1 hr).1⟩, ?_⟩
    intro z hz hzK hl
    rcases hl with rfl | hl
    · rcases hsc with ⟨rfl, -⟩ | ⟨hs, -⟩
      · exact .inl rfl
      · exact absurd hz hs
    · exact .inr (la z hzK hl)
  | _, σ, Λ, Θ, .sset _ _ _ _ _ k₁ _, .sset _ _ _ _ _ k₂ _, .sset x n off y y' ty hy hk, JK, JK',
      JL, K, K', E, E', h => by
    obtain ⟨hE, -, ⟨ix, hix, hkx⟩, ⟨iy, hiy, hky, -⟩, -, hob, -, -, hk₁⟩ := h.typed
    obtain ⟨ihr, ihl⟩ := Code.Box.sim G hk {
      h with
      typed := hk₁, expects := h.expects.2, casesOk := h.casesOk.2, inv := h.inv.dropσ,
      excl := fun _ z hz => h.excl trivial z hz
    }
    obtain ⟨ix', hix', hrx⟩ := h.inv.kRel _ _ hix
    obtain ⟨iy', hiy', hky', -, -, hT⟩ :=
      ExpectVar.fits h.inv hy hiy (h.expects.1 y ty ⟨rfl, rfl⟩) hky
    exact ⟨⟨h.excl trivial x hE, ⟨ix', hix', hrx.1 ▸ hkx⟩, ⟨iy', hiy', hky', hT hob⟩, hob, trivial, ihr⟩,
      fun z _ hzK hl => hl.elim .inl (fun hl => .inr (ihl z rfl hzK hl))⟩
  | _, σ, Λ, Θ, .uset _ _ _ k₁ _, .uset _ _ _ k₂ _, .uset x n y y' hy hk, JK, JK', JL, K, K', E, E',
      h => by
    obtain ⟨hE, -, ⟨ix, hix, hkx⟩, ⟨iy, hiy, hky, -⟩, -, -, hk₁⟩ := h.typed
    obtain ⟨ihr, ihl⟩ := Code.Box.sim G hk {
      h with
      typed := hk₁, expects := h.expects.2, casesOk := h.casesOk.2, inv := h.inv.dropσ,
      excl := fun _ z hz => h.excl trivial z hz
    }
    obtain ⟨ix', hix', hrx⟩ := h.inv.kRel _ _ hix
    obtain ⟨iy', hiy', hky', -, -, hT⟩ :=
      ExpectVar.fits h.inv hy hiy (h.expects.1 y usize ⟨rfl, rfl⟩) hky
    exact ⟨⟨h.excl trivial x hE, ⟨ix', hix', hrx.1 ▸ hkx⟩,
        ⟨iy', hiy', hky', by rw [hT usize_scalar]; rfl⟩, trivial, ihr⟩,
      fun z _ hzK hl => hl.elim .inl (fun hl => .inr (ihl z rfl hzK hl))⟩
  | _, σ, Λ, Θ, _, _, .return x y hr, JK, JK', JL, K, K', E, E', h => by
    obtain ⟨i, hi, hk, -, -⟩ := h.typed
    obtain ⟨i', hi', hk', ho, -⟩ := ExpectVar.fits h.inv hr hi (h.expects x retTy ⟨rfl, rfl⟩) hk
    refine ⟨⟨i', hi', hk', ho⟩, ?_⟩
    intro z hz _ hl
    subst hl
    rcases hr.varRel with h | h
    · exact h
    · rw [hz] at h; cases h
  | _, σ, Λ, Θ, .returnValues as₁ _, .returnValues as₂ _, .returnValues rl hrl ha, JK, JK', JL,
      K, K', E, E', h => by
    obtain ⟨rl', objs, t, hrl', hpos, has₁, hlen, hobjs, it, hit, hkt, htyt⟩ := h.typed
    rw [hrl] at hrl'; cases hrl'
    have hsz₁ : as₁.size = rl.numObjs + 1 := by
      have := congrArg List.length has₁
      simpa [hlen] using this
    have hsz₂ : as₂.size = rl.numObjs + 1 := ha.1.trans hsz₁
    have hlast₁ : as₁[rl.numObjs]'(by omega) = .fvar t := by
      have : as₁.toList[rl.numObjs]'(by simp [hsz₁]) = .fvar t := by simp [has₁, hlen]
      simpa using this
    have hlast₂ : as₂[rl.numObjs]'(by omega) = .fvar t := by
      have he := ha.2 rl.numObjs (by omega) (by omega)
      rw [hlast₁] at he
      have hty_last : rl.types[rl.numObjs]! = uint8 := by
        rw [getElem!_pos rl.types rl.numObjs (by simp [ResultLayout.types])]
        unfold ResultLayout.types
        rw [Array.getElem_push]; simp
      dsimp only at he
      rw [hty_last] at he
      cases h2 : as₂[rl.numObjs]'(by omega) with
      | fvar y =>
        rw [h2] at he
        have heqv : TypesEqv it.ty uint8 = true := by
          rw [htyt]; simp [TypesEqv, exprBEq_refl]
        rw [ExpectVar.noCast h.inv he hit heqv]
      | erased => rw [h2] at he; exact he.elim
      | type _ ht => nomatch ht
    have has₂ : as₂.toList = as₂.toList.take rl.numObjs ++ [.fvar t] := by
      refine List.ext_getElem (by simp [hsz₂]) fun k hk₁ hk₂ => ?_
      by_cases hlt : k < rl.numObjs
      · simp [List.getElem_append_left (by simp [hsz₂]; omega : k < (as₂.toList.take rl.numObjs).length)]
      · have hkeq : k = rl.numObjs := by simp [hsz₂] at hk₁; omega
        subst hkeq
        simp only [List.getElem_append_right (by simp [hsz₂] : (as₂.toList.take rl.numObjs).length ≤ rl.numObjs)]
        have htl : (as₂.toList.take rl.numObjs).length = rl.numObjs := by simp [hsz₂]
        simp [htl, hlast₂]
    obtain ⟨it', hit', hrit⟩ := h.inv.kRel _ _ hit
    refine ⟨⟨rl, as₂.toList.take rl.numObjs, t, hrl, hpos, has₂, by simp [hsz₂], ?_,
      it', hit', hrit.1 ▸ hkt, by rw [hrit.2.1, htyt]; rfl⟩, ?_⟩
    · intro a ha'
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ha'
      have hkl : k < rl.numObjs := by simp [hsz₂] at hk; omega
      have htk : (as₂.toList.take rl.numObjs)[k] = as₂[k]'(by omega) := by simp
      rw [htk]
      have he := ha.2 k (by omega) (by omega)
      have hty_k : rl.types[k]! = tobject := by
        rw [getElem!_pos rl.types k (by simp [ResultLayout.types]; omega)]
        unfold ResultLayout.types
        rw [Array.getElem_push_lt (by rw [Array.size_replicate]; exact hkl), Array.getElem_replicate]
      dsimp only at he
      rw [hty_k] at he
      have hmem₁ : as₁[k]'(by omega) ∈ objs := by
        have h1 : as₁[k]'(by omega) = as₁.toList[k]'(by simp [hsz₁]; omega) := rfl
        rw [h1]
        have h2 : as₁.toList[k]'(by simp [hsz₁]; omega) = objs[k]'(by omega) := by
          simp [has₁, List.getElem_append_left (by omega : k < objs.length)]
        rw [h2]
        exact List.getElem_mem _
      exact ExpectArg.obj h.inv he (hobjs _ hmem₁)
    · intro z hz _ hl
      exact (ArgsRel.fv ha.argsRel hl).resolve_right (by simp [hz])
  | _, σ, Λ, Θ, .jmp _ as₁, .jmp _ as₂, .jmp j ps hΛ ha, JK, JK', JL, K, K', E, E', h => by
    obtain ⟨jp, hjp, hsz, hf, hb⟩ := h.typed
    rw [h.inv.lam _ _ hjp] at hΛ
    cases hΛ
    obtain ⟨jp', hjp', hpar⟩ := h.inv.jk _ _ hjp
    have hkn
        : ∀ (k : Nat) (x : FVarId),
          as₁[k]? = some (Arg.fvar x) → KnownImpureTy jp.params[k]!.type := fun k x hk =>
      h.expects x _ ⟨jp.params, k, h.inv.lam _ _ hjp, hk, rfl⟩
    obtain ⟨hfit, hlive⟩ := ArgsExpect.argsFit h.inv ha hsz hf hkn
    obtain ⟨hbu, hbn⟩ := hb rfl
    refine ⟨⟨jp', hjp', by rw [hpar, hsz, ha.1], by rw [hpar]; exact hfit, hlive, ?_⟩, ?_⟩
    · rw [hpar]
      refine BorrowArgsUnowned.of_getElem fun k h₁ h₂ hbor y hy => ?_
      simp only [Array.length_toList] at h₁ h₂
      simp only [Array.getElem_toList] at hy ⊢
      have hk₁ : k < _ := ha.1 ▸ h₂
      have he := ha.2 k hk₁ h₂
      simp only [getElem!_pos jp.params k h₁, hy] at he
      match h₃ : as₁[k], he with
      | .fvar x, he =>
        have hx₁ : as₁.toList[k]'(by simpa using hk₁) = Arg.fvar x := by
          simp only [Array.getElem_toList]; exact h₃
        obtain ⟨inf, hinf, hkind⟩ :=
          hbu.getElem k (by simpa using h₁) (by simpa using hk₁) (by simpa using hbor) x
            (by simpa using hx₁)
        obtain ⟨inf₂, hinf₂, hobj⟩ :=
          hbn.getElem k (by simpa using h₁) (by simpa using hk₁) (by simpa using hbor) x
            (by simpa using hx₁)
        rw [hinf] at hinf₂
        cases hinf₂
        have hfit' := hf.getElem k (by simpa using h₁) (by simpa using hk₁)
        simp only [Array.getElem_toList] at hfit' hobj
        rw [h₃] at hfit'
        obtain ⟨inf₃, hinf₃, -, -, hsa, -⟩ := hfit'
        rw [hinf] at hinf₃
        cases hinf₃
        have hkp := hkn k x (by rw [Array.getElem?_eq_getElem hk₁, h₃])
        rw [getElem!_pos jp.params k h₁] at hkp
        have hka := h.inv.known _ _ hinf
        have hobj' : IsObjTy inf.ty ↔ IsObjTy jp.params[k].type := by
          rw [hka.isObjTy_iff_isScalar, hkp.isObjTy_iff_isScalar, hobj]
        have heqv : TypesEqv inf.ty jp.params[k].type = true := by
          by_cases ho : IsObjTy inf.ty
          · exact typesEqv_obj ho (hobj'.1 ho)
          · exact typesEqv_scalar hka hkp ho (fun h => ho (hobj'.2 h)) hsa
        rw [ExpectVar.noCast h.inv he hinf heqv]
        obtain ⟨i', hi', hr⟩ := h.inv.kRel _ _ hinf
        refine ⟨i', hi', ?_⟩
        rcases hkind with hk | hu
        · exact .inl (hr.1 ▸ hk)
        · exact .inr (hr.2.2.2.1 hu)
      | .erased, he => exact he.elim
    · intro z hz hzK hl
      rcases hl with hl | hl
      · exact .inl (h.inv.jtok j z hzK hl)
      · exact .inr ((ArgsRel.fv ha.argsRel hl).resolve_right (by simp [hz]))
  | _, σ, Λ, Θ, _, _, .unreach t, JK, JK', JL, K, K', E, E', h => ⟨trivial, fun _ _ _ h => h.elim⟩

theorem Alts.Box.sim (G : GHyps B Aux S₀ T RL)
    : ∀ {Γ : Binds} {Λ : JpParams} {Θ : TyCtx} {alts₁ alts₂ : List (Alt .impure)},
      Alts.Box B Aux S₀ retTy rl? Γ (fun _ => none) Λ Θ alts₁ alts₂
        → ∀ {JK JK' : JPreCtx} {JL : FVarId → FVarId → Prop} {K K' : KCtx} {E' : FVarId → Prop}
            {d d' : FVarId} {i i' : KInfo} {rf : Bool} {tn : Name},
          AltsSimH S₀ T RL R retTy rl? Θ Λ JK JK' JL K K' d d' i i' rf tn alts₁ alts₂
            → Alts.RcPreW (mkSigs T RL) R retTy rl? JK' K' E' d' i' alts₂ ∧ AltsTokLive JK JK' K alts₁ alts₂
  | _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _ => ⟨trivial, fun _ _ h => h.elim⟩
  | _, Λ, Θ, .ctorAlt _ k₁ _ :: alts₁, .ctorAlt _ k₂ _ :: alts₂, .ctorAlt info hk ha, JK, JK', JL,
      K, K', E', d, d', i, i', rf, tn, h => by
    obtain ⟨hk₁, has⟩ := h.typed
    have hn := List.nodup_append.1 h.nodup
    obtain ⟨ra, la⟩ := Alts.Box.sim G ha {
      h with
      typed := has, expects := h.expects.2, dead := h.dead.2,
      casesOk := (Alts.casesOk_ctorAlt.1 h.casesOk).2.2,
      refs := fun f hf => h.refs f (.inr hf), resets := fun y hy => h.resets y (.inr hy),
      nodup := hn.2.1, fresh := fresh_sub h.fresh (fun z hz => by simp [Alts.binders, hz]),
      jfresh := jfresh_sub h.jfresh (fun z hz => by simp [Alts.binders, hz])
    }
    have core
        : ∃ Kin : KCtx,
          Code.ImpureTypedInv ⟨true, true⟩ (mkSigs S₀ RL) R retTy rl? JK Kin (fun _ => False) k₁
            ∧ Inv R Θ (fun _ => none) Λ JK JK' JL Kin (K'.refine d' info)
            ∧ (∀ z,
              (K z = none ∨ ∃ i, K z = some i ∧ i.kind = .token)
                → (Kin z = none ∨ ∃ i, Kin z = some i ∧ i.kind = .token)) := by
      rcases h.discr with ⟨he, hr, hrf⟩ | ⟨hdK, hrf⟩
      · subst hrf; have hd' := h.hd'; rw [he] at hd' ⊢
        refine ⟨K.refine d info, by simpa using hk₁, h.inv.refine h.hd hd' hr info, fun z hz => ?_⟩
        by_cases he : z = d
        · subst he; rcases hz with hz | ⟨i₀, hz, hk₀⟩ <;> rw [h.hd] at hz <;> cases hz
          exact absurd hk₀ h.hdk
        · rwa [KCtx.refine_ne info he]
      · have hctx : (if rf then K.refine d info else K) = K := by
          cases rf; rfl; exact KCtx.refine_nonref info h.hd (hrf rfl)
        exact ⟨K, hctx ▸ hk₁, h.inv.refineOut hdK info, fun _ => id⟩
    obtain ⟨Kin, hkin, hinv, htok⟩ := core
    obtain ⟨rk, lk⟩ := Code.Box.sim G hk {
      typed := hkin, expects := h.expects.1, dead := h.dead.1,
      casesOk := (Alts.casesOk_ctorAlt.1 h.casesOk).2.1,
      refs := fun f hf => h.refs f (.inl hf), resets := fun y hy => h.resets y (.inl hy),
      inv := hinv, nodup := hn.1,
      fresh := fun z hz hm =>
        h.fresh z (fun h' => hz (KCtx.refine_none.2 h')) (by simp [Alts.binders, hm]),
      jfresh := jfresh_sub h.jfresh (fun z hz => by simp [Alts.binders, hz]),
      excl := fun _ _ h => h.elim, exclU := fun _ _ h => h.elim
    }
    exact ⟨⟨rk, ra⟩, fun z hzK hl => hl.elim (fun hl => .inl (lk z rfl (htok z hzK) hl))
      (fun hl => .inr (la z hzK hl))⟩
  | _, Λ, Θ, .default k₁ :: alts₁, .default k₂ :: alts₂, .default hk ha, JK, JK', JL, K, K', E', d,
      d', i, i', rf, tn, h => by
    obtain ⟨hk₁, has⟩ := h.typed
    have hn := List.nodup_append.1 h.nodup
    obtain ⟨ra, la⟩ := Alts.Box.sim G ha {
      h with
      typed := has, expects := h.expects.2, dead := h.dead.2,
      casesOk := (Alts.casesOk_default.1 h.casesOk).2,
      refs := fun f hf => h.refs f (.inr hf), resets := fun y hy => h.resets y (.inr hy),
      nodup := hn.2.1, fresh := fresh_sub h.fresh (fun z hz => by simp [Alts.binders, hz]),
      jfresh := jfresh_sub h.jfresh (fun z hz => by simp [Alts.binders, hz])
    }
    obtain ⟨rk, lk⟩ := Code.Box.sim G hk {
      typed := hk₁, expects := h.expects.1, dead := h.dead.1,
      casesOk := (Alts.casesOk_default.1 h.casesOk).1,
      refs := fun f hf => h.refs f (.inl hf), resets := fun y hy => h.resets y (.inl hy),
      inv := h.inv, nodup := hn.1,
      fresh := fresh_sub h.fresh (fun z hz => by simp [Alts.binders, hz]),
      jfresh := jfresh_sub h.jfresh (fun z hz => by simp [Alts.binders, hz]),
      excl := fun _ _ h => h.elim, exclU := fun _ _ h => h.elim
    }
    exact ⟨⟨rk, ra⟩, fun z hzK hl => hl.elim (fun hl => .inl (lk z rfl hzK hl))
      (fun hl => .inr (la z hzK hl))⟩

end

end Sim

/-! ## Syntactic facts about the relation -/

section Syn

variable {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)}
  {retTy : Expr} {rl? : Option ResultLayout}

variable {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure}

theorem Code.Box.binders_sublist (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : (Code.binders c₁).Sublist (Code.binders c₂) := by
  induction h using
      Code.Box.rec
        (motive_2 := fun _ _ _ _ alts₁ alts₂ _ => (Alts.binders alts₁).Sublist (Alts.binders alts₂))
    <;> grind [Code.binders, Alts.binders, List.Sublist.append]

theorem Alts.Box.binders_sublist
    {alts₁ alts₂ : List (Alt .impure)} (h : Alts.Box B Aux S retTy rl? Γ σ Λ Θ alts₁ alts₂)
    : (Alts.binders alts₁).Sublist (Alts.binders alts₂) := by
  induction h using Alts.Box.rec (motive_1 := fun _ _ _ _ _ _ _ => True)
    <;> grind [Alts.binders, List.Sublist.append, Code.Box.binders_sublist]

theorem Code.Box.resetTarget (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : ∀ y, Code.ResetTarget c₂ y → Code.ResetTarget c₁ y := by
  induction h using
      Code.Box.rec
        (motive_2 := fun _ _ _ _ alts₁ alts₂ _ =>
          ∀ y, Alts.ResetTarget alts₂ y → Alts.ResetTarget alts₁ y)
    <;> grind [Code.ResetTarget, Alts.ResetTarget, LetValue.Box.reset_inv, → Cast.facts,
      cases LetValue.Box]

end Syn

/-! ## Declarations -/

theorem Inv.empty (R : FVarId → Prop)
    : Inv R
      (fun _ => none)
      (fun _ => none)
      (fun _ => none)
      (fun _ => none)
      (fun _ => none)
      (fun _ _ => False)
      (fun _ => none)
      (fun _ => none) where
  kRel _ _ h := nomatch h
  ty _ _ h := nomatch h
  known _ _ h := nomatch h
  nonref _ _ h := nomatch h
  cast _ _ h := nomatch h
  jk _ _ h := nomatch h
  jkNone _ _ := rfl
  jl _ _ h := by obtain ⟨_, h, _⟩ := h; cases h
  jtok _ _ _ h := by obtain ⟨_, h, _⟩ := h; cases h
  lam _ _ h := nomatch h

/--
The body `c₂` of an output declaration before `elimDeadVars` satisfies the precondition of
`explicitRc` without the condition that every join point is jumped to.
-/
theorem Decl.box_rcPreW
    {B : Name → Prop} {Aux : AuxName} {S₀ T : Std.HashMap Name (Signature .impure)}
    {RL : Std.HashMap Name ResultLayout}
    (G : GHyps B Aux S₀ T RL)
    {d₁ : Decl .impure} {c₁ c₂ : Code .impure} (hv₁ : d₁.value = .code c₁)
    (hS₀d : (S₀[d₁.name]?).isSome)
    (hbox : Code.Box B Aux S₀ d₁.type RL[d₁.name]?
      (fun _ => none)
      (fun _ => none)
      (fun _ => none)
      (TyCtx.ofParams d₁.params) c₁ c₂)
    (hty : Decl.ImpureTypedInv ⟨true, true⟩ (mkSigs S₀ RL) d₁) (hdead : Decl.ResetsDead d₁)
    (hcok : Decl.CasesOk CasesObjTy d₁) (hex : Decl.ExpectsKnown S₀ RL d₁)
    (hrefs : ∀ f, Code.Refs c₁ f → T[f]? = S₀[f]? ∧ ¬ IsBoxedName f)
    (hu : (d₁.params.toList.map (·.fvarId) ++ Code.binders c₂).Nodup)
    : Code.RcPreW (mkSigs T RL) (Code.ResetTarget c₁) d₁.type RL[d₁.name]?
        (fun _ => none)
        (KCtx.bindParams (fun _ => none) d₁.params.toList)
        (fun _ => False)
        c₂ := by
  unfold Decl.ImpureTypedInv at hty
  unfold Decl.ResetsDead at hdead
  replace hcok := hcok.code hv₁
  rw [hv₁] at hty hdead
  obtain ⟨hkp, htc⟩ := hty
  obtain ⟨sg, hsg⟩ := Option.isSome_iff_exists.1 hS₀d
  have hrl_eq : (mkSigs S₀ RL).resultLayout d₁.name = RL[d₁.name]? := by
    simp [Sigs.resultLayout, mkSigs, hsg]
  rw [hrl_eq] at htc
  obtain ⟨hpn, hbn, hdisj⟩ := List.nodup_append.1 hu
  have inv :=
    (Inv.empty (Code.ResetTarget c₁)).bindParams (ps := d₁.params.toList)
      (fun p hp => ⟨rfl, hkp p hp⟩)
      hpn
  have h : SimH S₀ T RL (Code.ResetTarget c₁) d₁.type RL[d₁.name]? (TyCtx.ofParams d₁.params)
      (fun _ => none)
      (fun _ => none)
      (fun _ => none)
      (fun _ => none)
      (fun _ _ => False)
      (KCtx.bindParams (fun _ => none) d₁.params.toList)
      (KCtx.bindParams (fun _ => none) d₁.params.toList)
      (fun _ => False)
      (fun _ => False)
      c₁ c₂ := {
    typed := htc
    expects := by simpa only [Decl.ExpectsKnown, hv₁] using hex
    dead := hdead
    casesOk := hcok
    refs := hrefs
    resets := fun _ => id
    inv := inv
    nodup := hbn
    fresh := fun z hz hm => by
      by_cases hp : z ∈ d₁.params.toList.map (·.fvarId)
      · exact hdisj z hp z hm rfl
      · exact hz (by rw [KCtx.bindParams_not_mem hp])
    jfresh := fun _ h => absurd rfl h
    excl := fun _ _ h => h.elim
    exclU := fun _ _ h => h.elim
  }
  exact (Code.Box.sim G hbox h).1

end Lean.Compiler.LCNF.ExplicitBoxingSpec

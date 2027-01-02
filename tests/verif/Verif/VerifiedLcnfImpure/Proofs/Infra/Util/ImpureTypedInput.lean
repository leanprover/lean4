module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTypedInv
public import Lean.Compiler.LCNF.Semantics.ToImpureOk
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Builtins
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The typing `Decl.ImpureTyped` of the output of `toImpure` implies the typing invariant
`Decl.ImpureTypedInv` of the passes before any of them has run (`Decl.ImpureTyped.impureTypedInv`), by
induction on the typing. The contexts of the invariant agree with the ones of the typing on the
types (`TCtx.Rel`), except that the invariant binds `erased` lets at `tagged`, and that the typing
and the invariant refine the discriminant of a `cases` differently, to object types that are not
ignored. The typing has no `reset` or `reuse`, so the liveness, reset targets, and ownership that
the invariant records do not matter. The conditions of the invariant on the calls of `builtins`
follow from their signatures (`Sigs.BuiltinsAgree`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-! ## Compatible types -/

section
variable {s t : Expr}

theorem not_ignored_of_scalar {t : Expr} {sty : ScalarTy} (h : ScalarTy.ofExpr? t = some sty)
    : ¬ IsIgnoredTy t := by
  rintro (rfl | rfl) <;> simp [ScalarTy.ofExpr?] at h

theorem TyStrictlyCompatible.ofExpr? (h : TyStrictlyCompatible s t)
    : ScalarTy.ofExpr? s = ScalarTy.ofExpr? t := by
  cases h <;> rfl

theorem TyStrictlyCompatible.ignored (h : TyStrictlyCompatible s t) (hs : IsIgnoredTy s)
    : IsIgnoredTy t ∨ t = tobject := by
  cases h <;> first
    | exact .inl hs
    | exact .inr rfl
    | exact .inl (.inl rfl)
    | exact .inl (.inr rfl)
    | (exfalso; revert hs; simp [IsIgnoredTy, tobject, erased, void])

theorem TyStrictlyCompatible.isObjTy (h : TyStrictlyCompatible erased t) : IsObjTy t := by
  generalize he : erased = s at h
  cases h <;> first
    | (subst he; exact .inr (.inr (.inr (.inl rfl))))
    | exact .inr (.inl rfl)
    | exact .inr (.inr (.inr (.inr rfl)))
    | (revert he; simp [tobject, object, tagged, erased, void])

theorem boxed_ofExpr? (e : Expr) : ScalarTy.ofExpr? e.boxed = none := by
  unfold Lean.Expr.boxed
  split <;> rfl

theorem TyBoxingCompatible.ignored (h : TyBoxingCompatible s t) (hs : IsIgnoredTy s)
    : IsIgnoredTy t ∨ t = tobject := by
  cases h with
  | strict h => exact h.ignored hs
  | boxed h1 => exact absurd hs (not_ignored_of_scalar h1)
  | unboxTobject | unboxTagged | unboxObject =>
    revert hs; simp [IsIgnoredTy, tobject, object, tagged, erased, void]

theorem TyBoxingCompatible.scalarsAgree (h : TyBoxingCompatible s t) : ScalarsAgree s t := by
  intro t₁ t₂ h₁ h₂
  cases h with
  | strict h => rw [h.ofExpr?, h₂] at h₁; exact Option.some.inj h₁.symm
  | boxed _ h => rw [← h.ofExpr?, boxed_ofExpr?] at h₂; cases h₂
  | unboxTobject | unboxTagged | unboxObject => cases h₁

theorem TyBoxingCompatible.not_ignored
    (h : TyBoxingCompatible s t) {sty : ScalarTy} (ht : ScalarTy.ofExpr? t = some sty)
    : ¬ IsIgnoredTy s := by
  cases h with
  | strict h => exact not_ignored_of_scalar (h.ofExpr?.trans ht)
  | boxed h1 => exact not_ignored_of_scalar h1
  | unboxTobject | unboxTagged | unboxObject =>
    simp [IsIgnoredTy, tobject, object, tagged, erased, void]

/-- The type of a discriminant that is compatible with an object type is an object type. -/
theorem TyBoxingCompatible.isObjTy
    (h : TyBoxingCompatible s t) (ht : IsObjTy t)
    (hs : ∀ sty, ScalarTy.ofExpr? s = some sty → s = t)
    : IsObjTy s := by
  cases h with
  | strict h => cases h <;> first | exact ht | simp [IsObjTy]
  | boxed h1 => exact hs _ h1 ▸ ht
  | unboxTobject h1 | unboxTagged h1 | unboxObject h1 => exact absurd ht (not_isObjTy_of_scalar h1)

end

/-! ## The relation between the contexts -/

/-- `ty` is an object type other than the ignored ones. -/
def IsValObjTy (ty : Expr) : Prop := IsObjTy ty ∧ ¬ IsIgnoredTy ty

/--
The invariant's information `i` about a variable of type `t` in the typing: no token, and the same
type, except for an `erased` let, which the invariant binds at `tagged`, and a discriminant that
the typing and the invariant refine differently, to object types that are not ignored.
-/
def TyRel (t : Expr) (i : KInfo) : Prop :=
  i.kind ≠ .token ∧ (i.ty = t ∨ (IsIgnoredTy t ∧ i.ty = tagged) ∨ (IsValObjTy t ∧ IsValObjTy i.ty))

def TCtx.Rel (T : TCtx) (K : KCtx) : Prop := ∀ x, Option.Rel TyRel (T x) (K x)

def JCtx.Rel (JT : JCtx) (JK : JPreCtx) : Prop :=
  ∀ j, Option.Rel (fun ps jp => jp.params = ps) (JT j) (JK j)

/-- The fresh object of the typing is one of the invariant, bound at its type as an object. -/
def TCtx.ExclRel (T : TCtx) (K : KCtx) (Ej E : FVarId → Prop) : Prop :=
  ∀ y,
    Ej y → E y ∧ ∃ t i, T y = some t ∧ K y = some i ∧ i.ty = t ∧ (t.isPossibleRef → i.kind = .obj)

section
variable {t : Expr} {i : KInfo}

theorem TyRel.valObjTy (h : TyRel t i) (ht : IsValObjTy t) : IsValObjTy i.ty := by
  rcases h.2 with he | ⟨hi, -⟩ | ⟨-, h⟩
  · exact he ▸ ht
  · exact absurd hi ht.2
  · exact h

theorem TyRel.not_erased (h : TyRel t i) (ht : t ≠ erased) : i.ty ≠ erased := by
  rcases h.2 with he | ⟨-, he⟩ | ⟨-, h⟩
  · exact he ▸ ht
  · rw [he]; simp [tagged, erased]
  · exact fun he => h.2 (.inl he)

theorem TyRel.not_ignored (h : TyRel t i) (ht : ¬ IsIgnoredTy t) : ¬ IsIgnoredTy i.ty := by
  rcases h.2 with he | ⟨hi, -⟩ | ⟨-, h⟩
  · exact he ▸ ht
  · exact absurd hi ht
  · exact h.2

theorem TyRel.projectable (h : TyRel t i) (ht : t.isPossibleRef = true)
    : i.kind ≠ .token ∧ IsObjTy i.ty ∧ ¬ IsIgnoredTy i.ty :=
  ⟨h.1, h.valObjTy ⟨isObjTy_of_possibleRef ht, not_ignored_of_possibleRef ht⟩⟩

/-- An argument of type `t` that fits `ty` in the typing fits it in the invariant. -/
theorem TyRel.fits (h : TyRel t i) {ty : Expr} (hc : TyBoxingCompatible t ty)
    : (IsIgnoredTy i.ty → IsIgnoredTy ty ∨ ty = tobject) ∧ ScalarsAgree i.ty ty := by
  rcases h.2 with he | ⟨-, he⟩ | ⟨-, ho⟩
  · exact he ▸ ⟨hc.ignored, hc.scalarsAgree⟩
  · rw [he]
    exact
      ⟨fun hi => absurd hi (by simp [IsIgnoredTy, tagged, erased, void]), fun _ _ h => by cases h⟩
  · exact ⟨fun hi => absurd hi ho.2, fun _ _ h => by rw [scalar_none_of_isObjTy ho.1] at h; cases h⟩

/-- The information of a discriminant after a refinement in the typing and in the invariant. -/
theorem TyRel.refine
    (h : TyRel t i) (ht : IsValObjTy t)
    {t' : Expr} (ht' : IsValObjTy t')
    {i' : KInfo} (hty : i'.ty = i.ty) (hk : i'.kind ≠ .token)
    : TyRel t' i' :=
  ⟨hk, .inr (.inr ⟨ht', hty ▸ h.valObjTy ht⟩)⟩

end

section
variable {T : TCtx} {K : KCtx}

theorem TCtx.Rel.get (h : TCtx.Rel T K) {x : FVarId} {t : Expr} (hx : T x = some t)
    : ∃ i, K x = some i ∧ TyRel t i := by
  have := h x
  rw [hx] at this
  revert this
  generalize K x = o
  intro this
  cases this with
  | some hr => exact ⟨_, rfl, hr⟩

theorem TCtx.Rel.get_none (h : TCtx.Rel T K) {x : FVarId} (hx : T x = none) : K x = none := by
  have := h x
  rw [hx] at this
  revert this
  generalize K x = o
  rintro ⟨⟩
  rfl

theorem TCtx.Rel.set (h : TCtx.Rel T K) (x : FVarId) {t : Expr} {i : KInfo} (hr : TyRel t i)
    : TCtx.Rel (T.bind x t) (K.set x (some i)) := fun y => by
  unfold TCtx.bind KCtx.set
  split
  · exact .some hr
  · exact h y

theorem TCtx.Rel.bind
    (h : TCtx.Rel T K) (x : FVarId)
    {t ty : Expr} {k : RcKind} {c : Option CtorInfo} {u : Prop}
    (hk : k ≠ .token) (ht : ty = t ∨ (IsIgnoredTy t ∧ ty = tagged))
    : TCtx.Rel (T.bind x t) (K.bind x ty k c u) :=
  h.set x ⟨by simp only; split <;> simp [hk], ht.imp id .inl⟩

theorem TCtx.Rel.bindParams
    : ∀ {T : TCtx} {K : KCtx} (ps : List (Param .impure)),
      TCtx.Rel T K → TCtx.Rel (T.bindParams ps) (K.bindParams ps)
  | _, _, [], h => h
  | _, _, p :: ps, h => TCtx.Rel.bindParams ps (h.bind p.fvarId (by simp) (.inl rfl))

theorem TCtx.Rel.argOk (h : TCtx.Rel T K) {a : Arg .impure} (ha : T.ArgStorable a) : K.ArgOk a := by
  match a, ha with
  | .fvar x, ⟨⟨t, hx, _⟩, hne⟩ =>
    obtain ⟨i, hi, hr⟩ := h.get hx
    exact ⟨i, hi, hr.1, hr.not_erased fun he => hne x rfl (he ▸ hx)⟩
  | .erased, _ => trivial

theorem TCtx.Rel.argFits (h : TCtx.Rel T K) {a : Arg .impure} {ty : Expr} (ha : T.ArgFits a ty)
    : K.ArgFits a ty := by
  match a, ha with
  | .fvar x, ⟨t, hx, hc, hobj⟩ =>
    obtain ⟨i, hi, hr⟩ := h.get hx
    exact ⟨i, hi, hr.1, (hr.fits hc).1, (hr.fits hc).2, fun ho =>
      (hr.projectable (hobj ho)).2.1⟩
  | .erased, ha => exact TyStrictlyCompatible.isObjTy ha

theorem TCtx.Rel.argsFit (h : TCtx.Rel T K)
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)}, T.ArgsFit ps as → K.ArgsFit ps as
  | _ :: _, _ :: _, ⟨h₁, h₂⟩ => ⟨h.argFits h₁, h.argsFit h₂⟩
  | [], [], _ => trivial

theorem TCtx.Rel.projectable (h : TCtx.Rel T K) {y : FVarId} (hy : T.IsPossibleRef y)
    : K.Projectable y := by
  obtain ⟨t, hy, hp⟩ := hy
  obtain ⟨i, hi, hr⟩ := h.get hy
  exact ⟨i, hi, hr.projectable hp⟩

end

theorem TCtx.ArgsFit.length {T : TCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      T.ArgsFit ps as → ps.length = as.length
  | _ :: _, _ :: _, h => congrArg (· + 1) (TCtx.ArgsFit.length h.2)
  | [], [], _ => rfl

theorem TCtx.ArgsFit.getElem? {T : TCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)} {k : Nat} {p : Param .impure}
        {a : Arg .impure},
      T.ArgsFit ps as → ps[k]? = some p → as[k]? = some a → T.ArgFits a p.type
  | _ :: _, _ :: _, 0, _, _, h, hp, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp ha
    exact hp ▸ ha ▸ h.1
  | _ :: _, _ :: _, _ + 1, _, _, h, hp, ha => TCtx.ArgsFit.getElem? h.2 hp ha
  | [], _, _, _, _, _, hp, _ => by simp at hp
  | _ :: _, [], _, _, _, _, _, ha => by simp at ha

theorem JCtx.Rel.get
    {JT : JCtx} {JK : JPreCtx} (h : JCtx.Rel JT JK)
    {j : FVarId} {ps : Array (Param .impure)} (hj : JT j = some ps)
    : ∃ jp, JK j = some jp ∧ jp.params = ps := by
  have := h j
  rw [hj] at this
  generalize JK j = o at this
  cases this
  exact ⟨_, rfl, ‹_›⟩

theorem JCtx.Rel.get_none
    {JT : JCtx} {JK : JPreCtx} (h : JCtx.Rel JT JK) {j : FVarId} (hj : JT j = none)
    : JK j = none := by
  have := h j
  rw [hj] at this
  generalize JK j = o at this
  cases this
  rfl

theorem JCtx.Rel.set
    {JT : JCtx} {JK : JPreCtx} (h : JCtx.Rel JT JK)
    (j : FVarId) (ps : Array (Param .impure)) (live : FVarId → Prop)
    : JCtx.Rel (JT.set j ps) (JK.set j ⟨ps, live⟩) := fun j' => by
  unfold JCtx.set JPreCtx.set
  split
  · exact .some rfl
  · exact h j'

/-! ## Let values -/

section
variable {S : Sigs} {T : TCtx} {K : KCtx} {v : LetValue .impure} {ty : Expr}

/-- The invariant binds a typed `let` at the type of the typing, or an `erased` one at `tagged`. -/
theorem LetValue.ImpureTyped.effTy (hv : LetValue.ImpureTyped S T v ty)
    : LetValue.effTy S ty v = LetValue.boundTy S ty v
      ∨ (IsIgnoredTy (LetValue.boundTy S ty v) ∧ LetValue.effTy S ty v = tagged) := by
  cases hv with
  | erased h => exact .inr ⟨h, rfl⟩
  | litNatSmall h => exact .inl (by simp [LetValue.effTy, LetValue.boundTy, h])
  | litNatBig h => exact .inl (by simp [LetValue.effTy, LetValue.boundTy, h])
  | _ => exact .inl rfl

theorem LetValue.ImpureTyped.rcKind (hv : LetValue.ImpureTyped S T v ty)
    : LetValue.rcKind v ≠ .token := by
  cases hv <;> unfold LetValue.rcKind <;> split <;> simp_all

/-- The array argument of a typed call of a builtin with a borrowing variant is a variable. -/
theorem LetValue.ImpureTyped.builtin_array
    (hS : S.BuiltinsAgree)
    {f : Name} {as : Array (Arg .impure)} {h} (hv : LetValue.ImpureTyped S T (.fap f as h) ty)
    {b : Builtin} {bv : BorrowedVariant} (hb : b ∈ builtins) (hbv : b.borrowed? = some bv)
    (hf : b.name = f)
    : ∃ k ∈ bv.derived, ∃ y, as[k]? = some (.fvar y) := by
  cases hv with
  | fap _ hps _ hfit =>
    subst hf
    have hlen := TCtx.ArgsFit.length hfit
    simp only [Array.length_toList] at hlen
    obtain ⟨k, hk, hpk⟩ := Builtin.exists_derived_object hb hbv
    have hb' := hS.getElem? hb hps k
    rw [hpk] at hb'
    obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.1 hb'
    simp only [Prod.mk.injEq] at hpe
    have hlt : k < as.size := hlen ▸ (Array.getElem?_eq_some_iff.1 hp).1
    have hfit' :=
      TCtx.ArgsFit.getElem? (k := k) (a := as[k]) hfit (by simpa using hp)
        (by simp [hlt])
    rw [hpe.2] at hfit'
    refine ⟨k, hk, ?_⟩
    rw [Array.getElem?_eq_getElem hlt]
    revert hfit'
    generalize as[k] = a
    cases a with
    | fvar y => exact fun _ => ⟨y, rfl⟩
    | erased => exact fun h => by cases h
    | type _ h => nomatch h

theorem LetValue.ImpureTyped.impureTypedInv_fap
    (hS : S.BuiltinsAgree) (hK : ∀ f rt, S.ret f = some rt → KnownImpureTy rt)
    {f : Name} {as : Array (Arg .impure)} {hh} (hB : borrowedDerived f = none)
    (h : TCtx.Rel T K) (hv : LetValue.ImpureTyped S T (.fap f as hh) ty)
    {st : ImpureStage}
    : LetValue.ImpureTypedInv st S K ty (.fap f as hh) := by
  have hbi := fun {b bv} => hv.builtin_array hS (b := b) (bv := bv)
  cases hv with
  | fap h1 h2 _ h4 =>
    have hlen := TCtx.ArgsFit.length h4
    simp only [Array.length_toList] at hlen
    refine ⟨
      hB,
      ⟨_, h1, hK _ _ h1⟩,
      fun he ⟨b, hb, hf, hbv⟩ => ?_,
      fun hd => fapDerivedArgs?_isSome hd as,
      _,
      h2,
      hlen,
      h.argsFit h4
    ⟩
    obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.1 hbv
    obtain ⟨k, -, y, hy⟩ := hbi hb hbv hf
    simp [he] at hy

theorem LetValue.ImpureTyped.impureTypedInv
    (hS : S.BuiltinsAgree) (hK : ∀ f rt, S.ret f = some rt → KnownImpureTy rt)
    (hB : ∀ f as h, v = .fap f as h → borrowedDerived f = none) (h : TCtx.Rel T K)
    (hv : LetValue.ImpureTyped S T v ty) (st : ImpureStage)
    : LetValue.ImpureTypedInv st S K ty v := by
  cases hv with
  | litUInt8
  | litUInt16
  | litUInt32
  | litUInt64
  | litUSize
  | litFloat
  | litFloat32
  | litNatSmall
  | litNatBig
  | litByteArray
  | litString =>
    rfl
  | erased =>
    trivial
  | ctor _ h2 h3 h4 =>
    exact ⟨rfl, fun a ha => h.argOk (h2 a (Array.mem_toList_iff.1 ha)), h3, h4⟩
  | oproj h1 h2 h3 =>
    refine ⟨?_, h.projectable h2, h3⟩
    rcases h1 with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
  | uproj h1 h2 =>
    exact ⟨rfl, h.projectable h1, h2⟩
  | sproj h1 h2 h3 h4 =>
    exact ⟨not_isObjTy_of_scalar h1, h.projectable h2, h3, h4⟩
  | fap h1 h2 h3 h4 =>
    exact impureTypedInv_fap hS hK (hB _ _ _ rfl) h (.fap h1 h2 h3 h4)
  | pap _ _ h3 =>
    exact fun a ha => h.argOk (h3 a (Array.mem_toList_iff.1 ha))
  | fvar h1 h2 h3 =>
    obtain ⟨i, hi, hr⟩ := h.get h1
    have hp := hr.projectable h2
    exact ⟨
      ⟨i, hi, hr.1, fun he => hp.2.2 (.inl he)⟩,
      ⟨i, hi, hp.2.1⟩,
      fun a ha => h.argOk (h3 a (Array.mem_toList_iff.1 ha))
    ⟩

/-- The conditions on single instructions that the typing contains. -/
def Head.Typed (i : Head) : Prop :=
  Head.ImpureTypesKnown i ∧ Head.CasesImpureTypesKnown i ∧ Head.CasesOk CasesObjTy i
    ∧ Head.CtorArity i ∧ Head.NoRC i ∧ Head.LetValuesNoMemory i

theorem LetValue.ImpureTyped.head
    {decl : LetDecl .impure}
    (ht : KnownImpureTy decl.type) (hv : LetValue.ImpureTyped S T decl.value decl.type)
    : Head.Typed (.let decl) := by
  obtain ⟨_, _, _, _⟩ := decl
  refine ⟨⟨ht, ?_⟩, trivial, trivial, fun _ _ _ he => ?_, trivial, ?_⟩
  · cases hv <;> trivial
  · rw [he] at hv
    cases hv with
    | ctor h1 => exact h1
  · show LetValue.NoMemory _
    cases hv <;> trivial

end

/-! ## Code -/

theorem knownImpureTy_of_scalar {t : Expr} {sty : ScalarTy} (h : ScalarTy.ofExpr? t = some sty)
    : KnownImpureTy t :=
  .inr (.inr (.inr (.inr (.inr (by simp [h])))))

theorem knownImpureTy_of_possibleRef {t : Expr} (h : t.isPossibleRef = true) : KnownImpureTy t := by
  unfold Lean.Expr.isPossibleRef at h
  split at h
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · cases h

section
variable {S : Sigs} {retTy : Expr}

mutual

theorem Code.ImpureTyped.allH
    : ∀ {JT : JCtx} {T : TCtx} {Ej : FVarId → Prop} {c : Code .impure},
      Code.ImpureTyped S retTy JT T Ej c → Code.AllH Head.Typed c
  | _, _, _, _, .let _ h2 h3 h4 => ⟨h3.head h2, Code.ImpureTyped.allH h4⟩
  | _, _, _, .jp ⟨_, _, _, _, _⟩ _, .jp _ h2 _ h4 h5 h6 => ⟨
    ⟨⟨h4, fun p hp => (h2 p (Array.mem_toList_iff.1 hp)).2⟩, by trivial⟩,
    Code.ImpureTyped.allH h5,
    Code.ImpureTyped.allH h6
  ⟩
  | _, _, _, .cases ⟨_, _, _, ⟨_⟩⟩, .cases h1 h2 _ _ _ _ h7 => by
    have := Alts.ImpureTyped.allH h7
    exact ⟨⟨h1, h2.1, this.2, by trivial⟩, this.1⟩
  | _, _, _, _, .sset _ _ _ h4 _ _ _ _ h9 =>
    ⟨⟨knownImpureTy_of_scalar h4, by trivial⟩, Code.ImpureTyped.allH h9⟩
  | _, _, _, _, .uset _ _ _ _ _ _ h7 =>
    ⟨⟨trivial, by trivial⟩, Code.ImpureTyped.allH h7⟩
  | _, _, _, _, .unreach h1 =>
    ⟨h1, by trivial⟩
  | _, _, _, _, .return _
  | _, _, _, _, .jmp .. =>
    ⟨trivial, by trivial⟩

theorem Alts.ImpureTyped.allH
    : ∀ {JT : JCtx} {T : TCtx} {tn : Name} {d : FVarId} {alts : List (Alt .impure)},
      Alts.ImpureTyped S retTy JT T tn d alts
        → Alts.AllH Head.Typed alts ∧ ∀ info, some info ∈ alts.map Alt.info? → CasesObjTy tn info
  | _, _, _, _, _, .empty => ⟨trivial, nofun⟩
  | _, _, _, _, _, .ctorAlt h1 h2 h3 h4 => by
    have := Alts.ImpureTyped.allH h3
    refine ⟨⟨Code.ImpureTyped.allH h2, this.1⟩, fun info hi => ?_⟩
    simp only [List.map_cons, List.mem_cons, Alt.info?, Option.some.injEq] at hi
    rcases hi with rfl | hi
    · refine ⟨fun hr => ?_, h4⟩
      rcases h1 hr with h | h <;> rw [h]
      · exact ⟨.inl rfl, not_ignored_of_possibleRef rfl⟩
      · exact ⟨.inr (.inl rfl), not_ignored_of_possibleRef rfl⟩
    · exact this.2 info hi
  | _, _, _, _, _, .default h1 h2 => by
    have := Alts.ImpureTyped.allH h2
    refine ⟨⟨Code.ImpureTyped.allH h1, this.1⟩, fun info hi => ?_⟩
    simp only [List.map_cons, List.mem_cons, Alt.info?, reduceCtorEq, false_or] at hi
    exact this.2 info hi

end

theorem Code.ImpureTyped.not_resetTarget
    {JT : JCtx} {T : TCtx} {Ej : FVarId → Prop} {c : Code .impure}
    (h : Code.ImpureTyped S retTy JT T Ej c)
    (y : FVarId)
    : ¬ Code.ResetTarget c y :=
  Code.LetValuesNoMemory.not_resetTarget (h.allH.mono fun _ hi => hi.2.2.2.2.2) y

variable {R : FVarId → Prop} {rl? : Option ResultLayout}

theorem TCtx.refine_ne {T : TCtx} {d z : FVarId} (info : CtorInfo) (hz : z ≠ d)
    : T.refine d info z = T z := by
  unfold TCtx.refine
  split
  · simp [TCtx.bind, hz]
  · cases T d with
    | none => rfl
    | some ty => simp only; split <;> simp [TCtx.bind, hz]

theorem TCtx.refine_self
    {T : TCtx} {d : FVarId} {dty : Expr} (info : CtorInfo) (hd : T d = some dty)
    : T.refine d info d
      = some
        (if info.isRef then
           object
         else if dty.isPossibleRef then
           tagged
         else
           dty) := by
  unfold TCtx.refine
  split
  · simp_all [TCtx.bind]
  · rw [hd]; split <;> simp_all [TCtx.bind]

/-- The refinement of the discriminant `d` of a `cases` in an alternative for `info`. -/
theorem TCtx.Rel.refine
    {T : TCtx} {K : KCtx} (h : TCtx.Rel T K)
    {d : FVarId} {tn : Name} {dty : Expr} {i : KInfo} (hd : T d = some dty) (hi : K d = some i)
    (hr : TyRel dty i) (hig : ¬ IsIgnoredTy dty) (hc : TyBoxingCompatible dty (mkConst tn))
    (hs : ∀ sty, ScalarTy.ofExpr? dty = some sty → dty = mkConst tn)
    (rf : Bool)
    {info : CtorInfo} (hinfo : info.isRef → mkConst tn = object ∨ mkConst tn = tobject)
    : TCtx.Rel (T.refine d info) (if rf then K.refine d info else K) := by
  obtain ⟨i', hi', hty, hk⟩
      : ∃ i',
        (if rf then K.refine d info else K) d = some i' ∧ i'.ty = i.ty ∧ i'.kind ≠ .token := by
    cases rf
    · exact ⟨i, hi, rfl, hr.1⟩
    · simp only [↓reduceIte, KCtx.refine_eq, hi]
      split
      · exact ⟨i, hi, rfl, hr.1⟩
      · refine ⟨i.refine info, by simp [KCtx.set], rfl, ?_⟩
        simp only [KInfo.refine]; split <;> simp [hr.1]
  have hobj : ∀ t', IsValObjTy t' → (info.isRef ∨ dty.isPossibleRef) → TyRel t' i' := by
    refine fun t' ht' hor => hr.refine ⟨?_, hig⟩ ht' hty hk
    rcases hor with hir | hp
    · rcases hinfo hir with h' | h' <;> exact hc.isObjTy (by rw [h']; simp [IsObjTy]) hs
    · exact isObjTy_of_possibleRef hp
  intro z
  by_cases hz : z = d
  · subst hz
    rw [TCtx.refine_self info hd, hi']
    refine .some ?_
    split
    · exact hobj _ ⟨.inl rfl, by simp [IsIgnoredTy, object, erased, void]⟩ (.inl ‹_›)
    · split
      · exact hobj _ ⟨.inr (.inr (.inl rfl)), by simp [IsIgnoredTy, tagged, erased, void]⟩
          (.inr ‹_›)
      · exact ⟨hk, hty ▸ hr.2⟩
  · rw [TCtx.refine_ne info hz]
    cases rf
    · exact h z
    · simp only [↓ reduceIte, KCtx.refine_ne info hz]; exact h z

mutual

theorem Code.ImpureTyped.impureTypedInv
    (hS : S.BuiltinsAgree) (hK : ∀ f rt, S.ret f = some rt → KnownImpureTy rt)
    : ∀ {JT : JCtx} {T : TCtx} {Ej : FVarId → Prop} {c : Code .impure},
      Code.ImpureTyped S retTy JT T Ej c
        → ∀ {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop},
          JCtx.Rel JT JK → TCtx.Rel T K → TCtx.ExclRel T K Ej E → Code.AllH Head.NoBorrowedCall c
            → Code.ImpureTypedInv ⟨false, false⟩ S R retTy rl? JK K E c
  | _, _, _, .let ⟨x, _, ty, v⟩ k, .let h1 h2 h3 h4, _, _, _, hJ, hT, hE, hB => by
    refine ⟨
      hT.get_none h1,
      h2,
      h3.impureTypedInv hS hK hB.1 hT _,
      fun _ _ _ he => (by rw [he] at h3; nomatch h3),
      fun _ _ _ _ _ he => (by rw [he] at h3; nomatch h3),
      fun _ => h4.not_resetTarget _,
      Code.ImpureTyped.impureTypedInv hS hK h4 hJ (hT.bind _ h3.rcKind h3.effTy) (fun y hy => ?_) hB.2
    ⟩
    obtain ⟨rfl, info, as, hh, rfl⟩ := hy
    cases h3
    refine ⟨
      .inl ⟨rfl, .inl ⟨info, as, hh, rfl⟩⟩,
      _,
      _,
      ite_eq_left rfl,
      ite_eq_left rfl,
      rfl,
      fun hp => ite_eq_left hp
    ⟩
  | _, _, _, .jp ⟨j, _, ps, _, b⟩ k, .jp h1 h2 h3 _ h5 h6, _, _, _, hJ, hT, _, hB => ⟨
    hJ.get_none h1,
    fun p hp =>
      ⟨hT.get_none (h2 p (Array.mem_toList_iff.1 hp)).1, (h2 p (Array.mem_toList_iff.1 hp)).2⟩,
    h3,
    Code.ImpureTyped.impureTypedInv hS hK h5 hJ (hT.bindParams _) (fun _ h => h.elim) hB.2.1,
    Code.ImpureTyped.impureTypedInv hS hK h6 (hJ.set _ _ _) hT (fun _ h => h.elim) hB.2.2
  ⟩
  | _, _, _, .jmp _ _, .jmp h1 h2, _, _, _, hJ, hT, _, _ => by
    obtain ⟨jp, hj, rfl⟩ := hJ.get h1
    exact ⟨jp, hj, by simpa using TCtx.ArgsFit.length h2, hT.argsFit h2, nofun⟩
  | _, _, _, .return _, .return h1, _, _, _, _, hT, _, _ => by
    obtain ⟨t, hx, hc, -⟩ := h1
    obtain ⟨i, hi, hr⟩ := hT.get hx
    exact ⟨i, hi, hr.1, hr.fits hc⟩
  | _, _, _, .unreach _, .unreach _, _, _, _, _, _, _, _ =>
    trivial
  | _, _, _, .cases ⟨tn, _, d, ⟨alts⟩⟩, .cases _ h2 h3 h4 h5 h6 h7, _, _, _, hJ, hT, _, hB => by
    obtain ⟨i, hi, hr⟩ := hT.get h3
    have htn : ¬ IsIgnoredTy (mkConst tn) := h2.2
    refine ⟨nofun, i, hi, hr.1, hr.not_ignored h4, ⟨?_, fun ho => ?_⟩, htn, ?_⟩
    · rcases hr.2 with he | ⟨hig, -⟩ | ⟨-, ho⟩
      · exact he ▸ h5.scalarsAgree
      · exact absurd hig h4
      · intro _ _ h; rw [scalar_none_of_isObjTy ho.1] at h; cases h
    · exact (hr.valObjTy ⟨h5.isObjTy ho h6, h4⟩).1
    · refine Alts.ImpureTyped.impureTypedInv hS hK h7 hJ hT
        (fun info hinfo => hT.refine h3 hi hr h4 h5 h6 _ hinfo)
        hB.2
  | _, _, _, .sset .., .sset h1 h2 h3 h4 h5 h6 h7 h8 h9, _, _, _, hJ, hT, hE, hB => by
    obtain ⟨hx, t, i₁, ht, hi₁, hty, hk⟩ := hE _ h1
    obtain ⟨t', ht', hp⟩ := h3
    rw [ht] at ht'
    cases ht'
    obtain ⟨i, hi, hr⟩ := hT.get h5
    exact ⟨
      hx,
      h2,
      ⟨i₁, hi₁, hk hp⟩,
      ⟨i, hi, hr.1, hr.not_erased fun he => h6.not_ignored h4 (he ▸ .inl rfl)⟩,
      ⟨i, hi, (hr.fits h6).2⟩,
      not_isObjTy_of_scalar h4,
      h7, h8,
      Code.ImpureTyped.impureTypedInv hS hK h9 hJ hT hE hB.2
    ⟩
  | _, _, _, .uset .., .uset h1 h2 h3 h4 h5 h6 h7, _, _, _, hJ, hT, hE, hB => by
    obtain ⟨hx, t, i₁, ht, hi₁, hty, hk⟩ := hE _ h1
    obtain ⟨t', ht', hp⟩ := h3
    rw [ht] at ht'
    cases ht'
    obtain ⟨i, hi, hr⟩ := hT.get h4
    exact ⟨
      hx,
      h2,
      ⟨i₁, hi₁, hk hp⟩,
      ⟨i, hi, hr.1, hr.not_erased fun he => h5.not_ignored (sty := .usize) rfl (he ▸ .inl rfl)⟩,
      ⟨i, hi, (hr.fits h5).2⟩,
      h6,
      Code.ImpureTyped.impureTypedInv hS hK h7 hJ hT hE hB.2
    ⟩

theorem Alts.ImpureTyped.impureTypedInv
    (hS : S.BuiltinsAgree) (hK : ∀ f rt, S.ret f = some rt → KnownImpureTy rt)
    : ∀ {JT : JCtx} {T : TCtx} {tn : Name} {d : FVarId} {alts : List (Alt .impure)},
      Alts.ImpureTyped S retTy JT T tn d alts
        → ∀ {JK : JPreCtx} {K : KCtx} {rf : Bool},
          JCtx.Rel JT JK → TCtx.Rel T K
            → (∀ info,
              (info.isRef → mkConst tn = object ∨ mkConst tn = tobject)
                → TCtx.Rel (T.refine d info) (if rf then K.refine d info else K))
            → Alts.AllH Head.NoBorrowedCall alts
            → Alts.ImpureTypedInv ⟨false, false⟩ S R retTy rl? JK K (fun _ => False) d rf alts
  | _, _, _, _, _, .empty, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, .ctorAlt h1 h2 h3 _, _, _, _, hJ, hT, hR, hB => ⟨
    Code.ImpureTyped.impureTypedInv hS hK h2 hJ (hR _ h1) (fun _ h => h.elim) hB.1,
    Alts.ImpureTyped.impureTypedInv hS hK h3 hJ hT hR hB.2
  ⟩
  | _, _, _, _, _, .default h1 h2, _, _, _, hJ, hT, hR, hB => ⟨
    Code.ImpureTyped.impureTypedInv hS hK h1 hJ hT (fun _ h => h.elim) hB.1,
    Alts.ImpureTyped.impureTypedInv hS hK h2 hJ hT hR hB.2
  ⟩

end

end

/-- The typing of the output of `toImpure` implies the invariant before any pass has run. -/
theorem Decl.ImpureTyped.impureTypedInv
    {S : Sigs} {decl : Decl .impure} (hS : S.BuiltinsAgree)
    (hK : ∀ f rt, S.ret f = some rt → KnownImpureTy rt) (h : Decl.ImpureTyped S decl)
    (hB : Decl.NoBorrowedCalls decl)
    : Decl.ImpureTypedInv ⟨false, false⟩ S decl := by
  refine ⟨h.2.1, ?_⟩
  have h₂ := h.2.2
  split at h₂ <;> rename_i hv <;> simp only [hv]
  exact Code.ImpureTyped.impureTypedInv hS hK h₂
    (fun _ => .none)
    (TCtx.Rel.bindParams _ fun _ => .none)
    (fun _ h => h.elim)
    (hB.code hv)

theorem ToImpureOk.typedInv
    {decls : Array (Decl .impure)} {s : CompilerM.State} {ctx : CompilerM.Context}
    (h : ToImpureOk decls s ctx)
    : ∀ decl ∈ decls, Decl.ImpureTypedInv ⟨false, false⟩ s.sigs decl := fun decl hd =>
  (h.typed decl hd).impureTypedInv h.builtinSigs.builtinsAgree
    (fun f rt hr => by
      cases hsig : s.impureSigs[f]? with
      | none => simp [Sigs.ret, CompilerM.StateModel.sigs, hsig] at hr
      | some sig =>
        simp [Sigs.ret, CompilerM.StateModel.sigs, hsig] at hr
        exact hr ▸ (h.sigImpureTypesKnown f sig hsig).1)
    (h.noBorrowedCalls decl hd)

/-! ## The conditions on instructions -/

section
variable {S : Sigs}

theorem Decl.ImpureTyped.allH {decl : Decl .impure} (h : Decl.ImpureTyped S decl)
    : Decl.AllH Head.Typed decl := by
  refine Decl.all_iff.2 fun c hv => ?_
  unfold Decl.ImpureTyped at h
  rw [hv] at h
  exact Code.ImpureTyped.allH h.2.2

theorem Decl.ImpureTyped.impureTypesKnown {decl : Decl .impure} (h : Decl.ImpureTyped S decl)
    : Decl.ImpureTypesKnown decl :=
  ⟨h.1, h.2.1, h.allH.mono fun _ hi => hi.1⟩

theorem Decl.ImpureTyped.casesImpureTypesKnown {decl : Decl .impure} (h : Decl.ImpureTyped S decl)
    : Decl.CasesImpureTypesKnown decl :=
  h.allH.mono fun _ hi => hi.2.1

theorem Decl.ImpureTyped.casesObj {decl : Decl .impure} (h : Decl.ImpureTyped S decl)
    : Decl.CasesOk CasesObjTy decl :=
  h.allH.mono fun _ hi => hi.2.2.1

theorem Decl.ImpureTyped.ctorArity {decl : Decl .impure} (h : Decl.ImpureTyped S decl)
    : Decl.CtorArity decl :=
  h.allH.mono fun _ hi => hi.2.2.2.1

theorem Decl.ImpureTyped.preRC {decl : Decl .impure} (h : Decl.ImpureTyped S decl) : Decl.PreRC decl :=
  ⟨h.allH.mono fun _ hi => hi.2.2.2.2.1, h.allH.mono fun _ hi => hi.2.2.2.2.2⟩

theorem LetValue.ImpureTyped.indicesInBounds
    {T : TCtx} {decl : LetDecl .impure} (hv : LetValue.ImpureTyped S T decl.value decl.type)
    : Head.IndicesInBounds (.let decl) := by
  obtain ⟨_, _, _, _⟩ := decl
  cases hv with
  | oproj _ _ h3 => exact h3
  | uproj _ h2 => exact h2
  | sproj _ _ h3 h4 => exact ⟨h3, h4⟩
  | _ => trivial

mutual

theorem Code.ImpureTyped.indicesInBounds
    : ∀ {retTy : Expr} {JT : JCtx} {T : TCtx} {Ej : FVarId → Prop} {c : Code .impure},
      Code.ImpureTyped S retTy JT T Ej c → Code.IndicesInBounds c
  | _, _, _, _, _, .let _ _ h3 h4 =>
    ⟨h3.indicesInBounds, Code.ImpureTyped.indicesInBounds h4⟩
  | _, _, _, _, .jp ⟨_, _, _, _, _⟩ _, .jp _ _ _ _ h5 h6 =>
    ⟨trivial, Code.ImpureTyped.indicesInBounds h5, Code.ImpureTyped.indicesInBounds h6⟩
  | _, _, _, _, .cases ⟨_, _, _, ⟨_⟩⟩, .cases _ _ _ _ _ _ h7 =>
    ⟨trivial, Alts.ImpureTyped.indicesInBounds h7⟩
  | _, _, _, _, _, .sset _ _ _ _ _ _ h7 h8 h9 =>
    ⟨⟨h7, h8⟩, Code.ImpureTyped.indicesInBounds h9⟩
  | _, _, _, _, _, .uset _ _ _ _ _ h6 h7 =>
    ⟨h6, Code.ImpureTyped.indicesInBounds h7⟩
  | _, _, _, _, _, .unreach _
  | _, _, _, _, _, .return _
  | _, _, _, _, _, .jmp .. =>
    trivial

theorem Alts.ImpureTyped.indicesInBounds
    : ∀ {retTy : Expr} {JT : JCtx} {T : TCtx} {tn : Name} {d : FVarId} {alts : List (Alt .impure)},
      Alts.ImpureTyped S retTy JT T tn d alts → Alts.IndicesInBounds alts
  | _, _, _, _, _, _, .empty => trivial
  | _, _, _, _, _, _, .ctorAlt _ h2 h3 _ =>
    ⟨Code.ImpureTyped.indicesInBounds h2, Alts.ImpureTyped.indicesInBounds h3⟩
  | _, _, _, _, _, _, .default h1 h2 =>
    ⟨Code.ImpureTyped.indicesInBounds h1, Alts.ImpureTyped.indicesInBounds h2⟩

end

theorem Decl.ImpureTyped.indicesInBounds {decl : Decl .impure} (h : Decl.ImpureTyped S decl)
    : Decl.IndicesInBounds decl := by
  refine Decl.all_iff.2 fun c hv => ?_
  unfold Decl.ImpureTyped at h
  rw [hv] at h
  exact Code.ImpureTyped.indicesInBounds h.2.2

private theorem LetValue.ImpureTyped.sigsKnown
    {K : TCtx} {v : LetValue .impure} {ty : Expr} (h : LetValue.ImpureTyped S K v ty)
    {f : Name} {args : Array (Arg .impure)} (hv : v = .fap f args ∨ v = .pap f args)
    : (S f).isSome := by
  cases h with
  | fap _ h2 _ _ =>
    rcases hv with hv | hv
    · cases hv; simp only [Sigs.params, Option.map_eq_some_iff] at h2
      obtain ⟨sig, hs, -⟩ := h2; simp [hs]
    · cases hv
  | pap h1 _ _ =>
    rcases hv with hv | hv
    · cases hv
    · cases hv; simp only [Sigs.params, Option.map_eq_some_iff] at h1
      obtain ⟨sig, hs, -⟩ := h1; simp [hs]
  | _ => rcases hv with hv | hv <;> cases hv

mutual

theorem Code.ImpureTyped.sigsKnown
    : ∀ {retTy : Expr} {JT : JCtx} {T : TCtx} {E : FVarId → Prop} {c : Code .impure},
      Code.ImpureTyped S retTy JT T E c → ∀ f, Code.Refs c f → (S f).isSome
  | _, _, _, _, _, .let _ _ h3 h4, f, hr => by
    rcases hr with ⟨args, hv⟩ | hr
    · exact LetValue.ImpureTyped.sigsKnown h3 hv
    · exact Code.ImpureTyped.sigsKnown h4 f hr
  | _, _, _, _, _, .jp (decl := ⟨_, _, _, _, _⟩) _ _ _ _ h5 h6, f, hr => by
    rcases hr with hr | hr
    · exact Code.ImpureTyped.sigsKnown h5 f hr
    · exact Code.ImpureTyped.sigsKnown h6 f hr
  | _, _, _, _, _, .cases (cs := ⟨_, _, _, ⟨_⟩⟩) _ _ _ _ _ _ h7, f, hr =>
    Alts.ImpureTyped.sigsKnown h7 f hr
  | _, _, _, _, _, .sset _ _ _ _ _ _ _ _ h9, f, hr => Code.ImpureTyped.sigsKnown h9 f hr
  | _, _, _, _, _, .uset _ _ _ _ _ _ h7, f, hr => Code.ImpureTyped.sigsKnown h7 f hr
  | _, _, _, _, _, .unreach _, _, hr
  | _, _, _, _, _, .return _, _, hr
  | _, _, _, _, _, .jmp .., _, hr => hr.elim

theorem Alts.ImpureTyped.sigsKnown
    : ∀ {retTy : Expr} {JT : JCtx} {T : TCtx} {tn : Name} {d : FVarId} {alts : List (Alt .impure)},
      Alts.ImpureTyped S retTy JT T tn d alts → ∀ f, Alts.Refs alts f → (S f).isSome
  | _, _, _, _, _, _, .empty, _, hr => hr.elim
  | _, _, _, _, _, _, .ctorAlt _ h2 h3 _, f, hr => by
    rcases hr with hr | hr
    · exact Code.ImpureTyped.sigsKnown h2 f hr
    · exact Alts.ImpureTyped.sigsKnown h3 f hr
  | _, _, _, _, _, _, .default h1 h2, f, hr => by
    rcases hr with hr | hr
    · exact Code.ImpureTyped.sigsKnown h1 f hr
    · exact Alts.ImpureTyped.sigsKnown h2 f hr

end

end

section
variable {decls : Array (Decl .impure)} {s : CompilerM.State} (h : ToImpureDeclsOk decls s)
include h

theorem ToImpureDeclsOk.sigsKnown
    : ∀ decl ∈ decls, ∀ c, decl.value = .code c → ∀ f, Code.Refs c f → (s.impureSigs[f]?).isSome := by
  intro decl hd c hv f hf
  have ht := h.typed decl hd
  unfold Decl.ImpureTyped at ht
  rw [hv] at ht
  have hs := Code.ImpureTyped.sigsKnown ht.2.2 f hf
  simp only [CompilerM.StateModel.sigs] at hs
  cases hsig : s.impureSigs[f]? <;> simp [hsig] at hs ⊢

theorem ToImpureDeclsOk.preRC : ∀ decl ∈ decls, Decl.PreRC decl := fun decl hd =>
  (h.typed decl hd).preRC

theorem ToImpureDeclsOk.impureTypesKnown : ∀ decl ∈ decls, Decl.ImpureTypesKnown decl :=
  fun decl hd => (h.typed decl hd).impureTypesKnown

theorem ToImpureDeclsOk.casesImpureTypesKnown : ∀ decl ∈ decls, Decl.CasesImpureTypesKnown decl :=
  fun decl hd => (h.typed decl hd).casesImpureTypesKnown

theorem ToImpureDeclsOk.casesObj : ∀ decl ∈ decls, Decl.CasesOk CasesObjTy decl := fun decl hd =>
  (h.typed decl hd).casesObj

theorem ToImpureDeclsOk.ctorArity : ∀ decl ∈ decls, Decl.CtorArity decl := fun decl hd =>
  (h.typed decl hd).ctorArity

theorem ToImpureDeclsOk.indicesInBounds : ∀ decl ∈ decls, Decl.IndicesInBounds decl := fun decl hd =>
  (h.typed decl hd).indicesInBounds

end

mutual

private theorem code_binders_inLCtx {lctx : LCtx}
    : ∀ {c : Code .impure}, Code.InLCtx lctx c → ∀ x ∈ Code.binders c,
      ((lctx.letDecls .impure)[x]?).isSome
        ∨ ((lctx.params .impure)[x]?).isSome
        ∨ ((lctx.funDecls .impure)[x]?).isSome
  | .let decl k, ⟨hl, hk⟩, x, hx => by
    simp only [Code.binders, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact .inl (by rw [hl]; rfl)
    · exact code_binders_inLCtx hk x hx
  | .letValues ps _ _ k _, ⟨hl, hk⟩, x, hx => by
    simp only [Code.binders, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩ | hx
    · exact .inr (.inl (by rw [(hl p hp).1]; rfl))
    · exact code_binders_inLCtx hk x hx
  | .jp ⟨j, _, ps, _, b⟩ k, ⟨⟨hj, hps⟩, hb, hk⟩, x, hx => by
    simp only [Code.binders, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hx
    rcases hx with rfl | ⟨⟨p, hp, rfl⟩ | hx⟩ | hx
    · exact .inr (.inr (by change (lctx.funDecls .impure)[x]? = _ at hj; rw [hj]; rfl))
    · exact .inr (.inl (by rw [(hps p hp).1]; rfl))
    · exact code_binders_inLCtx hb x hx
    · exact code_binders_inLCtx hk x hx
  | .cases ⟨_, _, _, ⟨alts⟩⟩, ⟨_, ha⟩, x, hx => alts_binders_inLCtx ha x hx
  | .oset _ _ _ k _, ⟨_, hk⟩, x, hx
  | .uset _ _ _ k _, ⟨_, hk⟩, x, hx
  | .sset _ _ _ _ _ k _, ⟨_, hk⟩, x, hx
  | .setTag _ _ k _, ⟨_, hk⟩, x, hx
  | .inc _ _ _ _ k _, ⟨_, hk⟩, x, hx
  | .dec _ _ _ _ _ k _, ⟨_, hk⟩, x, hx
  | .del _ k _, ⟨_, hk⟩, x, hx => code_binders_inLCtx hk x hx
  | .jmp .., _, _, hx
  | .return .., _, _, hx
  | .returnValues .., _, _, hx
  | .unreach .., _, _, hx => by simp [Code.binders] at hx

private theorem alts_binders_inLCtx {lctx : LCtx}
    : ∀ {alts : List (Alt .impure)}, Alts.InLCtx lctx alts → ∀ x ∈ Alts.binders alts,
      ((lctx.letDecls .impure)[x]?).isSome
        ∨ ((lctx.params .impure)[x]?).isSome
        ∨ ((lctx.funDecls .impure)[x]?).isSome
  | [], _, _, hx => by simp [Alts.binders] at hx
  | .ctorAlt _ k _ :: alts, ⟨hk, ha⟩, x, hx
  | .default k :: alts, ⟨hk, ha⟩, x, hx => by
    simp only [Alts.binders, List.mem_append] at hx
    rcases hx with hx | hx
    · exact code_binders_inLCtx hk x hx
    · exact alts_binders_inLCtx ha x hx

end

theorem ToImpureOk.ngen
    {decls : Array (Decl .impure)} {s : CompilerM.State} {ctx : CompilerM.Context}
    (h : ToImpureOk decls s ctx)
    : ∀ decl ∈ decls, NGenFresh s.ngen decl := by
  intro decl hd x hx i hi heq
  subst heq
  have hfr := h.lctxFresh i hi
  have hl := h.lctx decl hd
  unfold Decl.vars at hx
  simp only [List.mem_append] at hx
  rcases hx with hp | hb
  · simp only [Decl.paramIds, List.mem_map] at hp
    obtain ⟨p, hp, he⟩ := hp
    have := (hl.1 p hp).1
    rw [he] at this
    simp [hfr.2.1] at this
  · cases hv : decl.value with
    | extern _ => simp [hv] at hb
    | code c =>
      simp only [hv] at hb
      have hc : Code.InLCtx s.lctx c := hl.2.code hv
      rcases code_binders_inLCtx hc _ hb with h1 | h2 | h3
      · simp [hfr.1] at h1
      · simp [hfr.2.1] at h2
      · simp [hfr.2.2] at h3

end Lean.Compiler.LCNF.Sem

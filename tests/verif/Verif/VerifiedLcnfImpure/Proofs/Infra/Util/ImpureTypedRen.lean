module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Renames
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
import all Lean.Compiler.LCNF.Basic

/-!
The typing before `explicitBoxing` (`Code.ImpureTypedInv`) is invariant under consistent renamings to
fresh variables (`InternalizeSpec.Code.Renames`), for code without `reset` and `reuse` before
`inferBorrow`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.InternalizeSpec

open Sem

/-! ## Renamed contexts -/

variable {σ : Ren} {K₁ K₂ K : KCtx} {y : FVarId} {v : LetValue .impure}

/-- `K₂` renames `K₁` by `σ`, up to ownership. -/
def KRen (σ : Ren) (K₁ K₂ : KCtx) : Prop :=
  ∀ x i,
    K₁ x = some i → ∃ i', K₂ (σ x) = some i' ∧ i'.kind = i.kind ∧ i'.ty = i.ty ∧ i'.ctor? = i.ctor?

/-- `σ` is injective on the variables in scope. -/
def KInj (σ : Ren) (K : KCtx) : Prop := ∀ x y, K x ≠ none → K y ≠ none → σ x = σ y → x = y

/-- `JK₂` renames `JK₁` by `σ`, up to the names of the parameters and what the bodies read. -/
def JRen (σ : Ren) (JK₁ JK₂ : JPreCtx) : Prop :=
  ∀ j jp,
    JK₁ j = some jp
      → ∃ jp', JK₂ (σ j) = some jp' ∧ jp'.params.toList.map (·.type) = jp.params.toList.map (·.type)

/-- The binders of `c` are pairwise distinct and not in scope. -/
def RFresh (c : Code .impure) (K : KCtx) (JK : JPreCtx) : Prop :=
  (Code.binders c).Nodup ∧ ∀ y ∈ Code.binders c, K y = none ∧ JK y = none

theorem KRen.ne (h : KRen σ K₁ K₂) {x : FVarId} (hx : K₁ x ≠ none) (hy : K₂ y = none)
    : σ x ≠ y := by
  rintro rfl
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨i', hi', -⟩ := h x i hi
  rw [hi'] at hy
  cases hy

theorem KRen.congr {σ' : Ren} (h : KRen σ K₁ K₂) (he : ∀ x, K₁ x ≠ none → σ' x = σ x)
    : KRen σ' K₁ K₂ := by
  intro x i hi
  rw [he x (by rw [hi]; simp)]
  exact h x i hi

theorem KInj.congr {σ' : Ren} (h : KInj σ K) (he : ∀ x, K x ≠ none → σ' x = σ x) : KInj σ' K := by
  intro x y hx hy hxy
  rw [he x hx, he y hy] at hxy
  exact h x y hx hy hxy

theorem JRen.congr
    {σ' : Ren} {JK₁ JK₂ : JPreCtx} (h : JRen σ JK₁ JK₂) (he : ∀ j, JK₁ j ≠ none → σ' j = σ j)
    : JRen σ' JK₁ JK₂ := by
  intro j jp hj
  rw [he j (by rw [hj]; simp)]
  exact h j jp hj

theorem KRen.bind
    (h : KRen σ K₁ K₂)
    {x₁ x₂ : FVarId} (hx₁ : K₁ x₁ = none) (hx₂ : K₂ x₂ = none)
    (ty : Expr) (kind : RcKind) (ctor? : Option CtorInfo) (u u' : Prop)
    : KRen (σ.set x₁ x₂) (K₁.bind x₁ ty kind ctor? u) (K₂.bind x₂ ty kind ctor? u') := by
  intro x i hi
  by_cases hx : x = x₁
  · subst hx
    simp only [KCtx.bind, KCtx.set_apply, ↓ reduceIte, Option.some.injEq] at hi
    subst hi
    exact ⟨
      KInfo.mk (if ImpureType.Lean.Expr.isPossibleRef ty then kind else .nonref) ty ctor? u',
      by simp [KCtx.bind, KCtx.set_apply],
      rfl,
      rfl,
      rfl
    ⟩
  · simp only [KCtx.bind, KCtx.set_apply, hx, ↓ reduceIte] at hi
    obtain ⟨i', hi', hk⟩ := h x i hi
    have hne := h.ne (x := x) (by rw [hi]; simp) hx₂
    exact ⟨i', by simp [KCtx.bind, KCtx.set_apply, Ren.set_ne _ _ hx, hne, hi'], hk⟩

theorem KInj.bind
    (h : KInj σ K₁) (hr : KRen σ K₁ K₂)
    {x₁ x₂ : FVarId} (hx₂ : K₂ x₂ = none)
    (ty : Expr) (kind : RcKind) (ctor? : Option CtorInfo) (u : Prop)
    : KInj (σ.set x₁ x₂) (K₁.bind x₁ ty kind ctor? u) := by
  intro x y hx hy hxy
  by_cases hxe : x = x₁ <;> by_cases hye : y = x₁
  · rw [hxe, hye]
  · simp only [KCtx.bind, KCtx.set_apply, hye, ↓ reduceIte] at hy
    rw [hxe, Ren.set_same, Ren.set_ne _ _ hye] at hxy
    exact absurd hxy.symm (hr.ne hy hx₂)
  · simp only [KCtx.bind, KCtx.set_apply, hxe, ↓ reduceIte] at hx
    rw [hye, Ren.set_same, Ren.set_ne _ _ hxe] at hxy
    exact absurd hxy (hr.ne hx hx₂)
  · simp only [KCtx.bind, KCtx.set_apply, hxe, hye, ↓ reduceIte] at hx hy
    rw [Ren.set_ne _ _ hxe, Ren.set_ne _ _ hye] at hxy
    exact h x y hx hy hxy

theorem KRen.bindParams
    : ∀ {σ : Ren} {K₁ K₂ : KCtx} {ps₁ ps₂ : List (Param .impure)},
      Params.Renames ps₁ ps₂ → (ps₁.map (·.fvarId)).Nodup → (ps₂.map (·.fvarId)).Nodup
        → (∀ p ∈ ps₁, K₁ p.fvarId = none) → (∀ p ∈ ps₂, K₂ p.fvarId = none) → KRen σ K₁ K₂
        → KInj σ K₁
        → KRen (σ.setParams ps₁ ps₂) (K₁.bindParams ps₁) (K₂.bindParams ps₂)
          ∧ KInj (σ.setParams ps₁ ps₂) (K₁.bindParams ps₁)
  | _, _, _, [], [], _, _, _, _, _, hr, hi => ⟨hr, hi⟩
  | σ, K₁, K₂, p₁ :: ps₁, p₂ :: ps₂, hps, hnd₁, hnd, h₁, h₂, hr, hi => by
    obtain ⟨⟨-, hty, hbo⟩, hps⟩ := hps
    simp only [List.map_cons, List.nodup_cons] at hnd hnd₁
    simp only [KCtx.bindParams, Ren.setParams]
    have hx₁ := h₁ p₁ List.mem_cons_self
    have hx₂ := h₂ p₂ List.mem_cons_self
    have hr' : KRen (σ.set p₁.fvarId p₂.fvarId) (K₁.bind p₁.fvarId p₁.type .obj none p₁.borrow)
        (K₂.bind p₂.fvarId p₂.type .obj none p₂.borrow) := by
      rw [hty]; exact hr.bind hx₁ hx₂ _ _ _ _ _
    refine KRen.bindParams hps hnd₁.2 hnd.2
      (fun p hp => ?_)
      (fun p hp => ?_)
      hr' (hi.bind hr hx₂ _ _ _ _)
    · have hne : p.fvarId ≠ p₁.fvarId := fun he => hnd₁.1 (he ▸ List.mem_map_of_mem hp)
      simp [KCtx.bind, KCtx.set_apply, hne, h₁ p (List.mem_cons_of_mem _ hp)]
    · have hne : p.fvarId ≠ p₂.fvarId := fun he => hnd.1 (he ▸ List.mem_map_of_mem hp)
      simp [KCtx.bind, KCtx.set_apply, hne, h₂ p (List.mem_cons_of_mem _ hp)]
  | _, _, _, [], _ :: _, hps, _, _, _, _, _, _
  | _, _, _, _ :: _, [], hps, _, _, _, _, _, _ => by
    simp [Params.Renames, AlphaEqv.ListRel] at hps

theorem KRen.refine
    (h : KRen σ K₁ K₂) (hinj : KInj σ K₁)
    {d : FVarId} {i : KInfo} (hd : K₁ d = some i)
    (info : CtorInfo)
    : KRen σ (K₁.refine d info) (K₂.refine (σ d) info) := by
  obtain ⟨i', hd', hk, hty, hc⟩ := h d i hd
  rw [KCtx.refine_eq, KCtx.refine_eq, hd, hd']
  simp only
  by_cases hn : i.kind = .nonref
  · simp only [hn, ↓ reduceIte, hk]; exact h
  · simp only [hn, ↓ reduceIte, hk]
    intro x j hj
    by_cases hx : x = d
    · grind [KCtx.set_apply, Option.some.injEq, KInfo.refine]
    · simp only [KCtx.set_apply, hx, ↓ reduceIte] at hj
      have hne : σ x ≠ σ d := fun he => hx (hinj x d (by rw [hj]; simp) (by rw [hd]; simp) he)
      obtain ⟨j', hj', hjk⟩ := h x j hj
      exact ⟨j', by simp [KCtx.set_apply, hne, hj'], hjk⟩

theorem KInj.refine (h : KInj σ K) (d : FVarId) (info : CtorInfo)
    : KInj σ (K.refine d info) := fun x y hx hy =>
  h x y (fun h' => hx (KCtx.refine_none.2 h')) (fun h' => hy (KCtx.refine_none.2 h'))

theorem JRen.set
    {JK₁ JK₂ : JPreCtx} (h : JRen σ JK₁ JK₂)
    {j₁ j₂ : FVarId} (hj₂ : JK₂ j₂ = none)
    {jp₁ jp₂ : JPre} (hps : jp₂.params.toList.map (·.type) = jp₁.params.toList.map (·.type))
    : JRen (σ.set j₁ j₂) (JK₁.set j₁ jp₁) (JK₂.set j₂ jp₂) := by
  intro j jp hj
  by_cases he : j = j₁
  · simp_all [JPreCtx.set, Option.some.injEq]
  · simp only [JPreCtx.set, he, ↓ reduceIte] at hj
    obtain ⟨jp', hj', hp⟩ := h j jp hj
    have hne : σ j ≠ j₂ := by rintro rfl; rw [hj'] at hj₂; cases hj₂
    exact ⟨jp', by simp [JPreCtx.set, Ren.set_ne _ _ he, hne, hj'], hp⟩

/-! ## Arguments and values -/

theorem KCtx.ArgOk.rename (h : KRen σ K₁ K₂) {a : Arg .impure} (ha : K₁.ArgOk a)
    : K₂.ArgOk (Arg.rename σ a) := by
  cases a with
  | fvar x =>
    obtain ⟨i, hi, hk, hig⟩ := ha
    obtain ⟨i', hi', hk', hty, -⟩ := h x i hi
    exact ⟨i', hi', hk' ▸ hk, hty ▸ hig⟩
  | _ => trivial

theorem KCtx.ArgFits.rename (h : KRen σ K₁ K₂) {a : Arg .impure} {ty : Expr} (ha : K₁.ArgFits a ty)
    : K₂.ArgFits (Arg.rename σ a) ty := by
  cases a with
  | fvar x =>
    obtain ⟨i, hi, hk, hig, hsc, hobj⟩ := ha
    obtain ⟨i', hi', hk', hty, -⟩ := h x i hi
    exact ⟨i', hi', hk' ▸ hk, hty ▸ hig, hty ▸ hsc, hty ▸ hobj⟩
  | _ => exact ha

theorem KCtx.ArgsFit.rename (h : KRen σ K₁ K₂)
    : ∀ {ps ps' : List (Param .impure)} {as : List (Arg .impure)},
      K₁.ArgsFit ps as → ps'.map (·.type) = ps.map (·.type) → K₂.ArgsFit ps' (as.map (Arg.rename σ))
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, _, hps
  | _ :: _, [], _, _, hps => by
    simp at hps
  | _ :: _, _ :: _, [], _, _ =>
    trivial
  | p :: ps, p' :: ps', a :: as, ha, hps => by
    simp only [List.map_cons, List.cons.injEq] at hps
    simp only [KCtx.ArgsFit, List.map_cons] at ha ⊢
    exact ⟨hps.1 ▸ KCtx.ArgFits.rename h ha.1, KCtx.ArgsFit.rename h ha.2 hps.2⟩

theorem KCtx.ArgsFit.dom
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      K.ArgsFit ps as → ps.length = as.length → ∀ y, .fvar y ∈ as → K y ≠ none
  | [], [], _, _, _, hy => by simp at hy
  | p :: ps, a :: as, ha, hlen, y, hy => by
    simp only [KCtx.ArgsFit] at ha
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨i, hi, -⟩ := ha.1; rw [hi]; simp
    · exact KCtx.ArgsFit.dom ha.2 hlen y hy
  | [], _ :: _, _, hlen, _, _
  | _ :: _, [], _, hlen, _, _ => by
    simp at hlen

theorem fapDerivedArgs?_rename
    {f : Name} {as : Array (Arg .impure)} {y₂ : FVarId}
    (h : y₂ ∈ (fapDerivedArgs? f (as.map (Arg.rename σ))).getD [])
    : ∃ y₁ ∈ (fapDerivedArgs? f as).getD [], σ y₁ = y₂ := by
  obtain ⟨k, hk, ha⟩ := mem_fapDerivedArgs.1 h
  simp only [Array.getElem?_map, Option.map_eq_some_iff] at ha
  obtain ⟨a, ha, he⟩ := ha
  cases a with
  | fvar y₁ => cases he; exact ⟨y₁, mem_fapDerivedArgs.2 ⟨k, hk, ha⟩, rfl⟩
  | erased => cases he
  | type _ h => nomatch h

theorem fapDerivedArgs?_isSome_rename
    {f : Name} {as : Array (Arg .impure)} (h : (fapDerivedArgs? f as).isSome)
    : (fapDerivedArgs? f (as.map (Arg.rename σ))).isSome := by
  simpa [fapDerivedArgs?] using h

theorem fapDerivedArgs?_mem
    {f : Name} {as : Array (Arg .impure)} (h : y ∈ (fapDerivedArgs? f as).getD [])
    : .fvar y ∈ as := by
  obtain ⟨k, -, hk⟩ := mem_fapDerivedArgs.1 h
  exact Array.mem_of_getElem? hk

theorem LetValue.effTy_rename (S : Sigs) (ty : Expr) (σ : Ren) (v : LetValue .impure)
    : LetValue.effTy S ty (LetValue.rename σ v) = LetValue.effTy S ty v := by
  cases v <;> rfl

theorem LetValue.rcKind_rename (σ : Ren) (v : LetValue .impure)
    : LetValue.rcKind (LetValue.rename σ v) = LetValue.rcKind v := by
  cases v with
  | fap f as h => rcases as with ⟨_ | _⟩ <;> simp [LetValue.rename, LetValue.rcKind]
  | _ => rfl

theorem LetValue.ctor?_rename (σ : Ren) (v : LetValue .impure)
    : LetValue.ctor? (LetValue.rename σ v) = LetValue.ctor? v := by
  cases v <;> rfl

theorem LetValue.nextExclImpure_rename
    {E₁ E₂ : FVarId → Prop} {x₁ x₂ : FVarId}
    (hpre : LetValue.NoMemory v) (h : LetValue.nextExclImpure E₁ x₁ v y)
    : LetValue.nextExclImpure E₂ x₂ (LetValue.rename σ v) ((σ.set x₁ x₂) y) := by
  obtain ⟨rfl, ⟨info, as, hh, rfl⟩ | ⟨w, info, u, as, hh, rfl⟩⟩ | ⟨n, z, hh, rfl, -⟩ := h
  · exact .inl ⟨by simp, .inl ⟨_, _, _, rfl⟩⟩
  · exact .inl ⟨by simp, .inr ⟨_, _, _, _, _, rfl⟩⟩
  · exact hpre.elim

theorem KCtx.NonPtr.rename (h : KRen σ K₁ K₂) (hy : K₁.NonPtr y) : K₂.NonPtr (σ y) := by
  obtain ⟨i, hi, hk, ho, hig⟩ := hy
  obtain ⟨i', hi', hk', hty, -⟩ := h y i hi
  exact ⟨i', hi', hk' ▸ hk, hty ▸ ho, hty ▸ hig⟩

theorem KCtx.Projectable.dom {K : KCtx} {y : FVarId} (h : K.Projectable y) : K y ≠ none := by
  obtain ⟨i, hi, -⟩ := h; simp [hi]

theorem KCtx.Projectable.rename (h : KRen σ K₁ K₂) (hy : K₁.Projectable y)
    : K₂.Projectable (σ y) := by
  obtain ⟨i, hi, hk, ho, hig⟩ := hy
  obtain ⟨i', hi', hk', hty, -⟩ := h y i hi
  exact ⟨i', hi', hk' ▸ hk, hty ▸ ho, hty ▸ hig⟩

theorem LetValue.ImpureTypedInv.rename
    {st : ImpureStage} (hb : st.borrows = false)
    {S : Sigs} {ty : Expr}
    (hK : KRen σ K₁ K₂) (h : LetValue.ImpureTypedInv st S K₁ ty v)
    : LetValue.ImpureTypedInv st S K₂ ty (LetValue.rename σ v) := by
  have argOk
      : ∀ as : Array (Arg .impure),
        (∀ a ∈ as.toList, K₁.ArgOk a) → ∀ a ∈ (as.map (Arg.rename σ)).toList, K₂.ArgOk a := by
    intro as h a ha
    simp only [Array.toList_map, List.mem_map] at ha
    obtain ⟨a₁, ha₁, rfl⟩ := ha
    exact KCtx.ArgOk.rename hK (h a₁ ha₁)
  cases v with
  | lit l => exact h
  | erased => exact h
  | ctor info as _ => exact ⟨h.1, argOk as h.2.1, h.2.2⟩
  | oproj _ y _ => exact ⟨h.1, KCtx.Projectable.rename hK h.2.1, h.2.2⟩
  | uproj _ y _ => exact ⟨h.1, KCtx.Projectable.rename hK h.2.1, h.2.2⟩
  | sproj _ _ y _ => exact ⟨h.1, KCtx.Projectable.rename hK h.2.1, h.2.2⟩
  | fap f as _ =>
    obtain ⟨hd, ⟨rt, hrt, hkn⟩, hnil, hdv, ps, hps', hsz, hfit⟩ := h
    have hmap : as.map (Arg.rename σ) = #[] ↔ as = #[] := by grind
    exact ⟨
      hd,
      ⟨rt, hrt, hkn⟩,
      fun he => hnil (hmap.1 he),
      fun h => fapDerivedArgs?_isSome_rename (hdv h),
      ps,
      hps',
      by simpa using hsz,
      by simpa using KCtx.ArgsFit.rename hK hfit rfl
    ⟩
  | pap _ as _ =>
    exact argOk as h
  | fvar f as =>
    obtain ⟨hf, ⟨i, hi, hobj⟩, has⟩ := h
    obtain ⟨i', hi', -, hty, -⟩ := hK f i hi
    exact ⟨KCtx.ArgOk.rename hK (a := .fvar f) hf, ⟨i', hi', hty ▸ hobj⟩, argOk as has⟩
  | reset _ y _ =>
    obtain ⟨hty, ⟨i, hi, hk, hu⟩ | hn⟩ := h
    · obtain ⟨i', hi', hk', -⟩ := hK y i hi
      exact ⟨hty, .inl ⟨i', hi', hk' ▸ hk, by simp [hb]⟩⟩
    · exact ⟨hty, .inr (KCtx.NonPtr.rename hK hn)⟩
  | reuse w info _ as _ =>
    obtain ⟨hobj, ⟨i, hi, hk⟩, h₁, h₂, h₃, has⟩ := h
    obtain ⟨i', hi', hk', -⟩ := hK w i hi
    exact ⟨hobj, ⟨i', hi', hk' ▸ hk⟩, h₁, h₂, h₃, argOk as has⟩
  | box => simp only [LetValue.ImpureTypedInv] at h
  | unbox => simp only [LetValue.ImpureTypedInv] at h
  | isShared => simp only [LetValue.ImpureTypedInv] at h
  | proj => simp only [LetValue.ImpureTypedInv] at h
  | const => simp only [LetValue.ImpureTypedInv] at h

theorem KCtx.bind_ne_none
    {K : KCtx} {x y : FVarId} (hx : K x = none) (hy : K y ≠ none)
    {t : Expr} {k : RcKind} {c : Option CtorInfo} {u : Prop}
    : K.bind x t k c u y ≠ none := by
  have : y ≠ x := by rintro rfl; exact hy hx
  simpa [KCtx.bind, KCtx.set_apply, this] using hy

theorem KCtx.bindParams_ne_none {K : KCtx}
    : ∀ {ps : List (Param .impure)} {x : FVarId}, K x ≠ none → K.bindParams ps x ≠ none
  | [], _, h => h
  | p :: ps, x, h => by
    simp only [KCtx.bindParams]
    refine KCtx.bindParams_ne_none ?_
    by_cases hx : x = p.fvarId <;> simp [KCtx.bind, KCtx.set_apply, hx, h]

theorem Alts.Renames.length_eq
    : ∀ {alts₁ alts₂ : List (Alt .impure)}, Alts.Renames σ alts₁ alts₂ → alts₁.length = alts₂.length
  | [], [], _ => rfl
  | .ctorAlt .. :: _, .ctorAlt .. :: _, h => by
    simp only [Alts.Renames] at h; simp [Alts.Renames.length_eq h.2.2]
  | .default _ :: _, .default _ :: _, h => by
    simp only [Alts.Renames] at h; simp [Alts.Renames.length_eq h.2]
  | [], _ :: _, h
  | _ :: _, [], h
  | .ctorAlt .. :: _, .default _ :: _, h
  | .default _ :: _, .ctorAlt .. :: _, h => by
    simp [Alts.Renames] at h
  | .alt _ _ _ h :: _, _ :: _, _
  | _ :: _, .alt _ _ _ h :: _, _ =>
    nomatch h

theorem RFresh.let
    {d : LetDecl .impure} {k : Code .impure} {K : KCtx} {JK : JPreCtx} (h : RFresh (.let d k) K JK)
    : K d.fvarId = none ∧ JK d.fvarId = none
      ∧ ∀ ty kind ctor? u, RFresh k (K.bind d.fvarId ty kind ctor? u) JK := by
  obtain ⟨hn, hf⟩ := h
  rw [Code.binders, List.nodup_cons] at hn
  have hd := hf d.fvarId (by simp [Code.binders])
  refine ⟨hd.1, hd.2, fun ty kind ctor? u => ⟨hn.2, fun y hy => ?_⟩⟩
  have hne : y ≠ d.fvarId := fun he => hn.1 (he ▸ hy)
  have := hf y (by simp [Code.binders, hy])
  simp [KCtx.bind, KCtx.set_apply, hne, this]

theorem RFresh.letValues
    {ps : Array (Param .impure)} {f : Name} {as : Array (Arg .impure)} {k : Code .impure} {p}
    {K : KCtx} {JK : JPreCtx} (h : RFresh (.letValues ps f as k p) K JK)
    : (ps.toList.map (·.fvarId)).Nodup
      ∧ (∀ q ∈ ps.toList, K q.fvarId = none ∧ JK q.fvarId = none)
      ∧ RFresh k (K.bindParams ps.toList) JK := by
  obtain ⟨hn, hf⟩ := h
  rw [Code.binders, List.nodup_append] at hn
  refine ⟨
    hn.1,
    fun q hq => hf _ (List.mem_append_left _ (List.mem_map_of_mem hq)),
    ⟨hn.2.1, fun y hy => ?_⟩
  ⟩
  have hm := hf y (List.mem_append_right _ hy)
  have hnm : y ∉ ps.toList.map (·.fvarId) := fun hm' => hn.2.2 y hm' y hy rfl
  exact ⟨by rw [KCtx.bindParams_not_mem hnm]; exact hm.1, hm.2⟩

theorem RFresh.jp
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure} {K : KCtx}
    {JK : JPreCtx} (h : RFresh (.jp ⟨j, n, ps, t, b⟩ k) K JK)
    : K j = none ∧ JK j = none ∧ (ps.toList.map (·.fvarId)).Nodup
      ∧ (∀ p ∈ ps.toList, K p.fvarId = none ∧ JK p.fvarId = none)
      ∧ RFresh b (K.bindParams ps.toList) JK ∧ ∀ jp, RFresh k K (JK.set j jp) := by
  obtain ⟨hn, hf⟩ := h
  rw [Code.binders] at hn hf
  have h₁ := List.nodup_cons.1 hn
  have h₂ := List.nodup_append.1 h₁.2
  have h₃ := List.nodup_append.1 h₂.1
  have hj := hf j (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  refine ⟨
    hj.1,
    hj.2,
    h₃.1,
    fun p hp =>
      hf _
        (List.mem_append_left _
          (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp)))),
    ⟨h₃.2.1, fun y hy => ?_⟩,
    fun jp => ⟨h₂.2.1, fun y hy => ?_⟩
  ⟩
  · have hm := hf y (List.mem_append_left _ (List.mem_append_right _ hy))
    have hnm : y ∉ ps.toList.map (·.fvarId) := fun hm' => h₃.2.2 y hm' y hy rfl
    exact ⟨by rw [KCtx.bindParams_not_mem hnm]; exact hm.1, hm.2⟩
  · have hm := hf y (List.mem_append_right _ hy)
    have hne : y ≠ j := fun he => h₁.1 (he ▸ List.mem_append_right _ hy)
    exact ⟨hm.1, by simp [JPreCtx.set, hne, hm.2]⟩

/--
The contexts of an alternative of a `cases` on `d` with typing info `i`, and its renaming, satisfy
the invariants of the renaming.
-/
theorem alt_ctx
    (hK : KRen σ K₁ K₂) (hI : KInj σ K₁)
    {d : FVarId} {i : KInfo} (hd : K₁ d = some i)
    (info : CtorInfo) (rf : Bool)
    : KRen σ (if rf then K₁.refine d info else K₁) (if rf then K₂.refine (σ d) info else K₂)
      ∧ KInj σ (if rf then K₁.refine d info else K₁)
      ∧ (∀ x, (if rf then K₁.refine d info else K₁) x = none ↔ K₁ x = none)
      ∧ (∀ x, (if rf then K₂.refine (σ d) info else K₂) x = none ↔ K₂ x = none) := by
  cases rf
  · exact ⟨hK, hI, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · exact
      ⟨hK.refine hI hd info, hI.refine d info, fun _ => KCtx.refine_none, fun _ => KCtx.refine_none⟩

section Typed

variable {st : ImpureStage} {S : Sigs} {R₁ R₂ : FVarId → Prop} {retTy : Expr}
  {rl? : Option ResultLayout}

/-- `JK₂` renames `JK₁` by `σ` on the join points that `c` jumps to. -/
def JRenFor (c : Code .impure) (σ : Ren) (JK₁ JK₂ : JPreCtx) : Prop :=
  ∀ j jp,
    Code.jfv c j → JK₁ j = some jp
      → ∃ jp', JK₂ (σ j) = some jp' ∧ jp'.params.toList.map (·.type) = jp.params.toList.map (·.type)

theorem KCtx.Le.erase (K : KCtx) (x : FVarId) : KCtx.Le (· = x) K (K.set x none) := by
  intro y
  by_cases hy : y = x
  · grind [KCtx.set_apply]
  · simp only [KCtx.set_apply, hy, ↓ reduceIte]
    exact ⟨id, fun i h => ⟨i, h, KInfo.Le.refl i⟩, fun i h h' => by rw [h] at h'; cases h'⟩

/-- Renaming `c₁` to fresh variables keeps it typed. -/
def RenTyped (st : ImpureStage) (S : Sigs) (R₁ R₂ : FVarId → Prop) (retTy : Expr)
    (rl? : Option ResultLayout) (c₁ : Code .impure) : Prop :=
  ∀ (c₂ : Code .impure) (σ : Ren) (JK₁ JK₂ : JPreCtx) (K₁ K₂ : KCtx) (E₁ E₂ : FVarId → Prop),
    Code.Renames σ c₁ c₂ → Code.LetValuesNoMemory c₁ → Code.KindsSep c₁
      → Code.ImpureTypedInv st S R₁ retTy rl? JK₁ K₁ E₁ c₁ → KRen σ K₁ K₂ → KInj σ K₁
      → JRenFor c₁ σ JK₁ JK₂ → (∀ x, E₁ x → E₂ (σ x)) → RFresh c₂ K₂ JK₂
      → Code.ImpureTypedInv st S R₂ retTy rl? JK₂ K₂ E₂ c₂

theorem Alts.ImpureTypedInv.rename_of
    : ∀ {alts₁ alts₂ : List (Alt .impure)} {σ : Ren} {JK₁ JK₂ : JPreCtx} {K₁ K₂ : KCtx} {d : FVarId}
        {i : KInfo} {rf : Bool},
      (∀ a ∈ alts₁, RenTyped st S R₁ R₂ retTy rl? a.getCode) → Alts.Renames σ alts₁ alts₂
        → Alts.LetValuesNoMemory alts₁ → Alts.KindsSep alts₁
        → Alts.ImpureTypedInv st S R₁ retTy rl? JK₁ K₁ (fun _ => False) d rf alts₁ → K₁ d = some i
        → KRen σ K₁ K₂ → KInj σ K₁
        → (∀ j jp,
          Alts.jfv alts₁ j → JK₁ j = some jp
            → ∃ jp',
              JK₂ (σ j) = some jp' ∧ jp'.params.toList.map (·.type) = jp.params.toList.map (·.type))
        → (Alts.binders alts₂).Nodup → (∀ y ∈ Alts.binders alts₂, K₂ y = none ∧ JK₂ y = none)
        → Alts.ImpureTypedInv st S R₂ retTy rl? JK₂ K₂ (fun _ => False) (σ d) rf alts₂
  | [], [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .ctorAlt info k₁ _ :: alts₁, .ctorAlt info' k₂ _ :: alts₂, σ, JK₁, JK₂, K₁, K₂, d, i, rf, ih,
      hr, hpre, hsep, h, hd, hK, hI, hJ, hn₂, hf₂ => by
    simp only [Alts.Renames] at hr
    obtain ⟨rfl, hrk, hr⟩ := hr
    simp only [Alts.ImpureTypedInv, Alts.LetValuesNoMemory, Alts.KindsSep] at h hpre hsep ⊢
    simp only [Alts.binders, List.nodup_append, List.mem_append] at hn₂ hf₂
    obtain ⟨hkt, hrest⟩ := h
    refine ⟨
      ?_,
      Alts.ImpureTypedInv.rename_of
        (fun a ha => ih a (List.mem_cons_of_mem _ ha))
        hr hpre.2 hsep.2 hrest hd hK hI
        (fun j jp hj => hJ j jp (by simp [Alts.jfv, hj]))
        hn₂.2.1
        (fun y hy => hf₂ y (.inr hy))
    ⟩
    have hJk : JRenFor k₁ σ JK₁ JK₂ := fun j jp hj => hJ j jp (by simp [Alts.jfv, hj])
    obtain ⟨hKa, hIa, -, -⟩ := alt_ctx hK hI hd info' rf
    refine ih _ List.mem_cons_self k₂ σ JK₁ JK₂ _ _ _ _ hrk hpre.1 hsep.1 hkt hKa hIa hJk
      (fun _ h => False.elim h)
      ⟨hn₂.1, fun y hy => ?_⟩
    cases rf
    · exact hf₂ y (.inl hy)
    · exact ⟨KCtx.refine_none.2 (hf₂ y (.inl hy)).1, (hf₂ y (.inl hy)).2⟩
  | .default k₁ :: alts₁, .default k₂ :: alts₂, σ, JK₁, JK₂, K₁, K₂, d, i, rf, ih, hr, hpre, hsep,
      h, hd, hK, hI, hJ, hn₂, hf₂ => by
    simp only [Alts.Renames] at hr
    simp only [Alts.ImpureTypedInv, Alts.LetValuesNoMemory, Alts.KindsSep] at h hpre hsep ⊢
    simp only [Alts.binders, List.nodup_append, List.mem_append] at hn₂ hf₂
    exact ⟨
      ih _ List.mem_cons_self k₂ σ JK₁ JK₂ K₁ K₂ _ _ hr.1 hpre.1 hsep.1 h.1 hK hI
        (fun j jp hj => hJ j jp (by simp only [Alt.getCode] at hj; simp [Alts.jfv, hj]))
        (fun _ h => False.elim h)
        ⟨hn₂.1, fun y hy => hf₂ y (.inl hy)⟩,
      Alts.ImpureTypedInv.rename_of
        (fun a ha => ih a (List.mem_cons_of_mem _ ha))
        hr.2 hpre.2 hsep.2 h.2 hd hK hI
        (fun j jp hj => hJ j jp (by simp [Alts.jfv, hj]))
        hn₂.2.1
        (fun y hy => hf₂ y (.inr hy))
    ⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, hr, _, _, _, _, _, _, _, _, _
  | _ :: _, [], _, _, _, _, _, _, _, _, _, hr, _, _, _, _, _, _, _, _, _
  | .ctorAlt .. :: _, .default _ :: _, _, _, _, _, _, _, _, _, _, hr, _, _, _, _, _, _, _, _, _
  | .default _ :: _, .ctorAlt .. :: _, _, _, _, _, _, _, _, _, _, hr, _, _, _, _, _, _, _, _,
      _ => by
    simp [Alts.Renames] at hr
  | .alt _ _ _ h :: _, _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | _ :: _, .alt _ _ _ h :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    nomatch h

theorem Code.Renames.hasLet
    (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    {p : LetValue .impure → Prop} (hp : Code.HasLet p c₂)
    : Code.HasLet (fun v => ∃ σ', p (LetValue.rename σ' v)) c₁ := by
  induction h using Code.Renames.induction
    <;> grind [Code.HasLet, Code.hasLet_jp, Code.hasLet_cases]

/-- Renaming code without `reset`s gives code without `reset` targets. -/
theorem Code.Renames.not_resetTarget
    {c₁ c₂ : Code .impure} {σ : Ren} (h : Code.Renames σ c₁ c₂) (hpre : Code.LetValuesNoMemory c₁)
    (y : FVarId)
    : ¬ Code.ResetTarget c₂ y := fun hr => by
  rw [Code.resetTarget_iff_hasLet] at hr
  refine Code.AllH.not_hasLet (fun d hd ⟨σ', n, hh, he⟩ => ?_) hpre (h.hasLet _ _ _ hr)
  simp only [Head.LetValuesNoMemory] at hd
  cases hv : d.value <;> rw [hv] at hd he <;> simp_all [LetValue.NoMemory, LetValue.rename]

theorem KRen.dom {σ : Ren} {K₁ K₂ : KCtx} (h : KRen σ K₁ K₂) {x : FVarId} (hx : K₁ x ≠ none)
    : K₂ (σ x) ≠ none := by
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨i', hi', -⟩ := h x i hi
  rw [hi']
  simp

theorem KCtx.set_none_ne {K : KCtx} {j x : FVarId} (h : K.set j none x ≠ none)
    : x ≠ j ∧ K x ≠ none := by
  by_cases hx : x = j
  · subst hx; simp [KCtx.set_apply] at h
  · simpa [KCtx.set_apply, hx] using h

/-- Erasing `j₁` from the context and renaming it to `j₂`. -/
theorem KRen.erase (hK : KRen σ K₁ K₂) (hI : KInj σ K₁) (j₁ j₂ : FVarId)
    : KRen (σ.set j₁ j₂) (K₁.set j₁ none) K₂ ∧ KInj (σ.set j₁ j₂) (K₁.set j₁ none) := by
  refine ⟨fun x i hi => ?_, fun x y hx hy hxy => ?_⟩
  · have hx := (KCtx.set_none_ne (x := x) (by rw [hi]; simp)).1
    simp only [KCtx.set_apply, hx, ↓ reduceIte] at hi
    rw [Ren.set_ne _ _ hx]
    exact hK x i hi
  · obtain ⟨hx₁, hx₂⟩ := KCtx.set_none_ne hx
    obtain ⟨hy₁, hy₂⟩ := KCtx.set_none_ne hy
    rw [Ren.set_ne _ _ hx₁, Ren.set_ne _ _ hy₁] at hxy
    exact hI x y hx₂ hy₂ hxy

theorem Code.ImpureTypedInv.rename (hb : st.borrows = false)
    : ∀ c₁ : Code .impure, RenTyped st S R₁ R₂ retTy rl? c₁
  | .let d₁ k₁, c₂, σ, JK₁, JK₂, K₁, K₂, E₁, E₂, hr, hpre, hsep, h, hK, hI, hJ, hE, hf₂ => by
    cases c₂ <;> simp only [Code.Renames] at hr
    rename_i d₂ k₂
    obtain ⟨-, hty, hv, hrk⟩ := hr
    simp only [Code.ImpureTypedInv, Code.LetValuesNoMemory, Code.KindsSep] at h hpre hsep ⊢
    obtain ⟨hx, hkt, hvt, -, -, -, hk⟩ := h
    have hvt : LetValue.ImpureTypedInv st S K₁ d₁.type d₁.value := hvt
    obtain ⟨hx₂, -, hf₂⟩ := hf₂.let
    have hpre₂ := (LetValue.noMemory_rename (σ := σ)).2 hpre.1
    rw [hty, hv]
    refine ⟨
      hx₂,
      hkt,
      LetValue.ImpureTypedInv.rename hb hK hvt,
      fun n y hh he => ?_,
      fun w info u as hh he => ?_,
      fun _ => hrk.not_resetTarget hpre.2 _,
      ?_
    ⟩
    · rw [he] at hpre₂; exact hpre₂.elim
    · rw [he] at hpre₂; exact hpre₂.elim
    rw [LetValue.effTy_rename, LetValue.rcKind_rename, LetValue.ctor?_rename]
    have hdom : ∀ x, K₁ x ≠ none → x ≠ d₁.fvarId := by rintro x hx' rfl; exact hx' hx
    have hK' :=
      hK.bind hx hx₂ (LetValue.effTy S d₁.type d₁.value) (LetValue.rcKind d₁.value)
        (LetValue.ctor? d₁.value) (LetValue.UnownedImpure R₁ K₁ d₁.fvarId d₁.value)
        (LetValue.UnownedImpure R₂ K₂ d₂.fvarId (LetValue.rename σ d₁.value))
    exact Code.ImpureTypedInv.rename hb k₁ k₂ _ JK₁ JK₂ _ _ _ _ hrk hpre.2 hsep.2 hk hK'
      (hI.bind hK hx₂ _ _ _ _)
      (fun j jp hj hjp => by
        rw [Ren.set_ne _ _ fun he => hsep.1 (by rw [← he]; exact hj)]; exact hJ j jp hj hjp)
      (fun x hx => LetValue.nextExclImpure_rename hpre.1 hx)
      (hf₂ _ _ _ _)
  | .letValues ps₁ f₁ as₁ k₁ _, c₂, σ, JK₁, JK₂, K₁, K₂, E₁, E₂, hr, hpre, hsep, h, hK, hI, hJ,
      _, hf₂ => by
    cases c₂ <;> simp only [Code.Renames] at hr
    rename_i ps₂ f₂ as₂ k₂ _
    obtain ⟨rfl, rfl, hps, hrk⟩ := hr
    simp only [Code.ImpureTypedInv, Code.LetValuesNoMemory, Code.KindsSep] at h hpre hsep ⊢
    obtain ⟨hpk, hnd, ⟨rl, hrl, hpos, hts⟩, hbd, hne, ⟨fps, hfps, hsz, hfit⟩, hk⟩ := h
    obtain ⟨hnd₂, hp₂, hfk₂⟩ := hf₂.letValues
    obtain ⟨hKk, hIk⟩ :=
      KRen.bindParams hps hnd hnd₂ (fun p hp => (hpk p hp).1) (fun p hp => (hp₂ p hp).1) hK hI
    have hmap : as₁.map (Arg.rename σ) = #[] ↔ as₁ = #[] := by grind
    refine ⟨
      fun p hp => by
        obtain ⟨p₁, hp₁, -, hpt, hpb⟩ := AlphaEqv.ListRel.exists_of_mem_right hps hp
        exact ⟨(hp₂ p hp).1, hpb.trans (hpk p₁ hp₁).2.1, hpt ▸ (hpk p₁ hp₁).2.2⟩,
      hnd₂,
      ⟨rl, hrl, hpos, (Params.Renames.types_eq hps).trans hts⟩,
      hbd,
      fun he => hne (hmap.1 he),
      ⟨fps, hfps, by simpa using hsz, by simpa using KCtx.ArgsFit.rename hK hfit rfl⟩,
      Code.ImpureTypedInv.rename hb k₁ k₂ _ JK₁ JK₂ _ _ _ _ hrk hpre.2 hsep.2 hk hKk hIk
        (fun j jp hj hjp => by
          rw [Ren.setParams_of_not_mem _ (hsep.1 j hj)]
          exact hJ j jp hj hjp)
        (fun _ h => False.elim h)
        hfk₂
    ⟩
  | .jp ⟨j₁, n₁, ps₁, t₁, b₁⟩ k₁, c₂, σ, JK₁, JK₂, K₁, K₂, E₁, E₂, hr, hpre, hsep, h, hK, hI, hJ,
      hE, hf₂ => by
    obtain ⟨⟨j₂, n₂, ps₂, t₂, b₂⟩, k₂, rfl⟩ := Code.renames_jp_left hr
    rw [Code.renames_jp] at hr
    obtain ⟨-, -, hps, hrb, hrk⟩ := hr
    rw [Code.kindsSep_jp] at hsep
    simp only [Code.ImpureTypedInv, Code.LetValuesNoMemory] at h hpre ⊢
    obtain ⟨hj, hpk, hnd, hbt, hk⟩ := h
    simp only [FunDecl.value, FunDecl.params, FunDecl.fvarId] at hrb hrk hps hsep
    obtain ⟨hsb, hsk, hsepb, hsepk⟩ := hsep
    obtain ⟨-, hj₂, hnd₂, hp₂, hfb₂, hfk₂⟩ := hf₂.jp
    obtain ⟨hKb, hIb⟩ :=
      KRen.bindParams hps hnd hnd₂ (fun p hp => (hpk p hp).1) (fun p hp => (hp₂ p hp).1) hK hI
    have hdomp : ∀ x, K₁ x ≠ none → x ∉ ps₁.toList.map (·.fvarId) := by grind
    have hk' :=
      Code.ImpureTypedInv.mono hb (Sigs.SameTypes.refl S) (R' := R₁) k₁ hk (KCtx.Le.erase K₁ j₁)
        (JPreCtx.Le.refl _)
        (fun _ => id)
        fun x hx => hx ▸ hsk
    have hne : ∀ x, K₁.set j₁ none x ≠ none → x ≠ j₁ := by
      rintro x hx rfl; simp [KCtx.set_apply] at hx
    have hKe : ∀ x, K₁.set j₁ none x ≠ none → K₁.set j₁ none x = K₁ x := fun x hx => by
      simp [KCtx.set_apply, hne x hx]
    refine ⟨
      hj₂,
      fun p hp => ⟨
        (hp₂ p hp).1,
        by
          obtain ⟨p₁, hp₁, -, hpt, -⟩ := AlphaEqv.ListRel.exists_of_mem_right hps hp
          rw [hpt]
          exact (hpk p₁ hp₁).2
      ⟩,
      hnd₂,
      Code.ImpureTypedInv.rename hb b₁ b₂ _ JK₁ JK₂ _ _ _ _ hrb hpre.2.1 hsepb hbt hKb hIb
        (fun j jp hjf hjp => by
          rw [Ren.setParams_of_not_mem _ (hsb j hjf).2]
          exact hJ j jp ((Code.jfv_jp _ _ _).2 (.inl hjf)) hjp)
        (fun _ h => False.elim h)
        hfb₂,
      Code.ImpureTypedInv.rename hb k₁ k₂ (σ.set j₁ j₂) _ _ (K₁.set j₁ none) K₂ _ _ hrk hpre.2.2 hsepk
        hk' (hK.erase hI j₁ j₂).1 (hK.erase hI j₁ j₂).2
        (fun j jp hjf hjp => ?_)
        (fun _ h => False.elim h)
        (hfk₂ _)
    ⟩
    · by_cases he : j = j₁
      · subst he
        simp only [JPreCtx.set, ↓ reduceIte, Option.some.injEq] at hjp
        subst hjp
        exact ⟨
          ⟨ps₂, fun x => Code.LiveIn JK₂.live b₂ x ∧ x ∉ ps₂.toList.map (·.fvarId)⟩,
          by simp [JPreCtx.set],
          Params.Renames.types_eq hps
        ⟩
      · simp only [JPreCtx.set, he, ↓ reduceIte] at hjp
        obtain ⟨jp', hj', hpt⟩ := hJ j jp ((Code.jfv_jp _ _ _).2 (.inr ⟨he, hjf⟩)) hjp
        have hne' : σ j ≠ j₂ := by rintro h'; rw [h'] at hj'; rw [hj'] at hj₂; cases hj₂
        exact ⟨jp', by simp [JPreCtx.set, Ren.set_ne _ _ he, hne', hj'], hpt⟩
  | .jmp j₁ as₁, c₂, σ, JK₁, JK₂, K₁, K₂, E₁, E₂, hr, hpre, hsep, h, hK, hI, hJ, hE, _ => by
    cases c₂ <;> simp only [Code.Renames] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨jp, hjp, hsz, hfit, -⟩ := h
    obtain ⟨jp', hjp', hps⟩ := hJ _ jp (by simp [Code.jfv]) hjp
    have hsz' : jp'.params.size = jp.params.size := by simpa using congrArg List.length hps
    exact
      ⟨jp', hjp', by simp [hsz', hsz], by simpa using KCtx.ArgsFit.rename hK hfit hps, by simp [hb]⟩
  | .cases ⟨tn₁, rt₁, d₁, ⟨alts₁⟩⟩, c₂, σ, JK₁, JK₂, K₁, K₂, E₁, E₂, hr, hpre, hsep, h, hK, hI, hJ,
      hE, hf₂ => by
    obtain ⟨⟨tn₂, rt₂, d₂, ⟨alts₂⟩⟩, rfl⟩ := Code.renames_cases_left hr
    simp only [Code.Renames] at hr
    obtain ⟨rfl, -, rfl, hra⟩ := hr
    simp only [Code.ImpureTypedInv, Code.LetValuesNoMemory, Code.KindsSep] at h hpre hsep ⊢
    obtain ⟨hne, i, hi, hk, hig, hsc, hte, halts⟩ := h
    obtain ⟨i', hi', hk', hty, -⟩ := hK d₁ i hi
    obtain ⟨hn₂, hf₂⟩ := hf₂
    simp only [Code.binders] at hn₂ hf₂
    refine ⟨fun hc' hnil => hne hc' ?_, i', hi', hk' ▸ hk, hty ▸ hig, hty ▸ hsc, hte, ?_⟩
    · subst hnil
      cases alts₁ with
      | nil => rfl
      | cons a as => cases a <;> simp [Alts.Renames] at hra
    rw [hty]
    exact Alts.ImpureTypedInv.rename_of
      (fun a ha => Code.ImpureTypedInv.rename hb a.getCode)
      hra hpre.2 hsep halts hi hK hI
      (fun j jp hj => hJ j jp (by simpa [Code.jfv] using hj))
      hn₂ hf₂
  | .return x₁, c₂, σ, JK₁, JK₂, K₁, K₂, E₁, E₂, hr, hpre, hsep, h, hK, hI, hJ, hE, _ => by
    cases c₂ <;> simp only [Code.Renames] at hr
    subst hr
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨i, hi, hk, hig, hsc⟩ := h
    obtain ⟨i', hi', hk', hty, -⟩ := hK x₁ i hi
    exact ⟨i', hi', hk' ▸ hk, hty ▸ hig, hty ▸ hsc⟩
  | .returnValues as₁ _, c₂, σ, JK₁, JK₂, K₁, K₂, E₁, E₂, hr, _, _, h, hK, _, _, _, _ => by
    cases c₂ <;> simp only [Code.Renames] at hr
    subst hr
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨rl, objs, t, hrl, hpos, has, hlen, hobjs, it, hit, hkt, htyt⟩ := h
    obtain ⟨it', hit', hkt', htyt', -⟩ := hK t it hit
    refine ⟨
      rl, objs.map (Arg.rename σ), σ t, hrl, hpos,
      by simp [has, List.map_append, Arg.rename],
      by simp [hlen],
      fun a ha => by
        obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.1 ha
        exact KCtx.ArgOk.rename hK (hobjs a₁ ha₁),
      it', hit', hkt' ▸ hkt, htyt' ▸ htyt
    ⟩
  | .unreach _, c₂, σ, JK₁, JK₂, K₁, K₂, E₁, E₂, hr, _, _, _, _, _, _, _, _ => by
    cases c₂ <;> simp only [Code.Renames] at hr
    simp only [Code.ImpureTypedInv]
  | .sset x₁ _ _ y₁ ty₁ k₁ _, c₂, σ, JK₁, JK₂, K₁, K₂, E₁, E₂, hr, hpre, hsep, h, hK, hI, hJ, hE,
      hf₂ => by
    cases c₂ <;> simp only [Code.Renames] at hr
    obtain ⟨rfl, rfl, rfl, rfl, rfl, hrk⟩ := hr
    simp only [Code.ImpureTypedInv, Code.LetValuesNoMemory, Code.KindsSep] at h hpre hsep ⊢
    obtain ⟨hex, hne, ⟨i, hi, hk⟩, hy, ⟨j, hj, hsc⟩, hty, hi', ho', hkt⟩ := h
    obtain ⟨i', hi'', hk', -⟩ := hK x₁ i hi
    obtain ⟨j', hj', -, hjt, -⟩ := hK y₁ j hj
    refine ⟨
      hE x₁ hex,
      fun he => hne (hI y₁ x₁ (by rw [hj]; simp) (by rw [hi]; simp) he),
      ⟨i', hi'', hk' ▸ hk⟩,
      KCtx.ArgOk.rename hK (a := .fvar y₁) hy,
      ⟨j', hj', hjt ▸ hsc⟩,
      hty, hi', ho',
      Code.ImpureTypedInv.rename hb k₁ _ σ JK₁ JK₂ K₁ K₂ E₁ E₂ hrk hpre.2 hsep hkt hK hI
        (fun j jp hjf => hJ j jp (by simpa [Code.jfv] using hjf))
        hE hf₂
    ⟩
  | .uset x₁ _ y₁ k₁ _, c₂, σ, JK₁, JK₂, K₁, K₂, E₁, E₂, hr, hpre, hsep, h, hK, hI, hJ, hE,
      hf₂ => by
    cases c₂ <;> simp only [Code.Renames] at hr
    obtain ⟨rfl, rfl, rfl, hrk⟩ := hr
    simp only [Code.ImpureTypedInv, Code.LetValuesNoMemory, Code.KindsSep] at h hpre hsep ⊢
    obtain ⟨hex, hne, ⟨i, hi, hk⟩, hy, ⟨j, hj, hsc⟩, hi', hkt⟩ := h
    obtain ⟨i', hi'', hk', -⟩ := hK x₁ i hi
    obtain ⟨j', hj', -, hjt, -⟩ := hK y₁ j hj
    refine ⟨
      hE x₁ hex,
      fun he => hne (hI y₁ x₁ (by rw [hj]; simp) (by rw [hi]; simp) he),
      ⟨i', hi'', hk' ▸ hk⟩,
      KCtx.ArgOk.rename hK (a := .fvar y₁) hy,
      ⟨j', hj', hjt ▸ hsc⟩,
      hi',
      Code.ImpureTypedInv.rename hb k₁ _ σ JK₁ JK₂ K₁ K₂ E₁ E₂ hrk hpre.2 hsep hkt hK hI
        (fun j jp hjf => hJ j jp (by simpa [Code.jfv] using hjf))
        hE hf₂
    ⟩
  | .oset .., _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _
  | .setTag .., _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _
  | .inc .., _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _
  | .dec .., _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _
  | .del .., _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _
  | .fun .., _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by
    simp only [Code.ImpureTypedInv] at h
termination_by c₁ => sizeOf c₁
decreasing_by
  all_goals
    first
    | (simp_wf; omega)
    | (
        simp_wf
        have := List.sizeOf_lt_of_mem ‹_ ∈ alts₁›
        have := Alt.sizeOf_getCode_lt a
        omega
      )

end Typed

/-! ## Declarations -/

theorem KRen.empty : KRen id (fun _ => none) (fun _ => none) := fun _ _ h => by cases h

theorem KInj.empty : KInj id (fun _ => none) := fun _ _ h => (h rfl).elim

/-- Renaming a declaration without `reset` and `reuse` keeps it typed before `inferBorrow`. -/
theorem Decl.ImpureTypedInv.rename
    {st : ImpureStage} (hb : st.borrows = false)
    {S : Sigs} {d₁ d₂ : Decl .impure}
    (hr : Decl.Renames d₁ d₂) (hnd : (d₁.params.toList.map (·.fvarId)).Nodup)
    (hsep : Decl.KindsSep d₁) (hpre : Decl.PreRC d₁) (h : Decl.ImpureTypedInv st S d₁)
    : Decl.ImpureTypedInv st S d₂ := by
  obtain ⟨hps, hv⟩ := h
  have heq := hr.eq
  have hty : d₂.type = d₁.type := by rw [heq]
  have hname : d₂.name = d₁.name := by rw [heq]
  have hu₂ := hr.fresh
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨p₁, hp₁, -, hpt, -⟩ := AlphaEqv.ListRel.exists_of_mem_right hr.params hp
    rw [hpt]
    exact hps p₁ hp₁
  have hrv := hr.value
  rcases hv₁ : d₁.value with c₁ | e₁ <;> rcases hv₂ : d₂.value with c₂ | e₂ <;> rw [hv₁, hv₂] at hrv
    <;> simp only [DeclValue.Renames] at hrv
  · unfold Decl.UniqueBinders at hu₂
    rw [Decl.preRC_iff] at hpre
    unfold Decl.KindsSep at hsep
    rw [hv₁] at hv hpre hsep
    rw [hv₂] at hu₂
    dsimp only at hu₂ hv hpre hsep ⊢
    simp only [Decl.paramIds, List.nodup_append] at hu₂
    have hfr : RFresh c₂ (KCtx.bindParams (fun _ => none) d₂.params.toList) (fun _ => none) := by
      refine ⟨hu₂.2.1, fun y hy => ⟨?_, rfl⟩⟩
      rw [KCtx.bindParams_not_mem fun hm => hu₂.2.2 y hm y hy rfl]
    obtain ⟨hK, hI⟩ :=
      KRen.bindParams hr.params hnd hu₂.1 (fun _ _ => rfl) (fun _ _ => rfl) KRen.empty KInj.empty
    rw [hty, hname]
    exact Code.ImpureTypedInv.rename hb c₁ c₂ _ _
      (fun _ => none)
      _ _ _ _ hrv hpre.2 hsep hv hK hI
      (fun _ _ _ h => by cases h)
      (fun _ h => False.elim h)
      hfr
  · trivial

end Lean.Compiler.LCNF.InternalizeSpec

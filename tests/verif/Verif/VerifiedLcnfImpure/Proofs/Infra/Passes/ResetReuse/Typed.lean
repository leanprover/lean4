module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.RRDead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Syn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTypedRen
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.AlphaSymm
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
`Code.RR` transports `Code.ImpureTypedInv` from a typed input without resets to the output
(`Code.RR.impureTypedInv`), given the facts about the output that `insertResetReuse` establishes: the
reset targets and the reused tokens are not read afterwards (`Code.ResetsDead`,
`Code.ReusesDead`), the reset targets are not constants (`Code.ResetsIn X` and
`Code.ConstsNotIn X`), and the `cases` with alternatives of constructors with fields inspect objects
(`Code.CasesOk CasesObjTy`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem InternalizeSpec AlphaEqv ImpureType

variable {st : ImpureStage} {S : Sigs}

/-! ## Facts about the output -/

/-- The variable of a `let` is not in `X` if it is bound to a constant. -/
def Head.ConstsNotIn (X : VarSet) : Head → Prop
  | .let decl => LetValue.rcKind decl.value = .persistent → ¬ X decl.fvarId
  | _ => True

/-- The variables bound to constants by `c` are not in `X`. -/
abbrev Code.ConstsNotIn (X : VarSet) : Code .impure → Prop := Code.AllH (Head.ConstsNotIn X)

abbrev Alts.ConstsNotIn (X : VarSet) : List (Alt .impure) → Prop := Alts.AllH (Head.ConstsNotIn X)

/-- The facts about the output `c` that the transport of the typing uses. -/
structure OutFacts (JL : FVarId → FVarId → Prop) (X : VarSet) (c : Code .impure) : Prop where
  resetsDead : Code.ResetsDead JL c
  reusesDead : Code.ReusesDead JL c
  resetsIn : Code.ResetsIn X c
  consts : Code.ConstsNotIn X c
  casesObj : Code.CasesOk CasesObjTy c

/-- The facts about the alternatives `alts` that the transport of the typing uses. -/
structure AltsOutFacts
    (JL : FVarId → FVarId → Prop) (X : VarSet) (tn : Name) (alts : List (Alt .impure))
    : Prop where
  resetsDead : Alts.ResetsDead JL alts
  reusesDead : Alts.ReusesDead JL alts
  resetsIn : Alts.ResetsIn X alts
  consts : Alts.ConstsNotIn X alts
  casesObj : Alts.CasesOk CasesObjTy tn alts

/-! ## Contexts -/

/-- `K₂` weakens the variables of `K₁` and may bind further variables. -/
def KTr (K₁ K₂ : KCtx) : Prop := ∀ x i, K₁ x = some i → ∃ i', K₂ x = some i' ∧ KInfo.Le i i'

/-- `K₂` restricted to the variables of `K₁`. -/
def KTr.mid (K₁ K₂ : KCtx) : KCtx := fun x => if K₁ x = none then none else K₂ x

theorem KInfo.Le.congr_right
    {i i' i'' : KInfo} (h : KInfo.Le i i') (hk : i''.kind = i'.kind) (hty : i''.ty = i'.ty)
    : KInfo.Le i i'' := by
  unfold KInfo.Le at h ⊢; rw [hk, hty]; exact h

theorem KTr.le {K₁ K₂ : KCtx} (h : KTr K₁ K₂) : KCtx.Le (fun _ => False) K₁ (KTr.mid K₁ K₂) := by
  intro x
  refine ⟨fun hx => by simp [KTr.mid, hx], fun i' hi' => ?_, fun i hi hn => ?_⟩
  · unfold KTr.mid at hi'
    split at hi'
    · cases hi'
    · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 ‹_›
      obtain ⟨i₂, hi₂, hle⟩ := h x i hi
      rw [hi₂] at hi'
      cases hi'
      exact ⟨i, hi, hle⟩
  · obtain ⟨i₂, hi₂, -⟩ := h x i hi
    simp [KTr.mid, hi, hi₂] at hn

theorem KTr.ren {K₁ K₂ : KCtx} : KRen id (KTr.mid K₁ K₂) K₂ := by
  intro x i hi
  unfold KTr.mid at hi
  split at hi
  · cases hi
  · exact ⟨i, hi, rfl, rfl, rfl⟩

theorem KTr.of_pair
    {Z : FVarId → Prop} {K₁ K' K₂ : KCtx}
    (h₁ : KCtx.Le Z K₁ K') (h₂ : KRen id K' K₂) (hz : ∀ x, K₁ x ≠ none → ¬ Z x)
    : KTr K₁ K₂ := by
  intro x i hi
  obtain ⟨i', hi', hle⟩ := h₁.get hi (hz x (by simp [hi]))
  obtain ⟨i'', hi'', hk, hty, -⟩ := h₂ x i' hi'
  exact ⟨i'', hi'', KInfo.Le.congr_right hle hk hty⟩

theorem KTr.get {K₁ K₂ : KCtx} (h : KTr K₁ K₂) {x : FVarId} {i : KInfo} (hx : K₁ x = some i)
    : ∃ i', K₂ x = some i' ∧ KInfo.Le i i' :=
  h x i hx

theorem KTr.letValue
    (hb : st.borrows = false)
    {K₁ K₂ : KCtx} (h : KTr K₁ K₂)
    {ty : Expr} {v : LetValue .impure} (hv : LetValue.ImpureTypedInv st S K₁ ty v)
    : LetValue.ImpureTypedInv st S K₂ ty v := by
  have h₁ := hv.mono' hb (Sigs.SameTypes.refl S) h.le fun _ _ h => h
  have := LetValue.ImpureTypedInv.rename (σ := id) hb KTr.ren h₁
  rwa [show (id : Ren) = fun y => y from rfl, LetValue.rename_id'] at this

theorem KTr.argOk {K₁ K₂ : KCtx} (h : KTr K₁ K₂) {a : Arg .impure} (ha : K₁.ArgOk a)
    : K₂.ArgOk a := by
  cases a with
  | fvar x =>
    obtain ⟨i, hi, hk, hig⟩ := ha
    obtain ⟨i', hi', hle⟩ := h x i hi
    exact ⟨i', hi', hle.kind_ne_token hk, hle.1 ▸ hig⟩
  | _ => trivial

theorem KTr.argsFit
    {K₁ K₂ : KCtx} (h : KTr K₁ K₂)
    {ps ps' : List (Param .impure)} {as : List (Arg .impure)}
    (ha : K₁.ArgsFit ps as) (hps : ps'.map (·.type) = ps.map (·.type))
    : K₂.ArgsFit ps' as := by
  have h₁ := ha.mono h.le hps.symm.symm fun _ _ h => h
  have := KCtx.ArgsFit.rename (σ := id) KTr.ren h₁ rfl
  rwa [show (List.map (Arg.rename id) as) = as by
      simp only [show (id : Ren) = fun y => y from rfl]
      exact List.map_id'' (fun a => by cases a <;> rfl) as]
    at this

theorem KTr.bind
    {K₁ K₂ : KCtx} (h : KTr K₁ K₂)
    (x : FVarId)
    (ty : Expr) (kind : RcKind)
    {c₁ c₂ : Option CtorInfo} (u u' : Prop)
    (hc : KInfo.Le
      { kind := if ty.isPossibleRef then kind else .nonref, ty, ctor? := c₁, unowned := u }
      { kind := if ty.isPossibleRef then kind else .nonref, ty, ctor? := c₂, unowned := u' })
    : KTr (K₁.bind x ty kind c₁ u) (K₂.bind x ty kind c₂ u') := by
  intro y i hi
  by_cases hy : y = x
  · simp_all [KCtx.bind, KCtx.set_apply, Option.some.injEq]
  · simp only [KCtx.bind, KCtx.set_apply, hy, ↓ reduceIte] at hi ⊢
    exact h y i hi

theorem KTr.bind_right
    {K₁ K₂ : KCtx} (h : KTr K₁ K₂)
    {x : FVarId} (hx : K₁ x = none)
    (ty : Expr) (kind : RcKind) (c : Option CtorInfo) (u : Prop)
    : KTr K₁ (K₂.bind x ty kind c u) := by
  intro y i hi
  have hy : y ≠ x := by rintro rfl; rw [hx] at hi; cases hi
  simp only [KCtx.bind, KCtx.set_apply, hy, ↓ reduceIte]
  exact h y i hi

theorem KTr.bindParams
    : ∀ {K₁ K₂ : KCtx} {ps₁ ps₂ : List (Param .impure)},
      KTr K₁ K₂ → AlphaEqv.ListRel Param.BorrowEq ps₁ ps₂
        → KTr (K₁.bindParams ps₁) (K₂.bindParams ps₂)
  | _, _, [], [], h, _ => h
  | _, _, p₁ :: ps₁, p₂ :: ps₂, h, ⟨hp, hps⟩ => by
    simp only [KCtx.bindParams]
    have he : p₂.fvarId = p₁.fvarId ∧ p₂.type = p₁.type := by rw [hp]; exact ⟨rfl, rfl⟩
    rw [he.1, he.2]
    exact KTr.bindParams (h.bind _ _ _ _ _ ⟨rfl, .inl rfl⟩) hps
  | _, _, [], _ :: _, _, h
  | _, _, _ :: _, [], _, h =>
    h.elim

theorem KTr.refine {K₁ K₂ : KCtx} (h : KTr K₁ K₂) (d : FVarId) (info : CtorInfo)
    : KTr (K₁.refine d info) (K₂.refine d info) := by
  have hle := h.le.refine d info
  have hren : KRen id ((KTr.mid K₁ K₂).refine d info) (K₂.refine d info) := by
    cases hd : KTr.mid K₁ K₂ d with
    | none =>
      have hm : (KTr.mid K₁ K₂).refine d info = KTr.mid K₁ K₂ := by rw [KCtx.refine_eq, hd]
      rw [hm]
      intro x i hx
      have hxd : x ≠ d := by rintro rfl; rw [hd] at hx; cases hx
      obtain ⟨i', hi', hk, hty, hc'⟩ := KTr.ren x i hx
      refine ⟨i', ?_, hk, hty, hc'⟩
      simp only [id] at hi' ⊢
      rw [KCtx.refine_eq]
      cases hK2 : K₂ d with
      | none => exact hi'
      | some j =>
        simp only
        split
        · exact hi'
        · simp [KCtx.set_apply, hxd, hi']
    | some i => exact (KTr.ren).refine (fun _ _ _ _ h => h) hd info
  exact KTr.of_pair hle hren fun _ _ h => h

/-- The join points of `JK₂` are those of `JK₁`, with parameters of the same types. -/
def JTr (JK₁ JK₂ : JPreCtx) : Prop :=
  ∀ j jp,
    JK₁ j = some jp
      → ∃ jp', JK₂ j = some jp' ∧ jp'.params.toList.map (·.type) = jp.params.toList.map (·.type)

theorem JTr.set
    {JK₁ JK₂ : JPreCtx} (h : JTr JK₁ JK₂)
    (j : FVarId)
    {jp₁ jp₂ : JPre} (hps : jp₂.params.toList.map (·.type) = jp₁.params.toList.map (·.type))
    : JTr (JK₁.set j jp₁) (JK₂.set j jp₂) := by
  intro j' jp hj
  by_cases he : j' = j
  · grind [JPreCtx.set, Option.some.injEq]
  · simp only [JPreCtx.set, he, ↓ reduceIte] at hj ⊢; exact h j' jp hj

theorem object_isPossibleRef : ImpureType.object.isPossibleRef = true := by
  simp [Lean.Expr.isPossibleRef, ImpureType.object]

theorem CtorInfo.isRef_of_sameLayout {info i : CtorInfo} (hl : SameLayout info i) (h : info.isRef)
    : i.isRef := by
  simp_all [CtorInfo.isRef, Bool.or_eq_true, decide_eq_true_eq, hl.1, hl.2.1, hl.2.2]

theorem CtorInfo.type_of_isRef {i : CtorInfo} (h : i.isRef) : i.type = ImpureType.object := by
  simp [CtorInfo.type, h]

/-- The invariants on the contexts of the transport of the typing along `Code.RR R W`. -/
structure CInv (R : Resettable) (W : Tokens) (X : VarSet) (K₁ K₂ : KCtx) : Prop where
  ktr : KTr K₁ K₂
  resets : ∀ x info, R x info → info.isRef → K₂.Projectable x
  tokens : ∀ w info, W w info → info.isRef ∧ ∃ i, K₂ w = some i ∧ i.kind = .token
  persistent : ∀ y i, K₂ y = some i → i.kind = .persistent → ¬ X y

theorem CInv.bind
    {R : Resettable} {W : Tokens} {X : VarSet} {K₁ K₂ : KCtx} (h : CInv R W X K₁ K₂)
    {x : FVarId} (hx : K₂ x = none)
    (ty : Expr)
    (kind : RcKind)
    {c₁ c₂ : Option CtorInfo} (u u' : Prop)
    (hc : KInfo.Le
      { kind := if ty.isPossibleRef then kind else .nonref, ty, ctor? := c₁, unowned := u }
      { kind := if ty.isPossibleRef then kind else .nonref, ty, ctor? := c₂, unowned := u' })
    (hp : kind = .persistent → ¬ X x)
    : CInv R W X (K₁.bind x ty kind c₁ u) (K₂.bind x ty kind c₂ u') := by
  have hne : ∀ y i, K₂ y = some i → y ≠ x := by rintro y i hy rfl; rw [hx] at hy; cases hy
  refine
    ⟨h.ktr.bind x ty kind u u' hc, fun y info hy hi => ?_, fun w info hw => ?_, fun y i hy hk => ?_⟩
  · exact (h.resets y info hy hi).bind hx _ _ _ _
  · obtain ⟨hr, i, hi', hk⟩ := h.tokens w info hw
    exact ⟨hr, i, by simp [KCtx.bind, KCtx.set_apply, hne w i hi', hi'], hk⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [KCtx.bind, KCtx.set_apply, ↓ reduceIte, Option.some.injEq] at hy
      subst hy
      refine hp ?_
      dsimp only at hk
      split at hk
      · exact hk
      · cases hk
    · simp only [KCtx.bind, KCtx.set_apply, hyx, ↓ reduceIte] at hy
      exact h.persistent y i hy hk

theorem CInv.bindParams {R : Resettable} {W : Tokens} {X : VarSet}
    : ∀ {K₁ K₂ : KCtx} {ps₁ ps₂ : List (Param .impure)},
      CInv R W X K₁ K₂ → AlphaEqv.ListRel Param.BorrowEq ps₁ ps₂ → (ps₂.map (·.fvarId)).Nodup
        → (∀ p ∈ ps₂, K₂ p.fvarId = none)
        → CInv R W X (K₁.bindParams ps₁) (K₂.bindParams ps₂)
  | _, _, [], [], h, _, _, _ => h
  | _, K₂, p₁ :: ps₁, p₂ :: ps₂, h, ⟨hp, hps⟩, hnd, hf => by
    simp only [KCtx.bindParams]
    simp only [List.map_cons, List.nodup_cons] at hnd
    have he : p₂.fvarId = p₁.fvarId ∧ p₂.type = p₁.type := by rw [hp]; exact ⟨rfl, rfl⟩
    have h' :=
      h.bind (hf p₂ List.mem_cons_self) p₂.type .obj p₁.borrow p₂.borrow (c₁ := none) (c₂ := none)
        ⟨rfl, .inl rfl⟩ (by intro h; cases h)
    rw [he.1, he.2] at h' ⊢
    refine CInv.bindParams (K₂ := K₂.bind p₁.fvarId p₁.type .obj none p₂.borrow) ?_ hps hnd.2
      fun p hp' => ?_
    · rw [← he.1, ← he.2]; rw [← he.1, ← he.2] at h'; exact h'
    · have hne : p.fvarId ≠ p₁.fvarId := fun h' => hnd.1 (he.1 ▸ h' ▸ List.mem_map_of_mem hp')
      simp [KCtx.bind, KCtx.set_apply, hne, hf p (List.mem_cons_of_mem _ hp')]
  | _, _, [], _ :: _, _, h, _, _
  | _, _, _ :: _, [], _, h, _, _ =>
    h.elim

theorem CInv.token
    {R : Resettable} {W : Tokens} {X : VarSet} {K₁ K₂ : KCtx} (h : CInv R W X K₁ K₂)
    {w : FVarId} (hw : K₂ w = none) (hw₁ : K₁ w = none)
    {info : CtorInfo} (hi : info.isRef)
    (u : Prop)
    : CInv R (W.add w info) X K₁ (K₂.bind w ImpureType.tobject .token none u) := by
  have hne : ∀ y i, K₂ y = some i → y ≠ w := by rintro y i hy rfl; rw [hw] at hy; cases hy
  refine ⟨
    h.ktr.bind_right hw₁ _ _ _ _,
    fun y info' hy hi' => ?_,
    fun y info' hy => ?_,
    fun y i hy hk => ?_
  ⟩
  · exact (h.resets y info' hy hi').bind hw _ _ _ _
  · rcases hy with ⟨rfl, rfl⟩ | hy
    · simp_all [KCtx.bind, KCtx.set_apply, tobject_isPossibleRef]
    · obtain ⟨hr, i, hi'', hk⟩ := h.tokens y info' hy
      exact ⟨hr, i, by simp [KCtx.bind, KCtx.set_apply, hne y i hi'', hi''], hk⟩
  · by_cases hyw : y = w
    · subst hyw
      simp only [KCtx.bind, KCtx.set_apply, ↓ reduceIte, Option.some.injEq] at hy
      subst hy
      simp [tobject_isPossibleRef] at hk
    · simp only [KCtx.bind, KCtx.set_apply, hyw, ↓ reduceIte] at hy
      exact h.persistent y i hy hk

theorem CInv.alt
    {R : Resettable} {W : Tokens} {X : VarSet} {K₁ K₂ : KCtx} (h : CInv R W X K₁ K₂)
    {d : FVarId} {info : CtorInfo}
    (hdt : ∀ i, K₂ d = some i → i.kind ≠ .token) (hd : info.isRef → K₂.Projectable d)
    (rf : Bool) (hrf : info.isRef → rf = true)
    : CInv (R.add d info) W X (if rf then K₁.refine d info else K₁)
      (if rf then K₂.refine d info else K₂) := by
  have hproj : ∀ y, K₂.Projectable y → (if rf then K₂.refine d info else K₂).Projectable y := by
    intro y hy
    cases rf
    · exact hy
    · exact hy.refine info
  refine ⟨?_, fun y info' hy hi' => ?_, fun w info' hw => ?_, fun y i hy hk => ?_⟩
  · cases rf
    · exact h.ktr
    · exact KTr.refine h.ktr d info
  · rcases hy with ⟨rfl, rfl⟩ | hy
    · exact hproj _ (hd hi')
    · exact hproj _ (h.resets y info' hy hi')
  · obtain ⟨hr, j, hj, hk⟩ := h.tokens w info' hw
    refine ⟨hr, j, ?_, hk⟩
    cases rf
    · exact hj
    · have hwd : w ≠ d := by rintro rfl; exact hdt j hj hk
      simpa [KCtx.refine_ne info hwd] using hj
  · cases rf
    · exact h.persistent y i hy hk
    · obtain ⟨j, hj, hjk⟩ := KCtx.persistent_of_refine hy hk
      exact h.persistent y j hj hjk

/-- The binders of the alternatives `alts` are pairwise distinct and not in scope. -/
def AFresh (alts : List (Alt .impure)) (K : KCtx) (JK : JPreCtx) : Prop :=
  (Alts.binders alts).Nodup ∧ ∀ y ∈ Alts.binders alts, K y = none ∧ JK y = none

theorem AFresh.cons
    {a : Alt .impure} {alts : List (Alt .impure)} {K : KCtx} {JK : JPreCtx}
    (h : AFresh (a :: alts) K JK)
    : RFresh a.getCode K JK ∧ AFresh alts K JK := by
  obtain ⟨hn, hf⟩ := h
  rw [Alts.binders_cons, List.nodup_append] at hn
  exact ⟨⟨hn.1, fun y hy => hf y (by simp [hy])⟩, ⟨hn.2.1, fun y hy => hf y (by simp [hy])⟩⟩

theorem RFresh.refine
    {c : Code .impure} {K : KCtx} {JK : JPreCtx} (h : RFresh c K JK)
    (rf : Bool) (d : FVarId) (info : CtorInfo)
    : RFresh c (if rf then K.refine d info else K) JK := by
  cases rf
  · exact h
  · exact ⟨h.1, fun y hy => ⟨KCtx.refine_none.2 (h.2 y hy).1, (h.2 y hy).2⟩⟩

theorem OutFacts.let
    {JL : FVarId → FVarId → Prop} {X : VarSet} {decl : LetDecl .impure} {k : Code .impure}
    (h : OutFacts JL X (.let decl k))
    : OutFacts JL X k := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  simp only [Code.ResetsDead, Code.ReusesDead, Code.ResetsIn] at h₁ h₂ h₃
  exact ⟨h₁.2, h₂.2, h₃.2, h₄.2, h₅.2⟩

theorem OutFacts.jp
    {JL : FVarId → FVarId → Prop} {X : VarSet} {j : FVarId} {n : Name} {ps : Array (Param .impure)}
    {t : Expr} {b k : Code .impure} (h : OutFacts JL X (.jp ⟨j, n, ps, t, b⟩ k))
    : OutFacts JL X b ∧ OutFacts
      (fun j' y =>
        if j' = j then
          Code.ReadIn JL b y ∧ y ∉ ps.toList.map (·.fvarId)
        else
          JL j' y)
      X k := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  simp only [Code.ResetsDead, Code.ReusesDead, Code.ResetsIn] at h₁ h₂ h₃
  exact ⟨⟨h₁.1, h₂.1, h₃.1, h₄.2.1, h₅.2.1⟩, ⟨h₁.2, h₂.2, h₃.2, h₄.2.2, h₅.2.2⟩⟩

theorem OutFacts.cases
    {JL : FVarId → FVarId → Prop} {X : VarSet} {tn : Name} {rt : Expr} {d : FVarId}
    {alts : List (Alt .impure)} (h : OutFacts JL X (.cases ⟨tn, rt, d, ⟨alts⟩⟩))
    : AltsOutFacts JL X tn alts := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  simp only [Code.ResetsDead, Code.ReusesDead, Code.ResetsIn] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃, h₄.2, (Code.casesOk_cases_mk ..).1 h₅⟩

theorem OutFacts.letValues
    {JL : FVarId → FVarId → Prop} {X : VarSet} {ps : Array (Param .impure)} {f : Name}
    {args : Array (Arg .impure)} {k : Code .impure} {hh : _}
    (h : OutFacts JL X (.letValues ps f args k hh))
    : OutFacts JL X k := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  simp only [Code.ResetsDead, Code.ReusesDead, Code.ResetsIn] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃, h₄.2, h₅.2⟩

theorem OutFacts.sset
    {JL : FVarId → FVarId → Prop} {X : VarSet} {x : FVarId} {i o : Nat} {y : FVarId} {ty : Expr}
    {k : Code .impure} {hh : _} (h : OutFacts JL X (.sset x i o y ty k hh))
    : OutFacts JL X k := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  simp only [Code.ResetsDead, Code.ReusesDead, Code.ResetsIn] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃, h₄.2, h₅.2⟩

theorem OutFacts.uset
    {JL : FVarId → FVarId → Prop} {X : VarSet} {x : FVarId} {i : Nat} {y : FVarId}
    {k : Code .impure} {hh : _} (h : OutFacts JL X (.uset x i y k hh))
    : OutFacts JL X k := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  simp only [Code.ResetsDead, Code.ReusesDead, Code.ResetsIn] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃, h₄.2, h₅.2⟩

theorem AltsOutFacts.ctorAlt
    {JL : FVarId → FVarId → Prop} {X : VarSet} {tn : Name} {info : CtorInfo} {k : Code .impure}
    {alts : List (Alt .impure)} {hh : _} (h : AltsOutFacts JL X tn (.ctorAlt info k hh :: alts))
    : CasesObjTy tn info ∧ OutFacts JL X k ∧ AltsOutFacts JL X tn alts := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  simp only [Alts.ResetsDead, Alts.ReusesDead, Alts.ResetsIn] at h₁ h₂ h₃
  replace h₅ := Alts.casesOk_ctorAlt.1 h₅
  exact ⟨h₅.1, ⟨h₁.1, h₂.1, h₃.1, h₄.1, h₅.2.1⟩, ⟨h₁.2, h₂.2, h₃.2, h₄.2, h₅.2.2⟩⟩

theorem AltsOutFacts.default
    {JL : FVarId → FVarId → Prop} {X : VarSet} {tn : Name} {k : Code .impure}
    {alts : List (Alt .impure)} (h : AltsOutFacts JL X tn (.default k :: alts))
    : OutFacts JL X k ∧ AltsOutFacts JL X tn alts := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  simp only [Alts.ResetsDead, Alts.ReusesDead, Alts.ResetsIn] at h₁ h₂ h₃
  replace h₅ := Alts.casesOk_default.1 h₅
  exact ⟨⟨h₁.1, h₂.1, h₃.1, h₄.1, h₅.1⟩, ⟨h₁.2, h₂.2, h₃.2, h₄.2, h₅.2⟩⟩

theorem jlExt_of_live
    {JK : JPreCtx} {JL : FVarId → FVarId → Prop} (hL : ∀ j y, JK.live j y → JL j y)
    (j : FVarId) (ps : Array (Param .impure)) (b : Code .impure)
    : ∀ j' y,
      (JK.set j ⟨ps, fun x => Code.LiveIn JK.live b x ∧ x ∉ ps.toList.map (·.fvarId)⟩).live j' y
        → (if j' = j then Code.ReadIn JL b y ∧ y ∉ ps.toList.map (·.fvarId) else JL j' y) := by
  rintro j' y ⟨jp, hjp, hl⟩
  by_cases he : j' = j
  · subst he
    simp only [JPreCtx.set, ↓ reduceIte, Option.some.injEq] at hjp
    subst hjp
    simp only [↓ reduceIte]
    exact ⟨Code.LiveIn.readIn hL _ y hl.1, hl.2⟩
  · simp only [JPreCtx.set, he, ↓ reduceIte] at hjp ⊢
    exact hL j' y ⟨jp, hjp, hl⟩

theorem Alts.RRCore.ne_nil
    {R : Resettable} {W : Tokens} {d : FVarId} {alts₁ alts₂ : List (Alt .impure)}
    (h : Alts.RR R W d alts₁ alts₂) (hn : alts₁ ≠ [])
    : alts₂ ≠ [] := by
  cases h <;> simp_all

/-! ## The transport -/

section Transport

variable {R₁ R₂ : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}

mutual

/--
`Code.RR` transports the typing before `inferBorrow` from an input without resets to the output,
given the facts `OutFacts` about the output.
-/
theorem Code.RRCore.impureTypedInv
    (hb : st.borrows = false)
    {X : VarSet} {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure} {JK₁ JK₂ : JPreCtx}
    {K₁ K₂ : KCtx} {E₁ E₂ : FVarId → Prop} {JL : FVarId → FVarId → Prop} (h : Code.RR R W c₁ c₂)
    : Code.LetValuesNoMemory c₁ → Code.ImpureTypedInv st S R₁ retTy rl? JK₁ K₁ E₁ c₁ → CInv R W X K₁ K₂
      → (∀ y, E₁ y → E₂ y) → (∀ y, E₁ y → ∀ info, R y info → info.isRef → False) → JTr JK₁ JK₂
      → (∀ j y, JK₂.live j y → JL j y) → RFresh c₂ K₂ JK₂ → OutFacts JL X c₂
      → Code.ImpureTypedInv st S R₂ retTy rl? JK₂ K₂ E₂ c₂ :=
  match h with
  | .reset w bn x info hx hi h => fun hpre ht hI hE hER hJ hL hf ho => by
    obtain ⟨hw, -, hf'⟩ := hf.let
    have hdead := ho.resetsDead
    have hX := ho.resetsIn
    simp only [Code.ResetsDead, Code.ResetsIn] at hdead hX
    have ho' := ho.let
    have hw₁ : K₁ w = none := by
      cases h₁ : K₁ w with
      | none => rfl
      | some i => obtain ⟨i', hi', -⟩ := hI.ktr w i h₁; simp [hw] at hi'
    obtain ⟨i, hxi, hk, ho, hig⟩ := hI.resets x info hx hi
    have hty : (∃ i, K₂ x = some i ∧ i.kind = .obj ∧ (st.borrows → ¬i.unowned)) ∨ K₂.NonPtr x := by
      cases hk' : i.kind with
      | obj => exact .inl ⟨i, hxi, hk', fun h => by simp [hb] at h⟩
      | nonref => exact .inr ⟨i, hxi, hk', ho, hig⟩
      | persistent => exact absurd (hX.1 _ _ trivial rfl) (hI.persistent x i hxi hk')
      | token => exact absurd hk' hk
    simp only [Code.ImpureTypedInv]
    refine ⟨
      hw,
      .inr (.inl rfl),
      ⟨rfl, hty⟩,
      fun n y hh he hl => hdead.1 n y hh he (Code.LiveIn.readIn hL _ y hl),
      fun _ _ _ _ _ he => (by cases he),
      fun h => (by cases h),
      ?_
    ⟩
    refine Code.RRCore.impureTypedInv hb h hpre ht (hI.token hw hw₁ hi _)
      (fun y hy => ?_)
      hER hJ hL (hf' _ _ _ _) ho'
    exact .inr ⟨_, _, _, rfl, hE y hy, fun he => hER y hy info (he ▸ hx) hi⟩
  | .let decl h => fun hpre ht hI hE hER hJ hL hf ho => by
    obtain ⟨hz, -, hf'⟩ := hf.let
    have hcn := ho.consts
    have ho' := ho.let
    replace hpre : LetValue.NoMemory decl.value ∧ Code.LetValuesNoMemory _ := hpre
    simp only [Code.ImpureTypedInv] at ht ⊢
    obtain ⟨-, hty, hv, -, -, -, hk⟩ := ht
    refine ⟨
      hz,
      hty,
      hI.ktr.letValue hb hv,
      fun n y hh he => ?_,
      fun _ _ _ _ hh he => ?_,
      fun hc hr => hcn.1 hc (ho'.resetsIn.resetTarget hr),
      ?_
    ⟩
    · rw [he] at hpre; exact hpre.1.elim
    · rw [he] at hpre; exact hpre.1.elim
    refine Code.RRCore.impureTypedInv hb h hpre.2 hk (hI.bind hz _ _ _ _ ⟨rfl, .inl rfl⟩ hcn.1)
      (fun y hy => LetValue.nextExclImpure_mono hE hy)
      (fun y hy info hy' hi => ?_)
      hJ hL (hf' _ _ _ _) ho'
    rcases hy with ⟨rfl, -⟩ | ⟨n, z, hh, he, -⟩
    · obtain ⟨i, hi', -⟩ := hI.resets _ info hy' hi
      rw [hz] at hi'
      cases hi'
    · rw [he] at hpre; exact hpre.1.elim
  | .reuse decl w info i ys hw hv hl h => fun hpre ht hI hE hER hJ hL hf ho => by
    obtain ⟨hz, -, hf'⟩ := hf.let
    have hdead := ho.reusesDead
    simp only [Code.ReusesDead] at hdead
    have ho' := ho.let
    replace hpre : LetValue.NoMemory decl.value ∧ Code.LetValuesNoMemory _ := hpre
    simp only [Code.ImpureTypedInv] at ht ⊢
    obtain ⟨-, hkt, hvt, -, -, -, hk⟩ := ht
    rw [hv] at hvt hk
    obtain ⟨htyeq, hargs, htag, hsize⟩ := hvt
    obtain ⟨hinfo, j, hj, hjk⟩ := hI.tokens w info hw
    have hir : i.isRef := CtorInfo.isRef_of_sameLayout hl hinfo
    have hty : decl.type = ImpureType.object := htyeq.trans (CtorInfo.type_of_isRef hir)
    refine ⟨
      hz,
      hkt,
      ⟨hty, ⟨j, hj, hjk⟩, hir, htag hir, hsize, fun a ha => hI.ktr.argOk (hargs a ha)⟩,
      fun _ _ _ he => (by cases he),
      fun w' info' u as hh he hl' => hdead.1 w' info' u as hh he (Code.LiveIn.readIn hL _ w' hl'),
      fun h => (by cases h),
      ?_
    ⟩
    simp only [LetValue.effTy] at hk
    rw [← htyeq] at hk
    refine Code.RRCore.impureTypedInv hb h hpre.2 hk
      (hI.bind hz _ _ _ _ ?_ (by intro h; cases h))
      (fun y hy => ?_)
      (fun y hy info' hy' hi' => ?_)
      hJ hL (hf' _ _ _ _) ho'
    · exact ⟨rfl, by simp [LetValue.rcKind, hty, object_isPossibleRef]⟩
    · rcases hy with ⟨rfl, -⟩ | ⟨_, _, _, he, -⟩
      · exact .inl ⟨rfl, .inr ⟨_, _, _, _, _, rfl⟩⟩
      · cases he
    · rcases hy with ⟨rfl, -⟩ | ⟨_, _, _, he, -⟩
      · obtain ⟨i', hi'', -⟩ := hI.resets _ info' hy' hi'
        rw [hz] at hi''
        cases hi''
      · cases he
  | .reconstruct x info _ hx hr => fun _ _ hI _ _ _ _ _ _ => by
    obtain ⟨i, hi, hk, hobj, hig⟩ := hI.resets x info hx hr.isRef
    exact ⟨i, hi, hk, fun h => absurd h hig, fun t₁ _ ht₁ => by
      rw [scalar_none_of_isObjTy hobj] at ht₁; cases ht₁⟩
  | .jp j bn ps₁ ps₂ type hps hb' hk' => fun hpre ht hI hE hER hJ hL hf ho => by
    obtain ⟨-, hj₂, hnd₂, hfp, hfb, hfk⟩ := hf.jp
    obtain ⟨hob, hok⟩ := ho.jp
    replace hpre := hpre.2
    simp only [Code.ImpureTypedInv] at ht ⊢
    obtain ⟨-, hps₁, -, hbt, hkt⟩ := ht
    refine ⟨
      hj₂,
      fun p hp => ⟨(hfp p hp).1, hps.knownImpureTy (fun p hp => (hps₁ p hp).2) p hp⟩,
      hnd₂,
      ?_,
      ?_
    ⟩
    · exact Code.RRCore.impureTypedInv hb hb' hpre.1 hbt
        (hI.bindParams hps hnd₂ fun p hp => (hfp p hp).1)
        (fun _ h => h)
        (fun _ h => h.elim)
        hJ hL hfb hob
    · exact Code.RRCore.impureTypedInv hb hk' hpre.2 hkt hI
        (fun _ h => h)
        (fun _ h => h.elim)
        (hJ.set j (Params.BorrowEq.types_eq hps)) (jlExt_of_live hL j ps₂ _) (hfk _) hok
  | .cases tn rt d halts => fun hpre ht hI hE hER hJ hL hf ho => by
    replace hpre := hpre.2
    simp only [Code.ImpureTypedInv] at ht ⊢
    obtain ⟨hne, i, hi, hk, hig, hsc, hte, halts₁⟩ := ht
    obtain ⟨i', hi', hle⟩ := hI.ktr.get hi
    refine ⟨
      fun hc => halts.ne_nil (hne hc),
      i',
      hi',
      hle.kind_ne_token hk,
      hle.1 ▸ hig,
      hle.1 ▸ hsc,
      hte,
      ?_
    ⟩
    rw [hle.1]
    refine Alts.RRCore.impureTypedInv hb halts hpre halts₁
      (fun j hj => by rw [hi'] at hj; cases hj; exact hle.kind_ne_token hk)
      (fun hobj => ⟨?_, ?_⟩)
      hI hJ hL ⟨hf.1, fun y hy => hf.2 y hy⟩ ho.cases
    · simp [CastsDiscr, scalar_none_of_isObjTy hobj]
    · exact ⟨i', hi', hle.kind_ne_token hk, hle.1 ▸ hsc.2 hobj, hle.1 ▸ hig⟩
  | .letValues ps f args h => fun hpre ht hI _ _ hJ hL hf ho => by
    obtain ⟨hnd, hfp, hfk⟩ := hf.letValues
    simp only [Code.ImpureTypedInv] at ht ⊢
    obtain ⟨hps, -, hrl, hbd, hne, ⟨fps, hfps, hsz, hfit⟩, hk⟩ := ht
    refine ⟨
      fun p hp => ⟨(hfp p hp).1, (hps p hp).2⟩,
      hnd,
      hrl,
      hbd,
      hne,
      ⟨fps, hfps, hsz, hI.ktr.argsFit hfit rfl⟩,
      Code.RRCore.impureTypedInv hb h hpre.2 hk
        (hI.bindParams (Params.BorrowEq.refl ps) hnd fun p hp => (hfp p hp).1)
        (fun _ h => h)
        (fun _ h => h.elim)
        hJ hL hfk ho.letValues
    ⟩
  | .sset x n off y ty h => fun hpre ht hI hE hER hJ hL hf ho => by
    replace hpre := hpre.2
    simp only [Code.ImpureTypedInv] at ht ⊢
    obtain ⟨hex, hyx, ⟨ix, hix, hkx⟩, hay, ⟨iy, hiy, hsc⟩, hobj, hn, hoff, hk⟩ := ht
    obtain ⟨ix', hix', hlex⟩ := hI.ktr.get hix
    obtain ⟨iy', hiy', hley⟩ := hI.ktr.get hiy
    exact ⟨
      hE x hex,
      hyx,
      ⟨ix', hix', (hlex.kind_of_ne_nonref (by rw [hkx]; decide)).trans hkx⟩,
      hI.ktr.argOk hay,
      ⟨iy', hiy', hley.1 ▸ hsc⟩,
      hobj,
      hn,
      hoff,
      Code.RRCore.impureTypedInv hb h hpre hk hI hE hER hJ hL hf ho.sset
    ⟩
  | .uset x n y h => fun hpre ht hI hE hER hJ hL hf ho => by
    replace hpre := hpre.2
    simp only [Code.ImpureTypedInv] at ht ⊢
    obtain ⟨hex, hyx, ⟨ix, hix, hkx⟩, hay, ⟨iy, hiy, hsc⟩, hn, hk⟩ := ht
    obtain ⟨ix', hix', hlex⟩ := hI.ktr.get hix
    obtain ⟨iy', hiy', hley⟩ := hI.ktr.get hiy
    exact ⟨
      hE x hex,
      hyx,
      ⟨ix', hix', (hlex.kind_of_ne_nonref (by rw [hkx]; decide)).trans hkx⟩,
      hI.ktr.argOk hay,
      ⟨iy', hiy', hley.1 ▸ hsc⟩,
      hn,
      Code.RRCore.impureTypedInv hb h hpre hk hI hE hER hJ hL hf ho.uset
    ⟩
  | .return x => fun hpre ht hI hE hER hJ hL hf ho => by
    simp only [Code.ImpureTypedInv] at ht ⊢
    obtain ⟨i, hi, hk, hig, hsc⟩ := ht
    obtain ⟨i', hi', hle⟩ := hI.ktr.get hi
    exact ⟨i', hi', hle.kind_ne_token hk, hle.1 ▸ hig, hle.1 ▸ hsc⟩
  | .returnValues args => fun _ ht hI _ _ _ _ _ _ => by
    simp only [Code.ImpureTypedInv] at ht ⊢
    obtain ⟨rl, objs, t, hrl, hpos, hargs, hlen, hobjs, it, hit, hkt, htyt⟩ := ht
    obtain ⟨it', hit', hle⟩ := hI.ktr.get hit
    exact ⟨rl, objs, t, hrl, hpos, hargs, hlen, fun a ha => hI.ktr.argOk (hobjs a ha),
      it', hit', hle.kind_ne_token hkt, hle.1.trans htyt⟩
  | .jmp j as => fun hpre ht hI hE hER hJ hL hf ho => by
    simp only [Code.ImpureTypedInv] at ht ⊢
    obtain ⟨jp, hjp, hsz, hfit, -⟩ := ht
    obtain ⟨jp', hjp', hty⟩ := hJ j jp hjp
    have hlen : jp'.params.size = jp.params.size := by
      have := congrArg List.length hty; simpa using this
    exact ⟨jp', hjp', hlen.trans hsz, hI.ktr.argsFit hfit hty, by simp [hb]⟩
  | .unreach _ => fun hpre ht hI hE hER hJ hL hf ho => by simp only [Code.ImpureTypedInv]

theorem Alts.RRCore.impureTypedInv
    (hb : st.borrows = false)
    {X : VarSet} {R : Resettable} {W : Tokens} {d : FVarId} {alts₁ alts₂ : List (Alt .impure)}
    {JK₁ JK₂ : JPreCtx} {K₁ K₂ : KCtx} {JL : FVarId → FVarId → Prop} {rf : Bool} {tn : Name}
    (h : Alts.RR R W d alts₁ alts₂)
    : Alts.LetValuesNoMemory alts₁
      → Alts.ImpureTypedInv st S R₁ retTy rl? JK₁ K₁ (fun _ => False) d rf alts₁
      → (∀ i, K₂ d = some i → i.kind ≠ .token)
      → (IsObjTy (mkConst tn) → rf = true ∧ K₂.Projectable d) → CInv R W X K₁ K₂ → JTr JK₁ JK₂
      → (∀ j y, JK₂.live j y → JL j y) → AFresh alts₂ K₂ JK₂ → AltsOutFacts JL X tn alts₂
      → Alts.ImpureTypedInv st S R₂ retTy rl? JK₂ K₂ (fun _ => False) d rf alts₂ :=
  match h with
  | .nil => fun _ _ _ _ _ _ _ _ _ => by simp only [Alts.ImpureTypedInv]
  | .ctorAlt info hk ha => fun hpre ht hdt hrf hI hJ hL hf ho => by
    simp only [Alts.ImpureTypedInv] at ht ⊢
    obtain ⟨hkt, hat⟩ := ht
    obtain ⟨hco, hok, hoa⟩ := ho.ctorAlt
    obtain ⟨hfk, hfa⟩ := hf.cons
    refine ⟨?_, Alts.RRCore.impureTypedInv hb ha hpre.2 hat hdt hrf hI hJ hL hfa hoa⟩
    exact Code.RRCore.impureTypedInv hb hk hpre.1 hkt
      (hI.alt hdt (fun hr => (hrf (hco.1 hr).1).2) rf fun hr => (hrf (hco.1 hr).1).1)
      (fun _ h => h)
      (fun _ h => h.elim)
      hJ hL (RFresh.refine hfk rf d info) hok
  | .default hk ha => fun hpre ht hdt hrf hI hJ hL hf ho => by
    simp only [Alts.ImpureTypedInv] at ht ⊢
    obtain ⟨hkt, hat⟩ := ht
    obtain ⟨hok, hoa⟩ := ho.default
    obtain ⟨hfk, hfa⟩ := hf.cons
    exact ⟨
      Code.RRCore.impureTypedInv hb hk hpre.1 hkt hI (fun _ h => h) (fun _ h => h.elim) hJ hL hfk
        hok,
      Alts.RRCore.impureTypedInv hb ha hpre.2 hat hdt hrf hI hJ hL hfa hoa
    ⟩

end

end Transport

/-! ## Declarations -/

/-- The `let`s that `Code.RR` adds or changes do not bind constants. -/
theorem Code.RRCore.constsNotIn
    {X : VarSet} {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure} (h : Code.RR R W c₁ c₂)
    : Code.ConstsNotIn X c₁ → Code.ConstsNotIn X c₂ :=
  h.allH
    (fun _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ _ => trivial)
    (fun _ => trivial)

/-- The targets of the `reset`s of the body are not bound to constants. -/
def Decl.ResetsNotConst (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => ∃ X, Code.ResetsIn X c ∧ Code.ConstsNotIn X c
  | .extern .. => True

/--
Before `inferBorrow`, the output of `insertResetReuse` is typed if its input is, given that the
reset targets and reused tokens are dead afterwards and the reset targets are not constants.
-/
theorem Rel.impureTypedInv
    (hb : st.borrows = false)
    {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) (hpre : Decl.PreRC d₁) (ht : Decl.ImpureTypedInv st S d₁)
    (hco : Decl.CasesOk CasesObjTy d₁) (hrd : Decl.ResetsDead d₂) (hud : Decl.ReusesDead d₂)
    (hnc : Decl.ResetsNotConst d₂)
    : Decl.ImpureTypedInv st S d₂ := by
  have hco₂ := hr.casesOk hco
  have hv := hr.value
  have hty : d₂.type = d₁.type := congrArg (·.type) hr.eq
  have hfr := hr.fresh
  have hps := hr.params
  obtain ⟨hpk, ht⟩ := ht
  refine ⟨hps.knownImpureTy hpk, ?_⟩
  rw [Decl.preRC_iff] at hpre
  unfold Decl.CasesOk Decl.AllH Decl.All Decl.ResetsDead Decl.ReusesDead Decl.ResetsNotConst
      Decl.UniqueBinders Decl.paramIds
    at *
  rcases hv₁ : d₁.value with c₁ | e₁ <;> rcases hv₂ : d₂.value with c₂ | e₂
    <;> simp only [hv₁, hv₂, DeclValue.RR] at hv hpre ht hco₂ hrd hud hnc hfr ⊢
  · obtain ⟨X, hX₁, hX₂⟩ := hnc
    have hnd := List.nodup_append.1 hfr
    rw [hty, hr.name_eq]
    refine Code.RRCore.impureTypedInv hb hv hpre.2 ht ?_
      (fun _ h => h)
      (fun _ h => h.elim)
      (fun _ _ h => by cases h)
      (fun _ _ ⟨_, h, _⟩ => by cases h)
      ⟨hnd.2.1, fun y hy => ?_⟩ ⟨hrd, hud, hX₁, hX₂, hco₂⟩
    · exact CInv.bindParams
        ⟨
          fun _ _ h => (by cases h),
          fun _ _ h => h.elim,
          fun _ _ h => h.elim,
          fun _ _ h => (by cases h)
        ⟩
        hps hnd.1 fun _ _ => rfl
    · exact ⟨by rw [KCtx.bindParams_not_mem fun hm => hnd.2.2 y hm y hy rfl], rfl⟩
  all_goals first | exact hv.elim | trivial

end Lean.Compiler.LCNF.ResetReuseSpec

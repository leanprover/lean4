module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.UnboxResults.Syn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTypedInv
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types
import all Lean.Expr

/-!
Typing invariant preservation for `unboxResults`: from `Code.UR` / `Decl.UR` and
`Decl.ImpureTypedInv ⟨false, false⟩`, proves `Decl.ImpureTypedInv ⟨false, false⟩` on the
transformed declarations.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.UnboxResultsSpec

open Sem InternalizeSpec ImpureType

/-! ## Basic helpers on `ImpureType`, `KCtx`, and `LetValue` -/

theorem isObjTy_tobject : IsObjTy ImpureType.tobject := by
  simp [IsObjTy, ImpureType.tobject]

theorem not_isIgnoredTy_tobject : ¬ IsIgnoredTy ImpureType.tobject := by
  simp [IsIgnoredTy, ImpureType.tobject, ImpureType.erased, ImpureType.void]

theorem not_isIgnoredTy_uint8 : ¬ IsIgnoredTy ImpureType.uint8 := by
  simp [IsIgnoredTy, ImpureType.uint8, ImpureType.erased, ImpureType.void]

theorem not_isIgnoredTy_mkConst_uint8 : ¬ IsIgnoredTy (mkConst ``UInt8) := by
  simpa [mkConst, ImpureType.uint8] using not_isIgnoredTy_uint8

theorem scalarTy_tobject : ScalarTy.ofExpr? ImpureType.tobject = none := by
  simp [ScalarTy.ofExpr?, ImpureType.tobject]

theorem scalarTy_uint8 : ScalarTy.ofExpr? ImpureType.uint8 = some .uint8 := by
  simp [ScalarTy.ofExpr?, ImpureType.uint8]

theorem scalarTy_mkConst_uint8 : ScalarTy.ofExpr? (mkConst ``UInt8) = some .uint8 := by
  simpa [mkConst, ImpureType.uint8] using scalarTy_uint8

theorem scalarsAgree_tobject (t : Expr) : ScalarsAgree ImpureType.tobject t := by
  intro t₁ _ h1 _
  rw [scalarTy_tobject] at h1
  cases h1

theorem casesTyAgree_tobject (t : Expr) : CasesTyAgree ImpureType.tobject t :=
  ⟨scalarsAgree_tobject t, fun _ => isObjTy_tobject⟩

theorem casesTyAgree_uint8 : CasesTyAgree ImpureType.uint8 (mkConst ``UInt8) := by
  refine ⟨fun t₁ t₂ h1 h2 => ?_, fun hobj => ?_⟩
  · rw [scalarTy_uint8] at h1; rw [scalarTy_mkConst_uint8] at h2
    cases h1; cases h2; rfl
  · simp [IsObjTy, mkConst, ImpureType.object, ImpureType.tobject, ImpureType.tagged,
      ImpureType.void, ImpureType.erased] at hobj

theorem tobject_ne_erased : ImpureType.tobject ≠ ImpureType.erased := by
  simp [ImpureType.tobject, ImpureType.erased]

theorem tobject_ne_uint8 : ImpureType.tobject ≠ ImpureType.uint8 := by
  simp [ImpureType.tobject, ImpureType.uint8]

theorem tobject_isPossibleRef : ImpureType.tobject.isPossibleRef = true := by
  simp [Lean.Expr.isPossibleRef, ImpureType.tobject]

theorem uint8_isPossibleRef : ImpureType.uint8.isPossibleRef = false := by
  simp [Lean.Expr.isPossibleRef, ImpureType.uint8]

theorem KCtx.bindParams_none {K : KCtx} {ps : List (Param .impure)} {x : FVarId}
    (hx : x ∉ ps.map (·.fvarId)) : K.bindParams ps x = K x := by
  induction ps generalizing K with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [KCtx.bindParams, ih hx.2]
    simp [KCtx.bind, KCtx.set, hx.1]

theorem KCtx.bindParams_mem {K : KCtx} {ps : List (Param .impure)}
    (hnd : (ps.map (·.fvarId)).Nodup) {p : Param .impure} (hp : p ∈ ps)
    : K.bindParams ps p.fvarId = some {
        kind := if p.type.isPossibleRef then .obj else .nonref
        ty := p.type
        ctor? := none
        unowned := p.borrow
      } := by
  induction ps generalizing K with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hp with rfl | hmem
    · rw [KCtx.bindParams, KCtx.bindParams_none hnd.1]
      simp [KCtx.bind, KCtx.set]
    · exact ih hnd.2 hmem

theorem KCtx.bindParams_dom {K : KCtx} {ps : List (Param .impure)} {y : FVarId}
    (h : K.bindParams ps y ≠ none) : K y ≠ none ∨ y ∈ ps.map (·.fvarId) := by
  by_cases hm : y ∈ ps.map (·.fvarId)
  · exact .inr hm
  · rw [KCtx.bindParams_none hm] at h; exact .inl h

theorem KCtx.refine_nonref {K : KCtx} {x : FVarId} {i : KInfo}
    (hx : K x = some i) (hk : i.kind = .nonref) (info : CtorInfo)
    : K.refine x info = K := by
  unfold KCtx.refine
  rw [hx]; dsimp only; rw [hk]

theorem KCtx.refine_ne {K : KCtx} {x y : FVarId} (hne : y ≠ x) (info : CtorInfo)
    : K.refine x info y = K y := by
  unfold KCtx.refine
  cases K x with
  | none => rfl
  | some i =>
    dsimp only
    cases i.kind <;> simp [KCtx.set, hne]

theorem KCtx.refine_some {K : KCtx} {x : FVarId} {i : KInfo} (hx : K x = some i) (info : CtorInfo)
    : ∃ i', K.refine x info x = some i' ∧ i'.ty = i.ty
        ∧ i'.kind = (match i.kind with | .nonref => .nonref | k => if info.isRef then k else .nonref) := by
  unfold KCtx.refine
  rw [hx]; dsimp only
  cases hk : i.kind with
  | nonref => exact ⟨i, hx, rfl, hk⟩
  | obj =>
    exact ⟨{ i with kind := if info.isRef then .obj else .nonref, ctor? := i.ctor?.or (some info) },
      by simp [KCtx.set], rfl, rfl⟩
  | persistent =>
    exact ⟨{ i with kind := if info.isRef then .persistent else .nonref, ctor? := i.ctor?.or (some info) },
      by simp [KCtx.set], rfl, rfl⟩
  | token =>
    exact ⟨{ i with kind := if info.isRef then .token else .nonref, ctor? := i.ctor?.or (some info) },
      by simp [KCtx.set], rfl, rfl⟩

theorem KCtx.refine_dom {K : KCtx} {x y : FVarId} {info : CtorInfo}
    : K.refine x info y ≠ none ↔ K y ≠ none := by
  unfold KCtx.refine
  cases hx : K x with
  | none => rfl
  | some i =>
    dsimp only
    cases hk : i.kind with
    | nonref => rfl
    | obj | persistent | token =>
      dsimp only [KCtx.set]
      by_cases hy : y = x
      · subst hy; simp [hx]
      · simp [hy]

theorem letValue_effTy_subst (S : Sigs) (ty : Expr) (σ : FVarId → FVarId) (v : LetValue .impure)
    : LetValue.effTy S ty (substLetValue σ v) = LetValue.effTy S ty v := by
  cases v with
  | proj _ _ _ h | const _ _ _ h => nomatch h
  | lit l => cases l <;> rfl
  | _ => rfl

theorem letValue_rcKind_subst (σ : FVarId → FVarId) (v : LetValue .impure)
    : LetValue.rcKind (substLetValue σ v) = LetValue.rcKind v := by
  cases v with
  | proj _ _ _ h | const _ _ _ h => nomatch h
  | fap f args h =>
    cases args with
    | mk l => cases l <;> simp [substLetValue, LetValue.rcKind]
  | _ => rfl

theorem letValue_ctor?_subst (σ : FVarId → FVarId) (v : LetValue .impure)
    : LetValue.ctor? (substLetValue σ v) = LetValue.ctor? v := by
  cases v with
  | proj _ _ _ h | const _ _ _ h => nomatch h
  | _ => rfl

theorem fapDerivedArgs?_map (f : Name) (σ : FVarId → FVarId) (as : Array (Arg .impure))
    : (fapDerivedArgs? f (as.map (substArg σ))).isSome = (fapDerivedArgs? f as).isSome := by
  simp only [fapDerivedArgs?, Option.isSome_map]

mutual

theorem resetTarget_false_of_noMemory (x : FVarId) : ∀ {c : Code .impure},
    Code.NoRC c → Code.LetValuesNoMemory c → ¬ Code.ResetTarget c x
  | .let decl k, hrc, hnm => by
    rintro (⟨n, h, hv⟩ | hk)
    · have := hnm.1; simp [Head.LetValuesNoMemory, hv, LetValue.NoMemory] at this
    · exact resetTarget_false_of_noMemory x hrc.2 hnm.2 hk
  | .letValues _ _ _ k _, hrc, hnm => resetTarget_false_of_noMemory x (c := k) hrc.2 hnm.2
  | .jp ⟨_, _, _, _, b⟩ k, hrc, hnm => by
    rintro (hb | hk)
    · exact resetTarget_false_of_noMemory x hrc.2.1 hnm.2.1 hb
    · exact resetTarget_false_of_noMemory x hrc.2.2 hnm.2.2 hk
  | .cases ⟨_, _, _, ⟨alts⟩⟩, hrc, hnm =>
    alts_resetTarget_false_of_noMemory x hrc.2 hnm.2
  | .uset _ _ _ k _, hrc, hnm | .sset _ _ _ _ _ k _, hrc, hnm =>
    resetTarget_false_of_noMemory x (c := k) hrc.2 hnm.2
  | .oset .., hrc, _ | .setTag .., hrc, _ | .inc .., hrc, _
  | .dec .., hrc, _ | .del .., hrc, _ => hrc.1.elim
  | .fun .., hrc, _ => hrc.elim
  | .jmp .., _, _ | .return .., _, _ | .returnValues .., _, _ | .unreach .., _, _ => id

theorem alts_resetTarget_false_of_noMemory (x : FVarId) : ∀ {alts : List (Alt .impure)},
    Alts.AllH Head.NoRC alts → Alts.AllH Head.LetValuesNoMemory alts → ¬ Alts.ResetTarget alts x
  | [], _, _ => id
  | .ctorAlt _ k _ :: alts, hrc, hnm => by
    rintro (hk | ha)
    · exact resetTarget_false_of_noMemory x hrc.1 hnm.1 hk
    · exact alts_resetTarget_false_of_noMemory x hrc.2 hnm.2 ha
  | .default k :: alts, hrc, hnm => by
    rintro (hk | ha)
    · exact resetTarget_false_of_noMemory x hrc.1 hnm.1 hk
    · exact alts_resetTarget_false_of_noMemory x hrc.2 hnm.2 ha
  | .alt _ _ _ h :: _, _, _ => nomatch h

end

theorem resultLayout_types_getElem_obj (rl : ResultLayout) {i : Nat} (hi : i < rl.numObjs)
    : rl.types[i]'(by rw [resultLayout_types_size]; omega) = ImpureType.tobject := by
  simp only [ResultLayout.types]
  rw [Array.getElem_push_lt (by simp; omega)]
  simp

theorem resultLayout_types_getElem_tag (rl : ResultLayout)
    : rl.types[rl.numObjs]'(by rw [resultLayout_types_size]; omega) = ImpureType.uint8 := by
  simp only [ResultLayout.types]
  have hsz : (Array.replicate rl.numObjs ImpureType.tobject).size = rl.numObjs := Array.size_replicate
  simpa [hsz] using Array.getElem_push_eq (xs := Array.replicate rl.numObjs ImpureType.tobject) (x := ImpureType.uint8)

/-! ## Context relations `JRel` and `KRel` -/

/-- Join-point context relation: same domain and same parameter arrays (liveness is unused when `borrows = false`). -/
def JRel (JK JK' : JPreCtx) : Prop :=
  (∀ j, JK' j = none ↔ JK j = none)
  ∧ (∀ j jp, JK j = some jp → ∃ jp', JK' j = some jp' ∧ jp'.params = jp.params)

theorem JRel.set {JK JK' : JPreCtx} (h : JRel JK JK') (j : FVarId) (ps : Array (Param .impure))
    (live live' : FVarId → Prop)
    : JRel (JK.set j ⟨ps, live⟩) (JK'.set j ⟨ps, live'⟩) := by
  refine ⟨fun j' => ?_, fun j' jp hj => ?_⟩
  · by_cases he : j' = j
    · subst he; simp [JPreCtx.set]
    · simp [JPreCtx.set, he, h.1 j']
  · by_cases he : j' = j
    · subst he; simp only [JPreCtx.set, ↓reduceIte, Option.some.injEq] at hj ⊢
      subst hj; exact ⟨_, rfl, rfl⟩
    · simp only [JPreCtx.set, he, ↓reduceIte] at hj ⊢
      exact h.2 j' jp hj

/--
Typing context relation between `K` (original) and `K'` (transformed) at generator state `g`:
- Every `res r = some (rl, ps)` has `ps[i]` (`i < rl.numObjs`) typed as `tobject` (not token) in `GenRange g₀ g`,
  and `ps.back!` typed as `uint8` (`.nonref`) in `GenRange g₀ g`.
- Every `x` with `res x = none`:
  - if `σ x = x`, `K' x` agrees with `K x` on `kind` and `ty`;
  - if `σ x ≠ x` (projection-dropped), `σ x` is in `GenRange g₀ g` and typed as `tobject` (not token) in `K'`.
- `K` only binds variables outside `GenFrom g₀`, and `K'` only binds variables in `dom K ∪ GenRange g₀ g`.
-/
structure KRel (g₀ g : NameGenerator) (res : ResMap) (σ : FVarId → FVarId) (K K' : KCtx) : Prop where
  resOk : ∀ r rl ps, res r = some (rl, ps) →
    ps.size = rl.numObjs + 1
    ∧ (∀ i, i < rl.numObjs → ∃ hp : i < ps.size,
        GenRange g₀ g (ps[i]'hp).fvarId ∧
        ∃ i', K' (ps[i]'hp).fvarId = some i' ∧ i'.kind ≠ .token ∧ i'.ty = ImpureType.tobject)
    ∧ (GenRange g₀ g ps.back!.fvarId ∧
        ∃ i', K' ps.back!.fvarId = some i' ∧ i'.kind = .nonref ∧ i'.ty = ImpureType.uint8)
  varEq : ∀ x, res x = none → σ x = x →
    ∀ i₀, K x = some i₀ → ∃ i', K' x = some i' ∧ i'.kind = i₀.kind ∧ i'.ty = i₀.ty
  varSub : ∀ x, res x = none → σ x ≠ x →
    GenRange g₀ g (σ x) ∧ ∃ i', K' (σ x) = some i' ∧ i'.kind ≠ .token ∧ i'.ty = ImpureType.tobject
  kFresh : ∀ y, K y ≠ none → ¬ GenFrom g₀ y
  domSub : ∀ y, K' y ≠ none → K y ≠ none ∨ GenRange g₀ g y

theorem KRel.mono {g₀ g₁ g₂ : NameGenerator} {res : ResMap} {σ : FVarId → FVarId} {K K' : KCtx}
    (h : KRel g₀ g₁ res σ K K') (hle : g₁.idx ≤ g₂.idx) : KRel g₀ g₂ res σ K K' where
  resOk r rl ps hr := by
    obtain ⟨hsz, hi, hgr_b, hb⟩ := h.resOk r rl ps hr
    exact ⟨hsz, fun i hilt => let ⟨hp, hgr, hi'⟩ := hi i hilt; ⟨hp, hgr.le hle, hi'⟩,
      hgr_b.le hle, hb⟩
  varEq := h.varEq
  varSub x hr hne := let ⟨hgr, hi'⟩ := h.varSub x hr hne; ⟨hgr.le hle, hi'⟩
  kFresh := h.kFresh
  domSub y hy := (h.domSub y hy).imp_right (fun hgr => hgr.le hle)

theorem KRel.argOk {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId} {K K' : KCtx}
    (h : KRel g₀ g res σ K K') {a : Arg .impure}
    (hno : ∀ x, a = .fvar x → res x = none) (hok : K.ArgOk a)
    : K'.ArgOk (substArg σ a) := by
  cases a with
  | erased => trivial
  | type _ hh => nomatch hh
  | fvar x =>
    simp only [substArg, KCtx.ArgOk] at hok ⊢
    obtain ⟨i₀, hkx, hnt, hne⟩ := hok
    have hrx := hno x rfl
    by_cases hσ : σ x = x
    · rw [hσ]
      obtain ⟨i', hkx', hke, hte⟩ := h.varEq x hrx hσ i₀ hkx
      exact ⟨i', hkx', hke ▸ hnt, hte ▸ hne⟩
    · obtain ⟨_, i', hkx', hnt', hte'⟩ := h.varSub x hrx hσ
      exact ⟨i', hkx', hnt', hte' ▸ tobject_ne_erased⟩

theorem KRel.argFits {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId} {K K' : KCtx}
    (h : KRel g₀ g res σ K K') {a : Arg .impure} {ty : Expr}
    (hno : ∀ x, a = .fvar x → res x = none) (hfit : K.ArgFits a ty)
    : K'.ArgFits (substArg σ a) ty := by
  cases a with
  | erased => exact hfit
  | type _ hh => nomatch hh
  | fvar x =>
    simp only [substArg, KCtx.ArgFits] at hfit ⊢
    obtain ⟨i₀, hkx, hnt, hign, hsa, hobj⟩ := hfit
    have hrx := hno x rfl
    by_cases hσ : σ x = x
    · rw [hσ]
      obtain ⟨i', hkx', hke, hte⟩ := h.varEq x hrx hσ i₀ hkx
      exact ⟨i', hkx', hke ▸ hnt, hte ▸ hign, hte ▸ hsa, hte ▸ hobj⟩
    · obtain ⟨_, i', hkx', hnt', hte'⟩ := h.varSub x hrx hσ
      refine ⟨i', hkx', hnt', fun hi => absurd (hte' ▸ hi) not_isIgnoredTy_tobject,
        hte' ▸ scalarsAgree_tobject ty, fun _ => hte' ▸ isObjTy_tobject⟩

theorem KRel.argsFit {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId} {K K' : KCtx}
    (h : KRel g₀ g res σ K K')
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      (∀ x, Arg.fvar x ∈ as → res x = none) →
      K.ArgsFit ps as →
      K'.ArgsFit ps (as.map (substArg σ))
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | _ :: ps, a :: as, hno, ⟨h1, h2⟩ =>
    ⟨h.argFits (fun x hx => hno x (by rw [← hx]; exact List.mem_cons_self)) h1,
     h.argsFit (fun x hx => hno x (List.mem_cons_of_mem _ hx)) h2⟩

theorem KRel.projectable {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId} {K K' : KCtx}
    (h : KRel g₀ g res σ K K') {y : FVarId} (hno : res y = none) (hp : K.Projectable y)
    : K'.Projectable (σ y) := by
  obtain ⟨i₀, hky, hnt, hobj, hnign⟩ := hp
  by_cases hσ : σ y = y
  · rw [hσ]
    obtain ⟨i', hky', hke, hte⟩ := h.varEq y hno hσ i₀ hky
    exact ⟨i', hky', hke ▸ hnt, hte ▸ hobj, hte ▸ hnign⟩
  · obtain ⟨_, i', hky', hnt', hte'⟩ := h.varSub y hno hσ
    exact ⟨i', hky', hnt', hte' ▸ isObjTy_tobject, hte' ▸ not_isIgnoredTy_tobject⟩

theorem KRel.letValue_impureTypedInv
    {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId} {S : Sigs} {K K' : KCtx}
    (h : KRel g₀ g res σ K K') {ty : Expr} {v : LetValue .impure}
    (hnm : LetValue.NoMemory v)
    (hno : ∀ x, LetValue.fv v x → res x = none)
    (hv : LetValue.ImpureTypedInv ⟨false, false⟩ S K ty v)
    : LetValue.ImpureTypedInv ⟨false, false⟩ S K' ty (substLetValue σ v) := by
  cases v with
  | lit _ | erased => exact hv
  | ctor info as hh =>
    refine ⟨hv.1, fun a ha => ?_, hv.2.2⟩
    simp only [Array.toList_map, List.mem_map] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    exact h.argOk (fun x hx => hno x (Array.mem_def.2 (hx ▸ ha₀))) (hv.2.1 a₀ ha₀)
  | oproj i y hh =>
    exact ⟨hv.1, h.projectable (hno y rfl) hv.2.1, hv.2.2⟩
  | uproj i y hh =>
    exact ⟨hv.1, h.projectable (hno y rfl) hv.2.1, hv.2.2⟩
  | sproj n off y hh =>
    exact ⟨hv.1, h.projectable (hno y rfl) hv.2.1, hv.2.2⟩
  | fap f as hh =>
    obtain ⟨hbd, hret, hne, hder, ps, hps, hsz, hfit⟩ := hv
    refine ⟨hbd, hret, fun hem => hne (by simpa using hem),
      fun hd => by rw [fapDerivedArgs?_map]; exact hder hd,
      ps, hps, by simpa using hsz, ?_⟩
    rw [Array.toList_map]
    exact h.argsFit (fun x hx => hno x (Array.mem_def.2 hx)) hfit
  | pap f as hh =>
    intro a ha
    simp only [Array.toList_map, List.mem_map] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    exact h.argOk (fun x hx => hno x (Array.mem_def.2 (hx ▸ ha₀))) (hv a₀ ha₀)
  | fvar f as =>
    obtain ⟨hokf, ⟨i₀, hkf, hobj⟩, hokas⟩ := hv
    refine ⟨h.argOk (fun x hx => by cases hx; exact hno f (.inl rfl)) hokf, ?_, fun a ha => ?_⟩
    · by_cases hσ : σ f = f
      · rw [hσ]
        obtain ⟨i', hkf', _, hte⟩ := h.varEq f (hno f (.inl rfl)) hσ i₀ hkf
        exact ⟨i', hkf', hte ▸ hobj⟩
      · obtain ⟨_, i', hkf', _, hte'⟩ := h.varSub f (hno f (.inl rfl)) hσ
        exact ⟨i', hkf', hte' ▸ isObjTy_tobject⟩
    · simp only [Array.toList_map, List.mem_map] at ha
      obtain ⟨a₀, ha₀, rfl⟩ := ha
      exact h.argOk (fun x hx => hno x (.inr (Array.mem_def.2 (hx ▸ ha₀)))) (hokas a₀ ha₀)
  | reset _ _ _ | reuse _ _ _ _ _ | box _ _ _ | unbox _ _ | isShared _ _ => exact hnm.elim
  | proj _ _ _ hh | const _ _ _ hh => nomatch hh

theorem KRel.k'_none_of_fresh_gen {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId}
    {K K' : KCtx} (h : KRel g₀ g res σ K K') {y : FVarId}
    (hle : NGLe g₀ g) (hy : GenFrom g y) : K' y = none := by
  cases hky : K' y with
  | none => rfl
  | some _ =>
    exfalso
    rcases h.domSub y (by simp [hky]) with hk | hgr
    · exact h.kFresh y hk (hy.mono hle)
    · exact hgr.not_genFrom hy (Nat.le_refl _)

theorem KRel.k'_none_of_k_none {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId}
    {K K' : KCtx} (h : KRel g₀ g res σ K K') {y : FVarId}
    (hky : K y = none) (hng : ¬ GenFrom g₀ y) : K' y = none := by
  cases hky' : K' y with
  | none => rfl
  | some _ =>
    exfalso
    rcases h.domSub y (by simp [hky']) with hk | hgr
    · exact hk hky
    · exact hng hgr.genFrom

theorem KRel.bind_both {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId}
    {K K' : KCtx} (h : KRel g₀ g res σ K K')
    {x : FVarId} (hng : ¬ GenFrom g₀ x) (hσx : σ x = x)
    (ty : Expr) (kind : RcKind) (ctor? : Option CtorInfo) (u u' : Prop)
    : KRel g₀ g res σ (K.bind x ty kind ctor? u) (K'.bind x ty kind ctor? u') where
  resOk r rl ps hr := by
    obtain ⟨hsz, hi, hgr_b, ib, hkb, hkb_k, hkb_t⟩ := h.resOk r rl ps hr
    refine ⟨hsz, fun i hilt => ?_, hgr_b, ib, ?_, hkb_k, hkb_t⟩
    · obtain ⟨hp, hgr, i', hki', hnt, hty⟩ := hi i hilt
      have hne : (ps[i]'hp).fvarId ≠ x := fun he => hng (he ▸ hgr.genFrom)
      exact ⟨hp, hgr, i', by simp [KCtx.bind, KCtx.set, hne, hki'], hnt, hty⟩
    · have hne : ps.back!.fvarId ≠ x := fun he => hng (he ▸ hgr_b.genFrom)
      simp [KCtx.bind, KCtx.set, hne, hkb]
  varEq y hry hσy i₀ hky := by
    by_cases he : y = x
    · subst he
      simp only [KCtx.bind, KCtx.set, ↓reduceIte, Option.some.injEq] at hky ⊢
      subst hky
      exact ⟨_, rfl, rfl, rfl⟩
    · simp only [KCtx.bind, KCtx.set, he, ↓reduceIte] at hky ⊢
      exact h.varEq y hry hσy i₀ hky
  varSub y hry hσy := by
    obtain ⟨hgr, i', hki', hnt, hty⟩ := h.varSub y hry hσy
    have hne : σ y ≠ x := fun he => hng (he ▸ hgr.genFrom)
    exact ⟨hgr, i', by simp [KCtx.bind, KCtx.set, hne, hki'], hnt, hty⟩
  kFresh y hy := by
    by_cases he : y = x
    · exact he ▸ hng
    · simp only [KCtx.bind, KCtx.set, he, ↓reduceIte] at hy
      exact h.kFresh y hy
  domSub y hy := by
    by_cases he : y = x
    · subst he; exact .inl (by simp [KCtx.bind, KCtx.set])
    · simp only [KCtx.bind, KCtx.set, he, ↓reduceIte] at hy ⊢
      exact h.domSub y hy

theorem KRel.bindParams_both {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId}
    {K K' : KCtx} (h : KRel g₀ g res σ K K')
    {ps : List (Param .impure)}
    (hng : ∀ p ∈ ps, ¬ GenFrom g₀ p.fvarId)
    (hσ : ∀ p ∈ ps, σ p.fvarId = p.fvarId)
    : KRel g₀ g res σ (K.bindParams ps) (K'.bindParams ps) := by
  induction ps generalizing K K' with
  | nil => exact h
  | cons p ps ih =>
    exact ih
      (h.bind_both (hng p List.mem_cons_self) (hσ p List.mem_cons_self) p.type .obj none p.borrow p.borrow)
      (fun q hq => hng q (List.mem_cons_of_mem _ hq))
      (fun q hq => hσ q (List.mem_cons_of_mem _ hq))

theorem KRel.refine_left_res {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId}
    {K K' : KCtx} (h : KRel g₀ g res σ K K') {d : FVarId} {rl : ResultLayout}
    {ps : Array (Param .impure)} (hres_d : res d = some (rl, ps)) (info : CtorInfo)
    : KRel g₀ g res σ (K.refine d info) K' where
  resOk := h.resOk
  varEq x hrx hσx i₀ hkx := by
    have hne : x ≠ d := fun he => by rw [he, hres_d] at hrx; cases hrx
    rw [KCtx.refine_ne hne info] at hkx
    exact h.varEq x hrx hσx i₀ hkx
  varSub := h.varSub
  kFresh y hy := h.kFresh y (KCtx.refine_dom.1 hy)
  domSub y hy := (h.domSub y hy).imp_left KCtx.refine_dom.2

theorem KRel.refine_both_eq {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId}
    {K K' : KCtx} (h : KRel g₀ g res σ K K') {d : FVarId} {id₀ : KInfo}
    (hkd : K d = some id₀) (hres_d : res d = none) (hσd : σ d = d) (info : CtorInfo)
    : KRel g₀ g res σ (K.refine d info) (K'.refine d info) where
  resOk r rl ps hr := by
    have hd_ng : ¬ GenFrom g₀ d := h.kFresh d (by simp [hkd])
    obtain ⟨hsz, hi, hgr_b, ib, hkb, hkb_k, hkb_t⟩ := h.resOk r rl ps hr
    refine ⟨hsz, fun i hilt => ?_, hgr_b, ib, ?_, hkb_k, hkb_t⟩
    · obtain ⟨hp, hgr, i', hki', hnt, hty⟩ := hi i hilt
      have hne : (ps[i]'hp).fvarId ≠ d := fun he => hd_ng (he ▸ hgr.genFrom)
      exact ⟨hp, hgr, i', by rw [KCtx.refine_ne hne]; exact hki', hnt, hty⟩
    · have hne : ps.back!.fvarId ≠ d := fun he => hd_ng (he ▸ hgr_b.genFrom)
      rw [KCtx.refine_ne hne]; exact hkb
  varEq x hrx hσx i₀ hkx := by
    by_cases he : x = d
    · subst he
      obtain ⟨id', hkd', hke, hte⟩ := h.varEq x hres_d hσd id₀ hkd
      obtain ⟨i₁, hk₁, ht₁, hk₁_eq⟩ := KCtx.refine_some hkd info
      obtain ⟨i₂, hk₂, ht₂, hk₂_eq⟩ := KCtx.refine_some hkd' info
      rw [hk₁] at hkx; cases hkx
      exact ⟨i₂, hk₂, by rw [hk₂_eq, hk₁_eq, hke], by rw [ht₂, ht₁, hte]⟩
    · rw [KCtx.refine_ne he] at hkx ⊢
      exact h.varEq x hrx hσx i₀ hkx
  varSub x hrx hσx := by
    have hd_ng : ¬ GenFrom g₀ d := h.kFresh d (by simp [hkd])
    obtain ⟨hgr, i', hki', hnt, hty⟩ := h.varSub x hrx hσx
    have hne : σ x ≠ d := fun he => hd_ng (he ▸ hgr.genFrom)
    exact ⟨hgr, i', by rw [KCtx.refine_ne hne]; exact hki', hnt, hty⟩
  kFresh y hy := h.kFresh y (KCtx.refine_dom.1 hy)
  domSub y hy := (h.domSub y (KCtx.refine_dom.1 hy)).imp_left KCtx.refine_dom.2

theorem KRel.refine_both_sub {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId}
    {K K' : KCtx} (h : KRel g₀ g res σ K K') {d : FVarId}
    (hres_d : res d = none) (hσd : σ d ≠ d) (rf rf' : Bool) (info : CtorInfo)
    : KRel g₀ g res σ (if rf then K.refine d info else K) (if rf' then K'.refine (σ d) info else K') := by
  obtain ⟨hgr_d, id', hkd', hnt_d, hty_d⟩ := h.varSub d hres_d hσd
  have hrf_left : ∀ y, (if rf then K.refine d info else K) y ≠ none ↔ K y ≠ none := fun y => by
    cases rf <;> simp [KCtx.refine_dom]
  have hrf_right : ∀ y, (if rf' then K'.refine (σ d) info else K') y ≠ none ↔ K' y ≠ none := fun y => by
    cases rf' <;> simp [KCtx.refine_dom]
  have hrf_tobj : ∀ y i', K' y = some i' → i'.kind ≠ .token → i'.ty = ImpureType.tobject →
      ∃ i'', (if rf' then K'.refine (σ d) info else K') y = some i'' ∧ i''.kind ≠ .token ∧ i''.ty = ImpureType.tobject := by
    intro y i' hky hnt hty
    cases rf'
    · exact ⟨i', hky, hnt, hty⟩
    · simp only [↓reduceIte]
      by_cases he : y = σ d
      · subst he
        obtain ⟨i'', hk'', hty'', hk''_eq⟩ := KCtx.refine_some hky info
        refine ⟨i'', hk'', ?_, hty''.trans hty⟩
        rw [hk''_eq]
        cases hk : i'.kind with
        | nonref => simp
        | obj | persistent => cases info.isRef <;> simp
        | token => exact absurd hk hnt
      · rw [KCtx.refine_ne he]; exact ⟨i', hky, hnt, hty⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r rl ps hr
    obtain ⟨hsz, hi, hgr_b, ib, hkb, hkb_k, hkb_t⟩ := h.resOk r rl ps hr
    refine ⟨hsz, fun i hilt => ?_, hgr_b, ib, ?_, hkb_k, hkb_t⟩
    · obtain ⟨hp, hgr, i', hki', hnt, hty⟩ := hi i hilt
      exact ⟨hp, hgr, hrf_tobj _ i' hki' hnt hty⟩
    · have hne : ps.back!.fvarId ≠ σ d := fun he => by
        rw [he, hkd'] at hkb; cases hkb; exact tobject_ne_uint8 (hty_d.symm.trans hkb_t)
      cases rf'
      · exact hkb
      · simp only [↓reduceIte]; rw [KCtx.refine_ne hne]; exact hkb
  · intro x hrx hσx i₀ hkx
    have hne_d : x ≠ d := fun he => hσd (he ▸ hσx)
    have hkx₀ : K x = some i₀ := by
      cases rf
      · exact hkx
      · simp only [↓reduceIte] at hkx; rwa [KCtx.refine_ne hne_d] at hkx
    have hne_σd : x ≠ σ d := fun he => h.kFresh x (by simp [hkx₀]) (he ▸ hgr_d.genFrom)
    obtain ⟨i', hkx', hke, hte⟩ := h.varEq x hrx hσx i₀ hkx₀
    refine ⟨i', ?_, hke, hte⟩
    cases rf'
    · exact hkx'
    · simp only [↓reduceIte]; rw [KCtx.refine_ne hne_σd]; exact hkx'
  · intro x hrx hσx
    obtain ⟨hgr, i', hki', hnt, hty⟩ := h.varSub x hrx hσx
    exact ⟨hgr, hrf_tobj _ i' hki' hnt hty⟩
  · intro y hy; exact h.kFresh y ((hrf_left y).1 hy)
  · intro y hy; exact (h.domSub y ((hrf_right y).1 hy)).imp_left (hrf_left y).2

/-! ## Main typing preservation theorem -/

theorem alts_impureTypedInv_zeroCtorSizes
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {d : FVarId} {rf : Bool}
    (hnonref : ∀ info, K.refine d info = K)
    : ∀ {alts : List (Alt .impure)},
      Alts.ImpureTypedInv ⟨false, false⟩ S R retTy rl? JK K E d rf alts →
      Alts.ImpureTypedInv ⟨false, false⟩ S R retTy rl? JK K E d rf (zeroCtorSizes alts)
  | [], _ => trivial
  | .ctorAlt info k hh :: alts, ⟨hk, ha⟩ => by
    refine ⟨?_, alts_impureTypedInv_zeroCtorSizes hnonref ha⟩
    cases rf <;> simp [hnonref] at hk ⊢ <;> exact hk
  | .default k :: alts, ⟨hk, ha⟩ => ⟨hk, alts_impureTypedInv_zeroCtorSizes hnonref ha⟩
  | .alt _ _ _ hh :: _, _ => nomatch hh

/--
Main typing preservation for `Code.UR`: preserves `Code.ImpureTypedInv ⟨false, false⟩` across
`unboxResults`, using `CtorArity`, `ResultLayoutsCtorOk`, `PreRC`, and freshness.
-/
theorem Code.UR.impureTypedInv
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g₀ g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c')
    {S : Sigs} {R R' : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    (hsigs_rl : ∀ f, (S.params f).isSome → S.resultLayout f = rls[f]?)
    (hpos : ∀ (f : Name) (rl : ResultLayout), rls[f]? = some rl → 0 < rl.numObjs)
    (hres_opt : ∀ rl, result? = some rl → rl? = some rl ∧ 0 < rl.numObjs ∧ ∃ (f : Name), rls[f]? = some rl)
    (hle₀ : NGLe g₀ g)
    (hnd : (Code.binders c).Nodup)
    (hng_c : NGFresh g₀ (Code.binders c))
    (hσ_bind : ∀ x ∈ Code.binders c, σ x = x)
    (hpre : Code.NoRC c ∧ Code.LetValuesNoMemory c)
    (hctorArity : Code.CtorArity c)
    (hctorOk : Code.AllH (Head.ResultLayoutsCtorOk rls) c)
    {JK JK' : JPreCtx} {K K' : KCtx} {E E' : FVarId → Prop}
    (hJ : JRel JK JK')
    (hK : KRel g₀ g res σ K K')
    (hE : ∀ x, E x → σ x = x ∧ E' x)
    (hty : Code.ImpureTypedInv ⟨false, false⟩ S R retTy rl? JK K E c)
    : Code.ImpureTypedInv ⟨false, false⟩ S R' retTy rl? JK' K' E' c' := by
  induction h using Code.UR.rec
      (motive_2 := fun res σ g g' as as' _ =>
        NGLe g₀ g →
        (Alts.binders as).Nodup →
        NGFresh g₀ (Alts.binders as) →
        (∀ x ∈ Alts.binders as, σ x = x) →
        (Alts.AllH Head.NoRC as ∧ Alts.AllH Head.LetValuesNoMemory as) →
        Alts.CtorArity as →
        Alts.AllH (Head.ResultLayoutsCtorOk rls) as →
        ∀ {JK JK' : JPreCtx} {K K' : KCtx} {d d' : FVarId} {rf rf' : Bool},
          JRel JK JK' →
          (∀ info, KRel g₀ g res σ (if rf then K.refine d info else K) (if rf' then K'.refine d' info else K')) →
          KRel g₀ g res σ K K' →
          Alts.ImpureTypedInv ⟨false, false⟩ S R retTy rl? JK K (fun _ => False) d rf as →
          Alts.ImpureTypedInv ⟨false, false⟩ S R' retTy rl? JK' K' (fun _ => False) d' rf' as')
      generalizing JK JK' K K' E E' with
  | @ctorRet res σ g g' decl i args k layout tag hh hv hres_eq hret hctor htag_ty htag_val hfr hno =>
    obtain ⟨hrl_eq, hpos_rl, f, hrf⟩ := hres_opt layout hres_eq
    have htag_gr : GenRange g g' tag.fvarId := hfr.genRange List.mem_cons_self
    have hkt_none : K' tag.fvarId = none := hK.k'_none_of_fresh_gen hle₀ htag_gr.genFrom
    obtain ⟨_, _, hlv, _, _, _, _⟩ := hty
    rw [hv] at hlv
    have hargs_len : args.size = layout.numObjs := by
      have h1 := hctorArity.1 i args hh hv
      have ⟨h2, _, _⟩ := hctorOk.1 i args hh hv f layout hrf hctor
      omega
    refine ⟨hkt_none, htag_ty ▸ knownImpureTy_uint8, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htag_ty, htag_val]; rfl
    · intro n y h' heq; rw [htag_val] at heq; cases heq
    · intro w info u as h' heq; rw [htag_val] at heq; cases heq
    · intro _ hrt; exact hrt
    · refine ⟨layout, (args.map (substArg σ)).toList, tag.fvarId, hrl_eq, hpos_rl,
        by simp [Array.toList_push], by simpa using hargs_len, ?_, ?_⟩
      · intro a ha
        simp only [Array.toList_map, List.mem_map] at ha
        obtain ⟨a₀, ha₀, rfl⟩ := ha
        have hok' := hK.argOk (fun x hx => hno x (Array.mem_def.2 (hx ▸ ha₀))) (hlv.2.1 a₀ ha₀)
        cases a₀ with
        | erased => trivial
        | type _ hh' => nomatch hh'
        | fvar x =>
          simp only [substArg, KCtx.ArgOk] at hok' ⊢
          obtain ⟨i', hkx', hnt, hne⟩ := hok'
          have hne_tag : σ x ≠ tag.fvarId := fun he => by rw [he, hkt_none] at hkx'; cases hkx'
          exact ⟨i', by simp [KCtx.bind, KCtx.set, hne_tag, hkx'], hnt, hne⟩
      · refine ⟨⟨if (LetValue.effTy S tag.type tag.value).isPossibleRef then LetValue.rcKind tag.value else .nonref,
            LetValue.effTy S tag.type tag.value, LetValue.ctor? tag.value,
            LetValue.UnownedImpure R' K' tag.fvarId tag.value⟩,
          by simp [KCtx.bind, KCtx.set], ?_, ?_⟩
        · rw [htag_ty, htag_val]; simp [LetValue.effTy, uint8_isPossibleRef]
        · rw [htag_ty, htag_val]; rfl
  | @fapUnbox res σ g g₁ g' decl f args k layout ps k' hh hv hcall hrl hne hobj hps_ty hps_bor hfr hno hk ih =>
    simp only [Code.binders, List.nodup_cons] at hnd
    obtain ⟨_, _, hlv, _, _, _, hty_k⟩ := hty
    rw [hv] at hlv
    obtain ⟨hbd, _, _, _, fps, hfps, hfsz, hfit⟩ := hlv
    have hps_sz : ps.size = layout.numObjs + 1 := by
      have := congrArg List.length hps_ty
      simp only [List.length_map, Array.length_toList] at this
      rw [this, resultLayout_types_size]
    have hps_none : ∀ p ∈ ps.toList, K' p.fvarId = none := fun p hp =>
      hK.k'_none_of_fresh_gen hle₀ (hfr.genRange (List.mem_map_of_mem hp)).genFrom
    have hK' : KRel g₀ g₁ (fun z => if z = decl.fvarId then some (layout, ps) else res z) σ
        (K.bind decl.fvarId (LetValue.effTy S decl.type decl.value) (LetValue.rcKind decl.value)
          (LetValue.ctor? decl.value) (LetValue.UnownedImpure R K decl.fvarId decl.value))
        (K'.bindParams ps.toList) := by
      have hps_not_g : ∀ y, GenRange g₀ g y → y ∉ ps.toList.map (·.fvarId) := fun y hgr hm =>
        hgr.not_genFrom (hfr.genRange hm).genFrom (Nat.le_refl _)
      have hps_not_k : ∀ y, K y ≠ none → y ∉ ps.toList.map (·.fvarId) := fun y hy hm =>
        hK.kFresh y hy ((hfr.genRange hm).genFrom.mono hle₀)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro r rl ps' hr
        by_cases he : r = decl.fvarId
        · subst he
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          have hget_ty : ∀ (j : Nat) (hj : j < ps.size),
              (ps[j]'hj).type = layout.types[j]'(by rw [resultLayout_types_size]; omega) := fun j hj => by
            have h1 : (ps.toList.map (·.type))[j]'(by simp; omega)
                = layout.types.toList[j]'(by simp [resultLayout_types_size]; omega) := by
              simp [hps_ty]
            simpa [Array.getElem_toList] using h1
          refine ⟨hps_sz, fun i hi => ?_, ?_⟩
          · have hp : i < ps.size := by omega
            have hmem : ps[i]'hp ∈ ps.toList := Array.getElem_mem_toList hp
            have hty_i : (ps[i]'hp).type = ImpureType.tobject := by
              rw [hget_ty i hp, resultLayout_types_getElem_obj layout hi]
            refine ⟨hp, (hfr.genRange (List.mem_map_of_mem hmem)).of_le hle₀ (Nat.le_refl _),
              _, KCtx.bindParams_mem hfr.2.2.1 hmem, ?_, hty_i⟩
            simp [hty_i, tobject_isPossibleRef]
          · have hb_pos : ps.back! = ps[layout.numObjs]'(by omega) := by
              simp [Array.back!, hps_sz]
            have hmem : ps.back! ∈ ps.toList := by
              rw [hb_pos]; exact Array.getElem_mem_toList (by omega)
            have hty_b : ps.back!.type = ImpureType.uint8 := by
              rw [hb_pos, hget_ty layout.numObjs (by omega), resultLayout_types_getElem_tag layout]
            refine ⟨(hfr.genRange (List.mem_map_of_mem hmem)).of_le hle₀ (Nat.le_refl _),
              _, KCtx.bindParams_mem hfr.2.2.1 hmem, ?_, hty_b⟩
            simp [hty_b, uint8_isPossibleRef]
        · simp only [he, ↓reduceIte] at hr
          obtain ⟨hsz, hi, hgr_b, ib, hkb, hkb_k, hkb_t⟩ := hK.resOk r rl ps' hr
          refine ⟨hsz, fun i hilt => ?_, hgr_b.le hfr.ngle.2, ib, ?_, hkb_k, hkb_t⟩
          · obtain ⟨hp, hgr, i', hki', hnt, hty'⟩ := hi i hilt
            exact ⟨hp, hgr.le hfr.ngle.2, i',
              by rw [KCtx.bindParams_none (hps_not_g _ hgr)]; exact hki', hnt, hty'⟩
          · rw [KCtx.bindParams_none (hps_not_g _ hgr_b)]; exact hkb
      · intro x hrx hσx i₀ hkx
        have hne_d : x ≠ decl.fvarId := fun he => by simp [he] at hrx
        simp only [hne_d, ↓reduceIte] at hrx
        simp only [KCtx.bind, KCtx.set, hne_d, ↓reduceIte] at hkx
        obtain ⟨i', hkx', hke, hte⟩ := hK.varEq x hrx hσx i₀ hkx
        exact ⟨i', by rw [KCtx.bindParams_none (hps_not_k x (by simp [hkx]))]; exact hkx', hke, hte⟩
      · intro x hrx hσx
        have hne_d : x ≠ decl.fvarId := fun he => by simp [he] at hrx
        simp only [hne_d, ↓reduceIte] at hrx
        obtain ⟨hgr, i', hki', hnt, hty'⟩ := hK.varSub x hrx hσx
        exact ⟨hgr.le hfr.ngle.2, i',
          by rw [KCtx.bindParams_none (hps_not_g _ hgr)]; exact hki', hnt, hty'⟩
      · intro y hy
        by_cases he : y = decl.fvarId
        · exact he ▸ hng_c.not_genFrom List.mem_cons_self
        · simp only [KCtx.bind, KCtx.set, he, ↓reduceIte] at hy
          exact hK.kFresh y hy
      · intro y hy
        rcases KCtx.bindParams_dom hy with hk' | hmem
        · rcases hK.domSub y hk' with hk₀ | hgr
          · by_cases he : y = decl.fvarId
            · subst he; exact .inl (by simp [KCtx.bind, KCtx.set])
            · exact .inl (by simp [KCtx.bind, KCtx.set, he, hk₀])
          · exact .inr (hgr.le hfr.ngle.2)
        · exact .inr ((hfr.genRange hmem).of_le hle₀ (Nat.le_refl _))
    refine ⟨fun p hp => ⟨hps_none p hp, hps_bor p hp, resultLayout_types_known _ p.type (hps_ty ▸ List.mem_map_of_mem hp)⟩,
      hfr.2.2.1, ⟨layout, by rw [hsigs_rl f (by simp [hfps]), hrl], hpos f layout hrl, hps_ty⟩,
      hbd, by simpa using hne, ⟨fps, hfps, by simpa using hfsz, by rw [Array.toList_map]; exact hK.argsFit (fun x hx => hno x (Array.mem_def.2 hx)) hfit⟩,
      ih (hle₀.trans hfr.ngle) hnd.2 (hng_c.sub fun _ hx => List.mem_cons_of_mem _ hx)
        (fun z hz => hσ_bind z (List.mem_cons_of_mem _ hz)) ⟨hpre.1.2, hpre.2.2⟩
        hctorArity.2 hctorOk.2 hJ hK' (fun _ hx => by simp [LetValue.nextExclImpure, hv] at hx) hty_k⟩
  | @oprojDrop res σ g g' decl i x k layout ps k' hh hv hres_x hi hsize hk ih =>
    simp only [Code.binders, List.nodup_cons] at hnd
    have hng_d : ¬ GenFrom g₀ decl.fvarId := hng_c.not_genFrom List.mem_cons_self
    have hK' : KRel g₀ g res (fun z => if z = decl.fvarId then ps[i]!.fvarId else σ z)
        (K.bind decl.fvarId (LetValue.effTy S decl.type decl.value) (LetValue.rcKind decl.value)
          (LetValue.ctor? decl.value) (LetValue.UnownedImpure R K decl.fvarId decl.value))
        K' := by
      obtain ⟨_, hi_res, _⟩ := hK.resOk x layout ps hres_x
      obtain ⟨hp, hgr_i, i', hki', hnt', hty'⟩ := hi_res i hi
      have hpos_i : ps[i]! = ps[i]'hp := getElem!_pos ps i hp
      refine ⟨hK.resOk, ?_, ?_, ?_, ?_⟩
      · intro y hry hσy i₀ hky
        by_cases he : y = decl.fvarId
        · subst he
          simp only [↓reduceIte, hpos_i] at hσy
          exact absurd (hσy ▸ hgr_i.genFrom) hng_d
        · simp only [he, ↓reduceIte] at hσy
          simp only [KCtx.bind, KCtx.set, he, ↓reduceIte] at hky
          exact hK.varEq y hry hσy i₀ hky
      · intro y hry hσy
        by_cases he : y = decl.fvarId
        · subst he; simp only [↓reduceIte, hpos_i]
          exact ⟨hgr_i, i', hki', hnt', hty'⟩
        · simp only [he, ↓reduceIte] at hσy ⊢
          exact hK.varSub y hry hσy
      · intro y hy
        by_cases he : y = decl.fvarId
        · exact he ▸ hng_d
        · simp only [KCtx.bind, KCtx.set, he, ↓reduceIte] at hy
          exact hK.kFresh y hy
      · intro y hy
        rcases hK.domSub y hy with hk₀ | hgr
        · by_cases he : y = decl.fvarId
          · subst he; exact .inl (by simp [KCtx.bind, KCtx.set])
          · exact .inl (by simp [KCtx.bind, KCtx.set, he, hk₀])
        · exact .inr hgr
    exact ih hle₀ hnd.2 (hng_c.sub fun _ hz => List.mem_cons_of_mem _ hz)
      (fun z hz => by
        have hne : z ≠ decl.fvarId := fun he => hnd.1 (he ▸ hz)
        simp only [hne, ↓reduceIte]
        exact hσ_bind z (List.mem_cons_of_mem _ hz))
      ⟨hpre.1.2, hpre.2.2⟩ hctorArity.2 hctorOk.2 hJ hK'
      (fun _ hx => by simp [LetValue.nextExclImpure, hv] at hx) hty.2.2.2.2.2.2
  | @letKeep res σ g g' decl k k' hnc hno hk ih =>
    simp only [Code.binders, List.nodup_cons] at hnd
    have hng_d : ¬ GenFrom g₀ decl.fvarId := hng_c.not_genFrom List.mem_cons_self
    have hσ_d : σ decl.fvarId = decl.fvarId := hσ_bind decl.fvarId List.mem_cons_self
    obtain ⟨hk_none, hkn, hlv, _, _, _, hty_k⟩ := hty
    have hnm_sub : LetValue.NoMemory (substLetValue σ decl.value) := letValue_noMemory_subst σ hpre.2.1
    have hpre_k' := hk.preRC ⟨hpre.1.2, hpre.2.2⟩
    have hK' : KRel g₀ g res σ
        (K.bind decl.fvarId (LetValue.effTy S decl.type decl.value) (LetValue.rcKind decl.value)
          (LetValue.ctor? decl.value) (LetValue.UnownedImpure R K decl.fvarId decl.value))
        (K'.bind decl.fvarId (LetValue.effTy S decl.type (substLetValue σ decl.value))
          (LetValue.rcKind (substLetValue σ decl.value)) (LetValue.ctor? (substLetValue σ decl.value))
          (LetValue.UnownedImpure R' K' decl.fvarId (substLetValue σ decl.value))) := by
      rw [letValue_effTy_subst, letValue_rcKind_subst, letValue_ctor?_subst]
      exact hK.bind_both hng_d hσ_d _ _ _ _ _
    have hE' : ∀ x, LetValue.nextExclImpure E decl.fvarId decl.value x →
        σ x = x ∧ LetValue.nextExclImpure E' decl.fvarId (substLetValue σ decl.value) x := by
      intro x hx
      rcases hx with ⟨rfl, ⟨info, as, hh, hv⟩ | ⟨w, info, u, as, hh, hv⟩⟩ | ⟨n, z, hh, hv, _⟩
      · exact ⟨hσ_d, .inl ⟨rfl, .inl ⟨info, as.map (substArg σ), hh, by simp [hv, substLetValue]⟩⟩⟩
      · have : LetValue.NoMemory decl.value := hpre.2.1; rw [hv] at this; exact this.elim
      · have : LetValue.NoMemory decl.value := hpre.2.1; rw [hv] at this; exact this.elim
    refine ⟨hK.k'_none_of_k_none hk_none hng_d, hkn,
      hK.letValue_impureTypedInv hpre.2.1 hno hlv,
      fun n y hh hv => by dsimp only at hv; rw [hv] at hnm_sub; exact hnm_sub.elim,
      fun w info u as hh hv => by dsimp only at hv; rw [hv] at hnm_sub; exact hnm_sub.elim,
      fun _ => resetTarget_false_of_noMemory decl.fvarId hpre_k'.1 hpre_k'.2,
      ih hle₀ hnd.2 (hng_c.sub fun _ hz => List.mem_cons_of_mem _ hz)
        (fun z hz => hσ_bind z (List.mem_cons_of_mem _ hz)) ⟨hpre.1.2, hpre.2.2⟩
        hctorArity.2 hctorOk.2 hJ hK' hE' hty_k⟩
  | @retUnbox res σ g x layout ps hres_x hret =>
    obtain ⟨hrl_eq, hpos_rl, _, _⟩ := hres_opt layout hret
    obtain ⟨hsz, hi, _, ib, hkb, hkb_k, hkb_t⟩ := hK.resOk x layout ps hres_x
    have hlast : ps.toList = ps.toList.dropLast ++ [ps.back!] := by
      refine List.ext_getElem (by simp [hsz]) fun j hj₁ hj₂ => ?_
      have hj_sz : j < ps.size := by simpa using hj₁
      by_cases hlt : j < ps.size - 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_dropLast]
      · have hjeq : j = ps.size - 1 := by omega
        rw [List.getElem_append_right (by simp; omega)]
        simp [hjeq, Array.back!, Array.getElem_toList, getElem!_pos ps (ps.size - 1) (by omega)]
    have hmap_eq : (ps.map Param.toArg).toList = ps.toList.dropLast.map Param.toArg ++ [.fvar ps.back!.fvarId] := by
      rw [Array.toList_map]
      conv => lhs; rw [hlast]
      rw [List.map_append]
      rfl
    refine ⟨layout, ps.toList.dropLast.map Param.toArg, ps.back!.fvarId, hrl_eq, hpos_rl,
      hmap_eq, by simp [hsz], ?_, ib, hkb, by simp [hkb_k], hkb_t⟩
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
    rw [List.length_dropLast, Array.length_toList] at hidx
    have hilt : idx < layout.numObjs := by omega
    obtain ⟨hp', _, i', hki', hnt', hty'⟩ := hi idx hilt
    have hget : ps.toList.dropLast[idx]'(by simp; omega) = ps[idx]'hp' := by
      rw [List.getElem_dropLast, Array.getElem_toList]
    rw [hget]
    exact ⟨i', hki', hnt', hty' ▸ tobject_ne_erased⟩
  | @retKeep res σ g x hno =>
    obtain ⟨i₀, hkx, hnt, hign, hsa⟩ := hty
    by_cases hσ : σ x = x
    · rw [hσ]
      obtain ⟨i', hkx', hke, hte⟩ := hK.varEq x hno hσ i₀ hkx
      exact ⟨i', hkx', hke ▸ hnt, hte ▸ hign, hte ▸ hsa⟩
    · obtain ⟨_, i', hkx', hnt', hte'⟩ := hK.varSub x hno hσ
      exact ⟨i', hkx', hnt', fun hi => absurd (hte' ▸ hi) not_isIgnoredTy_tobject,
        hte' ▸ scalarsAgree_tobject retTy⟩
  | @casesUnbox res σ g g' tn rt d alts alts' layout ps hres_d hctors halts ih =>
    obtain ⟨_, i₀, hkd, _, _, _, _, halts_ty⟩ := hty
    obtain ⟨_, _, _, ib, hkb, hkb_k, hkb_t⟩ := hK.resOk d layout ps hres_d
    refine ⟨(fun h => nomatch h), ib, hkb, by simp [hkb_k], hkb_t ▸ not_isIgnoredTy_uint8,
      hkb_t ▸ casesTyAgree_uint8, not_isIgnoredTy_mkConst_uint8, ?_⟩
    have hnonref : ∀ info, K'.refine ps.back!.fvarId info = K' :=
      fun info => KCtx.refine_nonref hkb hkb_k info
    refine alts_impureTypedInv_zeroCtorSizes hnonref
      (ih hle₀ hnd hng_c hσ_bind ⟨hpre.1.2, hpre.2.2⟩ hctorArity.2 hctorOk.2 hJ
        (d' := ps.back!.fvarId) (rf' := !CastsDiscr ib.ty ``UInt8)
        (fun info => ?_) hK halts_ty)
    have hr : (if !CastsDiscr ib.ty ``UInt8 then K'.refine ps.back!.fvarId info else K') = K' := by
      cases (!CastsDiscr ib.ty ``UInt8) <;> simp [hnonref]
    rw [hr]
    cases (!CastsDiscr i₀.ty tn)
    · exact hK
    · exact hK.refine_left_res hres_d info
  | @casesKeep res σ g g' tn rt d alts alts' hno halts ih =>
    obtain ⟨_, i₀, hkd, hnt, hnign, hcta, hnign_tn, halts_ty⟩ := hty
    by_cases hσ : σ d = d
    · rw [hσ]
      obtain ⟨i', hkd', hke, hte⟩ := hK.varEq d hno hσ i₀ hkd
      refine ⟨(fun h => nomatch h), i', hkd', hke ▸ hnt, hte ▸ hnign, hte ▸ hcta, hnign_tn, ?_⟩
      refine ih hle₀ hnd hng_c hσ_bind ⟨hpre.1.2, hpre.2.2⟩ hctorArity.2 hctorOk.2 hJ
        (d' := d) (rf' := !CastsDiscr i'.ty tn)
        (fun info => ?_) hK halts_ty
      rw [hte]
      cases (!CastsDiscr i₀.ty tn)
      · exact hK
      · exact hK.refine_both_eq hkd hno hσ info
    · obtain ⟨_, i', hkd', hnt', hte'⟩ := hK.varSub d hno hσ
      refine ⟨(fun h => nomatch h), i', hkd', hnt', hte' ▸ not_isIgnoredTy_tobject,
        hte' ▸ casesTyAgree_tobject (mkConst tn), hnign_tn, ?_⟩
      exact ih hle₀ hnd hng_c hσ_bind ⟨hpre.1.2, hpre.2.2⟩ hctorArity.2 hctorOk.2 hJ
        (d' := σ d) (rf' := !CastsDiscr i'.ty tn)
        (fun info => hK.refine_both_sub hno hσ _ _ info) hK halts_ty
  | @jp res σ g g₁ g' j bn ps ty b b' k k' hb hk ihb ihk =>
    simp only [Code.binders, List.nodup_append, List.nodup_cons] at hnd
    obtain ⟨hj_none, hps_k, hps_nd, hty_b, hty_k⟩ := hty
    have hng_ps : ∀ p ∈ ps.toList, ¬ GenFrom g₀ p.fvarId := fun p hp =>
      hng_c.not_genFrom (by simp [Code.binders, List.mem_map_of_mem hp])
    have hσ_ps : ∀ p ∈ ps.toList, σ p.fvarId = p.fvarId := fun p hp =>
      hσ_bind p.fvarId (by simp [Code.binders, List.mem_map_of_mem hp])
    refine ⟨(hJ.1 j).2 hj_none,
      fun p hp => ⟨hK.k'_none_of_k_none (hps_k p hp).1 (hng_ps p hp), (hps_k p hp).2⟩,
      hps_nd,
      ihb hle₀ hnd.1.2.1 (hng_c.sub fun _ hz => by simp [Code.binders, hz])
        (fun z hz => hσ_bind z (by simp [Code.binders, hz]))
        ⟨hpre.1.2.1, hpre.2.2.1⟩ hctorArity.2.1 hctorOk.2.1
        hJ (hK.bindParams_both hng_ps hσ_ps) (fun _ h => h.elim) hty_b,
      ihk (hle₀.trans hb.ngle) hnd.2.1 (hng_c.sub fun _ hz => by simp [Code.binders, hz])
        (fun z hz => hσ_bind z (by simp [Code.binders, hz]))
        ⟨hpre.1.2.2, hpre.2.2.2⟩ hctorArity.2.2 hctorOk.2.2
        (hJ.set j ps _ _) (hK.mono hb.ngle.2) (fun _ h => h.elim) hty_k⟩
  | @uset res σ g g' x i y k k' hh hx hy hk ih =>
    obtain ⟨hex, hne, ⟨ix, hkx, hxk⟩, hoky, ⟨iy, hky, hsay⟩, hidx, hty_k⟩ := hty
    obtain ⟨hσx, hex'⟩ := hE x hex
    have hne' : σ y ≠ σ x := by
      rw [hσx]
      by_cases hσy : σ y = y
      · rwa [hσy]
      · exact fun he => hK.kFresh x (by simp [hkx]) (he ▸ (hK.varSub y hy hσy).1.genFrom)
    obtain ⟨ix', hkx', hxk', _⟩ := hK.varEq x hx hσx ix hkx
    refine ⟨by rw [hσx]; exact hex', hne', ⟨ix', by rw [hσx]; exact hkx', hxk' ▸ hxk⟩,
      hK.argOk (fun z hz => by cases hz; exact hy) hoky, ?_, hidx,
      ih hle₀ hnd hng_c hσ_bind ⟨hpre.1.2, hpre.2.2⟩ hctorArity.2 hctorOk.2 hJ hK hE hty_k⟩
    by_cases hσy : σ y = y
    · rw [hσy]
      obtain ⟨iy', hky', _, hte⟩ := hK.varEq y hy hσy iy hky
      exact ⟨iy', hky', hte ▸ hsay⟩
    · obtain ⟨_, iy', hky', _, hte'⟩ := hK.varSub y hy hσy
      exact ⟨iy', hky', hte' ▸ scalarsAgree_tobject usize⟩
  | @sset res σ g g' x i o y ty k k' hh hx hy hk ih =>
    obtain ⟨hex, hne, ⟨ix, hkx, hxk⟩, hoky, ⟨iy, hky, hsay⟩, hnobj, hidx, hoff, hty_k⟩ := hty
    obtain ⟨hσx, hex'⟩ := hE x hex
    have hne' : σ y ≠ σ x := by
      rw [hσx]
      by_cases hσy : σ y = y
      · rwa [hσy]
      · exact fun he => hK.kFresh x (by simp [hkx]) (he ▸ (hK.varSub y hy hσy).1.genFrom)
    obtain ⟨ix', hkx', hxk', _⟩ := hK.varEq x hx hσx ix hkx
    refine ⟨by rw [hσx]; exact hex', hne', ⟨ix', by rw [hσx]; exact hkx', hxk' ▸ hxk⟩,
      hK.argOk (fun z hz => by cases hz; exact hy) hoky, ?_, hnobj, hidx, hoff,
      ih hle₀ hnd hng_c hσ_bind ⟨hpre.1.2, hpre.2.2⟩ hctorArity.2 hctorOk.2 hJ hK hE hty_k⟩
    by_cases hσy : σ y = y
    · rw [hσy]
      obtain ⟨iy', hky', _, hte⟩ := hK.varEq y hy hσy iy hky
      exact ⟨iy', hky', hte ▸ hsay⟩
    · obtain ⟨_, iy', hky', _, hte'⟩ := hK.varSub y hy hσy
      exact ⟨iy', hky', hte' ▸ scalarsAgree_tobject ty⟩
  | @jmp res σ g j args hno =>
    obtain ⟨jp, hj, hsz, hfit, _⟩ := hty
    obtain ⟨jp', hj', hp_eq⟩ := hJ.2 j jp hj
    refine ⟨jp', hj', by simpa [hp_eq] using hsz, ?_, fun h => nomatch h⟩
    rw [hp_eq, Array.toList_map]
    exact hK.argsFit (fun x hx => hno x (Array.mem_def.2 hx)) hfit
  | unreach => trivial
  | nil => trivial
  | @ctor res σ g g₁ g' info k k' hh as as' hk has ihk iha =>
    rename_i hleA hndA hngA hσA hpreA hcaA hcoA JK JK' K K' d d' rf rf' hJA hKref hKA htyA
    rw [Alts.binders_cons, Alt.getCode, List.nodup_append] at hndA
    refine ⟨ihk hleA hndA.1 (hngA.sub fun _ hz => by simp [Alts.binders_cons, Alt.getCode, hz])
        (fun z hz => hσA z (by simp [Alts.binders_cons, Alt.getCode, hz]))
        ⟨hpreA.1.1, hpreA.2.1⟩ hcaA.1 hcoA.1 hJA (hKref info) (fun _ h => h.elim) htyA.1,
      iha (hleA.trans hk.ngle) hndA.2.1 (hngA.sub fun _ hz => by simp [Alts.binders_cons, Alt.getCode, hz])
        (fun z hz => hσA z (by simp [Alts.binders_cons, Alt.getCode, hz]))
        ⟨hpreA.1.2, hpreA.2.2⟩ hcaA.2 hcoA.2 hJA
        (fun info' => (hKref info').mono hk.ngle.2) (hKA.mono hk.ngle.2) htyA.2⟩
  | @default res σ g g₁ g' k k' as as' hk has ihk iha =>
    rename_i hleA hndA hngA hσA hpreA hcaA hcoA JK JK' K K' d d' rf rf' hJA hKref hKA htyA
    rw [Alts.binders_cons, Alt.getCode, List.nodup_append] at hndA
    refine ⟨ihk hleA hndA.1 (hngA.sub fun _ hz => by simp [Alts.binders_cons, Alt.getCode, hz])
        (fun z hz => hσA z (by simp [Alts.binders_cons, Alt.getCode, hz]))
        ⟨hpreA.1.1, hpreA.2.1⟩ hcaA.1 hcoA.1 hJA hKA (fun _ h => h.elim) htyA.1,
      iha (hleA.trans hk.ngle) hndA.2.1 (hngA.sub fun _ hz => by simp [Alts.binders_cons, Alt.getCode, hz])
        (fun z hz => hσA z (by simp [Alts.binders_cons, Alt.getCode, hz]))
        ⟨hpreA.1.2, hpreA.2.2⟩ hcaA.2 hcoA.2 hJA
        (fun info' => (hKref info').mono hk.ngle.2) (hKA.mono hk.ngle.2) htyA.2⟩

theorem Decl.UR.impureTypedInv
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d')
    {S : Sigs}
    (hsigs_rl : ∀ f, (S.params f).isSome → S.resultLayout f = rls[f]?)
    (hsigs_d : S.resultLayout d.name = rls[d.name]?)
    (hpos : ∀ (f : Name) (rl : ResultLayout), rls[f]? = some rl → 0 < rl.numObjs)
    (hwf : Decl.WF d) (hng : NGenFresh g d)
    (hpre : Decl.PreRC d) (hca : Decl.CtorArity d) (hco : Decl.ResultLayoutsCtorOk rls d)
    (hty : Decl.ImpureTypedInv ⟨false, false⟩ S d)
    : Decl.ImpureTypedInv ⟨false, false⟩ S d' := by
  refine ⟨h.params_eq ▸ hty.1, ?_⟩
  rcases hd' : d'.value with c' | e'
  · obtain ⟨c, calls, g₁, g₂, hd, hle₁, _, hur⟩ := h.code_right hd'
    have hty_c := hty.2
    rw [hd] at hty_c
    rw [h.type_eq, h.name_eq, h.params_eq]
    have hnd := (hwf.hygienic hd).1
    have hng_c : NGFresh g₁ (Code.binders c) :=
      (NGFresh.sub (L := Decl.vars d) hng fun x hx => by simp [Decl.vars, hd, hx]).mono hle₁
    have hpre_c : Code.NoRC c ∧ Code.LetValuesNoMemory c := by
      rw [Decl.preRC_iff] at hpre; rw [hd] at hpre; exact hpre
    have hca_c : Code.CtorArity c := by
      unfold Decl.CtorArity Decl.AllH Decl.All at hca; rw [hd] at hca; exact hca
    have hco_c : Code.AllH (Head.ResultLayoutsCtorOk rls) c := by
      unfold Decl.ResultLayoutsCtorOk Decl.AllH Decl.All at hco; rw [hd] at hco; exact hco
    have hK₀ : KRel g₁ g₁ (fun _ => none) id
        (KCtx.bindParams (fun _ => none) d.params.toList)
        (KCtx.bindParams (fun _ => none) d.params.toList) := by
      refine ⟨by simp, fun _ _ _ _ hk => ⟨_, hk, rfl, rfl⟩, fun _ _ hne => absurd rfl hne, ?_, fun _ hy => .inl hy⟩
      intro y hy
      rcases KCtx.bindParams_dom hy with h0 | hmem
      · exact absurd rfl h0
      · exact fun hgf => NGFresh.not_genFrom (L := Decl.vars d) hng
          (by simp [Decl.vars, Decl.paramIds, hmem]) (hgf.mono hle₁)
    have hJ₀ : JRel (fun _ => none) (fun _ => none) := ⟨fun _ => Iff.rfl, fun _ _ h => by cases h⟩
    rcases hur with hr | hr
    · exact hr.impureTypedInv hsigs_rl hpos
        (fun rl hrl => ⟨by rw [hsigs_d, hrl], hpos d.name rl hrl, d.name, hrl⟩)
        (NGLe.refl g₁) hnd hng_c (fun _ _ => rfl) hpre_c hca_c hco_c hJ₀ hK₀
        (fun _ hx => hx.elim) hty_c
    · exact hr.impureTypedInv hsigs_rl hpos
        (fun _ hrl => by cases hrl)
        (NGLe.refl g₁) hnd hng_c (fun _ _ => rfl) hpre_c hca_c hco_c hJ₀ hK₀
        (fun _ hx => hx.elim) hty_c
  · trivial

end Lean.Compiler.LCNF.UnboxResultsSpec

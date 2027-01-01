module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Extend
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Lemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Builtins
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Extend
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! `letCtx` preserves `CtxInv`. -/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

def letVI (ctx : Context) (decl : LetDecl .impure) : VarInfo where
  isPossibleRef := decl.type.isPossibleRef
  isDefiniteRef := decl.type.isDefiniteRef
  persistent := decl.value.isPersistent
  idx := ctx.idx
  ctorInfo :=
    match decl.value with
    | .ctor ctorInfo .. => some ctorInfo
    | _ => none

def ctx₁Of (ctx : Context) (x : FVarId) (vi : VarInfo) : Context := {
  ctx with
  varMap := ctx.varMap.insert x vi
  idx := ctx.idx + 1
}

theorem letCtx_eq (ctx : Context) (decl : LetDecl .impure)
    : letCtx ctx decl = (ctx₁Of ctx decl.fvarId (letVI ctx decl)).addDerivedLetDecl decl :=
  rfl

theorem Context.addDerivedLetDecl_fap (ctx : Context) (x : FVarId) (bn : Name) (ty : Expr)
    (f : Name) (args : Array (Arg .impure)) (h) :
    ctx.addDerivedLetDecl ⟨x, bn, ty, .fap f args h⟩ =
      if f == ``Array.getInternal then
        if let .fvar parent := args[1]! then ctx.addDerivedLetValue #[parent] ⟨x, bn, ty, .fap f args h⟩ else ctx
      else if f == ``Array.get!Internal then
        let parents := #[args[1]!, args[2]!].filterMap fun
          | .fvar parent => some parent
          | .erased => none
        ctx.addDerivedLetValue parents ⟨x, bn, ty, .fap f args h⟩
      else if f == ``Array.uget then
        if let .fvar parent := args[1]! then ctx.addDerivedLetValue #[parent] ⟨x, bn, ty, .fap f args h⟩ else ctx
      else if args.isEmpty then
        ctx.addDerivedLetValue #[] ⟨x, bn, ty, .fap f args h⟩ |>.addUnconditionalBorrow x
      else
        ctx.addDerivedLetValue #[] ⟨x, bn, ty, .fap f args h⟩ := by
  by_cases h1 : f = ``Array.getInternal
  · subst h1
    rw [ite_eq_left_iff.mpr (fun h => absurd (by simp : (``Array.getInternal == ``Array.getInternal) = true) h)]; rfl
  by_cases h2 : f = ``Array.get!Internal
  · subst h2
    have hb1 : ¬ (``Array.get!Internal == ``Array.getInternal) = true := by simp
    have hb2 : (``Array.get!Internal == ``Array.get!Internal) = true := by simp
    rw [ite_eq_right_iff.mpr (fun h => absurd h hb1), ite_eq_left_iff.mpr (fun h => absurd hb2 h)]; rfl
  by_cases h3 : f = ``Array.uget
  · subst h3
    have hb1 : ¬ (``Array.uget == ``Array.getInternal) = true := by simp
    have hb2 : ¬ (``Array.uget == ``Array.get!Internal) = true := by simp
    have hb3 : (``Array.uget == ``Array.uget) = true := by simp
    rw [ite_eq_right_iff.mpr (fun h => absurd h hb1), ite_eq_right_iff.mpr (fun h => absurd h hb2),
      ite_eq_left_iff.mpr (fun h => absurd hb3 h)]; rfl
  have hb1 : ¬ (f == ``Array.getInternal) = true := by simp [h1]
  have hb2 : ¬ (f == ``Array.get!Internal) = true := by simp [h2]
  have hb3 : ¬ (f == ``Array.uget) = true := by simp [h3]
  rw [ite_eq_right_iff.mpr (fun h => absurd h hb1), ite_eq_right_iff.mpr (fun h => absurd h hb2),
    ite_eq_right_iff.mpr (fun h => absurd h hb3)]
  rcases args with ⟨l⟩
  cases l with
  | nil =>
    rw [ite_eq_left_iff.mpr (fun h => absurd (show (#[] : Array (Arg .impure)).isEmpty = true from rfl) h)]
    unfold Context.addDerivedLetDecl
    cases f with
    | anonymous => rfl
    | num _ _ => rfl
    | str p s =>
      cases p with
      | anonymous => rfl
      | num _ _ => rfl
      | str p' s' =>
        cases p' with
        | num _ _ => rfl
        | str _ _ => rfl
        | anonymous =>
          unfold Context.addDerivedLetDecl.match_6 Context.addDerivedLetDecl._sparseCasesOn_6
            Context.addDerivedLetDecl._sparseCasesOn_7 Context.addDerivedLetDecl._sparseCasesOn_8
          dsimp only
          split
          · rename_i hs'; subst hs'
            split
            · rename_i hs1; exact absurd (by subst hs1; rfl) h1
            · split
              · rename_i hs2; exact absurd (by subst hs2; rfl) h2
              · split
                · rename_i hs3; exact absurd (by subst hs3; rfl) h3
                · rfl
          · rfl
  | cons a l =>
    have hne : ¬ (⟨a :: l⟩ : Array (Arg .impure)).isEmpty = true := by simp [Array.isEmpty]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
    unfold Context.addDerivedLetDecl
    cases f with
    | anonymous => rfl
    | num _ _ => rfl
    | str p s =>
      cases p with
      | anonymous => rfl
      | num _ _ => rfl
      | str p' s' =>
        cases p' with
        | num _ _ => rfl
        | str _ _ => rfl
        | anonymous =>
          unfold Context.addDerivedLetDecl.match_6 Context.addDerivedLetDecl._sparseCasesOn_6
            Context.addDerivedLetDecl._sparseCasesOn_7 Context.addDerivedLetDecl._sparseCasesOn_8
          dsimp only
          split
          · rename_i hs'; subst hs'
            split
            · rename_i hs1; exact absurd (by subst hs1; rfl) h1
            · split
              · rename_i hs2; exact absurd (by subst hs2; rfl) h2
              · split
                · rename_i hs3; exact absurd (by subst hs3; rfl) h3
                · rfl
          · rfl

theorem Context.addDerivedLetDecl_varMap (ctx : Context) (decl : LetDecl .impure)
    : (ctx.addDerivedLetDecl decl).varMap = ctx.varMap := by
  rcases decl with ⟨x, bn, ty, v⟩
  cases v with
  | fap f args h =>
    rw [Context.addDerivedLetDecl_fap]
    repeat' split
    all_goals simp [Context.addDerivedLetValue, Context.addDerivedValue, Context.addUnconditionalBorrow]
    all_goals (split <;> rfl)
  | oproj _ _ _ | ctor _ _ _ | reuse _ _ _ _ _ =>
    dsimp only [Context.addDerivedLetDecl]
    unfold Context.addDerivedLetValue Context.addDerivedValue
    repeat' split
    all_goals rfl
  | _ => rfl

theorem isPossibleRef_of_def {ty : Expr} (h : ty.isDefiniteRef = true)
    : ty.isPossibleRef = true := by
  rw [isDefiniteRef_object h]; rfl

theorem letVI_ok
    {S : Sigs} {K : KCtx}
    (ctx : Context)
    (decl : LetDecl .impure)
    (u : Prop) (hv : LetValue.RcPre S K decl.type decl.value)
    : VarInfoOk
      ⟨
        if decl.type.isPossibleRef then LetValue.rcKind decl.value else .nonref,
        decl.type,
        LetValue.ctor? decl.value,
        u
      ⟩
      (letVI ctx decl) := by
  obtain ⟨x, bn, ty, v⟩ := decl
  have hk : LetValue.rcKind v ≠ .nonref := by unfold LetValue.rcKind; split <;> simp
  refine ⟨
    ?_,
    fun hd => .inl (isDefiniteRef_object hd),
    fun hn => ?_,
    fun hp => ?_,
    fun c hc hp => ?_,
    fun ht => ?_
  ⟩
  · grind [letVI]
  · simp only [letVI]
    cases hd : ty.isDefiniteRef
    · rfl
    · have := isPossibleRef_of_def hd; simp_all
  · simp only [letVI] at hp
    cases v with
    | fap f xs h' =>
      simp only [LetValue.isPersistent] at hp
      rcases xs with ⟨_ | ⟨a, l⟩⟩
      · grind [LetValue.rcKind]
      · simp at hp
    | _ => simp [LetValue.isPersistent] at hp
  · simp only [letVI] at hc hp
    split at hc
    · cases hc
      obtain ⟨-, -, -, -, hr⟩ := hv
      have hcr : c.isRef = true := by
        cases hcr : c.isRef
        · rw [hr hcr] at hp; cases hp
        · rfl
      exact ⟨hcr, c, rfl, hcr, rfl⟩
    · cases hc
  · cases hpr : ty.isPossibleRef
    · simp [hpr] at ht
    · simp only [hpr, ite_true] at ht
      unfold LetValue.rcKind at ht
      split at ht
      · obtain ⟨hty, -⟩ := hv
        simp only [letVI]
        subst hty
        refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl
      · cases ht
      · cases ht

theorem toRc_live {K : KCtx} {y : FVarId} (h : K.toRc.Live y)
    : ∃ i, K y = some i ∧ i.kind ≠ .token := by
  obtain ⟨j, hj, hl⟩ := h
  simp only [KCtx.toRc] at hj
  cases hy : K y with
  | none => simp [hy] at hj
  | some i =>
    simp only [hy, Option.map_some, Option.some.injEq] at hj
    subst hj
    refine ⟨i, rfl, fun ht => ?_⟩
    simp [VarInfo.IsLive, ht] at hl

theorem args_live
    {S : Sigs} {K : KCtx} {ty : Expr} {f : Name} {as : Array (Arg .impure)} {h}
    (hv : LetValue.RcPre S K ty (.fap f as h)) (hne : as ≠ #[])
    : ∀ y, Arg.fvar y ∈ as → ∃ i, K y = some i ∧ i.kind ≠ .token := by
  intro y hy
  obtain ⟨-, rt, -, -, -, -, hargs⟩ := hv
  obtain ⟨ps, -, -, -, hl⟩ := hargs hne
  exact toRc_live (hl _ (Array.mem_toList_iff.2 hy))

theorem fap_ne_empty
    {S : Sigs} {K : KCtx} {ty : Expr} {f : Name} {as : Array (Arg .impure)} {h}
    (hv : LetValue.RcPre S K ty (.fap f as h)) (hd : DerivableName f)
    : as ≠ #[] := by
  obtain ⟨-, rt, -, -, -, hemp, -⟩ := hv
  exact fun he => hemp he hd

theorem filterMap_args_congr
    (l : List (Arg .impure))
    (g₁ g₂ : Arg .impure → Option FVarId) (h₁ : ∀ y, g₁ (.fvar y) = some y) (h₂ : g₁ .erased = none)
    (h₃ : ∀ y, g₂ (.fvar y) = some y) (h₄ : g₂ .erased = none)
    : l.filterMap g₁ = l.filterMap g₂ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases Arg.impure_cases a with rfl | ⟨y, rfl⟩
    · simp [h₂, h₄, ih]
    · simp [h₁, h₃, ih]

theorem argsFit_getElem? {Γ : RcCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)} {i : Nat} {p : Param .impure}
        {a : Arg .impure},
      ArgsFit Γ ps as → ps[i]? = some p → as[i]? = some a → ArgFits Γ a p.type
  | _ :: _, _ :: _, 0, _, _, ⟨h, _⟩, hp, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp ha; subst hp ha; exact h
  | _ :: _, _ :: _, _ + 1, _, _, ⟨_, h⟩, hp, ha =>
    argsFit_getElem? h (by simpa using hp) (by simpa using ha)
  | [], _, _, _, _, _, hp, _ => by simp at hp
  | _ :: _, [], _, _, _, _, _, ha => by simp at ha

/-- Outside of dead ends, a derived value has a parent that may be a pointer. -/
theorem LetValue.RcPre.refParents_ne_nil
    {S : Sigs} {K : KCtx} {ty : Expr} {v : LetValue .impure} {ys : List FVarId}
    (hS : S.BuiltinsAgree) (hv : LetValue.RcPre S K ty v) (hnd : ¬ LetValue.DeadEnd S K.toRc v)
    (hys : LetValue.derivedArgs? v = some ys)
    : K.refParents ys ≠ [] := by
  cases v with
  | oproj i y h =>
    simp only [LetValue.derivedArgs?, Option.some.injEq] at hys
    subst hys
    rcases hv.2 with ⟨j, hj, hk⟩ | hn
    · rcases hk with hk | hk <;> simp [KCtx.refParents, hj, hk]
    · exact absurd (KCtx.toRc_nonPtr.2 hn) hnd
  | fap f as h =>
    have hd : DerivableName f :=
      Classical.byContradiction fun hd => by
        simp [LetValue.derivedArgs?, fapDerivedArgs?_none hd] at hys
    obtain ⟨b, hb, rfl, hbv⟩ := hd
    obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.1 hbv
    have hne := fap_ne_empty hv ⟨b, hb, rfl, by simp [hbv]⟩
    obtain ⟨-, rt, -, -, -, -, hargs⟩ := hv
    obtain ⟨ps, hps, hsz, hfit, -⟩ := hargs hne
    obtain ⟨k, hk, hpk⟩ := Builtin.exists_derived_object hb hbv
    have hpa := hS.getElem? hb hps k
    rw [hpk] at hpa
    obtain ⟨p, hp, hpe⟩ : ∃ p, ps[k]? = some p ∧ p.type = ImpureType.object := by
      cases h' : ps[k]? with
      | none => rw [h'] at hpa; cases hpa
      | some p => rw [h'] at hpa; simp at hpa; exact ⟨p, rfl, hpa.2⟩
    obtain ⟨a, ha⟩ : ∃ a, as[k]? = some a := by
      have := (Array.getElem?_eq_some_iff.1 hp).1
      exact ⟨_, Array.getElem?_eq_getElem (by omega)⟩
    have hna : ¬ K.toRc.ArgNonPtr a := fun hn => hnd ⟨ps, k, p, a, hps, hp, hpe, ha, hn⟩
    cases a with
    | fvar y =>
      have hfy := argsFit_getElem? hfit (by simpa using hp) (by simpa using ha)
      obtain ⟨j, hj, hobj, hig⟩ := hfy
      rw [hpe] at hobj hig
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hj
      have hk' : i.kind ≠ .nonref := fun hk' =>
        hna (KCtx.toRc_nonPtr.2 ⟨
          i,
          hi,
          hk',
          hobj.2 (by simp [IsObjTy, ImpureType.object]),
          fun h' => by
            have := hig h'
            simp [IsIgnoredTy, ImpureType.object, ImpureType.erased, ImpureType.void,
                ImpureType.tobject]
              at this
        ⟩)
      have hy : y ∈ ys := by
        have :=
          (mem_fapDerivedArgs_builtin hb hbv (y := y) (as := as)).2
            ⟨k, hk, ha⟩
        simp only [LetValue.derivedArgs?] at hys
        rwa [hys, Option.getD_some] at this
      exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hy, by simp [hi, hk']⟩)
    | _ => exact absurd trivial hna
  | _ => simp [LetValue.derivedArgs?] at hys

/-- What binding `x := v` does to the reader context, besides preserving `CtxInv`. -/
def LetCtxFacts
    (R : FVarId → Prop) (ctx ctx' : Context) (K : KCtx) (x : FVarId) (v : LetValue .impure)
    (K' : KCtx)
    : Prop :=
  CtxInv R ctx' K'
    ∧ (x ∈ ctx'.derivedValMap
      → (parentsOf ctx'.derivedValMap x).toList = K.refParents ((LetValue.derivedArgs? v).getD []))
    ∧ (∀ z, z ≠ x → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z)
    ∧ (∀ z,
      z ≠ x → ∀ y, y ∈ childrenOf ctx'.derivedValMap z → y ∈ childrenOf ctx.derivedValMap z ∨ y = x)
    ∧ (∀ z,
      z ∈ ctx'.unconditionalBorrows
        ↔ z ∈ ctx.unconditionalBorrows ∨ (z = x ∧ ∃ f, v = .fap f #[] rfl))
    ∧ ctx'.jpLiveVarMap = ctx.jpLiveVarMap
    ∧ (∀ z y, y ∈ childrenOf ctx.derivedValMap z → y ∈ childrenOf ctx'.derivedValMap z)

theorem CtxInv.letCtx
    {S : Sigs} {R : FVarId → Prop} {ctx : Context} {K : KCtx} (h : CtxInv R ctx K) (hK : KOk K)
    {decl : LetDecl .impure}
    (hx : K decl.fvarId = none) (hv : LetValue.RcPre S K decl.type decl.value)
    (hS : S.BuiltinsAgree) (hnd : ¬ LetValue.DeadEnd S K.toRc decl.value)
    : LetCtxFacts R ctx (letCtx ctx decl) K decl.fvarId decl.value
      (K.bind decl.fvarId decl.type (LetValue.rcKind decl.value) (LetValue.ctor? decl.value)
        (LetValue.Unowned R K decl.fvarId decl.value)) := by
  have hb₀ := fun ps root entry =>
    CtxInv.bindEntry (u := LetValue.Unowned R K decl.fvarId decl.value) h hK hx ps root entry
      (decl := decl) (hdx := rfl) (hdty := rfl) (vi := letVI ctx decl)
      (c := LetValue.ctor? decl.value) (kind := LetValue.rcKind decl.value)
  have fin
      : ∀ {ctx' : Context} {ps : Array FVarId} {root : Bool}
          (hps : K.refParents ps.toList = K.refParents ((LetValue.derivedArgs? decl.value).getD []))
          (hroot : root = true ↔ ∃ f, decl.value = .fap f #[] rfl),
        let K' :=
          K.bind decl.fvarId decl.type (LetValue.rcKind decl.value) (LetValue.ctor? decl.value)
            (LetValue.Unowned R K decl.fvarId decl.value)
        (CtxInv R ctx' K'
            ∧ (decl.fvarId ∈ ctx'.derivedValMap
              → (parentsOf ctx'.derivedValMap decl.fvarId).toList = K.refParents ps.toList)
            ∧ (∀ z,
              z ≠ decl.fvarId → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z)
            ∧ (∀ z,
              z ≠ decl.fvarId
                → ∀ y,
                  y ∈ childrenOf ctx'.derivedValMap z
                    → y ∈ childrenOf ctx.derivedValMap z ∨ y = decl.fvarId)
            ∧ (∀ z,
              z ∈ ctx'.unconditionalBorrows
                ↔ z ∈ ctx.unconditionalBorrows ∨ (z = decl.fvarId ∧ root = true))
            ∧ ctx'.jpLiveVarMap = ctx.jpLiveVarMap
            ∧ (∀ z y, y ∈ childrenOf ctx.derivedValMap z → y ∈ childrenOf ctx'.derivedValMap z))
          → LetCtxFacts R ctx ctx' K decl.fvarId decl.value K' := by
    intro ctx' ps root hps hroot K' ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, fun hm => (h2 hm).trans hps, h3, h4, fun z => (h5 z).trans ?_, h6, h7⟩
    rw [hroot]
  have hb := fun ps root entry hps hroot a b c d e f g =>
    fin (root := root) (ps := ps) hps hroot (hb₀ ps root entry a b c d e f g)
  have hvi := letVI_ok ctx decl (LetValue.Unowned R K decl.fvarId decl.value) hv
  have hnotroot
      : ∀ (hnc : ∀ f h, decl.value ≠ .fap f #[] h),
        (if decl.type.isPossibleRef then LetValue.rcKind decl.value else .nonref)
          ≠ .persistent := by
    intro hnc hp
    split at hp
    · unfold LetValue.rcKind at hp
      split at hp
      · cases hp
      · rename_i f h' heq; exact hnc f h' heq
      · cases hp
    · cases hp
  rw [letCtx_eq]
  obtain ⟨x, bn, ty, v⟩ := decl
  simp only at *
  have hpar := fun ys => LetValue.RcPre.refParents_ne_nil hS hv hnd (ys := ys)
  cases v with
  | oproj i y h' =>
    obtain ⟨iy, hy, hk⟩ : K.IsRef y := hv.2.resolve_right fun hn => hnd (KCtx.toRc_nonPtr.2 hn)
    refine hb #[y] false true (by simp [LetValue.derivedArgs?])
      ⟨fun h => (by cases h), fun ⟨_, he⟩ => (by cases he)⟩
      (fun p hp => ?_)
      (by simp)
      (fun _ _ => by simp [LetValue.rcKind])
      (fun _ hu => ?_)
      (by simp)
      (fun hp => absurd hp (hnotroot (fun _ _ h => by cases h)))
      hvi
    · simp only [Array.mem_singleton] at hp
      subst hp
      exact ⟨iy, hy, by rcases hk with hk | hk <;> simp [hk]⟩
    · rcases hu with ⟨f, h'', h⟩ | ⟨hR, ys, hys, hall⟩
      · cases h
      · have hne := hpar ys hys
        simp only [LetValue.derivedArgs?, Option.some.injEq] at hys
        subst hys
        exact .inr ⟨rfl, hR, hne, hall⟩
  | fap f as h' =>
    have hnotfap
        : ∀ (hne : as ≠ #[]) (hnd : ¬ DerivableName f),
          ¬ LetValue.Unowned R K x (.fap f as h') := by
      rintro hne hnd (⟨f', h'', he⟩ | ⟨-, ys, hys, -⟩)
      · cases he; exact hne rfl
      · simp only [LetValue.derivedArgs?, fapDerivedArgs?_none hnd] at hys
        cases hys
    rw [Context.addDerivedLetDecl_fap]
    have hlive := fun hne => args_live hv hne
    have hdecomp
        : ∀ ys,
          LetValue.derivedArgs? (.fap f as h') = some ys → as ≠ #[]
            → LetValue.Unowned R K x (.fap f as h')
            → ¬ R x ∧ K.refParents ys ≠ []
              ∧ ∀ p ∈ K.refParents ys, ∃ j, K p = some j ∧ j.unowned := by
      rintro ys hys hne (⟨f', h'', he⟩ | ⟨hR, ys', hys', hall⟩)
      · cases he; exact absurd rfl hne
      · rw [hys] at hys'; cases hys'; exact ⟨hR, hpar ys hys, hall⟩
    have hnp
        : (if ty.isPossibleRef then LetValue.rcKind (.fap f as h') else .nonref) = .persistent
          → as = #[] := by
      intro hp
      split at hp
      · unfold LetValue.rcKind at hp
        split at hp
        · cases hp
        · rename_i heq; cases heq; rfl
        · cases hp
      · cases hp
    have hrk : LetValue.rcKind (.fap f as h') ≠ .token := by
      unfold LetValue.rcKind
      split
      · rename_i heq; cases heq
      · intro h; cases h
      · intro h; cases h
    have hsingle : ∀ p, as[1]! = .fvar p → ∀ q ∈ #[p], ∃ i, K q = some i ∧ i.kind ≠ .token := by
      intro p hp q hq
      simp only [Array.mem_singleton] at hq
      rw [hq]
      exact hlive (fun he => by rw [he] at hp; cases hp) p (Arg.mem_of_getElem! hp)
    have hrootF : as ≠ #[] → (false = true ↔ ∃ f', LetValue.fap f as h' = .fap f' #[] rfl) :=
      fun hne => ⟨fun h => (by cases h), fun ⟨_, he⟩ => (by cases he; exact absurd rfl hne)⟩
    have hder := fun (ps : Array FVarId) (hne : as ≠ #[])
        (hda : LetValue.derivedArgs? (.fap f as h') = some ps.toList)
        (hp : ∀ p ∈ ps, ∃ i, K p = some i ∧ i.kind ≠ .token) =>
      hb ps false true (by rw [hda]; rfl) (hrootF hne) hp (by simp)
        (fun _ _ => hrk)
        (fun _ hu => .inr ⟨rfl, hdecomp _ hda hne hu⟩)
        (by simp)
        (fun hp' => absurd (hnp hp') hne)
        hvi
    have h1arg : ∀ b ∈ builtins, ∀ bv, b.borrowed? = some bv → b.name = f → bv.derived = [1] →
        fapDerivedArgs? f as = some (match as[1]! with | .fvar y => [y] | _ => []) := by
      intro b hbm bv hbv hbf hbi
      have h' := fapDerivedArgs?_builtin hbm hbv as
      rw [hbf, hbi] at h'
      rw [h']; cases h1 : as[1]! <;> simp [h1, argFVar?]
    by_cases hf1 : f = ``Array.getInternal
    · subst hf1
      have hne := fap_ne_empty hv (by simp [DerivableName, builtins])
      have hda := h1arg builtins[0] (by simp) _ rfl rfl rfl
      simp only [BEq.rfl, ite_true]
      split
      · rename_i p hp
        exact hder #[p] hne (by simp [LetValue.derivedArgs?, hda, hp]) (hsingle p hp)
      · exact absurd rfl (hpar [] (by simp [LetValue.derivedArgs?, hda]))
    by_cases hf2 : f = ``Array.get!Internal
    · subst hf2
      have hne := fap_ne_empty hv (by simp [DerivableName, builtins])
      have hng : ``Array.get!Internal ≠ ``Array.getInternal := by simp
      have hda : LetValue.derivedArgs? (.fap ``Array.get!Internal as h') =
          some (#[as[1]!, as[2]!].filterMap fun (a : Arg .impure) =>
            match a with
            | .fvar parent => some parent
            | .erased => none).toList := by
        have h' := fapDerivedArgs?_builtin (b := builtins[1]) (by simp [builtins]) rfl as
        simp only [builtins, List.getElem_cons_succ, List.getElem_cons_zero] at h'
        simp only [LetValue.derivedArgs?, h', Option.some.injEq, Array.toList_filterMap]
        change ([as[1]!, as[2]!].filterMap argFVar?) = _
        refine filterMap_args_congr _ _ _ ?_ ?_ ?_ ?_ <;> intros <;> rfl
      simp only [BEq.rfl, ite_true, beq_iff_eq, hng, ite_false]
      refine hder _ hne hda fun p hp => ?_
      obtain ⟨a, ha, hga⟩ := Array.mem_filterMap.1 hp
      rcases Arg.impure_cases a with rfl | ⟨y, rfl⟩
      · cases hga
      · cases hga
        simp only [List.mem_toArray, List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with h1 | h1 <;> exact hlive hne _ (Arg.mem_of_getElem! h1.symm)
    by_cases hf3 : f = ``Array.uget
    · subst hf3
      have hne := fap_ne_empty hv (by simp [DerivableName, builtins])
      have hng1 : ``Array.uget ≠ ``Array.getInternal := by simp
      have hng2 : ``Array.uget ≠ ``Array.get!Internal := by simp
      have hda := h1arg builtins[2] (by simp) _ rfl rfl rfl
      simp only [BEq.rfl, ite_true, beq_iff_eq, hng1, hng2, ite_false]
      split
      · rename_i p hp
        exact hder #[p] hne (by simp [LetValue.derivedArgs?, hda, hp]) (hsingle p hp)
      · exact absurd rfl (hpar [] (by simp [LetValue.derivedArgs?, hda]))
    have hnd : ¬ DerivableName f := by
      rintro ⟨b, hbin, rfl, hbv⟩
      simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hbin
      rcases hbin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        <;> first | exact hf1 rfl | exact hf2 rfl | exact hf3 rfl | cases hbv
    simp only [beq_iff_eq, hf1, hf2, hf3, ite_false]
    by_cases hemp : as.isEmpty = true
    · simp only [hemp, ite_true]
      have has : as = #[] := by simpa using hemp
      have hd : LetValue.derivedArgs? (.fap f as h') = none := by
        simp [LetValue.derivedArgs?, fapDerivedArgs?_none hnd]
      refine hb #[] true true (by rw [hd]; rfl) ⟨fun _ => ⟨f, by rw [has]⟩, fun _ => rfl⟩ (by simp)
        (fun _ => ⟨rfl, rfl⟩)
        (fun _ _ => hrk)
        (fun _ _ => .inl rfl)
        (fun _ => .inl ⟨f, h', by rw [has]⟩)
        (fun _ => rfl)
        hvi
    · simp only [hemp, Bool.false_eq_true, ite_false]
      have hne : as ≠ #[] := fun he => hemp (by simp [he])
      have hd : LetValue.derivedArgs? (.fap f as h') = none := by
        simp [LetValue.derivedArgs?, fapDerivedArgs?_none hnd]
      refine hb #[] false true (by rw [hd]; rfl) (hrootF hne) (by simp) (by simp)
        (fun _ _ => hrk)
        (fun _ hu => absurd hu (hnotfap hne hnd))
        (by simp)
        (fun hp' => absurd (hnp hp') hne)
        hvi
  | ctor | reuse =>
    refine hb #[] false true rfl ⟨fun h => (by cases h), fun ⟨_, he⟩ => (by cases he)⟩ (by simp)
      (by simp)
      (fun _ _ => by simp [LetValue.rcKind])
      (fun _ hu => by rcases hu with ⟨_, _, h⟩ | ⟨_, _, hys, _⟩ <;> simp [LetValue.derivedArgs?] at *)
      (by simp)
      (fun hp => absurd hp (hnotroot (fun _ _ h => by cases h)))
      hvi
  | _ =>
    refine hb #[] false false rfl ⟨fun h => (by cases h), fun ⟨_, he⟩ => (by cases he)⟩ (by simp)
      (by simp)
      (fun h => by cases h)
      (fun _ hu => by rcases hu with ⟨_, _, h⟩ | ⟨_, _, hys, _⟩ <;> simp [LetValue.derivedArgs?] at *)
      (by simp)
      (fun hp => absurd hp (hnotroot (fun _ _ h => by cases h)))
      hvi

end Lean.Compiler.LCNF.ExplicitRcModel

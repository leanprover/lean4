module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.GrindAttr
import all Lean.Compiler.LCNF.Basic

/-!
Facts about `Code.SetsFollow`, `Code.setsAfter`, `Code.setsAfterR` and the coverage predicates
`Code.CtorsCovered`, `Code.CtorsCoveredR` and `Code.ReuseCovered`: under `Code.SetsFollow`, the sets
that `Code.setsAfterR` sees after an allocation are exactly those up to the next instruction other
than a set or a `reset`. On code without `reset`s, the coverage with `Code.setsAfterR` is the one
with `Code.setsAfter` (`Decl.ctorsCoveredR_of_preRC`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-- `c` starts with an `oset`, `sset` or `uset`, possibly after `reset`s. -/
def Code.isSet : Code .impure → Bool
  | .oset .. | .sset .. | .uset .. => true
  | .let decl k => LetValue.isReset decl.value && Code.isSet k
  | .jp ..
  | .cases ..
  | .jmp ..
  | .return ..
  | .unreach ..
  | .setTag ..
  | .inc ..
  | .dec ..
  | .del ..
  | .letValues ..
  | .returnValues ..
  | .fun .. =>
    false

theorem LetValue.setsTarget_none
    {x : FVarId} {v : LetValue .impure} (h : LetValue.isAlloc v = false)
    : LetValue.setsTarget none x v = none := by
  cases v <;> simp_all [LetValue.setsTarget, LetValue.isAlloc]

theorem LetValue.setsTarget_of_not_isReset
    {o : Option FVarId} {x : FVarId} {v : LetValue .impure} (h : LetValue.isReset v = false)
    : LetValue.setsTarget o x v = if LetValue.isAlloc v then some x else none := by
  cases v <;> simp_all [LetValue.setsTarget, LetValue.isReset, LetValue.isAlloc]

theorem Code.SetsFollow.not_isSet
    : ∀ {c : Code .impure}, Code.SetsFollow none c → Code.isSet c = false
  | .let decl k, h => by
    simp only [Code.isSet, Bool.and_eq_false_iff]
    by_cases ha : LetValue.isAlloc decl.value
    · left; revert ha; cases decl.value <;> simp [LetValue.isAlloc, LetValue.isReset]
    · exact .inr <|
        Code.SetsFollow.not_isSet (c := k) (LetValue.setsTarget_none (by simpa using ha) ▸ h)
  | .oset .., h | .sset .., h | .uset .., h => by simp [Code.SetsFollow] at h
  | .jp .., _ | .cases .., _ | .jmp .., _ | .return .., _ | .unreach .., _ | .setTag .., _
  | .inc .., _ | .dec .., _ | .del .., _ | .letValues .., _ | .returnValues .., _
  | .fun .., _ => rfl

theorem Code.SetsFollow.of_not_isSet
    : ∀ {o o' : Option FVarId} {c : Code .impure}, Code.isSet c = false → Code.SetsFollow o c
      → Code.SetsFollow o' c
  | o, o', .let decl k, hc, h => by
    simp only [Code.isSet, Bool.and_eq_false_iff] at hc
    simp only [Code.SetsFollow] at h ⊢
    rcases hc with hr | hk
    · rwa [LetValue.setsTarget_of_not_isReset hr, ← LetValue.setsTarget_of_not_isReset hr]
    · exact Code.SetsFollow.of_not_isSet hk h
  | _, _, .jp decl k, _, h => by rcases decl; exact h
  | _, _, .cases cs, _, h => by rcases cs with ⟨_, _, _, ⟨_⟩⟩; exact h
  | _, _, .oset .., hc, _ | _, _, .sset .., hc, _ | _, _, .uset .., hc, _ => by
    simp [Code.isSet] at hc
  | _, _, .jmp .., _, h | _, _, .return .., _, h | _, _, .unreach .., _, h | _, _, .setTag .., _, h
  | _, _, .inc .., _, h | _, _, .dec .., _, h | _, _, .del .., _, h | _, _, .letValues .., _, h
  | _, _, .returnValues .., _, h | _, _, .fun .., _, h => h

theorem Code.setsAfter_of_not_isSet {r : FVarId} {c : Code .impure} (hc : Code.isSet c = false)
    : Code.setsAfter r c = ([], []) := by
  cases c <;> first | rfl | simp [Code.isSet] at hc

theorem Code.setsAfterR_of_not_isSet {r : FVarId}
    : ∀ {c : Code .impure}, Code.isSet c = false → Code.setsAfterR r c = ([], [])
  | .let decl k, hc => by
    simp only [Code.isSet, Bool.and_eq_false_iff] at hc
    simp only [Code.setsAfterR]
    rcases hc with hr | hk
    · simp [hr]
    · simp [Code.setsAfterR_of_not_isSet hk]
  | .oset .., hc | .sset .., hc | .uset .., hc => by simp [Code.isSet] at hc
  | .jp .., _ | .cases .., _ | .jmp .., _ | .return .., _ | .unreach .., _ | .setTag .., _
  | .inc .., _ | .dec .., _ | .del .., _ | .letValues .., _ | .returnValues .., _
  | .fun .., _ => rfl

theorem Code.setsFollow_let (o : Option FVarId) (decl : LetDecl .impure) (k : Code .impure)
    : Code.SetsFollow o (.let decl k)
      ↔ Code.SetsFollow (LetValue.setsTarget o decl.fvarId decl.value) k :=
  Iff.rfl

theorem Code.ctorsCovered_let (decl : LetDecl .impure) (k : Code .impure)
    : Code.CtorsCovered (.let decl k)
      ↔ (match decl.value with
          | .ctor info _ _ => ObjSetsCover decl.fvarId info k
          | _ => True)
        ∧ Code.CtorsCovered k :=
  Iff.rfl

theorem Code.ctorsCoveredR_let (decl : LetDecl .impure) (k : Code .impure)
    : Code.CtorsCoveredR (.let decl k)
      ↔ (match decl.value with
          | .ctor info _ _ => ObjSetsCoverR decl.fvarId info k
          | _ => True)
        ∧ Code.CtorsCoveredR k :=
  Iff.rfl

theorem Code.reuseCovered_let (decl : LetDecl .impure) (k : Code .impure)
    : Code.ReuseCovered (.let decl k)
      ↔ (match decl.value with
          | .reuse _ info _ _ _ => ObjSetsCoverR decl.fvarId info k
          | _ => True)
        ∧ Code.ReuseCovered k :=
  Iff.rfl

theorem Code.setsAfter_let {r : FVarId} {decl : LetDecl .impure} {k : Code .impure}
    : Code.setsAfter r (.let decl k) = ([], []) :=
  rfl

theorem Code.setsAfter_oset {r x : FVarId} {i : Nat} {y : Arg .impure} {k : Code .impure} {h}
    : Code.setsAfter r (.oset x i y k h)
      = if x = r then ((Code.setsAfter r k).1.cons i, (Code.setsAfter r k).2) else ([], []) :=
  rfl

theorem Code.setsAfter_uset {r x y : FVarId} {i : Nat} {k : Code .impure} {h}
    : Code.setsAfter r (.uset x i y k h)
      = if x = r then ((Code.setsAfter r k).1.cons i, (Code.setsAfter r k).2) else ([], []) :=
  rfl

theorem Code.setsAfter_sset {r x y : FVarId} {i off : Nat} {ty : Expr} {k : Code .impure} {h}
    : Code.setsAfter r (.sset x i off y ty k h)
      = if x = r then (
          (Code.setsAfter r k).1,
          (Code.setsAfter r k).2.cons (off, (ScalarTy.ofExpr? ty).elim 0 (·.bytes))
        )
        else
          ([], []) :=
  rfl

theorem Code.setsAfterR_let {r : FVarId} {decl : LetDecl .impure} {k : Code .impure}
    : Code.setsAfterR r (.let decl k)
      = if LetValue.isReset decl.value then Code.setsAfterR r k else ([], []) :=
  rfl

theorem Code.setsAfterR_oset {r x : FVarId} {i : Nat} {y : Arg .impure} {k : Code .impure} {h}
    : Code.setsAfterR r (.oset x i y k h)
      = if x = r then ((Code.setsAfterR r k).1.cons i, (Code.setsAfterR r k).2) else ([], []) :=
  rfl

theorem Code.setsAfterR_uset {r x y : FVarId} {i : Nat} {k : Code .impure} {h}
    : Code.setsAfterR r (.uset x i y k h)
      = if x = r then ((Code.setsAfterR r k).1.cons i, (Code.setsAfterR r k).2) else ([], []) :=
  rfl

theorem Code.setsAfterR_sset {r x y : FVarId} {i off : Nat} {ty : Expr} {k : Code .impure} {h}
    : Code.setsAfterR r (.sset x i off y ty k h)
      = if x = r then (
          (Code.setsAfterR r k).1,
          (Code.setsAfterR r k).2.cons (off, (ScalarTy.ofExpr? ty).elim 0 (·.bytes))
        )
        else
          ([], []) :=
  rfl

/--
The form of `Code.ctorsCovered_let` for `grind`, which must not split a `match` on a `LetValue`.
-/
theorem Code.ctorsCovered_let_iff (decl : LetDecl .impure) (k : Code .impure)
    : Code.CtorsCovered (.let decl k)
      ↔ (∀ info as h, decl.value = .ctor info as h → ObjSetsCover decl.fvarId info k)
        ∧ Code.CtorsCovered k := by
  rw [Code.ctorsCovered_let]
  refine and_congr_left fun _ => ⟨fun h info as hi hv => by simpa [hv] using h, fun h => ?_⟩
  split <;> first | exact h _ _ _ ‹_› | trivial

/-- The form of `Code.ctorsCoveredR_let` for `grind`. -/
theorem Code.ctorsCoveredR_let_iff (decl : LetDecl .impure) (k : Code .impure)
    : Code.CtorsCoveredR (.let decl k)
      ↔ (∀ info as h, decl.value = .ctor info as h → ObjSetsCoverR decl.fvarId info k)
        ∧ Code.CtorsCoveredR k := by
  rw [Code.ctorsCoveredR_let]
  refine and_congr_left fun _ => ⟨fun h info as hi hv => by simpa [hv] using h, fun h => ?_⟩
  split <;> first | exact h _ _ _ ‹_› | trivial

theorem Code.reuseCovered_let_iff (decl : LetDecl .impure) (k : Code .impure)
    : Code.ReuseCovered (.let decl k)
      ↔ (∀ w info u as h, decl.value = .reuse w info u as h → ObjSetsCoverR decl.fvarId info k)
        ∧ Code.ReuseCovered k := by
  rw [Code.reuseCovered_let]
  refine and_congr_left fun _ => ⟨fun h w info u as hi hv => by simpa [hv] using h, fun h => ?_⟩
  split <;> first | exact h _ _ _ _ _ ‹_› | trivial

attribute [coverage]
  Code.SetsFollow Alts.SetsFollow Code.CtorsCovered Alts.CtorsCovered Code.CtorsCoveredR
  Alts.CtorsCoveredR Code.ReuseCovered Alts.ReuseCovered Code.isSet LetValue.setsTarget
  LetValue.isReset
attribute [coverage =]
  Code.setsAfter_let Code.setsAfter_oset Code.setsAfter_uset Code.setsAfter_sset Code.setsAfterR_let
  Code.setsAfterR_oset Code.setsAfterR_uset Code.setsAfterR_sset
attribute [coverage →] Code.SetsFollow.not_isSet
attribute [coverage .] Code.SetsFollow.of_not_isSet
attribute [coverage =] Code.setsAfter_of_not_isSet Code.setsAfterR_of_not_isSet

theorem ObjSetsCover.congr
    {r : FVarId} {info : CtorInfo} {k k' : Code .impure}
    (he : Code.setsAfter r k' = Code.setsAfter r k) (h : ObjSetsCover r info k)
    : ObjSetsCover r info k' := by
  unfold ObjSetsCover at *; rw [he]; exact h

grind_pattern [coverage] ObjSetsCover.congr => ObjSetsCover r info k, ObjSetsCover r info k'

theorem ObjSetsCoverR.congr
    {r : FVarId} {info : CtorInfo} {k k' : Code .impure}
    (he : Code.setsAfterR r k' = Code.setsAfterR r k) (h : ObjSetsCoverR r info k)
    : ObjSetsCoverR r info k' := by
  unfold ObjSetsCoverR at *; rw [he]; exact h

grind_pattern [coverage] ObjSetsCoverR.congr => ObjSetsCoverR r info k, ObjSetsCoverR r info k'

mutual

theorem Code.reuseCovered_of_letValuesNoMemory
    : ∀ {c : Code .impure}, Code.LetValuesNoMemory c → Code.ReuseCovered c
  | .let decl k, h => by
    rw [Code.reuseCovered_let]
    refine ⟨?_, Code.reuseCovered_of_letValuesNoMemory h.2⟩
    have h1 : LetValue.NoMemory decl.value := h.1
    revert h1
    split
    · intro h1; simp [LetValue.NoMemory, *] at h1
    · intro; trivial
  | .jp ⟨_, _, _, _, b⟩ k, h =>
    ⟨Code.reuseCovered_of_letValuesNoMemory h.2.1, Code.reuseCovered_of_letValuesNoMemory h.2.2⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.reuseCovered_of_letValuesNoMemory h.2
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h
  | .letValues _ _ _ k _, h =>
    Code.reuseCovered_of_letValuesNoMemory (c := k) h.2
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.reuseCovered_of_letValuesNoMemory
    : ∀ {alts : List (Alt .impure)}, Alts.LetValuesNoMemory alts → Alts.ReuseCovered alts
  | [], _ => trivial
  | .ctorAlt _ _ _ :: _, h
  | .default _ :: _, h
  | .alt _ _ _ _ :: _, h =>
    ⟨Code.reuseCovered_of_letValuesNoMemory h.1, Alts.reuseCovered_of_letValuesNoMemory h.2⟩

end

theorem Decl.reuseCovered_of_preRC {decl : Decl .impure} (h : Decl.PreRC decl)
    : Decl.ReuseCovered decl := by
  rw [Decl.preRC_iff] at h
  unfold Decl.ReuseCovered
  split <;> rename_i hv <;> simp only [hv] at h
  · exact Code.reuseCovered_of_letValuesNoMemory h.2
  · trivial

theorem Code.setsFollow_jp (o : Option FVarId) (decl : FunDecl .impure) (k : Code .impure)
    : Code.SetsFollow o (.jp decl k)
      ↔ Code.SetsFollow none decl.value ∧ Code.SetsFollow none k := by
  cases decl; rfl

theorem Code.ctorsCovered_jp (decl : FunDecl .impure) (k : Code .impure)
    : Code.CtorsCovered (.jp decl k) ↔ Code.CtorsCovered decl.value ∧ Code.CtorsCovered k := by
  cases decl; rfl

theorem Code.setsFollow_cases (o : Option FVarId) (cs : Cases .impure)
    : Code.SetsFollow o (.cases cs) ↔ ∀ a ∈ cs.alts, Code.SetsFollow none a.getCode := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.SetsFollow, Cases.alts, List.mem_toArray]
  induction alts with
  | nil => simp [Alts.SetsFollow]
  | cons a as ih => cases a <;> simp [Alts.SetsFollow, ih, Alt.getCode]

theorem Alts.covered_iff
    : ∀ alts : List (Alt .impure),
      (Alts.CtorsCoveredR alts ∧ Alts.ReuseCovered alts)
        ↔ ∀ a ∈ alts, Code.CtorsCoveredR a.getCode ∧ Code.ReuseCovered a.getCode
  | [] => by simp [Alts.CtorsCoveredR, Alts.ReuseCovered]
  | .ctorAlt _ k _ :: as | .default k :: as => by
    have ih := Alts.covered_iff as
    simp only [Alts.CtorsCoveredR, Alts.ReuseCovered, List.mem_cons, forall_eq_or_imp, Alt.getCode]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨a, c⟩, ih.1 ⟨b, d⟩⟩
    · rintro ⟨⟨a, c⟩, h⟩; have := ih.2 h; exact ⟨⟨a, this.1⟩, c, this.2⟩
  | .alt _ _ _ h :: _ => nomatch h

theorem Code.covered_cases (cs : Cases .impure)
    : (Code.CtorsCoveredR (.cases cs) ∧ Code.ReuseCovered (.cases cs))
      ↔ ∀ a ∈ cs.alts, Code.CtorsCoveredR a.getCode ∧ Code.ReuseCovered a.getCode := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.CtorsCoveredR, Code.ReuseCovered, Cases.alts, List.mem_toArray]
  exact Alts.covered_iff alts

theorem Code.ctorsCovered_cases (cs : Cases .impure)
    : Code.CtorsCovered (.cases cs) ↔ ∀ a ∈ cs.alts, Code.CtorsCovered a.getCode := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.CtorsCovered, Cases.alts, List.mem_toArray]
  induction alts with
  | nil => simp [Alts.CtorsCovered]
  | cons a as ih => cases a <;> simp [Alts.CtorsCovered, ih, Alt.getCode]

/-! ## Code without `reset`s -/

theorem LetValue.isReset_of_noMemory {v : LetValue .impure} (h : LetValue.NoMemory v)
    : LetValue.isReset v = false := by
  cases v <;> simp_all [LetValue.NoMemory, LetValue.isReset]

theorem Code.setsAfterR_of_letValuesNoMemory {r : FVarId}
    : ∀ {c : Code .impure}, Code.LetValuesNoMemory c → Code.setsAfterR r c = Code.setsAfter r c
  | .let decl k, h => by
    simp [Code.setsAfterR, Code.setsAfter, LetValue.isReset_of_noMemory (v := decl.value) h.1]
  | .oset _ _ _ k _, h | .uset _ _ _ k _, h | .sset _ _ _ _ _ k _, h => by
    simp only [Code.setsAfterR, Code.setsAfter, Code.setsAfterR_of_letValuesNoMemory (c := k) h.2]
  | .jp .., _ | .cases .., _ | .jmp .., _ | .return .., _ | .unreach .., _ | .setTag .., _
  | .inc .., _ | .dec .., _ | .del .., _ | .letValues .., _ | .returnValues .., _
  | .fun .., _ => rfl

mutual

theorem Code.ctorsCoveredR_iff_of_letValuesNoMemory
    : ∀ {c : Code .impure}, Code.LetValuesNoMemory c → (Code.CtorsCoveredR c ↔ Code.CtorsCovered c)
  | .let decl k, h => by
    simp only [Code.ctorsCoveredR_let_iff, Code.ctorsCovered_let_iff, ObjSetsCoverR, ObjSetsCover,
      Code.setsAfterR_of_letValuesNoMemory h.2, Code.ctorsCoveredR_iff_of_letValuesNoMemory h.2]
  | .jp ⟨_, _, _, _, b⟩ k, h =>
    and_congr (Code.ctorsCoveredR_iff_of_letValuesNoMemory h.2.1)
      (Code.ctorsCoveredR_iff_of_letValuesNoMemory h.2.2)
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.ctorsCoveredR_iff_of_letValuesNoMemory h.2
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h
  | .letValues _ _ _ k _, h =>
    Code.ctorsCoveredR_iff_of_letValuesNoMemory (c := k) h.2
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    Iff.rfl

theorem Alts.ctorsCoveredR_iff_of_letValuesNoMemory
    : ∀ {alts : List (Alt .impure)},
      Alts.LetValuesNoMemory alts → (Alts.CtorsCoveredR alts ↔ Alts.CtorsCovered alts)
  | [], _ => Iff.rfl
  | .ctorAlt _ _ _ :: _, h
  | .default _ :: _, h
  | .alt _ _ _ _ :: _, h =>
    and_congr (Code.ctorsCoveredR_iff_of_letValuesNoMemory h.1)
      (Alts.ctorsCoveredR_iff_of_letValuesNoMemory h.2)

end

/-- On code without `reset`s, `Decl.CtorsCoveredR` is `Decl.CtorsCovered`. -/
theorem Decl.ctorsCoveredR_iff_of_preRC {decl : Decl .impure} (h : Decl.PreRC decl)
    : Decl.CtorsCoveredR decl ↔ Decl.CtorsCovered decl := by
  rw [Decl.preRC_iff] at h
  unfold Decl.CtorsCoveredR Decl.CtorsCovered
  rcases hv : decl.value with c | e <;> simp only [hv] at h ⊢
  exact Code.ctorsCoveredR_iff_of_letValuesNoMemory h.2

end Lean.Compiler.LCNF.Sem

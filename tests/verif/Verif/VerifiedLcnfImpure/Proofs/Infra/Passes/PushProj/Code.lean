module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Renames
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CollectUsed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Attach
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerState
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Cover
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CasesTypes
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Wp
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CollectUsed

/-!
The pure projection pushing `PushProjSpec.Decl.pushProj` keeps the syntactic facts that the
well-formedness proof needs (`Preserves`).

`Code.pushProj_rel` relates the input and output of the pass in every relation with the closure
properties `PushClosed`, which the syntactic facts, the refinements of the Impure level and of the Heap
level, and the typing instantiate.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec.Refine

open Sem InternalizeSpec
open Sem.Impure

/-! ## Syntactic facts -/

/-- `c` has no instructions that only `insertResetReuse` and later passes introduce. -/
def Code.PreRC (c : Code .impure) : Prop := Code.NoRC c ∧ Code.LetValuesNoMemory c

/-- The syntactic invariants of `S` carry over to `T`. -/
structure Preserves (S T : Code .impure) : Prop where
  fv : ∀ y, Code.fv T y → Code.fv S y
  jfv : ∀ y, Code.jfv T y → Code.jfv S y
  sep : Code.KindsSep S → Code.KindsSep T
  follow : ∀ o, Code.SetsFollow o S → Code.SetsFollow o T
  sets : ∀ o r, Code.SetsFollow o S → Code.setsAfter r T = Code.setsAfter r S
  ctors : ∀ o, Code.SetsFollow o S → Code.CtorsCovered S → Code.CtorsCovered T
  allH : ∀ H : Head → Prop, Code.AllH H S → Code.AllH H T

theorem Preserves.refl (c : Code .impure) : Preserves c c := ⟨
  fun _ => id,
  fun _ => id,
  id,
  fun _ => id,
  fun _ _ _ => rfl,
  fun _ _ => id,
  fun _ => id
⟩

theorem Preserves.trans {a b c : Code .impure} (h₁ : Preserves a b) (h₂ : Preserves b c)
    : Preserves a c := ⟨
  fun y h => h₁.fv y (h₂.fv y h),
  fun y h => h₁.jfv y (h₂.jfv y h),
  fun h => h₂.sep (h₁.sep h),
  fun o h => h₂.follow o (h₁.follow o h),
  fun o r h => (h₂.sets o r (h₁.follow o h)).trans (h₁.sets o r h),
  fun o hs h => h₂.ctors o (h₁.follow o hs) (h₁.ctors o hs h),
  fun H h => h₂.allH H (h₁.allH H h)
⟩

theorem Preserves.preRC {S T : Code .impure} (h : Preserves S T) (hp : Code.PreRC S)
    : Code.PreRC T :=
  ⟨h.allH _ hp.1, h.allH _ hp.2⟩

theorem Preserves.of_eq {a b : Code .impure} (h : a = b) : Preserves a b := h ▸ Preserves.refl a

theorem Preserves.attach (d : CodeDecl .impure) {T T' : Code .impure} (h : Preserves T T')
    : Preserves (attachCodeDecl d T) (attachCodeDecl d T') := by
  cases d with
  | «let» decl =>
    refine ⟨
      fun y hy => ?_,
      h.jfv,
      fun hs => ?_,
      fun o hs => h.follow _ hs,
      fun _ _ _ => rfl,
      fun o hs hc => ?_,
      fun H hk => ⟨hk.1, h.allH H hk.2⟩
    ⟩
    · exact hy.imp_right (And.imp_right (h.fv y))
    · exact ⟨fun hj => hs.1 (h.jfv _ hj), h.sep hs.2⟩
    · simp only [attachCodeDecl] at hs hc ⊢
      rw [Code.ctorsCovered_let] at hc ⊢
      refine ⟨?_, h.ctors _ hs hc.2⟩
      have he := h.sets _ decl.fvarId hs
      have h0 := hc.1
      revert h0
      generalize decl.value = v
      cases v <;> first | (intro h0; exact ObjSetsCover.congr he h0) | (intro; trivial)
  | letValues ps f args =>
    refine ⟨
      fun y hy => hy.imp_right (And.imp_right (h.fv y)),
      h.jfv,
      fun hs => ⟨fun x hj hx => hs.1 x (h.jfv _ hj) hx, h.sep hs.2⟩,
      fun _ hs => h.follow _ hs,
      fun _ _ _ => rfl,
      fun _ hs hc => h.ctors _ hs hc,
      fun H hk => ⟨hk.1, h.allH H hk.2⟩
    ⟩
  | jp decl =>
    simp only [attachCodeDecl]
    refine ⟨
      fun y hy => ?_,
      fun y hy => ?_,
      fun hs => ?_,
      fun o hs => by rcases decl with ⟨⟩; exact ⟨hs.1, h.follow _ hs.2⟩,
      fun o r hs => by rcases decl with ⟨⟩; rfl,
      fun o hs hc => by rcases decl with ⟨⟩; exact ⟨hc.1, h.ctors _ hs.2 hc.2⟩,
      fun H hk => by rcases decl with ⟨⟩; exact ⟨hk.1, hk.2.1, h.allH H hk.2.2⟩
    ⟩
    · rcases (Code.fv_jp _ _ _).1 hy with hy | hy
      · exact (Code.fv_jp _ _ _).2 (.inl hy)
      · exact (Code.fv_jp _ _ _).2 (.inr (h.fv y hy))
    · rcases (Code.jfv_jp _ _ _).1 hy with hy | ⟨hne, hy⟩
      · exact (Code.jfv_jp _ _ _).2 (.inl hy)
      · exact (Code.jfv_jp _ _ _).2 (.inr ⟨hne, h.jfv y hy⟩)
    · have hs := (Code.kindsSep_jp _ _).1 hs
      exact (Code.kindsSep_jp _ _).2 ⟨hs.1, fun hf => hs.2.1 (h.fv _ hf), hs.2.2.1, h.sep hs.2.2.2⟩
  | oset =>
    exact ⟨
      fun z hz => hz.imp_right (Or.imp_right (h.fv z)),
      h.jfv,
      h.sep,
      fun o hs => ⟨hs.1, h.follow _ hs.2⟩,
      fun o r hs => by simp only [attachCodeDecl, Code.setsAfter, h.sets _ r hs.2],
      fun o hs hc => h.ctors _ hs.2 hc,
      fun H hk => ⟨hk.1, h.allH H hk.2⟩
    ⟩
  | uset | sset =>
    exact ⟨
      fun z hz => hz.imp_right (Or.imp_right (h.fv z)),
      h.jfv,
      h.sep,
      fun o hs => ⟨hs.1, h.follow _ hs.2⟩,
      fun o r hs => by simp only [attachCodeDecl, Code.setsAfter, h.sets _ r hs.2],
      fun o hs hc => h.ctors _ hs.2 hc,
      fun H hk => ⟨hk.1, h.allH H hk.2⟩
    ⟩
  | setTag | inc | dec | del =>
    exact ⟨
      fun z hz => hz.imp_right (h.fv z),
      h.jfv,
      h.sep,
      fun o hs => h.follow _ hs,
      fun _ _ _ => rfl,
      fun o hs hc => h.ctors _ hs hc,
      fun H hk => ⟨hk.1, h.allH H hk.2⟩
    ⟩
  | «fun» _ h => nomatch h

theorem Preserves.jpBody
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b b' k : Code .impure}
    (h : Preserves b b')
    : Preserves (.jp ⟨j, n, ps, t, b⟩ k) (.jp ⟨j, n, ps, t, b'⟩ k) := by
  refine ⟨
    fun y hy => ?_,
    fun y hy => ?_,
    fun hs => ?_,
    fun o hs => ⟨h.follow _ hs.1, hs.2⟩,
    fun _ _ _ => rfl,
    fun o hs hc => ⟨h.ctors _ hs.1 hc.1, hc.2⟩,
    fun H hk => ⟨hk.1, h.allH H hk.2.1, hk.2.2⟩
  ⟩
  · exact hy.imp_left (And.imp_right (h.fv y))
  · exact hy.imp_left (h.jfv y)
  · exact ⟨fun y hy => hs.1 y (h.jfv y hy), hs.2.1, h.sep hs.2.2.1, hs.2.2.2⟩

theorem Cases.updateAlts_updateAlts (cs : Cases .impure) (alts alts' : Array (Alt .impure))
    : (cs.updateAlts alts).updateAlts alts' = cs.updateAlts alts' := by
  cases cs; rfl

theorem Preserves.cases
    {cs : Cases .impure} {alts' : Array (Alt .impure)}
    (h : AltsRel (fun _ => Preserves) cs.alts.toList alts'.toList)
    : Preserves (.cases cs) (.cases (cs.updateAlts alts')) := by
  have hcorr : ∀ b ∈ (cs.updateAlts alts').alts, ∃ a ∈ cs.alts, Preserves a.getCode b.getCode := by
    grind [Cases.alts_updateAlts]
  refine ⟨
    fun y hy => ?_,
    fun y hy => ?_,
    fun hs => ?_,
    fun o hs => ?_,
    fun _ _ _ => rfl,
    fun o hs hc => ?_,
    fun H hk => ?_
  ⟩
  · rcases (Code.fv_cases _ _).1 hy with hy | ⟨b, hb, hy⟩
    · grind [Cases.discr_updateAlts, Code.fv_cases]
    · obtain ⟨a, ha, hr⟩ := hcorr b hb
      exact (Code.fv_cases _ _).2 (.inr ⟨a, ha, hr.fv y hy⟩)
  · obtain ⟨b, hb, hy⟩ := (Code.jfv_cases _ _).1 hy
    obtain ⟨a, ha, hr⟩ := hcorr b hb
    exact (Code.jfv_cases _ _).2 ⟨a, ha, hr.jfv y hy⟩
  · refine (Code.kindsSep_cases _).2 fun b hb => ?_
    obtain ⟨a, ha, hr⟩ := hcorr b hb
    exact hr.sep ((Code.kindsSep_cases _).1 hs a ha)
  · rw [Code.setsFollow_cases] at hs ⊢
    intro b hb
    obtain ⟨a, ha, hr⟩ := hcorr b hb
    exact hr.follow _ (hs a ha)
  · rw [Code.ctorsCovered_cases] at hc ⊢
    intro b hb
    obtain ⟨a, ha, hr⟩ := hcorr b hb
    exact hr.ctors _ ((Code.setsFollow_cases _ _).1 hs a ha) (hc a ha)
  · refine Code.AllH.updateAlts h.infos (fun b hb => ?_) hk
    obtain ⟨a, ha, hr⟩ := hcorr b (by rw [Cases.alts_updateAlts]; exact hb)
    exact ⟨a, ha, hr.allH H⟩

/-! ## Alternatives indexed by position -/

theorem AltsRel.of_getElem {R : Option CtorInfo → Code .impure → Code .impure → Prop}
    : {l₁ l₂ : List (Alt .impure)} → l₁.length = l₂.length
      → (∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), AltRel R l₁[i] l₂[i])
      → AltsRel R l₁ l₂
  | [], [], _, _ => trivial
  | a :: l₁, b :: l₂, hlen, h => ⟨
    h 0 (by simp) (by simp),
    AltsRel.of_getElem (by simpa using hlen) fun i h₁ h₂ =>
      h (i + 1) (by simpa using h₁) (by simpa using h₂)
  ⟩
  | [], _ :: _, hlen, _
  | _ :: _, [], hlen, _ => by
    simp at hlen

theorem altRel_updateCode
    {R : Option CtorInfo → Code .impure → Code .impure → Prop}
    (a : Alt .impure)
    {k k' : Code .impure} (h : R (Alt.info? a) k k')
    : AltRel R (a.updateCode k) (a.updateCode k') := by
  cases a with
  | ctorAlt => exact ⟨rfl, h⟩
  | default => exact h
  | alt _ _ _ h => nomatch h

theorem altRel_self_updateCode
    {R : Option CtorInfo → Code .impure → Code .impure → Prop}
    (a : Alt .impure)
    {k' : Code .impure} (h : R (Alt.info? a) a.getCode k')
    : AltRel R a (a.updateCode k') := by
  cases a with
  | ctorAlt => exact ⟨rfl, h⟩
  | default => exact h
  | alt _ _ _ h => nomatch h

/-! ## Sequences of declarations -/

theorem foldr_jfv_mono
    {C C' : Code .impure} (h : ∀ y, Code.jfv C' y → Code.jfv C y)
    : ∀ (K : List (CodeDecl .impure)) (y : FVarId),
      Code.jfv (K.foldr attachCodeDecl C') y → Code.jfv (K.foldr attachCodeDecl C) y
  | [], y, hy => h y hy
  | e :: K, y, hy => by
    cases e with
    | jp decl =>
      simp only [List.foldr_cons, attachCodeDecl] at hy ⊢
      rcases (Code.jfv_jp decl _ y).1 hy with hy | ⟨hne, hy⟩
      · exact (Code.jfv_jp decl _ y).2 (.inl hy)
      · exact (Code.jfv_jp decl _ y).2 (.inr ⟨hne, foldr_jfv_mono h K y hy⟩)
    | «let» | letValues | oset | uset | sset | setTag | inc | dec | del =>
      exact foldr_jfv_mono h K y hy
    | «fun» _ hh => nomatch hh

theorem foldr_setsAfter_congr
    {C C' : Code .impure} (hC : Code.isSet C = false) (hC' : Code.isSet C' = false)
    : ∀ (K : List (CodeDecl .impure)) (r : FVarId),
      Code.setsAfter r (K.foldr attachCodeDecl C') = Code.setsAfter r (K.foldr attachCodeDecl C)
  | [], r => by
    simp only [List.foldr_nil, Code.setsAfter_of_not_isSet hC, Code.setsAfter_of_not_isSet hC']
  | e :: K, r => by
    cases e with
    | oset | uset | sset =>
      simp only [List.foldr_cons, attachCodeDecl, Code.setsAfter,
        foldr_setsAfter_congr hC hC' K r]
    | «let» | letValues | setTag | inc | dec | del => rfl
    | jp decl => rcases decl; rfl
    | «fun» _ hh => nomatch hh

theorem foldr_isSet_congr
    {C C' : Code .impure} (hC : Code.isSet C = false) (hC' : Code.isSet C' = false)
    : ∀ (K : List (CodeDecl .impure)),
      Code.isSet (K.foldr attachCodeDecl C') = Code.isSet (K.foldr attachCodeDecl C)
  | [] => by simp [hC, hC']
  | e :: K => by
    cases e with
    | «let» => simp only [List.foldr_cons, attachCodeDecl, Code.isSet, foldr_isSet_congr hC hC' K]
    | jp decl => rcases decl; rfl
    | «fun» _ hh => nomatch hh
    | _ => rfl

theorem foldr_follow
    {C C' : Code .impure} (h : ∀ o, Code.SetsFollow o C → Code.SetsFollow o C')
    : ∀ (K : List (CodeDecl .impure)) (o : Option FVarId),
      Code.SetsFollow o (K.foldr attachCodeDecl C)
        → Code.SetsFollow o (K.foldr attachCodeDecl C')
  | [], o, hs => h o hs
  | e :: K, o, hs => by
    cases e with
    | «let» d => exact foldr_follow h K _ hs
    | jp decl =>
      rcases decl
      simp only [List.foldr_cons, attachCodeDecl, Code.SetsFollow] at hs ⊢
      exact ⟨hs.1, foldr_follow h K none hs.2⟩
    | oset | uset | sset =>
      simp only [List.foldr_cons, attachCodeDecl, Code.SetsFollow] at hs ⊢
      exact ⟨hs.1, foldr_follow h K o hs.2⟩
    | letValues | setTag | inc | dec | del =>
      exact foldr_follow h K none hs
    | «fun» _ hh => nomatch hh

theorem foldr_ctors
    {C C' : Code .impure} (hC : Code.isSet C = false) (hC' : Code.isSet C' = false)
    (h : Code.CtorsCovered C → Code.CtorsCovered C')
    : ∀ (K : List (CodeDecl .impure)),
      Code.CtorsCovered (K.foldr attachCodeDecl C) → Code.CtorsCovered (K.foldr attachCodeDecl C')
  | [], hc => h hc
  | e :: K, hc => by
    cases e with
    | «let» d =>
      simp only [List.foldr_cons, attachCodeDecl] at hc ⊢
      rw [Code.ctorsCovered_let] at hc ⊢
      refine ⟨?_, foldr_ctors hC hC' h K hc.2⟩
      have he := foldr_setsAfter_congr hC hC' K d.fvarId
      have h0 := hc.1
      revert h0
      generalize d.value = v
      cases v <;> first | (intro h0; exact ObjSetsCover.congr he h0) | (intro; trivial)
    | jp decl =>
      rcases decl
      simp only [List.foldr_cons, attachCodeDecl, Code.CtorsCovered] at hc ⊢
      exact ⟨hc.1, foldr_ctors hC hC' h K hc.2⟩
    | letValues | oset | uset | sset | setTag | inc | dec | del =>
      exact foldr_ctors hC hC' h K hc
    | «fun» _ hh => nomatch hh

theorem foldr_allH
    {H : Head → Prop} {C C' : Code .impure} (h : Code.AllH H C → Code.AllH H C')
    : ∀ (K : List (CodeDecl .impure)),
      Code.AllH H (K.foldr attachCodeDecl C) → Code.AllH H (K.foldr attachCodeDecl C')
  | [], hk => h hk
  | e :: K, hk => by
    cases e with
    | jp decl =>
      rcases decl
      simp only [List.foldr_cons, attachCodeDecl] at hk ⊢
      exact ⟨hk.1, hk.2.1, foldr_allH h K hk.2.2⟩
    | «let» | letValues | oset | uset | sset | setTag | inc | dec | del =>
      simp only [List.foldr_cons, attachCodeDecl] at hk ⊢
      exact ⟨hk.1, foldr_allH h K hk.2⟩
    | «fun» _ hh => nomatch hh

/-! ## Moving a projection or partial application into the alternatives -/

/-- Projection values that `pushProj` moves in every occurrence. -/
def IsProj : LetValue .impure → Prop
  | .oproj .. | .uproj .. | .sproj .. => True
  | _ => False

/-- Partial applications that `pushProj` moves when `sinkPaps` is enabled. -/
def IsPap : LetValue .impure → Prop
  | .pap .. => True
  | _ => False

/-- The values that `pushProj` moves when `sinkPaps` is set. -/
def CanSink (sinkPaps : Bool) (v : LetValue .impure) : Prop :=
  IsProj v ∨ (sinkPaps = true ∧ IsPap v)

theorem CanSink.setsTarget {sinkPaps : Bool} {v : LetValue .impure} (h : CanSink sinkPaps v)
    (o : Option FVarId) (x : FVarId) : LetValue.setsTarget o x v = none := by
  rcases h with h | ⟨-, h⟩ <;> cases v <;> simp [IsProj, IsPap, LetValue.setsTarget] at h ⊢

/-- A projection or partial application is stuck or produces a unique value, trace-independently. -/
theorem Impure.LetValue.wp_det_of_canSink
    {sinkPaps : Bool} {sig : Sigs} {Δ : Env} {ρ : ValEnv} {type : Expr} {t : Impure.Trace}
    {K : Impure.Post} {v : LetValue .impure} (hv : CanSink sinkPaps v)
    (h : LetValue.wp sig Δ ρ type v t K)
    : ∃ r, K t r ∧ ∀ t' (K' : Impure.Post), K' t' r → LetValue.wp sig Δ ρ type v t' K' := by
  rcases hv with hv | ⟨-, hv⟩
  · cases v <;> simp only [IsProj] at hv
      <;> simp only [LetValue.wp, Option.Holds_bind, Option.Holds_pure] at h ⊢ <;> grind
  · cases v <;> simp only [IsPap] at hv
    simp only [LetValue.wp, Option.Holds_bind, Option.Holds_pure] at h ⊢
    grind

/-- The variables bound by a `CodeDecl` in its continuation. -/
def DeclBinds : CodeDecl .impure → FVarId → Prop
  | .let d, x => x = d.fvarId
  | .letValues ps _ _, x => x ∈ ps.toList.map (·.fvarId)
  | .jp d, x => x = d.fvarId
  | _, _ => False

/-- The free variables read by a `CodeDecl` (as collected by `CodeDecl.collectUsed`). -/
def DeclFV : CodeDecl .impure → FVarId → Prop
  | .let d, y => LetValue.fv d.value y
  | .letValues _ _ args, y => .fvar y ∈ args
  | .jp d, y => Code.fv d.value y
  | .oset x _ a, y => y = x ∨ a = .fvar y
  | .uset x _ z, y | .sset x _ _ z _, y => y = x ∨ y = z
  | .setTag x _, y | .inc x .., y | .dec x .., y | .del x, y => y = x
  | .fun _ h, _ => nomatch h

/-- The type annotations inside a `CodeDecl` are closed. -/
def DeclTypesClosed : CodeDecl .impure → Prop
  | .let d => d.type.hasFVar = false
  | .letValues ps _ _ => ∀ p ∈ ps.toList, p.type.hasFVar = false
  | .jp d =>
    d.type.hasFVar = false ∧ (∀ p ∈ d.params.toList, p.type.hasFVar = false)
      ∧ Code.TypesClosed d.value
  | _ => True

theorem collectUsed_decl_contains
    (e : CodeDecl .impure) (ht : DeclTypesClosed e) {s : FVarIdHashSet} {y : FVarId}
    (h : s.contains y = true ∨ DeclFV e y)
    : (e.collectUsed s).contains y = true := by
  cases e with
  | «let» d =>
    exact CodeDecl.collectUsed_let_contains d ht h
  | letValues ps _ args =>
    simp only [CodeDecl.collectUsed, collectParams_of_closed ht]
    exact collectArgs_contains args h
  | jp d =>
    simp only [CodeDecl.collectUsed, FunDecl.collectUsed,
      collectType_of_closed ht.1, collectParams_of_closed ht.2.1]
    exact Code.collectUsed_contains d.value ht.2.2 h
  | oset x i a =>
    simp only [CodeDecl.collectUsed]
    rcases h with h | rfl | h
    · cases a <;> simp [FVarIdHashSet.contains_insert, h]
    · cases a <;> simp [FVarIdHashSet.contains_insert]
    · subst h; simp [FVarIdHashSet.contains_insert]
  | uset x i z | sset x i o z ty =>
    simp only [CodeDecl.collectUsed]
    rcases h with h | rfl | rfl <;> simp [FVarIdHashSet.contains_insert, *]
  | setTag x _ | inc x _ _ _ | dec x _ _ _ _ | del x =>
    simp only [CodeDecl.collectUsed]
    rcases h with h | rfl <;> simp [FVarIdHashSet.contains_insert, *]
  | «fun» _ hh => nomatch hh

section Sink

variable {b : LetDecl .impure} {cs : Cases .impure} {alts' : Array (Alt .impure)}

/-- The alternatives after moving `b` into some of them. -/
abbrev SinkRel (b : LetDecl .impure) (k k' : Code .impure) : Prop :=
  k' = .let b k ∨ (k' = k ∧ ¬ Code.fv k b.fvarId)

/-- The side conditions on the declarations that `b` moves past. -/
def SinkPast (b : LetDecl .impure) (K : List (CodeDecl .impure)) : Prop :=
  ∀ e ∈ K,
    (∀ x, DeclBinds e x → x ≠ b.fvarId ∧ ¬ LetValue.fv b.value x)
      ∧ ¬ DeclFV e b.fvarId

theorem sink_fv
    (hd : cs.discr ≠ b.fvarId) (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    : ∀ (K : List (CodeDecl .impure)),
      SinkPast b K
        → ∀ y,
          Code.fv (K.foldr attachCodeDecl (.cases (cs.updateAlts alts'))) y
            → (Code.fv (K.foldr attachCodeDecl (.cases cs)) y ∧ y ≠ b.fvarId)
              ∨ LetValue.fv b.value y
  | [], _, y, hy => by
    simp only [List.foldr_nil] at hy ⊢
    rcases (Code.fv_cases _ _).1 hy with hy | ⟨a', ha', hy⟩
    · rw [Cases.discr_updateAlts] at hy
      exact .inl ⟨(Code.fv_cases _ _).2 (.inl hy), hy ▸ hd⟩
    · rw [Cases.alts_updateAlts] at ha'
      obtain ⟨a, ha, hr⟩ := halts.exists_of_mem_right (by simpa using ha')
      have ha : a ∈ cs.alts := by simpa using ha
      rcases hr with hr | ⟨hr, hnf⟩ <;> rw [hr] at hy
      · rcases hy with hy | ⟨hne, hy⟩
        · exact .inr hy
        · exact .inl ⟨(Code.fv_cases _ _).2 (.inr ⟨a, ha, hy⟩), hne⟩
      · exact .inl ⟨(Code.fv_cases _ _).2 (.inr ⟨a, ha, hy⟩), fun he => hnf (he ▸ hy)⟩
  | e :: K, hK, y, hy => by
    have ⟨_, hfv⟩ := hK e List.mem_cons_self
    have hK' : SinkPast b K := fun e' he' => hK e' (List.mem_cons_of_mem _ he')
    cases e with
    | «let» d =>
      simp only [List.foldr_cons, attachCodeDecl] at hy ⊢
      rcases hy with hy | ⟨hne, hy⟩
      · exact .inl ⟨.inl hy, fun he => hfv (he ▸ hy)⟩
      · rcases sink_fv hd halts K hK' y hy with ⟨hy, hne'⟩ | hy
        · exact .inl ⟨.inr ⟨hne, hy⟩, hne'⟩
        · exact .inr hy
    | letValues ps f args =>
      simp only [List.foldr_cons, attachCodeDecl] at hy ⊢
      rcases hy with hy | ⟨hnp, hy⟩
      · exact .inl ⟨.inl hy, fun he => hfv (he ▸ hy)⟩
      · rcases sink_fv hd halts K hK' y hy with ⟨hy, hne'⟩ | hy
        · exact .inl ⟨.inr ⟨hnp, hy⟩, hne'⟩
        · exact .inr hy
    | jp decl =>
      simp only [List.foldr_cons, attachCodeDecl] at hy ⊢
      rcases (Code.fv_jp decl _ y).1 hy with ⟨hnp, hy⟩ | hy
      · exact .inl ⟨(Code.fv_jp decl _ y).2 (.inl ⟨hnp, hy⟩), fun he => hfv (he ▸ hy)⟩
      · rcases sink_fv hd halts K hK' y hy with ⟨hy, hne'⟩ | hy
        · exact .inl ⟨(Code.fv_jp decl _ y).2 (.inr hy), hne'⟩
        · exact .inr hy
    | oset x i a =>
      simp only [List.foldr_cons, attachCodeDecl, Code.fv] at hy ⊢
      rcases hy with rfl | hy | hy
      · exact .inl ⟨.inl rfl, fun he => hfv (.inl he.symm)⟩
      · exact .inl ⟨.inr (.inl hy), fun he => hfv (.inr (he ▸ hy))⟩
      · rcases sink_fv hd halts K hK' y hy with ⟨hy, hne'⟩ | hy
        · exact .inl ⟨.inr (.inr hy), hne'⟩
        · exact .inr hy
    | uset x i z | sset x i o z ty =>
      simp only [List.foldr_cons, attachCodeDecl, Code.fv] at hy ⊢
      rcases hy with rfl | rfl | hy
      · exact .inl ⟨.inl rfl, fun he => hfv (.inl he.symm)⟩
      · exact .inl ⟨.inr (.inl rfl), fun he => hfv (.inr he.symm)⟩
      · rcases sink_fv hd halts K hK' y hy with ⟨hy, hne'⟩ | hy
        · exact .inl ⟨.inr (.inr hy), hne'⟩
        · exact .inr hy
    | setTag x _ | inc x _ _ _ | dec x _ _ _ _ | del x =>
      simp only [List.foldr_cons, attachCodeDecl, Code.fv] at hy ⊢
      rcases hy with rfl | hy
      · exact .inl ⟨.inl rfl, fun he => hfv he.symm⟩
      · rcases sink_fv hd halts K hK' y hy with ⟨hy, hne'⟩ | hy
        · exact .inl ⟨.inr hy, hne'⟩
        · exact .inr hy
    | «fun» _ hh => nomatch hh

theorem sink_alts
    (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    {a' : Alt .impure} (ha' : a' ∈ (cs.updateAlts alts').alts)
    : ∃ a ∈ cs.alts, SinkRel b a.getCode a'.getCode := by
  grind [Cases.alts_updateAlts]

theorem sink_jfv
    (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    (y : FVarId) (hy : Code.jfv (.cases (cs.updateAlts alts')) y)
    : Code.jfv (.cases cs) y := by
  obtain ⟨a', ha', hy⟩ := (Code.jfv_cases _ _).1 hy
  obtain ⟨a, ha, hr⟩ := sink_alts halts ha'
  rcases hr with hr | ⟨hr, -⟩ <;> rw [hr] at hy <;> exact (Code.jfv_cases _ _).2 ⟨a, ha, hy⟩

theorem sink_sep
    (hd : cs.discr ≠ b.fvarId) (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    : ∀ (K : List (CodeDecl .impure)),
      SinkPast b K
        → ¬ Code.jfv (K.foldr attachCodeDecl (.cases cs)) b.fvarId
        → Code.KindsSep (K.foldr attachCodeDecl (.cases cs))
        → Code.KindsSep (K.foldr attachCodeDecl (.cases (cs.updateAlts alts')))
  | [], _, hx, hs => by
    simp only [List.foldr_nil] at hx hs ⊢
    refine (Code.kindsSep_cases _).2 fun a' ha' => ?_
    obtain ⟨a, ha, hr⟩ := sink_alts halts ha'
    have hsa := (Code.kindsSep_cases _).1 hs a ha
    rcases hr with hr | ⟨hr, -⟩ <;> rw [hr]
    · exact ⟨fun hj => hx ((Code.jfv_cases _ _).2 ⟨a, ha, hj⟩), hsa⟩
    · exact hsa
  | e :: K, hK, hx, hs => by
    have ⟨hbind, _⟩ := hK e List.mem_cons_self
    have hK' : SinkPast b K := fun e' he' => hK e' (List.mem_cons_of_mem _ he')
    cases e with
    | «let» d =>
      simp only [List.foldr_cons, attachCodeDecl, Code.KindsSep] at hx hs ⊢
      exact ⟨
        fun hj => hs.1 (foldr_jfv_mono (sink_jfv halts) K d.fvarId hj),
        sink_sep hd halts K hK' hx hs.2
      ⟩
    | letValues ps f args =>
      simp only [List.foldr_cons, attachCodeDecl, Code.KindsSep] at hx hs ⊢
      exact ⟨
        fun x hj hx' => hs.1 x (foldr_jfv_mono (sink_jfv halts) K x hj) hx',
        sink_sep hd halts K hK' hx hs.2
      ⟩
    | jp decl =>
      obtain ⟨hne, hbv⟩ := hbind decl.fvarId rfl
      simp only [List.foldr_cons, attachCodeDecl] at hx hs ⊢
      have hs := (Code.kindsSep_jp decl _).1 hs
      refine (Code.kindsSep_jp decl _).2 ⟨hs.1, fun hf => ?_, hs.2.2.1, ?_⟩
      · rcases sink_fv hd halts K hK' decl.fvarId hf with ⟨hf', -⟩ | hbv'
        · exact hs.2.1 hf'
        · exact hbv hbv'
      · refine sink_sep hd halts K hK' (fun hj => ?_) hs.2.2.2
        exact hx ((Code.jfv_jp decl _ b.fvarId).2 (.inr ⟨Ne.symm hne, hj⟩))
    | oset | uset | sset | setTag | inc | dec | del =>
      exact sink_sep hd halts K hK' hx hs
    | «fun» _ hh => nomatch hh

theorem Preserves.sink
    {sinkPaps : Bool} (hb : CanSink sinkPaps b.value)
    {K : List (CodeDecl .impure)} (hK : SinkPast b K)
    (hd : cs.discr ≠ b.fvarId) (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    : Preserves (.let b (K.foldr attachCodeDecl (.cases cs)))
      (K.foldr attachCodeDecl (.cases (cs.updateAlts alts'))) := by
  have hsalt
      : ∀ a' ∈ (cs.updateAlts alts').alts, ∃ a ∈ cs.alts,
        (Code.SetsFollow none a.getCode → Code.SetsFollow none a'.getCode)
          ∧ (Code.CtorsCovered a.getCode → Code.CtorsCovered a'.getCode) := by
    intro a' ha'
    obtain ⟨a, ha, hr⟩ := sink_alts halts ha'
    refine ⟨a, ha, ?_⟩
    rcases hr with hr | ⟨hr, -⟩ <;> rw [hr]
    · refine ⟨fun h => ?_, fun h => ⟨?_, h⟩⟩
      · rw [Code.setsFollow_let, hb.setsTarget]; exact h
      · rcases hb with hb | ⟨-, hb⟩ <;> generalize b.value = v at hb ⊢
          <;> cases v <;> simp [IsProj, IsPap] at hb ⊢
    · exact ⟨id, id⟩
  refine ⟨
    fun y hy => ?_,
    fun y hy => ?_,
    fun hs => ?_,
    fun o hs => ?_,
    fun o r hs => ?_,
    fun o hs hc => ?_,
    fun H hk => ?_
  ⟩
  · rcases sink_fv hd halts K hK y hy with ⟨hy, hne⟩ | hy
    · exact .inr ⟨hne, hy⟩
    · exact .inl hy
  · exact foldr_jfv_mono (sink_jfv halts) K y hy
  · exact sink_sep hd halts K hK hs.1 hs.2
  · rw [Code.setsFollow_let, hb.setsTarget] at hs
    have hns : Code.isSet (K.foldr attachCodeDecl (.cases cs)) = false := hs.not_isSet
    have hns' : Code.isSet (K.foldr attachCodeDecl (.cases (cs.updateAlts alts'))) = false := by
      rw [foldr_isSet_congr (C := .cases cs) (C' := .cases (cs.updateAlts alts')) rfl rfl K, hns]
    have :=
      foldr_follow (C := .cases cs) (C' := .cases (cs.updateAlts alts'))
        (fun o h => by
          rw [Code.setsFollow_cases] at h ⊢
          intro a' ha'
          obtain ⟨a, ha, hf, -⟩ := hsalt a' ha'
          exact hf (h a ha))
        K none hs
    exact this.of_not_isSet hns'
  · rw [Code.setsFollow_let, hb.setsTarget] at hs
    have hns : Code.isSet (K.foldr attachCodeDecl (.cases cs)) = false := hs.not_isSet
    have hns' : Code.isSet (K.foldr attachCodeDecl (.cases (cs.updateAlts alts'))) = false := by
      rw [foldr_isSet_congr (C := .cases cs) (C' := .cases (cs.updateAlts alts')) rfl rfl K, hns]
    rw [Code.setsAfter_of_not_isSet hns']; rfl
  · rw [Code.ctorsCovered_let] at hc
    refine foldr_ctors rfl rfl (fun h => ?_) K hc.2
    rw [Code.ctorsCovered_cases] at h ⊢
    intro a' ha'
    obtain ⟨a, ha, -, hcv⟩ := hsalt a' ha'
    exact hcv (h a ha)
  · obtain ⟨hbH, hk⟩ := hk
    refine foldr_allH (fun h => ?_) K hk
    refine Code.AllH.updateAlts halts.infos (fun a' ha' => ?_) h
    obtain ⟨a, ha, hr⟩ := sink_alts halts (by rw [Cases.alts_updateAlts]; exact ha')
    refine ⟨a, ha, fun h => ?_⟩
    rcases hr with hr | ⟨hr, -⟩ <;> rw [hr]
    · exact ⟨hbH, h⟩
    · exact h

end Sink

/-! ## Relations that `pushProjGo` establishes -/

/--
The closure properties of a relation `R` between code that make `Code.pushProjGo` relate its input
to its output: `R` is a preorder, a congruence for the instructions in front of a `cases`, for join
point bodies and for alternatives, and it holds when a projection (or, if `sinkPaps`, a partial
application) moves into the alternatives.
-/
structure PushClosed (sinkPaps : Bool) (R : Code .impure → Code .impure → Prop) : Prop where
  refl : ∀ c, R c c
  trans : ∀ {a b c : Code .impure}, R a b → R b c → R a c
  attach
    : ∀ (d : CodeDecl .impure) {T T' : Code .impure},
      R T T' → R (attachCodeDecl d T) (attachCodeDecl d T')
  jpBody
    : ∀ {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b b' k : Code .impure},
      R b b' → R (.jp ⟨j, n, ps, t, b⟩ k) (.jp ⟨j, n, ps, t, b'⟩ k)
  cases
    : ∀ {cs : Cases .impure} {alts' : Array (Alt .impure)},
      AltsRel (fun _ => R) cs.alts.toList alts'.toList
        → R (.cases cs) (.cases (cs.updateAlts alts'))
  sink
    : ∀ {b : LetDecl .impure} {cs : Cases .impure} {alts' : Array (Alt .impure)}
        {K : List (CodeDecl .impure)},
      CanSink sinkPaps b.value → SinkPast b K
        → (sinkPaps = false → ∀ e ∈ K, ∃ d, e = .let d ∧ IsProj d.value)
        → cs.discr ≠ b.fvarId → AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList
        → R (.let b (K.foldr attachCodeDecl (.cases cs)))
          (K.foldr attachCodeDecl (.cases (cs.updateAlts alts')))

theorem PushClosed.of_eq
    {sinkPaps : Bool} {R : Code .impure → Code .impure → Prop} (hR : PushClosed sinkPaps R)
    {a b : Code .impure} (h : a = b)
    : R a b :=
  h ▸ hR.refl a

theorem PushClosed.attachCodeDecls
    {sinkPaps : Bool} {R : Code .impure → Code .impure → Prop} (hR : PushClosed sinkPaps R)
    (ds : Array (CodeDecl .impure))
    {T T' : Code .impure} (h : R T T')
    : R (attachCodeDecls ds T) (attachCodeDecls ds T') := by
  rw [attachCodeDecls_eq_foldr, attachCodeDecls_eq_foldr]
  induction ds.toList with
  | nil => exact h
  | cons d ds ih => exact hR.attach d ih

theorem Preserves.pushClosed (sinkPaps : Bool) : PushClosed sinkPaps Preserves := ⟨
  Preserves.refl,
  Preserves.trans,
  Preserves.attach,
  Preserves.jpBody,
  Preserves.cases,
  fun hb hK _ hd halts => Preserves.sink hb hK hd halts
⟩

/-! ## `pushProjsGo` -/

/--
`e` may precede `e'`: if `e` is a `let` and `e'` binds a variable in its continuation, they bind
different variables and `e` does not read the variable of `e'`.
-/
def Sep (e e' : CodeDecl .impure) : Prop :=
  ∀ d x, e = .let d → DeclBinds e' x → d.fvarId ≠ x ∧ ¬ LetValue.fv d.value x

theorem Sep.of_no_binder {e e' : CodeDecl .impure} (h : ∀ x, ¬ DeclBinds e' x) : Sep e e' :=
  fun _ x _ he' => absurd he' (h x)

/-- `cs` with the declarations `p[i]` in front of alternative `i`. -/
def casesWith (cs : Cases .impure) (p : Array (Array (CodeDecl .impure))) : Code .impure :=
  .cases (cs.updateAlts (cs.alts.mapIdx fun i a => a.updateCode (attachCodeDecls p[i]! a.getCode)))

theorem getElem!_mapIdx_of_lt
    [Inhabited β] {xs : Array α} {f : Nat → α → β} {i : Nat} [Inhabited α] (h : i < xs.size)
    : (xs.mapIdx f)[i]! = f i xs[i]! := by
  rw [getElem!_pos (xs.mapIdx f) i (by simpa using h), Array.getElem_mapIdx, getElem!_pos xs i h]

theorem getElem!_map_of_lt
    [Inhabited β] {xs : Array α} {f : α → β} {i : Nat} [Inhabited α] (h : i < xs.size)
    : (xs.map f)[i]! = f xs[i]! := by
  rw [getElem!_pos (xs.map f) i (by simpa using h), Array.getElem_map, getElem!_pos xs i h]

theorem attachCodeDecls_singleton (e : CodeDecl .impure) (k : Code .impure)
    : attachCodeDecls #[e] k = attachCodeDecl e k := by
  simp [attachCodeDecls_eq_foldr]

/-- The state of `pushProjsGo` processing the declarations `D₀` in front of `cs`. -/
structure GoInv (sinkPaps : Bool)
    (cs : Cases .impure) (D₀ decls : Array (CodeDecl .impure))
    (pushed : Array (Array (CodeDecl .impure))) (altsUsed : Array FVarIdHashSet)
    (ctx : Array (CodeDecl .impure)) (ctxUsed : FVarIdHashSet) (firstPap : Nat)
    : Prop where
  pushed_size : pushed.size = cs.alts.size
  used_size : altsUsed.size = cs.alts.size
  altsUsed
    : ∀ i (h : i < cs.alts.size) y,
      Code.fv (attachCodeDecls pushed[i]! cs.alts[i].getCode) y → altsUsed[i]!.contains y = true
  ctxUsed
    : ∀ y,
      (y = cs.discr ∨ ∃ e ∈ ctx, DeclFV e y) → ctxUsed.contains y = true
  ctx_proj : sinkPaps = false → ∀ e ∈ ctx, ∃ d, e = .let d ∧ IsProj d.value
  firstPap_false : sinkPaps = false → decls.size ≤ firstPap
  decls_pairwise : decls.toList.Pairwise Sep
  decls_ctx : ∀ e ∈ decls, ∀ e' ∈ ctx, Sep e e'
  decls_pushed : ∀ i < cs.alts.size, ∀ e ∈ decls, ∀ e' ∈ pushed[i]!, Sep e e'
  pushed_pairwise : ∀ i < cs.alts.size, pushed[i]!.toList.Pairwise Sep
  pushed_mem : ∀ i < cs.alts.size, ∀ e ∈ pushed[i]!, e ∈ D₀
  decls_mem : ∀ e ∈ decls, e ∈ D₀
  decls_types : ∀ e ∈ decls, DeclTypesClosed e

/-- What the alternatives receive from `pushProjsGo`. -/
structure GoOut
    (cs : Cases .impure) (D₀ : Array (CodeDecl .impure)) (pushed : Array (Array (CodeDecl .impure)))
    : Prop where
  size : pushed.size = cs.alts.size
  pairwise : ∀ i < cs.alts.size, pushed[i]!.toList.Pairwise Sep
  mem : ∀ i < cs.alts.size, ∀ e ∈ pushed[i]!, e ∈ D₀

theorem GoInv.out
    {sinkPaps cs D₀ decls pushed altsUsed ctx ctxUsed firstPap}
    (h : GoInv sinkPaps cs D₀ decls pushed altsUsed ctx ctxUsed firstPap)
    : GoOut cs D₀ pushed :=
  ⟨h.pushed_size, h.pushed_pairwise, h.pushed_mem⟩

theorem pairwise_push
    {l : Array (CodeDecl .impure)} {e : CodeDecl .impure} (h : (l.push e).toList.Pairwise Sep)
    : l.toList.Pairwise Sep ∧ ∀ e' ∈ l, Sep e' e := by
  grind

theorem push_step
    {sinkPaps : Bool} {R : Code .impure → Code .impure → Prop} (hR : PushClosed sinkPaps R)
    {cs : Cases .impure} {D₀ bs : Array (CodeDecl .impure)} {d : LetDecl .impure}
    {pushed : Array (Array (CodeDecl .impure))} {altsUsed : Array FVarIdHashSet}
    {ctx : Array (CodeDecl .impure)} {ctxUsed : FVarIdHashSet} {firstPap : Nat}
    (hinv : GoInv sinkPaps cs D₀ (bs.push (.let d)) pushed altsUsed ctx ctxUsed firstPap)
    (hp : CanSink sinkPaps d.value) (hu : ctxUsed.contains d.fvarId = false)
    : R (attachCodeDecls (bs.push (.let d)) (attachCodeDecls ctx.reverse (casesWith cs pushed)))
        (attachCodeDecls bs
          (attachCodeDecls ctx.reverse
            (casesWith cs
              (pushed.mapIdx fun i ds =>
                if altsUsed[i]!.contains d.fvarId then #[CodeDecl.let d] ++ ds else ds))))
      ∧ GoInv sinkPaps cs D₀ bs
        (pushed.mapIdx fun i ds =>
          if altsUsed[i]!.contains d.fvarId then #[CodeDecl.let d] ++ ds else ds)
        (altsUsed.map fun used =>
          if used.contains d.fvarId then (CodeDecl.let d).collectUsed used else used)
        ctx ctxUsed firstPap := by
  have hmem : CodeDecl.let d ∈ bs.push (.let d) := by simp
  have hdt : d.type.hasFVar = false := hinv.decls_types _ hmem
  obtain ⟨hpw, hsep⟩ := pairwise_push hinv.decls_pairwise
  have hnu : ∀ y, ctxUsed.contains y = true → y ≠ d.fvarId := by
    rintro y hy rfl; rw [hu] at hy; cases hy
  have hpushed
      : ∀ i (h : i < cs.alts.size),
        (pushed.mapIdx fun i ds =>
            if altsUsed[i]!.contains d.fvarId then #[CodeDecl.let d] ++ ds else ds)[i]!
          = if altsUsed[i]!.contains d.fvarId then
              #[CodeDecl.let d] ++ pushed[i]!
            else
              pushed[i]! := fun i h =>
    getElem!_mapIdx_of_lt (by rw [hinv.pushed_size]; exact h)
  refine ⟨
    ?_,
    ⟨
      by simp [hinv.pushed_size],
      by simp [hinv.used_size],
      ?_,
      hinv.ctxUsed,
      hinv.ctx_proj,
      fun hf => Nat.le_trans (by simp) (hinv.firstPap_false hf),
      hpw,
      fun e he => hinv.decls_ctx e (by simp [he]),
      ?_,
      ?_,
      ?_,
      fun e he => hinv.decls_mem e (by simp [he]),
      fun e he => hinv.decls_types e (by simp [he])
    ⟩
  ⟩
  · rw [attachCodeDecls_push]
    refine hR.attachCodeDecls bs ?_
    simp only [attachCodeDecl, casesWith, attachCodeDecls_eq_foldr ctx.reverse]
    have hsink := fun hK hP hd halts =>
      hR.sink (b := d)
        (cs :=
          cs.updateAlts (cs.alts.mapIdx fun i a =>
            a.updateCode (attachCodeDecls pushed[i]! a.getCode)))
        (alts' :=
          cs.alts.mapIdx fun i a =>
            a.updateCode (attachCodeDecls
              (pushed.mapIdx fun i ds =>
                if altsUsed[i]!.contains d.fvarId then #[CodeDecl.let d] ++ ds else ds)[i]!
              a.getCode))
        (K := ctx.reverse.toList) hp hK hP hd halts
    simp only [Cases.updateAlts_updateAlts] at hsink
    refine hsink (fun e he => ?_) (fun hf e he => hinv.ctx_proj hf e (by simpa using he)) ?_ ?_
    · have he' : e ∈ ctx := by simpa using he
      refine ⟨fun x hx => ?_, fun hfv => hnu _ (hinv.ctxUsed _ (.inr ⟨e, he', hfv⟩)) rfl⟩
      obtain ⟨hne, hfv⟩ := hinv.decls_ctx _ hmem _ he' d x rfl hx
      exact ⟨Ne.symm hne, hfv⟩
    · rw [Cases.discr_updateAlts]
      exact hnu _ (hinv.ctxUsed _ (.inl rfl))
    · rw [Cases.alts_updateAlts]
      refine AltsRel.of_getElem (by simp) fun i h₁ h₂ => ?_
      have hi : i < cs.alts.size := by simpa using h₁
      simp only [Array.getElem_toList, Array.getElem_mapIdx]
      refine altRel_updateCode _ ?_
      rw [hpushed i hi]
      split
      · next hc =>
          left
          rw [attachCodeDecls_append, attachCodeDecls_singleton]
          rfl
      · next hc =>
          refine .inr ⟨rfl, fun hf => hc ?_⟩
          exact hinv.altsUsed i hi _ hf
  · intro i hi y hy
    rw [getElem!_map_of_lt (by rw [hinv.used_size]; exact hi)]
    rw [hpushed i hi] at hy
    split
    · next hc =>
        simp only [hc, ↓ reduceIte, attachCodeDecls_append, attachCodeDecls_singleton] at hy
        refine CodeDecl.collectUsed_let_contains d hdt ?_
        rcases hy with hy | ⟨-, hy⟩
        · exact .inr hy
        · exact .inl (hinv.altsUsed i hi y hy)
    · next hc =>
        simp only [hc, Bool.false_eq_true, ↓ reduceIte] at hy
        exact hinv.altsUsed i hi y hy
  · intro i hi e he e' he'
    rw [hpushed i hi] at he'
    split at he'
    · rcases (by simpa using he' : e' = .let d ∨ e' ∈ pushed[i]!) with rfl | he'
      · exact hsep e he
      · exact hinv.decls_pushed i hi e (by simp [he]) e' he'
    · exact hinv.decls_pushed i hi e (by simp [he]) e' he'
  · intro i hi
    rw [hpushed i hi]
    split
    · rw [Array.toList_append]
      simp only [List.singleton_append, List.pairwise_cons]
      exact ⟨fun e' he' => hinv.decls_pushed i hi _ hmem e' (by simpa using he'),
        hinv.pushed_pairwise i hi⟩
    · exact hinv.pushed_pairwise i hi
  · intro i hi e he
    rw [hpushed i hi] at he
    split at he
    · rcases (by simpa using he : e = .let d ∨ e ∈ pushed[i]!) with rfl | he
      · exact hinv.decls_mem _ hmem
      · exact hinv.pushed_mem i hi e he
    · exact hinv.pushed_mem i hi e he

theorem skip_step
    {sinkPaps : Bool} {cs : Cases .impure} {D₀ bs : Array (CodeDecl .impure)} {b : CodeDecl .impure}
    {pushed : Array (Array (CodeDecl .impure))} {altsUsed : Array FVarIdHashSet}
    {ctx : Array (CodeDecl .impure)} {ctxUsed : FVarIdHashSet} {firstPap : Nat}
    (hinv : GoInv sinkPaps cs D₀ (bs.push b) pushed altsUsed ctx ctxUsed firstPap)
    (hp : sinkPaps = false → ∃ d, b = .let d ∧ IsProj d.value)
    (C : Code .impure)
    : attachCodeDecls (bs.push b) (attachCodeDecls ctx.reverse C)
        = attachCodeDecls bs (attachCodeDecls (ctx.push b).reverse C)
      ∧ GoInv sinkPaps cs D₀ bs pushed altsUsed (ctx.push b) (b.collectUsed ctxUsed) firstPap := by
  have hmem : b ∈ bs.push b := by simp
  have hdt : DeclTypesClosed b := hinv.decls_types _ hmem
  obtain ⟨hpw, hsep⟩ := pairwise_push hinv.decls_pairwise
  refine ⟨
    ?_,
    ⟨
      hinv.pushed_size,
      hinv.used_size,
      hinv.altsUsed,
      ?_,
      ?_,
      fun hf => Nat.le_trans (by simp) (hinv.firstPap_false hf),
      hpw,
      ?_,
      fun i hi e he => hinv.decls_pushed i hi e (by simp [he]),
      hinv.pushed_pairwise,
      hinv.pushed_mem,
      fun e he => hinv.decls_mem e (by simp [he]),
      fun e he => hinv.decls_types e (by simp [he])
    ⟩
  ⟩
  · grind [attachCodeDecls_push, Array.reverse_push, attachCodeDecls_append,
      attachCodeDecls_singleton]
  · intro y hy
    refine collectUsed_decl_contains b hdt ?_
    rcases hy with hy | ⟨e', he', hy⟩
    · exact .inl (hinv.ctxUsed y (.inl hy))
    · rcases (by simpa using he' : e' ∈ ctx ∨ e' = b) with he' | rfl
      · exact .inl (hinv.ctxUsed y (.inr ⟨e', he', hy⟩))
      · exact .inr hy
  · intro hf e he
    rcases (by simpa using he : e ∈ ctx ∨ e = b) with he | rfl
    · exact hinv.ctx_proj hf e he
    · exact hp hf
  · intro e he e' he'
    rcases (by simpa using he' : e' ∈ ctx ∨ e' = b) with he' | rfl
    · exact hinv.decls_ctx e (by simp [he]) e' he'
    · exact hsep e he

theorem pushProjsGo_rel
    {sinkPaps : Bool} {R : Code .impure → Code .impure → Prop} (hR : PushClosed sinkPaps R)
    (cs : Cases .impure) (D₀ : Array (CodeDecl .impure))
    : ∀ (n : Nat) (decls : Array (CodeDecl .impure)),
      decls.size = n
        → ∀ (pushed : Array (Array (CodeDecl .impure))) (altsUsed : Array FVarIdHashSet)
            (ctx : Array (CodeDecl .impure)) (ctxUsed : FVarIdHashSet)
            (firstPap : Nat) (adjacent : Bool),
          GoInv sinkPaps cs D₀ decls pushed altsUsed ctx ctxUsed firstPap
            → R (attachCodeDecls decls (attachCodeDecls ctx.reverse (casesWith cs pushed)))
                (attachCodeDecls
                  (pushProjsGo sinkPaps decls pushed altsUsed ctx ctxUsed firstPap adjacent).1
                  (casesWith cs
                    (pushProjsGo sinkPaps decls pushed altsUsed ctx ctxUsed firstPap adjacent).2))
              ∧ GoOut cs D₀
                (pushProjsGo sinkPaps decls pushed altsUsed ctx ctxUsed firstPap adjacent).2
  | 0, decls, hn, pushed, altsUsed, ctx, ctxUsed, firstPap, adjacent, hinv => by
    have he : decls = #[] := Array.eq_empty_of_size_eq_zero hn
    subst he
    rw [pushProjsGo]
    simp only [Array.isEmpty_empty, ↓ reduceIte, attachCodeDecls_empty]
    exact ⟨hR.refl _, hinv.out⟩
  | n + 1, decls, hn, pushed, altsUsed, ctx, ctxUsed, firstPap, adjacent, hinv => by
    have hne : decls.isEmpty = false := by
      cases h : decls.isEmpty
      · rfl
      · simp only [Array.isEmpty_iff_size_eq_zero] at h; omega
    have hdecls := Array.eq_push_pop_back!_of_size_ne_zero (xs := decls) (by omega)
    have hpop : decls.pop.size = n := by simp [hn]
    rw [pushProjsGo]
    simp only [hne, Bool.false_eq_true, ↓ reduceIte]
    generalize decls.back! = b at hdecls ⊢
    generalize decls.pop = bs at hdecls hpop ⊢
    subst hdecls
    have stop_case
        : R (attachCodeDecls (bs.push b) (attachCodeDecls ctx.reverse (casesWith cs pushed)))
            (attachCodeDecls
              (if bs.size <= firstPap then (bs.push b ++ ctx.reverse, pushed)
                else pushProjsGo sinkPaps bs pushed altsUsed (ctx.push b) (b.collectUsed ctxUsed)
                  firstPap false).1
              (casesWith cs
                (if bs.size <= firstPap then (bs.push b ++ ctx.reverse, pushed)
                  else pushProjsGo sinkPaps bs pushed altsUsed (ctx.push b) (b.collectUsed ctxUsed)
                    firstPap false).2))
          ∧ GoOut cs D₀
            (if bs.size <= firstPap then (bs.push b ++ ctx.reverse, pushed)
              else pushProjsGo sinkPaps bs pushed altsUsed (ctx.push b) (b.collectUsed ctxUsed)
                firstPap false).2 := by
      split
      · exact ⟨hR.of_eq (attachCodeDecls_append _ _ _).symm, hinv.out⟩
      · next hgt =>
          have hst : sinkPaps = true := by
            cases hs : sinkPaps
            · have := hinv.firstPap_false hs; simp at this; omega
            · rfl
          obtain ⟨h₁, hinv'⟩ :=
            skip_step hinv (fun hf => by rw [hst] at hf; cases hf) (casesWith cs pushed)
          obtain ⟨ih₁, ih₂⟩ := pushProjsGo_rel hR cs D₀ n bs hpop _ _ _ _ firstPap false hinv'
          exact ⟨hR.trans (hR.of_eq h₁) ih₁, ih₂⟩
    have push_case
        : ∀ (d : LetDecl .impure), b = .let d → CanSink sinkPaps d.value
          → R (attachCodeDecls (bs.push (.let d)) (attachCodeDecls ctx.reverse (casesWith cs pushed)))
              (attachCodeDecls
                (if (!ctxUsed.contains d.fvarId) = true then
                    pushProjsGo sinkPaps bs
                      (pushed.mapIdx fun i ds =>
                        if altsUsed[i]!.contains d.fvarId then #[CodeDecl.let d] ++ ds else ds)
                      (altsUsed.map fun used =>
                        if used.contains d.fvarId then (CodeDecl.let d).collectUsed used else used)
                      ctx ctxUsed firstPap adjacent
                  else
                    pushProjsGo sinkPaps bs pushed altsUsed (ctx.push (.let d))
                      ((CodeDecl.let d).collectUsed ctxUsed) firstPap adjacent).1
                (casesWith cs
                  (if (!ctxUsed.contains d.fvarId) = true then
                      pushProjsGo sinkPaps bs
                        (pushed.mapIdx fun i ds =>
                          if altsUsed[i]!.contains d.fvarId then #[CodeDecl.let d] ++ ds else ds)
                        (altsUsed.map fun used =>
                          if used.contains d.fvarId then (CodeDecl.let d).collectUsed used else used)
                        ctx ctxUsed firstPap adjacent
                    else
                      pushProjsGo sinkPaps bs pushed altsUsed (ctx.push (.let d))
                        ((CodeDecl.let d).collectUsed ctxUsed) firstPap adjacent).2))
            ∧ GoOut cs D₀
              (if (!ctxUsed.contains d.fvarId) = true then
                  pushProjsGo sinkPaps bs
                    (pushed.mapIdx fun i ds =>
                      if altsUsed[i]!.contains d.fvarId then #[CodeDecl.let d] ++ ds else ds)
                    (altsUsed.map fun used =>
                      if used.contains d.fvarId then (CodeDecl.let d).collectUsed used else used)
                    ctx ctxUsed firstPap adjacent
                else
                  pushProjsGo sinkPaps bs pushed altsUsed (ctx.push (.let d))
                    ((CodeDecl.let d).collectUsed ctxUsed) firstPap adjacent).2 := by
      rintro d rfl hp
      split
      · next hc =>
          obtain ⟨h₁, hinv'⟩ := push_step hR hinv hp (by simpa using hc)
          obtain ⟨ih₁, ih₂⟩ := pushProjsGo_rel hR cs D₀ n bs hpop _ _ _ _ firstPap adjacent hinv'
          exact ⟨hR.trans h₁ ih₁, ih₂⟩
      · next hc =>
          obtain ⟨h₁, hinv'⟩ :=
            skip_step hinv
              (fun hf => ⟨d, rfl, by rcases hp with hp | ⟨h', _⟩; exact hp; rw [hf] at h'; cases h'⟩)
              (casesWith cs pushed)
          obtain ⟨ih₁, ih₂⟩ := pushProjsGo_rel hR cs D₀ n bs hpop _ _ _ _ firstPap adjacent hinv'
          exact ⟨hR.trans (hR.of_eq h₁) ih₁, ih₂⟩
    cases b with
    | «let» d =>
      cases hv : d.value with
      | uproj | oproj | sproj =>
        simp only [hv]
        split
        · exact push_case d rfl (.inl (by rw [hv]; trivial))
        · exact stop_case
      | pap =>
        simp only [hv]
        split
        · next hc =>
            have hsp : sinkPaps = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
            exact push_case d rfl (.inr ⟨hsp, by rw [hv]; trivial⟩)
        · exact stop_case
      | _ =>
        simp only [hv]
        exact stop_case
    | _ => exact stop_case

/-! ## `Code.pushProjGo` -/

/-- Preconditions of `Code.pushProjGo c decls`, where `decls` precede `c` in the original code. -/
structure Pre (decls : Array (CodeDecl .impure)) (c : Code .impure) : Prop where
  pairwise : decls.toList.Pairwise Sep
  fresh
    : ∀ e ∈ decls, ∀ d,
      e = .let d → d.fvarId ∉ Code.binders c ∧ ∀ z ∈ Code.binders c, ¬ LetValue.fv d.value z
  types : ∀ e ∈ decls, DeclTypesClosed e
  hyg : Code.Hygienic c
  tc : Code.TypesClosed c

theorem Pre.empty {c : Code .impure} (hyg : Code.Hygienic c) (tc : Code.TypesClosed c)
    : Pre #[] c :=
  ⟨by simp, by simp, by simp, hyg, tc⟩

theorem Pre.push
    {decls : Array (CodeDecl .impure)} {c k : Code .impure} (h : Pre decls c)
    (e : CodeDecl .impure) (hsep : ∀ a ∈ decls, Sep a e)
    (hfe
      : ∀ d, e = .let d → d.fvarId ∉ Code.binders k ∧ ∀ z ∈ Code.binders k, ¬ LetValue.fv d.value z)
    (hte : DeclTypesClosed e)
    (hb : (Code.binders k).Sublist (Code.binders c)) (hyg : Code.Hygienic k)
    (tc : Code.TypesClosed k)
    : Pre (decls.push e) k := by
  refine ⟨?_, fun e' he' d hd => ?_, fun e' he' => ?_, hyg, tc⟩
  · rw [Array.toList_push, List.pairwise_append]
    refine ⟨h.pairwise, by simp, fun a ha b hb' => ?_⟩
    rw [List.mem_singleton] at hb'
    subst hb'
    exact hsep a (by simpa using ha)
  · rcases (by simpa using he' : e' ∈ decls ∨ e' = e) with he' | rfl
    · obtain ⟨h₁, h₂⟩ := h.fresh e' he' d hd
      exact ⟨fun hm => h₁ (hb.subset hm), fun z hz => h₂ z (hb.subset hz)⟩
    · exact hfe d hd
  · rcases (by simpa using he' : e' ∈ decls ∨ e' = e) with he' | rfl
    · exact h.types e' he'
    · exact hte

theorem Pre.push_other
    {decls : Array (CodeDecl .impure)} {c k : Code .impure} (h : Pre decls c)
    (e : CodeDecl .impure) (he : ∀ d, e ≠ .let d) (hnb : ∀ x, ¬ DeclBinds e x)
    (hte : DeclTypesClosed e)
    (hb : (Code.binders k).Sublist (Code.binders c)) (hyg : Code.Hygienic k)
    (tc : Code.TypesClosed k)
    : Pre (decls.push e) k :=
  h.push e
    (fun _ _ => Sep.of_no_binder hnb)
    (fun d hd => absurd hd (he d))
    hte hb hyg tc

theorem Pre.push_let
    {decls : Array (CodeDecl .impure)} {d : LetDecl .impure} {k : Code .impure}
    (h : Pre decls (.let d k))
    : Pre (decls.push (.let d)) k := by
  have hn := h.hyg.1
  simp only [Code.binders, List.nodup_cons] at hn
  have hx : d.fvarId ∈ Code.binders (.let d k) := List.mem_cons_self
  have hsub : (Code.binders k).Sublist (Code.binders (.let d k)) := List.sublist_cons_self _ _
  refine h.push _
    (fun a ha d₁ x h₁ h₂ => ?_)
    (fun d' hd => ?_)
    h.tc.1
    hsub h.hyg.let_cont h.tc.2
  · cases h₂
    obtain ⟨hn₁, hn₂⟩ := h.fresh a ha d₁ h₁
    exact ⟨fun he => hn₁ (he ▸ hx), hn₂ _ hx⟩
  · cases hd
    exact ⟨hn.1, fun z hz hf => h.hyg.2 z (.inl (.inl hf)) (hsub.subset hz)⟩

theorem initInv (sinkPaps : Bool) {cs : Cases .impure} {decls : Array (CodeDecl .impure)}
    (h : Pre decls (.cases cs))
    : GoInv sinkPaps cs decls decls (cs.alts.map fun _ => #[]) (cs.alts.map (·.getCode.collectUsed))
      #[] (({} : FVarIdHashSet).insert cs.discr) (firstPapIdx sinkPaps decls) := by
  have hempty
      : ∀ i (hi : i < cs.alts.size),
        (cs.alts.map fun _ => (#[] : Array (CodeDecl .impure)))[i]! = #[] := fun i hi =>
    getElem!_map_of_lt hi
  refine ⟨
    by simp,
    by simp,
    fun i hi y hy => ?_,
    fun y hy => ?_,
    by simp,
    fun hf => by simp [firstPapIdx, hf],
    h.pairwise,
    by simp,
    fun i hi e _ e' he' => ?_,
    fun i hi => ?_,
    fun i hi e he => ?_,
    fun _ => id,
    h.types
  ⟩
  · rw [hempty i hi, attachCodeDecls_empty] at hy
    rw [getElem!_map_of_lt hi, getElem!_pos cs.alts i hi]
    exact Code.collectUsed_contains _
      ((Code.typesClosed_cases cs).1 h.tc |>.2 _ (Array.getElem_mem hi)) (.inr hy)
  · rcases hy with rfl | ⟨e, he, _⟩
    · exact FVarIdHashSet.contains_insert_of_eq rfl
    · simp at he
  · rw [hempty i hi] at he'; simp at he'
  · rw [hempty i hi]; simp
  · rw [hempty i hi] at he; simp at he

/-- `Code.pushProjGo` relates its input to its output in every relation with `PushClosed`. -/
theorem Code.pushProjGo_rel
    {sinkPaps : Bool} {R : Code .impure → Code .impure → Prop} (hR : PushClosed sinkPaps R)
    : (c : Code .impure) → (decls : Array (CodeDecl .impure)) → Pre decls c
      → R (attachCodeDecls decls c) (PushProjSpec.Code.pushProjGo sinkPaps c decls)
  | .let d k, decls, h => by
    rw [PushProjSpec.Code.pushProjGo]
    have := Code.pushProjGo_rel hR k (decls.push (.let d)) h.push_let
    rwa [attachCodeDecls_push] at this
  | .letValues ps f args k _, decls, h => by
    rw [PushProjSpec.Code.pushProjGo]
    have hsub : (Code.binders k).Sublist (Code.binders (.letValues ps f args k)) := by
      simp only [Code.binders]; exact List.sublist_append_right _ _
    have := Code.pushProjGo_rel hR k (decls.push (.letValues ps f args))
      (h.push (.letValues ps f args)
        (fun a ha d₁ x h₁ hx => by
          have hxmem : x ∈ Code.binders (.letValues ps f args k) := by
            simp only [Code.binders]; exact List.mem_append_left _ hx
          obtain ⟨hn₁, hn₂⟩ := h.fresh a ha d₁ h₁
          exact ⟨fun he => hn₁ (he ▸ hxmem), hn₂ _ hxmem⟩)
        (fun _ => nofun)
        h.tc.1 hsub h.hyg.letValues_cont h.tc.2)
    rwa [attachCodeDecls_push] at this
  | .jp decl k, decls, h => by
    rw [PushProjSpec.Code.pushProjGo]
    have htc := (Code.typesClosed_jp _ _).1 h.tc
    have hb := Code.pushProjGo_rel hR decl.value #[] (Pre.empty h.hyg.jp_value htc.2.2.1)
    rw [attachCodeDecls_empty] at hb
    have hbp :=
      Code.pushProjGo_rel (Preserves.pushClosed sinkPaps) decl.value #[]
        (Pre.empty h.hyg.jp_value htc.2.2.1)
    rw [attachCodeDecls_empty] at hbp
    have htcb' : Code.TypesClosed (PushProjSpec.Code.pushProjGo sinkPaps decl.value #[]) :=
      hbp.allH _ htc.2.2.1
    rcases decl with ⟨j, n, ps, t, b⟩
    refine hR.trans (hR.attachCodeDecls decls (hR.jpBody (k := k) hb)) ?_
    have hsub : (Code.binders k).Sublist (Code.binders (.jp ⟨j, n, ps, t, b⟩ k)) := by
      rw [Code.binders_jp]
      exact (List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)
    have hjmem : j ∈ Code.binders (.jp ⟨j, n, ps, t, b⟩ k) := by
      rw [Code.binders_jp]; exact List.mem_cons_self
    have :=
      Code.pushProjGo_rel hR k
        (decls.push (.jp ⟨j, n, ps, t, PushProjSpec.Code.pushProjGo sinkPaps b #[]⟩))
        (h.push (k := k) (.jp ⟨j, n, ps, t, PushProjSpec.Code.pushProjGo sinkPaps b #[]⟩)
          (fun a ha d₁ x h₁ h₂ => by
            cases h₂
            obtain ⟨hn₁, hn₂⟩ := h.fresh a ha d₁ h₁
            exact ⟨fun he => hn₁ (he ▸ hjmem), hn₂ _ hjmem⟩)
          (fun _ => nofun)
          ⟨htc.1, htc.2.1, htcb'⟩
          hsub h.hyg.jp_cont htc.2.2.2)
    rw [attachCodeDecls_push] at this
    exact this
  | .cases cs, decls, h => by
    rw [PushProjSpec.Code.pushProjGo, PushProjSpec.Cases.pushProjs]
    dsimp only
    obtain ⟨h₁, hout⟩ :=
      pushProjsGo_rel hR cs decls _ decls rfl _ _ _ _ _ _ (initInv sinkPaps h)
    generalize pushProjsGo sinkPaps decls (cs.alts.map fun _ => #[])
          (cs.alts.map (·.getCode.collectUsed)) #[] (({} : FVarIdHashSet).insert cs.discr)
          (firstPapIdx sinkPaps decls) true
        = r
      at h₁ hout ⊢
    refine hR.trans (hR.attachCodeDecls decls ?_) (hR.trans h₁ (hR.attachCodeDecls r.1 ?_))
    · simp only [Array.reverse_empty, attachCodeDecls_empty, casesWith]
      refine hR.cases (AltsRel.of_getElem (by simp) fun i h₁ h₂ => ?_)
      have hi : i < cs.alts.size := by simpa using h₁
      simp only [Array.getElem_toList, Array.getElem_mapIdx]
      refine altRel_self_updateCode _ ?_
      rw [getElem!_map_of_lt hi, attachCodeDecls_empty]
      exact hR.refl _
    · simp only [casesWith]
      have hcases := fun hr =>
        hR.cases
          (cs :=
            cs.updateAlts (cs.alts.mapIdx fun i a =>
              a.updateCode (attachCodeDecls r.2[i]! a.getCode)))
          (alts' :=
            cs.alts.attach.mapIdx fun i ⟨alt, _⟩ =>
              alt.updateCode (PushProjSpec.Code.pushProjGo sinkPaps alt.getCode r.2[i]!))
          hr
      simp only [Cases.updateAlts_updateAlts] at hcases
      refine hcases ?_
      rw [Cases.alts_updateAlts]
      refine AltsRel.of_getElem (by simp) fun i h₁ h₂ => ?_
      have hi : i < cs.alts.size := by simpa using h₁
      have hm : cs.alts[i] ∈ cs.alts := Array.getElem_mem hi
      simp only [Array.getElem_toList, Array.getElem_mapIdx, Array.getElem_attach]
      refine altRel_updateCode _ (Code.pushProjGo_rel hR cs.alts[i].getCode r.2[i]! ?_)
      refine ⟨
        hout.pairwise i hi,
        fun e he d hd => ?_,
        fun e he => ?_,
        h.hyg.alt hm,
        (Code.typesClosed_cases cs).1 h.tc |>.2 _ hm
      ⟩
      · obtain ⟨h₁, h₂⟩ := h.fresh e (hout.mem i hi e he) d hd
        have hsub := Code.binders_sublist_of_mem hm
        exact ⟨fun hx => h₁ (hsub.subset hx), fun z hz => h₂ z (hsub.subset hz)⟩
      · exact h.types e (hout.mem i hi e he)
  | .oset _ _ _ k _, decls, h
  | .uset _ _ _ k _, decls, h
  | .sset _ _ _ _ _ k _, decls, h
  | .setTag _ _ k _, decls, h
  | .inc _ _ _ _ k _, decls, h
  | .dec _ _ _ _ _ k _, decls, h
  | .del _ k _, decls, h => by
    rw [PushProjSpec.Code.pushProjGo]
    refine hR.trans (hR.of_eq ?_)
      (Code.pushProjGo_rel hR k _
        (h.push_other (k := k) _
          (fun _ => nofun) (fun _ h => h) trivial
          (.refl _) (h.hyg.cont rfl (fun z hz => by simp [Code.fv, hz]) fun _ => id) h.tc.2))
    rw [attachCodeDecls_push]
    rfl
  | .jmp .., decls, _
  | .return .., decls, _
  | .returnValues .., decls, _
  | .unreach .., decls, _ => by
    rw [PushProjSpec.Code.pushProjGo]
    exact hR.refl _
  | .fun _ _ h, _, _ => nomatch h
termination_by c => sizeOf c

theorem Code.pushProj_rel
    {sinkPaps : Bool} {R : Code .impure → Code .impure → Prop} (hR : PushClosed sinkPaps R)
    {c : Code .impure} (hyg : Code.Hygienic c) (tc : Code.TypesClosed c)
    : R c (PushProjSpec.Code.pushProj sinkPaps c) := by
  have := Code.pushProjGo_rel hR c #[] (Pre.empty hyg tc)
  rwa [attachCodeDecls_empty] at this

theorem Code.pushProj_preserves
    {sinkPaps : Bool} {c : Code .impure} (hyg : Code.Hygienic c) (tc : Code.TypesClosed c)
    : Preserves c (PushProjSpec.Code.pushProj sinkPaps c) :=
  Code.pushProj_rel (Preserves.pushClosed sinkPaps) hyg tc

end Lean.Compiler.LCNF.PushProjSpec.Refine

namespace Lean.Compiler.LCNF.PushProjSpec

open Sem InternalizeSpec Refine

/-! ## Declarations -/

theorem Decl.value_pushProj_code
    {sinkPaps : Bool} {decl : Decl .impure} {c : Code .impure} (h : decl.value = .code c)
    : (PushProjSpec.Decl.pushProj sinkPaps decl).value
      = .code (PushProjSpec.Code.pushProj sinkPaps c) := by
  simp only [PushProjSpec.Decl.pushProj, h, DeclValue.mapCode]

theorem Decl.value_pushProj_extern
    {sinkPaps : Bool} {decl : Decl .impure} {e : ExternAttrData} (h : decl.value = .extern e)
    : (PushProjSpec.Decl.pushProj sinkPaps decl).value = .extern e := by
  simp only [PushProjSpec.Decl.pushProj, h, DeclValue.mapCode]

theorem Rel.code_back {sinkPaps : Bool} {d d' : Decl .impure} (hr : Rel sinkPaps d d')
    : (∃ c, d'.value = .code c) → ∃ c, d.value = .code c := fun hc =>
  have hr' : InternalizeSpec.Decl.Renames (Decl.pushProj sinkPaps d) d' := hr
  DeclValue.code_of_mapCode (DeclValue.code_back hr'.value (fun _ _ h => h) hc)

@[simp]
theorem Decl.params_pushProj (sinkPaps : Bool) (decl : Decl .impure)
    : (PushProjSpec.Decl.pushProj sinkPaps decl).params = decl.params :=
  rfl

@[simp]
theorem Decl.name_pushProj (sinkPaps : Bool) (decl : Decl .impure)
    : (PushProjSpec.Decl.pushProj sinkPaps decl).name = decl.name :=
  rfl

theorem Decl.pushProj_invariants
    {sinkPaps : Bool} {decl : Decl .impure} (hwf : Decl.WF decl) (htc : Decl.TypesClosed decl)
    : Decl.Closed (PushProjSpec.Decl.pushProj sinkPaps decl)
      ∧ Decl.KindsSep (PushProjSpec.Decl.pushProj sinkPaps decl)
      ∧ Decl.CasesWF (PushProjSpec.Decl.pushProj sinkPaps decl)
      ∧ Decl.TypesClosed (PushProjSpec.Decl.pushProj sinkPaps decl) := by
  rcases hv : decl.value with c | e
  · have hyg := hwf.hygienic hv
    have tc := htc.code hv
    have hr := Code.pushProj_preserves (sinkPaps := sinkPaps) hyg tc
    have hcl := hwf.closed
    simp only [Decl.Closed, hv] at hcl
    simp only [Decl.Closed, Decl.KindsSep, Decl.CasesWF, Decl.TypesClosed, Decl.AllH, Decl.All,
      Decl.value_pushProj_code hv]
    exact ⟨
      ⟨fun x hx => hcl.1 x (hr.fv x hx), fun x hx => hcl.2 x (hr.jfv x hx)⟩,
      hr.sep (Code.Hygienic.kindsSep c hyg),
      hr.allH _ (hwf.casesWF' hv),
      hr.allH _ tc
    ⟩
  · simp only [Decl.Closed, Decl.KindsSep, Decl.CasesWF, Decl.TypesClosed, Decl.AllH, Decl.All,
      Decl.value_pushProj_extern hv]
    exact ⟨trivial, trivial, trivial, trivial⟩

end Lean.Compiler.LCNF.PushProjSpec

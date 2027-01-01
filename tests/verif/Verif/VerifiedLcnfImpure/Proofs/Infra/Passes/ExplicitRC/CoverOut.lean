module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.SynOut
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.CoverWeak
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Main
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Equiv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetOk
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.CoverWeak
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
`explicitRc` keeps `Code.ReuseCoveredW`: between a `reuse` and its sets it inserts only `inc` and
`dec` of other variables.
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem

/-! ## Inserted reference counting instructions -/

namespace Code.RcPrefix

variable {ctx : Context} {PI PD : FVarId → Prop}

theorem setsAfterW {r : FVarId} (hI : ¬ PI r) (hD : ¬ PD r) {k k' : Code .impure}
    : Code.RcPrefix ctx PI PD k k' → Code.setsAfterW r k' = Code.setsAfterW r k
  | .refl _ => rfl
  | .inc (x := x) h _ hx => by
    have hne : x ≠ r := fun he => hI (he ▸ hx)
    simp only [Code.setsAfterW, hne, ↓ reduceIte]
    exact setsAfterW hI hD h
  | .decAnnot (x := x) h hx _ | .decPlain (x := x) h hx => by
    have hne : x ≠ r := fun he => hD (he ▸ hx)
    simp only [Code.setsAfterW, hne, ↓ reduceIte]
    exact setsAfterW hI hD h

theorem setsAfterW_nil {r : FVarId} {k k' : Code .impure} (hk : Code.setsAfterW r k = ([], []))
    : Code.RcPrefix ctx PI PD k k' → Code.setsAfterW r k' = ([], [])
  | .refl _ => hk
  | .inc h _ _ | .decAnnot h _ _ | .decPlain h _ => by
    simp only [Code.setsAfterW]
    split
    · rfl
    · exact setsAfterW_nil hk h

theorem reuseCoveredW {k k' : Code .impure} (hk : Code.ReuseCoveredW k)
    : Code.RcPrefix ctx PI PD k k' → Code.ReuseCoveredW k'
  | .refl _ => hk
  | .inc h _ _ | .decAnnot h _ _ | .decPlain h _ => by have := reuseCoveredW hk h; exact this

end Code.RcPrefix

theorem addDecIfNeededF_of_mem
    {ctx : Context} {L : LiveVars} {x : FVarId} (h : L.Mem x) (k : Code .impure)
    : addDecIfNeededF ctx L x k = k := by
  unfold ExplicitRcModel.addDecIfNeededF
  rcases h with h | h <;> simp [h]

/-! ## `let`s -/

theorem RenameOk.not_reuse
    {v v' : LetValue .impure} (h : RenameOk v v') (hv : ∀ w info u as h, v ≠ .reuse w info u as h)
    : ∀ w info u as h, v' ≠ .reuse w info u as h := by
  grind [RenameOk]

theorem RenameOk.skipsSets_iff {v v' : LetValue .impure} (h : RenameOk v v') (r : FVarId)
    : LetValue.SkipsSets r v' ↔ LetValue.SkipsSets r v := by
  refine ⟨
    fun ⟨h1, h2⟩ => ⟨fun hf => h1 ((h.fv_iff r).2 hf), fun w info u as hh he => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨fun hf => h1 ((h.fv_iff r).1 hf), h.not_reuse h2⟩
  ⟩
  rcases h with rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩
  · exact h2 w info u as hh he
  · cases he

theorem letCodeF_setsAfterW
    (sp : Name → Array (Param .impure)) (ctx : Context) (L : LiveVars)
    {decl : LetDecl .impure}
    (k : Code .impure)
    {r : FVarId} (hx : decl.fvarId ≠ r) (hs : LetValue.SkipsSets r decl.value)
    : Code.setsAfterW r (letCodeF sp ctx L decl k) = Code.setsAfterW r k := by
  obtain ⟨k', h₂, h₁⟩ := rcPrefix_letCodeF sp ctx L decl k
  have hr := renameOk_borrowedValue L decl.fvarId decl.value
  rw [h₁.setsAfterW hs.1 id]
  simp only [Code.setsAfterW, letOut, (hr.skipsSets_iff r).2 hs, ↓ reduceIte]
  exact h₂.setsAfterW (fun h => hx h.symm) (fun ⟨h, _⟩ => h.elim (fun h => hx h.symm) hs.1)

theorem letCodeF_setsAfterW_nil
    (sp : Name → Array (Param .impure)) (ctx : Context) (L : LiveVars)
    {decl : LetDecl .impure}
    (k : Code .impure)
    {r : FVarId} (hs : ¬ LetValue.SkipsSets r decl.value)
    : Code.setsAfterW r (letCodeF sp ctx L decl k) = ([], []) := by
  obtain ⟨k', _, h₁⟩ := rcPrefix_letCodeF sp ctx L decl k
  have hr := renameOk_borrowedValue L decl.fvarId decl.value
  refine h₁.setsAfterW_nil ?_
  have hs' : ¬ LetValue.SkipsSets r (letOut L decl).value := fun h => hs ((hr.skipsSets_iff r).1 h)
  simp only [Code.setsAfterW, hs', ↓ reduceIte]

theorem letCodeF_reuse
    (sp : Name → Array (Param .impure)) (ctx : Context) (L : LiveVars)
    {decl : LetDecl .impure}
    (k : Code .impure)
    {w : FVarId} {info : CtorInfo} {u : Bool} {as : Array (Arg .impure)}
    {h : Purity.impure = .impure} (hv : decl.value = .reuse w info u as h)
    : letCodeF sp ctx L decl k
      = addIncBeforeF ctx L as
        (fun _ => true)
        (.let decl (addDecIfNeededF ctx L decl.fvarId k)) := by
  unfold ExplicitRcModel.letCodeF; rw [hv]

theorem LiveVars.mem_erase {L : LiveVars} {x y : FVarId} (h : L.Mem y) (hne : x ≠ y)
    : (L.erase x).Mem y := by
  have hb : (x == y) = false := by simpa using hne
  rcases h with h | h
  · exact .inl (by simp [LiveVars.erase, Std.HashSet.contains_erase, hb, h])
  · exact .inr (by simp [LiveVars.erase, Std.HashSet.contains_erase, hb, h])

/-! ## The sets on a variable -/

section
variable (sp : Name → Array (Param .impure))

/--
The pass keeps the sets on `r` that `setsAfterW` sees, and `r` is live before them if there are
any.
-/
theorem codeF_setsAfterW
    (jp : FVarId → Array (Param .impure))
    (r : FVarId)
    (ctx : Context)
    (c : Code .impure) (hsup : Code.RcSupported c) (hb : r ∉ Code.binders c)
    : Code.setsAfterW r (codeF sp jp ctx c).1 = Code.setsAfterW r c
      ∧ (Code.setsAfterW r c ≠ ([], []) → (codeF sp jp ctx c).2.Mem r) := by
  match c with
  | .let decl k =>
    rw [codeF]
    simp only [Code.binders, List.mem_cons, not_or] at hb
    have hx : decl.fvarId ≠ r := fun h => hb.1 h.symm
    have ih := codeF_setsAfterW jp r (letCtx ctx decl) k hsup.2 hb.2
    by_cases hs : LetValue.SkipsSets r decl.value
    · simp only [Code.setsAfterW, hs, ↓ reduceIte]
      refine ⟨(letCodeF_setsAfterW sp _ _ _ hx hs).trans ih.1, fun hne => ?_⟩
      exact LiveVars.mem_erase (useLetValueF_mem _ (ih.2 hne)) hx
    · simp only [Code.setsAfterW, hs, ↓ reduceIte]
      exact ⟨letCodeF_setsAfterW_nil sp _ _ _ hs, fun h => absurd rfl h⟩
  | .uset x _ _ k _ | .sset x _ _ _ _ k _ =>
    rw [codeF]
    have ih := codeF_setsAfterW jp r ctx k hsup hb
    by_cases hx : x = r
    · simp only [Code.setsAfterW, hx, ↓ reduceIte]
      exact ⟨by rw [ih.1], fun _ => .inl (by rw [useVarF_vars]; simp)⟩
    · exact ⟨by simp [Code.setsAfterW, hx], fun h => absurd (by simp [Code.setsAfterW, hx]) h⟩
  | .jp .. =>
    rw [codeF]; exact ⟨rfl, fun h => absurd rfl h⟩
  | .letValues .. =>
    rw [codeF]
    exact ⟨(rcPrefix_addIncBeforeF ..).setsAfterW_nil rfl, fun h => absurd rfl h⟩
  | .returnValues .. =>
    rw [codeF]
    exact ⟨(rcPrefix_addIncBeforeF ..).setsAfterW_nil rfl, fun h => absurd rfl h⟩
  | .cases .. =>
    rw [codeF]; exact ⟨rfl, fun h => absurd rfl h⟩
  | .jmp j args =>
    rw [codeF]
    exact ⟨
      (rcPrefix_addIncBeforeF ..).setsAfterW_nil rfl,
      fun h => absurd rfl h
    ⟩
  | .return x =>
    rw [codeF]
    dsimp only
    refine ⟨?_, fun h => absurd rfl h⟩
    split
    · exact (rcPrefix_addIncF (PI := fun _ => True) (PD := fun _ => False) trivial _ _).setsAfterW_nil rfl
    · rfl
  | .unreach ty => rw [codeF]; exact ⟨rfl, fun h => absurd rfl h⟩
  | .oset .. | .setTag .. | .inc .. | .dec .. | .del .. => exact hsup.elim
termination_by sizeOf c
decreasing_by all_goals decreasing_tactic

theorem Alts.reuseCoveredW_of_mem
    : ∀ (alts : List (Alt .impure)),
      (∀ a ∈ alts, Code.ReuseCoveredW a.getCode) → Alts.ReuseCoveredW alts
  | [], _ => trivial
  | a :: alts, h => by
    have ha := h a (.head _)
    have hl := Alts.reuseCoveredW_of_mem alts fun b hb => h b (.tail _ hb)
    cases a <;> simp only [Alts.ReuseCoveredW, Alt.getCode] at ha ⊢ <;> exact ⟨ha, hl⟩

theorem Alts.reuseCoveredW_mem
    : ∀ {alts : List (Alt .impure)},
      Alts.ReuseCoveredW alts → ∀ a ∈ alts, Code.ReuseCoveredW a.getCode
  | [], _, _, ha => by cases ha
  | b :: alts, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · cases a <;> simp only [Alts.ReuseCoveredW, Alt.getCode] at h ⊢ <;> exact h.1
    · cases b <;> simp only [Alts.ReuseCoveredW] at h <;> exact Alts.reuseCoveredW_mem h.2 a ha'

theorem ObjSetsCoverW.of_nil
    {r : FVarId} {info : CtorInfo} {k k' : Code .impure} (h : ObjSetsCoverW r info k)
    (hk : Code.setsAfterW r k = ([], [])) (hk' : Code.setsAfterW r k' = ([], []))
    : ObjSetsCoverW r info k' := by
  unfold ObjSetsCoverW at h ⊢; rw [hk']; rw [hk] at h; exact h

/-- The pass keeps the coverage of reuses. -/
theorem codeF_reuseCoveredW
    (jp : FVarId → Array (Param .impure))
    (ctx : Context)
    (c : Code .impure)
    (hsup : Code.RcSupported c) (hnd : (Code.binders c).Nodup) (hc : Code.ReuseCoveredW c)
    : Code.ReuseCoveredW (codeF sp jp ctx c).1 := by
  match c with
  | .let decl k =>
    rw [codeF]
    simp only [Code.binders, List.nodup_cons] at hnd
    simp only [Code.ReuseCoveredW] at hc
    have ih := codeF_reuseCoveredW jp (letCtx ctx decl) k hsup.2 hnd.2 hc.2
    have h1 := hc.1
    split at h1
    · rename_i w info u as hh hv
      dsimp only
      rw [letCodeF_reuse sp _ _ _ hv]
      refine (rcPrefix_addIncBeforeF ..).reuseCoveredW ?_
      simp only [Code.ReuseCoveredW, hv]
      refine ⟨?_, (rcPrefix_addDecIfNeededF (PI := fun _ => False) (PD := fun _ => True)
        (fun _ => trivial) _).reuseCoveredW ih⟩
      have hW := codeF_setsAfterW sp jp decl.fvarId (letCtx ctx decl) k hsup.2 hnd.1
      by_cases hn : Code.setsAfterW decl.fvarId k = ([], [])
      · exact ObjSetsCoverW.of_nil h1 hn
          ((rcPrefix_addDecIfNeededF (PI := fun _ => False) (PD := fun _ => True)
            (fun _ => trivial) _).setsAfterW_nil (hW.1.trans hn))
      · unfold ObjSetsCoverW at h1 ⊢
        rw [addDecIfNeededF_of_mem (hW.2 hn), hW.1]
        exact h1
    · rename_i hv
      obtain ⟨k', h₂, h₁⟩ :=
        rcPrefix_letCodeF sp (letCtx ctx decl) (codeF sp jp (letCtx ctx decl) k).2 decl
          (codeF sp jp (letCtx ctx decl) k).1
      have hr := renameOk_borrowedValue (codeF sp jp (letCtx ctx decl) k).2 decl.fvarId decl.value
      refine h₁.reuseCoveredW ?_
      refine ⟨?_, h₂.reuseCoveredW ih⟩
      split
      · rename_i w info u as hh hv'
        exact absurd hv' (hr.not_reuse (fun w info u as hh he => hv w info u as hh he) _ _ _ _ _)
      · trivial
  | .jp ⟨j, bn, ps, ty, b⟩ k =>
    rw [codeF]
    simp only [Code.binders] at hnd
    have hnd' := (List.nodup_cons.1 hnd).2
    have h₁ := List.nodup_append.1 hnd'
    simp only [Code.ReuseCoveredW] at hc ⊢
    exact ⟨
      (rcPrefix_addDecForDeadParamsF ..).reuseCoveredW
        (codeF_reuseCoveredW jp _ b hsup.1 (List.nodup_append.1 h₁.1).2.1 hc.1),
      codeF_reuseCoveredW _ _ k hsup.2 h₁.2.1 hc.2
    ⟩
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩ =>
    rw [codeF]
    simp only [Cases.alts, arr_map_mk, List.map_map]
    simp only [Code.ReuseCoveredW, Code.binders] at hc hnd ⊢
    refine Alts.reuseCoveredW_of_mem _ fun a' ha' => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    have hsa := Alts.rcSupported_mem hsup ha
    have hca := Alts.reuseCoveredW_mem hc a ha
    have hna := Alts.binders_nodup_mem hnd a ha
    have hlt :=
      Sem.sizeOf_lt_cases (tn := tn) (rt := rt) (d := d) (alts := ⟨alts⟩) (by simpa using ha)
    match a, hsa, hlt, hca, hna with
    | .ctorAlt _ k _, hsa, hlt, hca, hna
    | .default k, hsa, hlt, hca, hna =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      simp only [Function.comp_apply, Alt.updateCode, Alt.getCode]
        at hca hna ⊢
      exact (rcPrefix_addPrologF ..).reuseCoveredW (codeF_reuseCoveredW jp _ k hsa hna hca)
  | .jmp j args =>
    rw [codeF]
    exact (rcPrefix_addIncBeforeF ..).reuseCoveredW (by simp [Code.ReuseCoveredW])
  | .letValues results f args k hh =>
    rw [codeF]
    simp only [Code.binders, List.nodup_append] at hnd
    simp only [Code.ReuseCoveredW] at hc
    exact (rcPrefix_addIncBeforeF ..).reuseCoveredW (by
      simp only [Code.ReuseCoveredW]
      exact (rcPrefix_addDecAfterFullAppF ..).reuseCoveredW
        ((rcPrefix_addDecForDeadParamsF ..).reuseCoveredW
          (codeF_reuseCoveredW jp _ k hsup hnd.2.1 hc)))
  | .returnValues args hh =>
    rw [codeF]
    exact (rcPrefix_addIncBeforeF ..).reuseCoveredW (by simp [Code.ReuseCoveredW])
  | .return x =>
    rw [codeF]
    dsimp only
    split
    · exact (rcPrefix_addIncF (PI := fun _ => True) (PD := fun _ => False) trivial _ _).reuseCoveredW
        (by simp [Code.ReuseCoveredW])
    · simp [Code.ReuseCoveredW]
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ =>
    rw [codeF]
    simp only [Code.ReuseCoveredW, Code.binders] at hc hnd ⊢
    exact codeF_reuseCoveredW jp ctx k hsup hnd hc
  | .unreach ty => rw [codeF]; simp [Code.ReuseCoveredW]
  | .oset .. | .setTag .. | .inc .. | .dec .. | .del .. => exact hsup.elim
termination_by sizeOf c
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *; omega)

end

/-- `explicitRc` keeps `Decl.ReuseCoveredW`. -/
public theorem explicitRc_reuseCoveredW
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hrun : ExplicitRcSpec.Runs decls ctx s decls' s') (hwf : Decls.WF decls)
    (hpre : ∀ decl ∈ decls, Decl.RcPre s.sigs decl)
    (_hjps : ∀ decl ∈ decls, Decl.JpsInLCtx s.lctx decl)
    (hin : ∀ decl ∈ decls, Decl.ReuseCoveredW decl)
    : ∀ decl ∈ decls', Decl.ReuseCoveredW decl := by
  have hsup := rcSupported_of_rcPre hpre
  obtain ⟨s'', hrun', -⟩ := explicitRc_run decls ctx s hsup (jumpsIn_of_rcPre hpre)
  unfold ExplicitRcSpec.Runs at hrun
  rw [hrun'] at hrun
  cases hrun
  intro d' hd'
  obtain ⟨d, hd, rfl⟩ := Array.mem_map.1 hd'
  have hi := hin d hd
  have hu := (hwf.decls d hd).1
  unfold Decl.ReuseCoveredW at hi ⊢
  unfold Decl.UniqueBinders at hu
  cases hv : d.value with
  | extern e => simp [declF, hv, DeclValue.mapCode]
  | code c =>
    rw [hv] at hi hu
    simp only [declF, hv, DeclValue.mapCode]
    exact (rcPrefix_addDecForDeadParamsF ..).reuseCoveredW
      (codeF_reuseCoveredW (sigP s.impureSigs) (jpP s.lctx) _ c (hsup d hd c hv)
        (List.nodup_append.1 hu).2.1 hi)

end Lean.Compiler.LCNF.ExplicitRcModel

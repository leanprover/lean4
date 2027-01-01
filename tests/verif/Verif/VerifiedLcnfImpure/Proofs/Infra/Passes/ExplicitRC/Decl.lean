module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Code
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Cases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Params
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Jp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Code
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Equiv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The output of `explicitRc` on a declaration is RC-typed. -/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

theorem collectResetTargets_go
    (code : Code .impure) (hsup : Code.RcSupported code) (s : FVarIdHashSet) (x : FVarId)
    : (collectResetTargets.go code s).contains x = true
      ↔ s.contains x = true ∨ Code.ResetTarget code x := by
  match code with
  | .let ⟨y, bn, ty, v⟩ k =>
    rw [collectResetTargets.go]
    rw [collectResetTargets_go k hsup.2]
    simp only [Code.ResetTarget]
    cases v with
    | reset n t h =>
      dsimp only
      by_cases htx : t = x <;> grind
    | _ => simp
  | .jp ⟨j, bn, ps, ty, b⟩ k =>
    rw [collectResetTargets.go, collectResetTargets_go k hsup.2,
      collectResetTargets_go (FunDecl.mk j bn ps ty b).value hsup.1]
    simp only [Code.ResetTarget, or_assoc]
    rfl
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩ =>
    rw [collectResetTargets.go]
    simp only [Cases.alts, Code.ResetTarget, ← Array.foldl_toList]
    have : ∀ (l : List (Alt .impure)),
        (∀ a ∈ l, sizeOf a.getCode < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩)) → Alts.RcSupported l
          → ∀ s,
            (l.foldl (fun s alt => collectResetTargets.go alt.getCode s) s).contains x = true
              ↔ s.contains x = true ∨ Alts.ResetTarget l x := by
      intro l hl hs
      induction l with
      | nil => simp [Alts.ResetTarget]
      | cons a l ih =>
        intro s
        rw [List.foldl_cons,
          ih (fun b hb => hl b (.tail _ hb)) (by cases a <;> simp_all [Alts.RcSupported])]
        have hlt := hl a (.head _)
        have hsa : Code.RcSupported a.getCode := by
          cases a <;> simp_all [Alts.RcSupported, Alt.getCode]
        rw [collectResetTargets_go a.getCode hsa]
        cases a <;> simp [Alts.ResetTarget, Alt.getCode, or_assoc] <;> simp_all [Alts.RcSupported]
    exact this alts (fun a ha => Sem.sizeOf_lt_cases (Array.mem_toList_iff.1 ha)) hsup s
  | .letValues _ _ _ k _ | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ =>
    rw [collectResetTargets.go, collectResetTargets_go k hsup]; simp [Code.ResetTarget]
  | .return .. | .returnValues .. | .jmp .. | .unreach .. =>
    rw [collectResetTargets.go]; simp [Code.ResetTarget]
  | .inc .. | .dec .. | .setTag .. | .oset .. | .del .. | .fun .. => exact hsup.elim
termination_by sizeOf code
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *; omega)

mutual

theorem rcPre_supported {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    : ∀ {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {c : Code .impure},
      Code.RcPre S R retTy rl? JK K E c → Code.RcSupported c
  | _, _, _, .let ⟨_, _, _, v⟩ k, h =>
    ⟨fun y hh he => by subst he; exact h.2.1.elim, rcPre_supported h.2.2.2.2⟩
  | _, _, _, .letValues _ _ _ k _, h =>
    show Code.RcSupported k from rcPre_supported h.2.2.2.2.2.2
  | _, _, _, .jp ⟨_, _, _, _, b⟩ k, h =>
    ⟨rcPre_supported h.2.2.2.2.1, rcPre_supported h.2.2.2.2.2⟩
  | _, _, _, .cases ⟨_, _, _, ⟨alts⟩⟩, h => by
    obtain ⟨-, i, -, -, -, ha, -⟩ := h
    exact altsRcPre_supported ha
  | _, _, _, .sset _ _ _ _ _ k _, h =>
    show Code.RcSupported k from rcPre_supported h.2.2.2.2.2
  | _, _, _, .uset _ _ _ k _, h =>
    show Code.RcSupported k from rcPre_supported h.2.2.2.2
  | _, _, _, .jmp .., _
  | _, _, _, .return .., _
  | _, _, _, .returnValues .., _
  | _, _, _, .unreach .., _ =>
    trivial
  | _, _, _, .oset .., h
  | _, _, _, .setTag .., h
  | _, _, _, .inc .., h
  | _, _, _, .dec .., h
  | _, _, _, .del .., h
  | _, _, _, .fun .., h =>
    h.elim

theorem altsRcPre_supported
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop}
    {d : FVarId} {i : KInfo}
    : ∀ {alts : List (Alt .impure)}, Alts.RcPre S R retTy rl? JK K E d i alts → Alts.RcSupported alts
  | [], _ => trivial
  | .ctorAlt _ _ _ :: _, h => ⟨rcPre_supported h.1, altsRcPre_supported h.2⟩
  | .default _ :: _, h => ⟨rcPre_supported h.1, altsRcPre_supported h.2⟩
  | .alt .. :: _, h => h.elim

end

theorem CtxInv.init (c : Code .impure) (hsup : Code.RcSupported c)
    : CtxInv (Code.ResetTarget c) { resetTargets := collectResetTargets c } (fun _ => none) := by
  have hD
      : ∀ x,
        x ∉ ({ resetTargets := collectResetTargets c } : Context).derivedValMap := fun x h => by
    simp at h
  have hC
      : ∀ p,
        childrenOf ({ resetTargets := collectResetTargets c } : Context).derivedValMap p = [] := by
    intro p; rw [childrenOf_eq]; simp
  refine ⟨
    fun x => ?_,
    fun _ _ h => (by cases h),
    fun x hx => ?_,
    fun x hx => absurd hx (hD x),
    fun x _ hx => absurd hx (hD x),
    fun p c' hc => (by rw [hC] at hc; cases hc),
    fun p c' hc => (by rw [hC] at hc; cases hc),
    fun _ c' hc => absurd hc (hD c'),
    ⟨
      fun _ => 0,
      fun p c' hc => (by rw [hC] at hc; cases hc),
      fun p c' hc => (by rw [hC] at hc; cases hc)
    ⟩,
    fun r hr => (by cases hr),
    fun _ _ h => (by cases h),
    fun _ _ h => (by cases h)
  ⟩
  · unfold collectResetTargets
    rw [collectResetTargets_go c hsup]
    have he : (∅ : Std.HashSet FVarId).contains x = false := Std.HashSet.contains_empty
    exact ⟨fun h => h.resolve_left fun h' => absurd (h'.symm.trans he) (by simp), .inr⟩
  · exfalso
    have h0
        : (∅ : Std.TreeMap FVarId VarInfo (fun x1 x2 => Name.quickCmp x1.name x2.name)).get? x
          = none := by
      rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_emptyc]
    change ((∅ : Std.TreeMap FVarId VarInfo (fun x1 x2 => Name.quickCmp x1.name x2.name)).get?
          x).isSome
        = true
      at hx
    rw [h0] at hx
    cases hx

theorem KOk.empty : KOk (fun _ => none) :=
  ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem decl_typed
    {S : Sigs} {sp : Name → Array (Param .impure)} {jpp : FVarId → Array (Param .impure)}
    (hS : SigOk S sp)
    {decl : Decl .impure}
    (hpre : Decl.RcPre S decl) (hwf : Decl.WF decl)
    : Decl.RcTyped S (declF sp jpp decl) := by
  unfold Decl.RcTyped declF
  obtain ⟨hu, -, -⟩ := hwf
  unfold Decl.RcPre at hpre
  unfold Decl.UniqueBinders at hu
  cases hv : decl.value with
  | extern => simp [DeclValue.mapCode]
  | code c =>
    rw [hv] at hpre hu
    simp only [DeclValue.mapCode]
    have hsup := rcPre_supported hpre
    have h0 := CtxInv.init c hsup
    have hnd : (decl.params.toList.map (·.fvarId)).Nodup := (List.nodup_append.1 hu).1
    have hpc
        : paramsCtx { resetTargets := collectResetTargets c } decl.params
          = decl.params.toList.foldl ExplicitRcModel.paramCtx {
            resetTargets := collectResetTargets c
          } := by
      unfold paramsCtx; rw [← Array.foldl_toList]
    have hbp := CtxInv.bindParams decl.params.toList _ _ hnd (fun _ _ => rfl) h0 KOk.empty
    rw [← hpc] at hbp
    obtain ⟨hb', -, hKb⟩ := hbp
    have ihb :=
      codeF_typed
        (retTy := decl.type) (rl? := S.resultLayout decl.name) hS jpp c _ _
        (fun _ => False)
        (fun _ => none)
        (fun _ => none)
        hb' hKb
        (fun _ => rfl)
        (JLOf.paramsCtx_empty (collectResetTargets c) decl.params)
        (fun _ h => h.elim)
        (fun _ h => h)
        hpre
    have := body_typed h0 KOk.empty decl.params hnd (fun _ _ => rfl) ihb.lok ihb.typed
    have hc0
        : canon
            (fun _ => none)
            (fun _ => False)
            (addDecForDeadParamsF (paramsCtx { resetTargets := collectResetTargets c } decl.params)
              decl.params
              (codeF sp jpp (paramsCtx { resetTargets := collectResetTargets c } decl.params) c).1
              (codeF sp jpp (paramsCtx { resetTargets := collectResetTargets c } decl.params)
                c).2).2
            ({ resetTargets := collectResetTargets c } : Context).derivedValMap
          = fun _ => none := by
      funext z; unfold canon; exact ctxOf_none rfl
    rw [hc0] at this
    exact this

end Lean.Compiler.LCNF.ExplicitRcModel

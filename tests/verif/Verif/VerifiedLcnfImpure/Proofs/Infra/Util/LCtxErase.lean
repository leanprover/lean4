module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Frames
import Std.Data.HashMap.Lemmas
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.LCtx

/-!
Erasing the entries of the binders of code from the local context keeps it outside of these
binders (`LCtxFrame.eraseCode`), and states that differ from a given one only in such a local
context (`LFrameFrom`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.Sem

theorem LCtxFrame.eraseLetDecl
    (X : FVarId → Prop) (l : LCtx) (d : LetDecl .impure) (hd : X d.fvarId)
    : LCtxFrame X l (l.eraseLetDecl d) := by
  refine ⟨fun x hx => ?_, fun _ _ => rfl, fun _ _ => rfl, fun h => ?_⟩
  · grind [beq_eq_false_iff_ne, LCtxModel.eraseLetDecl, LCtxModel.letDecls]
  · refine ⟨fun x d' h' => ?_, h.2.1, h.2.2⟩
    simp only [LCtxModel.eraseLetDecl, LCtxModel.letDecls, Std.HashMap.getElem?_erase] at h'
    split at h'
    · cases h'
    · exact h.1 x d' h'

theorem LCtxFrame.eraseParams
    (X : FVarId → Prop) (l : LCtx) (ps : Array (Param .impure)) (hps : ∀ p ∈ ps.toList, X p.fvarId)
    : LCtxFrame X l (l.eraseParams ps) := by
  rcases ps with ⟨ps⟩
  induction ps generalizing l with
  | nil => exact LCtxFrame.refl X l
  | cons p ps ih =>
    have h₁ : LCtxFrame X l { l with paramsImpure := l.paramsImpure.erase p.fvarId } := by
      refine ⟨fun _ _ => rfl, fun x hx => ?_, fun _ _ => rfl, fun h => ?_⟩
      · have hne : (p.fvarId == x) = false := by
          rw [beq_eq_false_iff_ne]; exact fun he => hx (he ▸ hps p (List.mem_cons_self ..))
        simp [LCtxModel.params, Std.HashMap.getElem?_erase, hne]
      · refine ⟨h.1, fun x p' h' => ?_, h.2.2⟩
        simp only [LCtxModel.params, Std.HashMap.getElem?_erase] at h'
        split at h'
        · cases h'
        · exact h.2.1 x p' h'
    have he
        : l.eraseParams ⟨p :: ps⟩
          = ({ l with paramsImpure := l.paramsImpure.erase p.fvarId } : LCtx).eraseParams ⟨ps⟩ := by
      simp only [LCtxModel.eraseParams, List.foldl_toArray', List.foldl_cons]
    rw [he]
    exact h₁.trans (ih _ fun q hq => hps q (List.mem_cons_of_mem _ hq))

theorem LCtxFrame.eraseFunDeclEntry (X : FVarId → Prop) (l : LCtx) (j : FVarId) (hj : X j)
    : LCtxFrame X l { l with funDeclsImpure := l.funDeclsImpure.erase j } := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun x hx => ?_, fun h => ?_⟩
  · grind [beq_eq_false_iff_ne, LCtxModel.funDecls]
  · refine ⟨h.1, h.2.1, fun x d' h' => ?_⟩
    simp only [LCtxModel.funDecls, Std.HashMap.getElem?_erase] at h'
    split at h'
    · cases h'
    · exact h.2.2 x d' h'

mutual

theorem LCtxFrame.eraseCode
    : ∀ (c : Code .impure) (l : LCtx), LCtxFrame (· ∈ Code.binders c) l (l.eraseCode c)
  | .let decl k, l => by
    rw [LCtxModel.eraseCode]
    exact ((LCtxFrame.eraseLetDecl _ l decl (by simp [Code.binders])).mono (fun _ h => h)).trans
      ((LCtxFrame.eraseCode k _).mono fun x h => by simp [Code.binders, h])
  | .letValues ps f as k p, l => by
    rw [LCtxModel.eraseCode]
    exact ((LCtxFrame.eraseParams _ l ps fun q hq => by
        simp [Code.binders]; exact Or.inl ⟨q, Array.mem_toList_iff.1 hq, rfl⟩).mono (fun _ h => h)).trans
      ((LCtxFrame.eraseCode k _).mono fun x h => by simp [Code.binders, h])
  | .jp decl k, l => by
    rw [LCtxModel.eraseCode]
    rcases decl with ⟨j, n, ps, t, b⟩
    exact ((LCtxFrame.eraseFunDecl j n ps t b l).mono fun x h => by
        simp only [Code.binders, List.mem_cons, List.mem_append, List.mem_map] at h ⊢
        rcases h with h | h | h <;> simp_all).trans
      ((LCtxFrame.eraseCode k _).mono fun x h => by simp [Code.binders, h])
  | .cases ⟨tn, rt, discr, ⟨alts⟩⟩, l => by
    rw [LCtxModel.eraseCode]
    simp only [Cases.alts]
    exact (LCtxFrame.eraseAlts alts l).mono fun x h => by simpa [Code.binders] using h
  | .oset _ _ _ k _, l
  | .uset _ _ _ k _, l
  | .sset _ _ _ _ _ k _, l
  | .setTag _ _ k _, l
  | .inc _ _ _ _ k _, l
  | .dec _ _ _ _ _ k _, l
  | .del _ k _, l => by
    rw [LCtxModel.eraseCode]
    exact (LCtxFrame.eraseCode k l).mono fun x h => by simpa [Code.binders] using h
  | .return .., l
  | .returnValues .., l
  | .jmp .., l
  | .unreach .., l => by
    rw [LCtxModel.eraseCode]; exact LCtxFrame.refl _ l

theorem LCtxFrame.eraseFunDecl
    : ∀ (j : FVarId) (n : Name) (ps : Array (Param .impure)) (t : Expr) (b : Code .impure)
        (l : LCtx),
      LCtxFrame
        (fun x => x = j ∨ x ∈ ps.toList.map (·.fvarId) ∨ x ∈ Code.binders b)
        l (l.eraseFunDecl ⟨j, n, ps, t, b⟩)
  | j, n, ps, t, b, l => by
    rw [LCtxModel.eraseFunDecl]
    simp only [ite_true]
    refine ((LCtxFrame.eraseFunDeclEntry _ l j (Or.inl rfl)).trans
        (LCtxFrame.eraseParams _ _ ps fun p hp => Or.inr (Or.inl (List.mem_map_of_mem hp)))).trans
      ((LCtxFrame.eraseCode b _).mono fun x h => Or.inr (Or.inr h))

theorem LCtxFrame.eraseAlts
    : ∀ (alts : List (Alt .impure)) (l : LCtx),
      LCtxFrame (· ∈ Alts.binders alts) l (LCtxModel.eraseAlts alts.toArray l)
  | [], l => by rw [LCtxModel.eraseAlts]; exact LCtxFrame.refl _ l
  | alt :: alts, l => by
    have ih := LCtxFrame.eraseAlts alts
    unfold LCtxModel.eraseAlts at ih ⊢
    simp only [List.foldl_toArray', List.foldl_cons] at ih ⊢
    cases alt with
    | ctorAlt i k | default k =>
      exact ((LCtxFrame.eraseCode k l).mono fun x h => by simp [Alts.binders, h]).trans
        ((ih _).mono fun x h => by simp [Alts.binders, h])
    | alt _ _ _ h => cases h

end

/-- `s` is `s₀` with a local context that agrees with the one of `s₀` outside of `X`. -/
def LFrameFrom (X : FVarId → Prop) (s₀ s : CompilerM.State) : Prop :=
  ∃ l, s = { s₀ with lctx := l } ∧ LCtxFrame X s₀.lctx l

theorem LFrameFrom.refl (X : FVarId → Prop) (s : CompilerM.State) : LFrameFrom X s s :=
  ⟨s.lctx, rfl, LCtxFrame.refl X _⟩

theorem LFrameFrom.step
    {X : FVarId → Prop} {s₀ s : CompilerM.State} (h : LFrameFrom X s₀ s)
    {f : LCtx → LCtx} (hf : LCtxFrame X s.lctx (f s.lctx))
    : LFrameFrom X s₀ { s with lctx := f s.lctx } := by
  obtain ⟨l, rfl, hl⟩ := h
  exact ⟨f l, rfl, hl.trans hf⟩

end Lean.Compiler.LCNF.Sem

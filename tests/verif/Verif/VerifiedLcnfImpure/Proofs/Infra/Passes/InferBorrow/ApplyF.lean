module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Apply
import all Lean.Compiler.LCNF.Basic

/-!
`apply decls map` returns the declarations with the borrow annotations of the parameter map
(`apply_eq`): every declaration and join point takes the annotations of its entry in `map`.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem

/-- The parameters `ps` with the borrow annotations of `bs`. -/
def updParamsF (ps bs : Array (Param .impure)) : Array (Param .impure) :=
  (ps.zip bs).map fun pb => { pb.1 with borrow := pb.2.borrow }

mutual

/-- The code `c` of the declaration `dn` with the borrow annotations of the join points in `M`. -/
def Code.applyF (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (dn : Name)
    : Code .impure → Code .impure
  | .jp ⟨j, bn, ps, t, b⟩ k =>
    .jp ⟨j, bn, updParamsF ps M[ParamMap.Key.jp dn j]!, t, Code.applyF M dn b⟩ (Code.applyF M dn k)
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩ => .cases ⟨tn, rt, d, ⟨Alts.applyF M dn alts⟩⟩
  | .letValues ps f as k h => .letValues ps f as (Code.applyF M dn k) h
  | .let decl k => .let decl (Code.applyF M dn k)
  | .uset x i y k h => .uset x i y (Code.applyF M dn k) h
  | .sset x i o y ty k h => .sset x i o y ty (Code.applyF M dn k) h
  | c => c

def Alts.applyF (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (dn : Name)
    : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | .ctorAlt i k h :: alts => .ctorAlt i (Code.applyF M dn k) h :: Alts.applyF M dn alts
  | .default k :: alts => .default (Code.applyF M dn k) :: Alts.applyF M dn alts
  | a :: alts => a :: Alts.applyF M dn alts

end

/-- The declaration `d` with the borrow annotations of `M`. -/
def Decl.applyF (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (d : Decl .impure)
    : Decl .impure :=
  match d.value with
  | .code c => {
    d with
    params := updParamsF d.params M[ParamMap.Key.decl d.name]!
    value := .code (Code.applyF M d.name c)
  }
  | .extern .. => d

theorem updateBorrow_eq_spec
    (p : Param .impure) (b : Bool) (s₀ : CompilerM.State) (post : Param .impure → CompilerM.Assn)
    : ⦃fun c s =>
      SameExceptLCtx s₀ s ∧ ∀ s', SameExceptLCtx s₀ s' → post { p with borrow := b } c s'⦄
      p.updateBorrow b
      ⦃post⦄ := by
  refine ⟨fun c s h => (Param.updateBorrow_spec (post := post) (epost := ⊥) p b).le_wp c s ?_⟩
  split
  · rename_i hb
    have : ({ p with borrow := b } : Param .impure) = p := by cases p; simp_all
    exact this ▸ h.2 _ h.1
  · exact h.2 _ (h.1.lctx _)

theorem updateParams_eq_spec
    (s₀ : CompilerM.State) (ps bs : Array (Param .impure))
    (post : Array (Param .impure) → CompilerM.Assn)
    : ⦃fun c s => SameExceptLCtx s₀ s ∧ ∀ s', SameExceptLCtx s₀ s' → post (updParamsF ps bs) c s'⦄
      apply.updateParams ps bs
      ⦃post⦄ := by
  rw [updateParams_eq]
  have :=
    array_mapM_rel (SameExceptLCtx s₀)
      (fun (pb : Param .impure × Param .impure) p' => p' = { pb.1 with borrow := pb.2.borrow })
      (fun x => x.1.updateBorrow x.2.borrow)
      (ps.zip bs)
      (fun ⟨p, b⟩ _ post =>
        ⟨fun c s h =>
          (updateBorrow_eq_spec p b.borrow s₀ post).le_wp c s ⟨h.1, fun s' hs => h.2 _ _ rfl hs⟩⟩)
      post
  refine ⟨fun c s h => this.le_wp c s ⟨h.1, fun ys s' hr hs => ?_⟩⟩
  have : ys = updParamsF ps bs := by
    unfold updParamsF
    apply Array.toList_inj.1
    rw [Array.toList_map]
    generalize (ps.zip bs).toList = l at hr
    rcases ys with ⟨ys⟩
    simp only at hr ⊢
    induction l generalizing ys with
    | nil => cases ys <;> simp_all [AlphaEqv.ListRel]
    | cons a l ih =>
      cases ys with
      | nil => exact hr.elim
      | cons y ys => simp only [List.map_cons, hr.1, ih ys hr.2]
  rw [this]
  exact h.2 _ hs

theorem applyGo_eq (s₀ : CompilerM.State) (map : ParamMap) (dn : Name)
    : ∀ code : Code .impure,
      Code.NoRC code
        → ∀ post : Code .impure → CompilerM.Assn,
          ⦃fun ctx s =>
            SameExceptLCtx s₀ s
              ∧ ∀ s', SameExceptLCtx s₀ s' → post (Code.applyF map.map dn code) ctx s'⦄
          apply.go map dn code
          ⦃post⦄ := by
  intro code
  induction code using apply.go.induct with
  | case1 decl k ihv ihk =>
    intro hrc post
    rcases decl with ⟨j, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hrc' := (Code.noRC_jp _ _).1 hrc
    simp only [FunDecl.value] at hrc'
    have hv := ihv hrc'.1
    have hk := ihk hrc'.2
    have hps := updateParams_eq_spec s₀ ps map.map[ParamMap.Key.jp dn j]!
    clear ihv ihk
    rw [apply.go]
    simp only [FunDecl.value, FunDecl.params, FunDecl.type, FunDecl.fvarId]
    vcgen
    all_goals first | assumption | skip
    rename_i hpost s₁ hs₁ s₂ hs₂ s₃ hs₃
    simp only [Code.updateFun!, FunDecl.fvarId, FunDecl.binderName]
    exact hpost _ hs₃
  | case2 cs ih =>
    intro hrc post
    rcases cs with ⟨tn, rt, discr, ⟨alts⟩⟩
    have hm :=
      array_mapM_rel (SameExceptLCtx s₀)
        (fun a b => b = (Alts.applyF map.map dn [a]).head!)
        (·.mapCodeM (apply.go map dn)) (Cases.mk tn rt discr ⟨alts⟩).alts
        (fun a ha post' => by
          have iha := ih a ha ((Code.noRC_cases _).1 hrc a ha)
          clear ih
          rw [Alt.mapCodeM_eq]
          cases a with
          | ctorAlt | default =>
            simp only [Alt.getCode] at iha ⊢
            vcgen
            all_goals first | assumption | skip
            rename_i h s' hs'
            refine h _ _ ?_ hs'
            simp [Alt.updateCode, Alts.applyF]
            try rfl
          | alt _ _ _ h => nomatch h)
    rw [apply.go, Array.mapMonoM_eq_mapM]
    vcgen
    all_goals first | assumption | skip
    rename_i h alts' s' hr hs'
    simp only [Code.updateAlts!, Cases.updateAlts]
    rcases alts' with ⟨alts'⟩
    have : alts' = Alts.applyF map.map dn alts := by
      simp only [Cases.alts] at hr
      clear h hm ih hrc
      induction alts generalizing alts' with
      | nil => cases alts' <;> simp_all [AlphaEqv.ListRel, Alts.applyF]
      | cons a l ihl =>
        cases alts' with
        | nil => exact hr.elim
        | cons b bs =>
          obtain ⟨hb, hbs⟩ := hr
          rw [ihl bs hbs]
          cases a with
          | ctorAlt | default => simp_all [Alts.applyF]; rfl
          | alt _ _ _ h => nomatch h
    subst this
    exact h _ hs'
  | case3 _ _ _ k ih | case4 decl k ih | case5 _ _ _ k _ ih | case6 _ _ _ _ _ k _ ih =>
    intro hrc post
    have := ih hrc.2
    clear ih
    rw [apply.go]
    vcgen
    all_goals first | assumption | skip
    rename_i h s' hs'
    simp only [Code.updateCont!]
    exact h _ hs'
  | case7 | case8 | case9 | case10 =>
    intro _ post
    rw [apply.go]
    vcgen
    rename_i hs h
    exact h _ hs
  | case11 | case12 | case13 | case14 | case15 => intro hrc; exact nomatch hrc.root

/-- `apply` returns the declarations with the borrow annotations of the parameter map. -/
theorem apply_eq
    (decls : Array (Decl .impure)) (hrc : ∀ d ∈ decls, Decl.NoRC d)
    (s₀ : CompilerM.State) (map : ParamMap) (post : Array (Decl .impure) → CompilerM.Assn)
    : ⦃fun c s =>
      SameExceptLCtx s₀ s
        ∧ ∀ s', SameExceptLCtx s₀ s' → post (decls.map (Decl.applyF map.map)) c s'⦄
      apply decls map
      ⦃post⦄ := by
  unfold apply
  refine ⟨fun c s h =>
    (array_mapM_rel (SameExceptLCtx s₀)
      (fun d d' => d' = Decl.applyF map.map d)
      _ decls
      (fun d hd post => by
        split
        · rename_i c hc
          have hrc' : Code.NoRC c := (hrc d hd).code hc
          have hgo := applyGo_eq s₀ map d.name c hrc'
          have hps := updateParams_eq_spec s₀ d.params map.map[ParamMap.Key.decl d.name]!
          vcgen
          all_goals first | assumption | skip
          rename_i h s₁ hs₁ s₂ hs₂
          refine h _ _ ?_ hs₂
          simp only [Decl.applyF, hc]
        · rename_i hc
          vcgen
          rename_i hs h
          refine h _ _ ?_ hs
          unfold Decl.applyF
          split
          · rename_i c hv; exact absurd hv (hc c)
          · rfl)
      post).le_wp c s ⟨h.1, fun ys s' hr hs => ?_⟩⟩
  have : ys = decls.map (Decl.applyF map.map) := by
    apply Array.toList_inj.1
    rw [Array.toList_map]
    rcases ys with ⟨ys⟩
    rcases decls with ⟨l⟩
    simp only at hr ⊢
    clear hrc h
    induction l generalizing ys with
    | nil => cases ys <;> simp_all [AlphaEqv.ListRel]
    | cons a l ih =>
      cases ys with
      | nil => exact hr.elim
      | cons y ys => simp only [List.map_cons, hr.1, ih ys hr.2]
  rw [this]
  exact h.2 _ hs

end Lean.Compiler.LCNF.InferBorrowSpec

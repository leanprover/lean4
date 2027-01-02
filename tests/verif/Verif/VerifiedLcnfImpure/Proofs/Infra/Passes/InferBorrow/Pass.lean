module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.FixGo
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Apply
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Code
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.PhaseExt

/-!
`inferBorrow` satisfies `InferBorrowSpec.PassSpec` (`InferBorrowSpec.passSpec`): the analysis
`infer` returns a parameter map satisfying `PMInv` (`Proofs/Infra/Passes/InferBorrow/FixGo.lean`),
`apply` relates the input to the output by `Rel` (`Proofs/Infra/Passes/InferBorrow/Apply.lean`),
`checkExportAnnotations` keeps the state, and the final loop saves the output (`Saved`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem

/-! ## The export check -/

/-- A program followed by a throw ends in an exception, whatever the program does. -/
theorem triple_const
    {α : Type} (x : CompilerM α) (Q : Prop) {epost : Exception → Prop} (hQ : Q → ∀ e, epost e)
    : ⦃fun _ _ => Q⦄ x ⦃fun _ _ _ => Q; epost⦄ := by
  grind [CompilerM.triple_iff]

@[spec]
theorem getEnv_spec {post : Environment → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun c s => post s.env c s⦄ (getEnv : CompilerM Environment) ⦃post; epost⦄ := by
  vcgen [getEnv] with finish

theorem checkExportAnnotations_spec
    (decls : Array (Decl .impure)) (ov : Std.HashMap FVarId OwnReason)
    (post : Unit → CompilerM.Assn)
    : ⦃post ()⦄ checkExportAnnotations decls ov ⦃post; fun _ => True⦄ := by
  have htos := fun (r : OwnReason) =>
    triple_const r.toString True (epost := fun _ => True) fun _ _ => trivial
  unfold checkExportAnnotations
  vcgen invariants
    · fun _ _ (_ : PUnit) => post ()
    · fun _ _ (_ : PUnit) => post ()
  all_goals first | assumption | trivial

/-! ## Saving the declarations -/

def saveOne (s : CompilerM.State) (d : Decl .impure) : CompilerM.State := {
  s with
  impureDecls := s.impureDecls.insert d.name d
  impureSigs := s.impureSigs.insert d.name d.toSignature
}

theorem saveLoop_spec
    (ds : Array (Decl .impure)) (post : PUnit → CompilerM.Assn) {epost : Exception → Prop}
    : ⦃fun c s => post ⟨⟩ c (ds.foldl saveOne s)⦄ ds.forM (·.saveImpure) ⦃post; epost⦄ := by
  rcases ds with ⟨l⟩
  rw [List.forM_toArray' l _ rfl]
  simp only [List.foldl_toArray]
  induction l generalizing post with
  | nil => simp only [List.forM, List.foldl_nil]; vcgen with finish
  | cons d l ih =>
    have hl := ih post
    clear ih
    simp only [List.forM, List.foldl_cons]
    vcgen [Decl.saveImpure]
    exact ‹_›

theorem saveAll_cache (ds : Array (Decl .impure)) (s : CompilerM.State)
    : (ds.foldl saveOne s).auxDeclCache = s.auxDeclCache := by
  rw [← Array.foldl_toList]
  generalize ds.toList = l
  induction l generalizing s with
  | nil => rfl
  | cons d l ih => exact ih (saveOne s d)

theorem saveAll_resultLayouts (ds : Array (Decl .impure)) (s : CompilerM.State)
    : (ds.foldl saveOne s).resultLayouts = s.resultLayouts := by
  rw [← Array.foldl_toList]
  generalize ds.toList = l
  induction l generalizing s with
  | nil => rfl
  | cons d l ih => exact ih (saveOne s d)

theorem saveAll_env_ngen (ds : Array (Decl .impure)) (s : CompilerM.State)
    : (ds.foldl saveOne s).env = s.env ∧ (ds.foldl saveOne s).ngen = s.ngen := by
  rw [← Array.foldl_toList]
  generalize ds.toList = l
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons d l ih => exact ih (saveOne s d)

theorem saveAll_frame
    : ∀ (l : List (Decl .impure)) (s : CompilerM.State) (n : Name),
      (∀ d ∈ l, d.name ≠ n)
        → (l.foldl saveOne s).impureSigs[n]? = s.impureSigs[n]?
          ∧ (l.foldl saveOne s).impureDecls[n]? = s.impureDecls[n]?
  | [], _, _, _ => ⟨rfl, rfl⟩
  | d :: l, s, n, h => by
    obtain ⟨h1, h2⟩ := saveAll_frame l (saveOne s d) n (fun d' hd' => h d' (by simp [hd']))
    simp only [List.foldl_cons]
    rw [h1, h2]
    have hne := h d (by simp)
    simp only [saveOne, Std.HashMap.getElem?_insert, beq_false_of_ne hne]
    exact ⟨by simp, by simp⟩

theorem saveAll_saved
    : ∀ (l : List (Decl .impure)) (s : CompilerM.State),
      (l.map (·.name)).Nodup
        → ∀ d ∈ l,
          (l.foldl saveOne s).impureSigs[d.name]? = some d.toSignature
            ∧ (l.foldl saveOne s).impureDecls[d.name]? = some d
  | [], _, _, _, h => by simp at h
  | d' :: l, s, hn, d, hd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hd with rfl | hd
    · obtain ⟨h1, h2⟩ :=
        saveAll_frame l (saveOne s d) d.name (fun d'' hd'' he => hn.1 ⟨d'', hd'', he⟩)
      rw [h1, h2]
      simp [saveOne]
    · exact saveAll_saved l _ hn.2 d hd

theorem saved_of_foldl
    (sigs : Std.HashMap Name (Signature .impure)) (impureDecls : Std.HashMap Name (Decl .impure))
    (out : Array (Decl .impure))
    (s : CompilerM.State) (hsigs : s.impureSigs = sigs) (hdecls : s.impureDecls = impureDecls)
    (hn : (out.toList.map (·.name)).Nodup)
    : Saved sigs impureDecls out (out.foldl saveOne s) := by
  rw [← Array.foldl_toList]
  refine ⟨
    fun d hd => (saveAll_saved _ s hn d (Array.mem_toList_iff.2 hd)).1,
    fun d hd => (saveAll_saved _ s hn d (Array.mem_toList_iff.2 hd)).2,
    fun n h => ?_,
    fun n h => ?_
  ⟩
  · rw [(saveAll_frame _ s n (fun d hd => h d (Array.mem_toList_iff.1 hd))).1, hsigs]
  · rw [(saveAll_frame _ s n (fun d hd => h d (Array.mem_toList_iff.1 hd))).2, hdecls]

/-! ## The pass -/

theorem names_nodup_of_rel
    {decls decls' : Array (Decl .impure)}
    (hwf : Decls.WF decls) (hrel : AlphaEqv.ListRel Rel decls.toList decls'.toList)
    : (decls'.toList.map (·.name)).Nodup := by
  rw [hrel.map_eq (g := (·.name)) fun _ _ hr => hr.name_eq]
  exact hwf.namesNodup

theorem passSpec : PassSpec := by
  intro decls hwf hrc env ngen sigs impureDecls
  refine ⟨fun c s₀ h => ?_⟩
  obtain ⟨henv, hngen, hsigs, hdecls⟩ := h
  have hinf := fun post => infer_spec decls s₀ hwf hrc post
  have happ := fun (map : ParamMap) (post : Array (Decl .impure) → CompilerM.Assn) =>
    (⟨fun c s h => (apply_spec hwf hrc s₀ h.1 post).le_wp c s h.2⟩ : ⦃fun c s =>
      PMInv decls map.map
        ∧ (SameExceptLCtx s₀ s
          ∧ ∀ r s',
            AlphaEqv.ListRel Rel decls.toList r.toList → SameExceptLCtx s₀ s' → post r c s')⦄
      apply decls map
      ⦃post⦄)
  have hchk := checkExportAnnotations_spec
  have hsave := fun ds post => saveLoop_spec ds post (epost := fun _ => True)
  have : ⦃fun _ s => s = s₀⦄
      (do
          let (map, overridden) ← infer decls
          let decls' ← apply decls map
          checkExportAnnotations decls' overridden
          decls'.forM (·.saveImpure)
          return decls'
        : CompilerM (Array (Decl .impure)))
      ⦃
        fun r _ s' =>
          AlphaEqv.ListRel Rel decls.toList r.toList ∧ s'.env = env ∧ s'.ngen = ngen
            ∧ Saved sigs impureDecls r s';
        fun _ => True
      ⦄ := by
    vcgen
    all_goals first | assumption | exact ⟨StoreEq.refl _, rfl⟩ | skip
    all_goals
      first
      | (rw [(saveAll_env_ngen _ _).1, ‹SameExceptLCtx s₀ _›.1.1, henv])
      | (rw [(saveAll_env_ngen _ _).2, ‹SameExceptLCtx s₀ _›.2, hngen])
      | exact saved_of_foldl sigs impureDecls _ _ (‹SameExceptLCtx s₀ _›.1.2.1.trans hsigs)
          (‹SameExceptLCtx s₀ _›.1.2.2.1.trans hdecls) (names_nodup_of_rel hwf ‹_›)
  exact this.le_wp c s₀ rfl

/--
A successful run of the pass on well-formed input without reference counting instructions relates
its input to its output by `Rel`, saves the output in the impure declaration store, and keeps the
environment and the name generator.
-/
theorem inferBorrow_run_rel
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : inferBorrow.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hrc : ∀ decl ∈ decls, Decl.NoRC decl)
    : AlphaEqv.ListRel Rel decls.toList decls'.toList ∧ s'.env = s.env ∧ s'.ngen = s.ngen
      ∧ Saved s.impureSigs s.impureDecls decls' s' := by
  have :=
    CompilerM.triple_iff.1 (passSpec decls hwf hrc s.env s.ngen s.impureSigs s.impureDecls) ctx s
      ⟨rfl, rfl, rfl, rfl⟩
  rw [h] at this
  exact this

/-- A successful run of the pass on well-formed input keeps the auxiliary declaration cache. -/
theorem inferBorrow_run_cache
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : inferBorrow.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hrc : ∀ decl ∈ decls, Decl.NoRC decl)
    : s'.auxDeclCache = s.auxDeclCache := by
  have hinf := fun post => infer_spec decls s hwf hrc post
  have happ := fun (map : ParamMap) (post : Array (Decl .impure) → CompilerM.Assn) =>
    (⟨fun c s₁ h => (apply_spec hwf hrc s h.1 post).le_wp c s₁ h.2⟩ : ⦃fun c s₁ =>
      PMInv decls map.map
        ∧ (SameExceptLCtx s s₁
          ∧ ∀ r s', AlphaEqv.ListRel Rel decls.toList r.toList → SameExceptLCtx s s' → post r c s')⦄
      apply decls map
      ⦃post⦄)
  have hchk := checkExportAnnotations_spec
  have hsave := fun ds post => saveLoop_spec ds post (epost := fun _ => True)
  have ht : ⦃fun _ s₁ => s₁ = s⦄
      (do
          let (map, overridden) ← infer decls
          let decls' ← apply decls map
          checkExportAnnotations decls' overridden
          decls'.forM (·.saveImpure)
          return decls'
        : CompilerM (Array (Decl .impure)))
      ⦃fun _ _ s' => s'.auxDeclCache = s.auxDeclCache; fun _ => True⦄ := by
    vcgen
    all_goals first | assumption | exact ⟨StoreEq.refl _, rfl⟩ | skip
    rw [saveAll_cache, ‹SameExceptLCtx s _›.1.2.2.2.1]
  have := CompilerM.triple_iff.1 ht ctx s rfl
  unfold inferBorrow at h
  simp only at h
  rw [h] at this
  exact this

/-- A successful run of the pass on well-formed input keeps the result layouts. -/
theorem inferBorrow_run_resultLayouts
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : inferBorrow.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hrc : ∀ decl ∈ decls, Decl.NoRC decl)
    : s'.resultLayouts = s.resultLayouts := by
  have hinf := fun post => infer_spec decls s hwf hrc post
  have happ := fun (map : ParamMap) (post : Array (Decl .impure) → CompilerM.Assn) =>
    (⟨fun c s₁ h => (apply_spec hwf hrc s h.1 post).le_wp c s₁ h.2⟩ : ⦃fun c s₁ =>
      PMInv decls map.map
        ∧ (SameExceptLCtx s s₁
          ∧ ∀ r s', AlphaEqv.ListRel Rel decls.toList r.toList → SameExceptLCtx s s' → post r c s')⦄
      apply decls map
      ⦃post⦄)
  have hchk := checkExportAnnotations_spec
  have hsave := fun ds post => saveLoop_spec ds post (epost := fun _ => True)
  have ht : ⦃fun _ s₁ => s₁ = s⦄
      (do
          let (map, overridden) ← infer decls
          let decls' ← apply decls map
          checkExportAnnotations decls' overridden
          decls'.forM (·.saveImpure)
          return decls'
        : CompilerM (Array (Decl .impure)))
      ⦃fun _ _ s' => s'.resultLayouts = s.resultLayouts; fun _ => True⦄ := by
    vcgen
    all_goals first | assumption | exact ⟨StoreEq.refl _, rfl⟩ | skip
    rw [saveAll_resultLayouts, ‹SameExceptLCtx s _›.1.2.2.2.2]
  have := CompilerM.triple_iff.1 ht ctx s rfl
  unfold inferBorrow at h
  simp only at h
  rw [h] at this
  exact this

end Lean.Compiler.LCNF.InferBorrowSpec

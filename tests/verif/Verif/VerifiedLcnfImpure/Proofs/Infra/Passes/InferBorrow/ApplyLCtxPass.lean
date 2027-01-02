module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.ApplyLCtx
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.ImpureOkPass
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.LCtx
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.ApplyLCtx

/-!
The local context after a successful run of `inferBorrow` records its output declarations
(`inferBorrow_run_lctx`), so a run on declarations satisfying `ImpureOk` after `simpCase` establishes
the input facts of `explicitBoxing` (`ImpureOk.inferBorrow_boxingInput`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem ExplicitBoxingSpec

variable {M : Std.HashMap ParamMap.Key (Array (Param .impure))}

theorem saveAll_lctx (ds : Array (Decl .impure)) (s : CompilerM.State)
    : (ds.foldl saveOne s).lctx = s.lctx := by
  rw [← Array.foldl_toList]
  generalize ds.toList = l
  induction l generalizing s with
  | nil => rfl
  | cons d l ih => simp only [List.foldl_cons]; rw [ih]; rfl

/--
A successful run of `inferBorrow` returns its input with the borrow annotations of the parameter map
of a state of the last step of the analysis, in the local context `declLCtx` of that map.
-/
theorem inferBorrow_run_lctx
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : inferBorrow.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hrc : ∀ decl ∈ decls, Decl.NoRC decl)
    : ∃ st,
      StepFix decls ctx.phase.toPurity s st ∧ decls' = decls.map (Decl.applyF st.paramMap.map)
        ∧ s'.lctx = decls.toList.foldl (declLCtx st.paramMap.map) s.lctx := by
  have hinf := fun post => infer_fix decls s hwf hrc post
  have happ := fun map post => apply_lctx decls hrc map post
  have hchk := checkExportAnnotations_spec
  have hsave := fun (ds : Array (Decl .impure)) post =>
    saveLoop_spec ds post (epost := fun _ => True)
  have : ⦃fun _ s₀ => s₀ = s⦄
      (do
          let (map, overridden) ← infer decls
          let decls' ← apply decls map
          checkExportAnnotations decls' overridden
          decls'.forM (·.saveImpure)
          return decls'
        : CompilerM (Array (Decl .impure)))
      ⦃
        fun r c s' =>
          ∃ st,
            StepFix decls c.phase.toPurity s st ∧ r = decls.map (Decl.applyF st.paramMap.map)
              ∧ s'.lctx = decls.toList.foldl (declLCtx st.paramMap.map) s.lctx;
        fun _ => True
      ⦄ := by
    vcgen [hinf, happ, hchk, hsave]
    exact ⟨_, ‹StepFix decls _ s _›, rfl, by rw [saveAll_lctx]; assumption⟩
  have ht : ⦃fun _ s₀ => s₀ = s⦄
      inferBorrow.run decls
      ⦃
        fun r c s' =>
          ∃ st,
            StepFix decls c.phase.toPurity s st ∧ r = decls.map (Decl.applyF st.paramMap.map)
              ∧ s'.lctx = decls.toList.foldl (declLCtx st.paramMap.map) s.lctx;
        fun _ => True
      ⦄ :=
    ⟨fun c s₀ h => this.le_wp c s₀ h⟩
  have := CompilerM.triple_iff.1 ht ctx s rfl
  rw [h] at this
  exact this

/-! ## The declarations in the computed local context -/

theorem declLCtx_fr (l : LCtx) (d : Decl .impure) : GoFr (Decl.vars d) l (declLCtx M l d) := by
  rcases hv : d.value with c | e
  · have h1
        : declLCtx M l d
          = updLCtx d.params M[ParamMap.Key.decl d.name]! (Code.goLCtx M d.name c l) := by
      unfold declLCtx; rw [hv]
    have h2 : Decl.vars d = Decl.paramIds d ++ Code.binders c := by unfold Decl.vars; rw [hv]
    rw [h1, h2]
    exact (Code.goLCtx_fr c l).trans (GoFr.updLCtx d.params _ _)
      (fun x hx => List.mem_append_right _ hx)
      (fun x hx => List.mem_append_left _ hx)
  · have h1 : declLCtx M l d = l := by unfold declLCtx; rw [hv]
    rw [h1]
    exact (GoFr.refl l).mono (by simp)

theorem Decl.InLCtx.of_fr
    {B : List FVarId} {l l' : LCtx} (h : GoFr B l l')
    {d : Decl .impure} (hB : ∀ x ∈ Decl.vars d, x ∉ B) (hl : Decl.InLCtx l d)
    : Decl.InLCtx l' d :=
  hl.congr fun x hx => ⟨by rw [h.lets], h.funs x (hB x hx), h.params x (hB x hx)⟩

theorem Decl.vars_applyF
    {decls : Array (Decl .impure)} (hwf : Decls.WF decls) (hpm : PMInv decls M)
    {d : Decl .impure} (hd : d ∈ decls)
    : Decl.vars (Decl.applyF M d) = Decl.vars d := by
  rcases hv : d.value with c | e
  · obtain ⟨ms, -, hb, he⟩ := Decl.applyF_code hwf hpm hd hv
    rw [he]
    unfold Decl.vars Decl.paramIds
    simp only [hv, Params.BorrowEq.fvarIds hb, Code.binders_applyF (JpsInM.of_src hwf hpm hd hv)]
  · unfold Decl.applyF; rw [hv]

theorem declLCtx_ok
    {decls : Array (Decl .impure)} (hwf : Decls.WF decls) (hpm : PMInv decls M)
    {d : Decl .impure} (hd : d ∈ decls) (htk : Decl.ImpureTypesKnown d)
    {l : LCtx} (hl : Decl.InLCtx l d) (hlt : LCtx.TypesClosed l)
    : Decl.InLCtx (declLCtx M l d) (Decl.applyF M d) ∧ LCtx.TypesClosed (declLCtx M l d) := by
  rcases hv : d.value with c | e
  · obtain ⟨ms, hms, hb, he⟩ := Decl.applyF_code hwf hpm hd hv
    have hg : declLCtx M l d = updLCtx d.params ms (Code.goLCtx M d.name c l) := by grind [declLCtx]
    rw [he, hg]
    have hu := (hwf.decls d hd).uniqueBinders
    unfold Decl.UniqueBinders at hu
    rw [hv] at hu
    obtain ⟨hnp, hnc, hdisj⟩ := List.nodup_append.1 hu
    have htc := htk.typesClosed.code hv
    replace hl := (Decl.inLCtx_code hv).1 hl
    have hM := JpsInM.of_src hwf hpm hd hv
    obtain ⟨ih, tc⟩ := Code.goLCtx_ok c l hnc hM htc hl.2 hlt
    have Fc := Code.goLCtx_fr (M := M) (dn := d.name) c l
    have Fp := GoFr.updLCtx d.params ms (Code.goLCtx M d.name c l)
    refine ⟨
      (Decl.inLCtx_code rfl).2 ⟨fun m hm => ⟨?_, ?_⟩, ?_⟩,
      updLCtx_typesClosed tc htk.extraTypesClosed.2.1
    ⟩
    · refine updLCtx_get _ hb hnp (fun p hp => ?_) m hm
      rw [Fc.params _ fun h => hdisj _ (List.mem_map.2 ⟨p, hp, rfl⟩) _ h rfl]
      exact (hl.1 p hp).1
    · rw [Fp.lets, Fc.lets]
      obtain ⟨p, hp, hpm⟩ := AlphaEqv.ListRel.exists_of_mem_right hb hm
      rw [hpm.fvarId]
      exact (hl.1 p hp).2
    · refine Code.InLCtx.of_fr Fp (fun x hx hx' => ?_) ih
      rw [Code.binders_applyF hM] at hx
      exact hdisj x hx' x hx rfl
  · grind [declLCtx, Decl.applyF]

theorem declsLCtx_fr
    : ∀ (ds : List (Decl .impure)) (l : LCtx),
      GoFr (ds.flatMap Decl.vars) l (ds.foldl (declLCtx M) l)
  | [], l => GoFr.refl l
  | d :: ds, l => by
    rw [List.foldl_cons, List.flatMap_cons]
    exact (declLCtx_fr l d).trans (declsLCtx_fr ds _)
      (fun x hx => List.mem_append_left _ hx)
      (fun x hx => List.mem_append_right _ hx)

theorem declsLCtx_ok
    {decls : Array (Decl .impure)}
    (hwf : Decls.WF decls) (hpm : PMInv decls M) (htk : ∀ d ∈ decls, Decl.ImpureTypesKnown d)
    : ∀ (ds : List (Decl .impure)) (l : LCtx),
      (∀ d ∈ ds, d ∈ decls) → (ds.map Decl.vars).Pairwise (fun xs ys => ∀ x ∈ xs, x ∉ ys)
        → (∀ d ∈ ds, Decl.InLCtx l d) → LCtx.TypesClosed l
        → (∀ d ∈ ds, Decl.InLCtx (ds.foldl (declLCtx M) l) (Decl.applyF M d))
          ∧ LCtx.TypesClosed (ds.foldl (declLCtx M) l)
  | [], l, _, _, _, hlt => ⟨fun _ h => absurd h List.not_mem_nil, hlt⟩
  | d :: ds, l, hds, hp, hl, hlt => by
    rw [List.map_cons, List.pairwise_cons] at hp
    have hd := hds d List.mem_cons_self
    obtain ⟨hl₁, tc₁⟩ := declLCtx_ok (M := M) hwf hpm hd (htk d hd) (hl d List.mem_cons_self) hlt
    have F₁ := declLCtx_fr (M := M) l d
    obtain ⟨ih, tc⟩ :=
      declsLCtx_ok hwf hpm htk ds _
        (fun d' h => hds d' (List.mem_cons_of_mem _ h))
        hp.2
        (fun d' h =>
          Decl.InLCtx.of_fr F₁
            (fun x hx hx' => hp.1 _ (List.mem_map.2 ⟨d', h, rfl⟩) x hx' hx)
            (hl d' (List.mem_cons_of_mem _ h)))
        tc₁
    rw [List.foldl_cons]
    refine ⟨fun d' hd' => ?_, tc⟩
    rcases List.mem_cons.1 hd' with rfl | hd'
    · refine Decl.InLCtx.of_fr (declsLCtx_fr ds _) (fun x hx hx' => ?_) hl₁
      rw [Decl.vars_applyF hwf hpm hd] at hx
      obtain ⟨d'', hd'', hx''⟩ := List.mem_flatMap.1 hx'
      exact hp.1 _ (List.mem_map.2 ⟨d'', hd'', rfl⟩) x hx hx''
    · exact ih d' hd'

/-- The local context after a successful run of `inferBorrow` records its output. -/
theorem ImpureOk.inferBorrow_lctx
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hok : ImpureOk ⟨true, false⟩ decls s) (h : inferBorrow.run decls ctx s = .ok (decls', s'))
    : (∀ decl ∈ decls', Decl.InLCtx s'.lctx decl) ∧ LCtx.TypesClosed s'.lctx := by
  have hrc : ∀ d ∈ decls, Decl.NoRC d := fun d hd => Decl.noRC_of_preBoxing (hok.preBoxing d hd)
  obtain ⟨st, ⟨hinv, -⟩, rfl, hl⟩ := inferBorrow_run_lctx h hok.wf hrc
  obtain ⟨ih, tc⟩ :=
    declsLCtx_ok (M := st.paramMap.map) hok.wf hinv.1 hok.impureTypesKnown decls.toList s.lctx
      (fun d h => Array.mem_toList_iff.1 h)
      hok.vars
      (fun d h => hok.lctx d (Array.mem_toList_iff.1 h))
      hok.lctxTypes
  rw [hl]
  refine ⟨fun d' hd' => ?_, tc⟩
  obtain ⟨d, hd, rfl⟩ := Array.mem_map.1 hd'
  exact ih d (Array.mem_toList_iff.2 hd)

mutual

theorem Code.goLCtx_letDecls (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (dn : Name)
    : ∀ (c : Code .impure) (l : LCtx), (Code.goLCtx M dn c l).letDecls .impure = l.letDecls .impure
  | .jp ⟨j, bn, ps, t, b⟩ k, l => by
    rw [Code.goLCtx, Code.goLCtx_letDecls M dn k]
    show ((Code.goLCtx M dn b (updLCtx ps M[ParamMap.Key.jp dn j]! l)).letDecls .impure) = _
    rw [Code.goLCtx_letDecls M dn b, updLCtx_lets]
  | .cases ⟨_, _, _, ⟨alts⟩⟩, l => by
    rw [Code.goLCtx, Alts.goLCtx_letDecls]
  | .letValues _ _ _ k _, l
  | .let _ k, l
  | .uset _ _ _ k _, l
  | .sset _ _ _ _ _ k _, l => by
    rw [Code.goLCtx, Code.goLCtx_letDecls M dn k]
  | .oset .., _
  | .setTag .., _
  | .inc .., _
  | .dec .., _
  | .del .., _
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ => by
    unfold Code.goLCtx; rfl

theorem Alts.goLCtx_letDecls (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (dn : Name)
    : ∀ (alts : List (Alt .impure)) (l : LCtx),
      (Alts.goLCtx M dn alts l).letDecls .impure = l.letDecls .impure
  | [], l => rfl
  | .ctorAlt _ k _ :: alts, l
  | .default k :: alts, l
  | .alt _ _ k _ :: alts, l => by
    show (Alts.goLCtx M dn alts (Code.goLCtx M dn k l)).letDecls .impure = _
    rw [Alts.goLCtx_letDecls M dn alts, Code.goLCtx_letDecls M dn k]

end

theorem declLCtx_letDecls (M : Std.HashMap ParamMap.Key (Array (Param .impure)))
    : ∀ (ds : List (Decl .impure)) (l : LCtx),
      (ds.foldl (declLCtx M) l).letDecls .impure = l.letDecls .impure
  | [], _ => rfl
  | d :: ds, l => by
    rw [List.foldl_cons, declLCtx_letDecls M ds]
    unfold declLCtx
    split
    · rw [updLCtx_lets, Code.goLCtx_letDecls]
    · rfl

/--
A successful run of `inferBorrow` on declarations satisfying `ImpureOk` after `simpCase` establishes
the input facts of `explicitBoxing`.
-/
theorem ImpureOk.inferBorrow_boxingInput
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hok : ImpureOk ⟨true, false⟩ decls s) (h : inferBorrow.run decls ctx s = .ok (decls', s'))
    (hphase : ctx.phase = .impure)
    : BoxingInputOk decls' s' := by
  have hl := ImpureOk.inferBorrow_lctx hok h
  have hrc : ∀ d ∈ decls, Decl.NoRC d := fun d hd => Decl.noRC_of_preBoxing (hok.preBoxing d hd)
  obtain ⟨st, -, -, hlc⟩ := inferBorrow_run_lctx h hok.wf hrc
  obtain ⟨-, -, hng, -⟩ := inferBorrow_run_rel h hok.wf hrc
  refine ImpureOk.inferBorrow_of_lctx hok h hphase hl.1 hl.2 fun y hy => ?_
  rw [hng] at hy
  show (s'.lctx.letDecls .impure)[y]? = none
  rw [hlc, declLCtx_letDecls]
  exact hok.letsFresh y hy

end Lean.Compiler.LCNF.InferBorrowSpec

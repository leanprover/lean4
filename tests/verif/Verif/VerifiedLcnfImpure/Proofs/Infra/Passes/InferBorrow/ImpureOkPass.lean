module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.BorrowsPass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Syn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Dead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BorrowEq
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Cover
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureOkMap
import all Lean.Compiler.LCNF.Basic

/-!
A successful run of `inferBorrow` on declarations satisfying `ImpureOk` after `simpCase` establishes
the input facts of `explicitBoxing` (`ImpureOk.inferBorrow_of_lctx`), provided that the local context
afterwards records the output declarations.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem ExplicitBoxingSpec

theorem Code.BorrowEq.refs {c₁ c₂ : Code .impure} {f : Name} (h : Code.BorrowEq c₁ c₂)
    : Code.Refs c₂ f → Code.Refs c₁ f := by
  induction h using
      Code.BorrowEq.rec (motive_2 := fun alts₁ alts₂ _ => Alts.Refs alts₂ f → Alts.Refs alts₁ f)
    <;> grind [Code.Refs, Alts.Refs]

theorem Rel.code
    {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) {c₂ : Code .impure} (hv : d₂.value = .code c₂)
    : ∃ c₁, d₁.value = .code c₁ ∧ Code.BorrowEq c₁ c₂ := by
  have h := hr.value
  rw [hv] at h
  rcases hv₁ : d₁.value with c₁ | e₁ <;> rw [hv₁] at h
  · exact ⟨c₁, rfl, h⟩
  · exact h.elim

theorem Rel.vars {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) : Decl.vars d₂ = Decl.vars d₁ := by
  have hv := hr.value
  unfold Decl.vars Decl.paramIds
  rw [hr.params.fvarIds]
  rcases hv₁ : d₁.value with c₁ | e₁ <;> rcases hv₂ : d₂.value with c₂ | e₂ <;> rw [hv₁, hv₂] at hv
    <;> simp only [DeclValue.BorrowEq] at hv
  · simp only [hv.binders]
  all_goals first | exact hv.elim | rfl

/-! ## Coverage -/

theorem Code.BorrowEq.setsAfterR {c₁ c₂ : Code .impure} (h : Code.BorrowEq c₁ c₂) (r : FVarId)
    : Code.setsAfterR r c₂ = Code.setsAfterR r c₁ := by
  induction h using Code.BorrowEq.rec (motive_2 := fun _ _ _ => True) <;> grind [coverage]

theorem Code.BorrowEq.cover {c₁ c₂ : Code .impure} (h : Code.BorrowEq c₁ c₂)
    : (Code.CtorsCoveredR c₁ → Code.CtorsCoveredR c₂)
      ∧ (Code.ReuseCovered c₁ → Code.ReuseCovered c₂) := by
  induction h using
    Code.BorrowEq.rec
      (motive_2 := fun alts₁ alts₂ _ =>
        (Alts.CtorsCoveredR alts₁ → Alts.CtorsCoveredR alts₂)
          ∧ (Alts.ReuseCovered alts₁ → Alts.ReuseCovered alts₂))
  case «let» =>
    simp only [Code.ctorsCoveredR_let_iff, Code.reuseCovered_let_iff]
    grind [coverage, Code.BorrowEq.setsAfterR]
  all_goals grind [coverage]

theorem Rel.cover {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂)
    : Decl.CtorsCoveredR d₁ ∧ Decl.ReuseCovered d₁
      → Decl.CtorsCoveredR d₂ ∧ Decl.ReuseCovered d₂ := by
  have hv := hr.value
  unfold Decl.CtorsCoveredR Decl.ReuseCovered
  rcases hv₁ : d₁.value with c | e <;> rcases hv₂ : d₂.value with c' | e'
    <;> simp only [hv₁, hv₂, DeclValue.BorrowEq] at hv ⊢
  · exact fun h => ⟨hv.cover.1 h.1, hv.cover.2 h.2⟩
  all_goals first | exact hv.elim | exact id

/--
A successful run of `inferBorrow` on declarations satisfying `ImpureOk` after `simpCase` establishes
the input facts of `explicitBoxing`, provided that the local context afterwards records the output.
-/
theorem ImpureOk.inferBorrow_of_lctx
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hok : ImpureOk ⟨true, false⟩ decls s) (h : inferBorrow.run decls ctx s = .ok (decls', s'))
    (hphase : ctx.phase = .impure)
    (hl : ∀ decl ∈ decls', Decl.InLCtx s'.lctx decl) (hlt : LCtx.TypesClosed s'.lctx)
    (hlf : LetsFresh s'.ngen s'.lctx)
    : BoxingInputOk decls' s' := by
  have hrc : ∀ d ∈ decls, Decl.NoRC d := fun d hd => Decl.noRC_of_preBoxing (hok.preBoxing d hd)
  obtain ⟨hrel, henv, hngen, hsaved⟩ := inferBorrow_run_rel h hok.wf hrc
  have hex : ∀ d' ∈ decls', ∃ d ∈ decls, Rel d d' := fun d' hd' => hrel.exists_of_mem_array hd'
  have hsome : ∀ f : Name, (s.impureSigs[f]?).isSome → (s'.impureSigs[f]?).isSome := by
    intro f hf
    by_cases hn : ∃ d' ∈ decls', d'.name = f
    · obtain ⟨d', hd', rfl⟩ := hn
      rw [hsaved.sig d' hd']
      rfl
    · rw [hsaved.sigsFrame f fun d' hd' he => hn ⟨d', hd', he⟩]; exact hf
  have hvars : decls'.toList.map Decl.vars = decls.toList.map Decl.vars :=
    AlphaEqv.ListRel.map_eq (fun _ _ hr => hr.vars) hrel
  have hbn : ∀ f ∈ builtinNames, s'.impureSigs[f]? = s.impureSigs[f]? :=
    inferBorrow_builtinSigs h hok.wf hrc hok.builtinNames
  exact {
    toImpureOk := hok.of_rel hex
      (fun _ _ _ hr => hr.name_eq)
      (fun _ _ _ hr c₂ hv₂ f hf =>
        let ⟨c₁, hv₁, hb⟩ := hr.code hv₂; ⟨c₁, hv₁, hb.refs hf⟩)
      henv hsome
      (decls_inferBorrow_wf hok.wf hrel)
      (ImpureOk.inferBorrow_typed hok h hphase)
      (by unfold VarsDisjoint; rw [hvars]; exact hok.vars)
      hl hlt
      (fun d' hd' => by
        obtain ⟨d, hd, hr⟩ := hex d' hd'
        unfold NGenFresh
        rw [hngen, hr.vars]
        exact hok.ngen d hd)
      hlf
      (fun d' hd' => ⟨_, hsaved.sig d' hd', rfl, rfl⟩)
      (fun n sig hsig => by
        by_cases hn : ∃ d' ∈ decls', d'.name = n
        · obtain ⟨d', hd', rfl⟩ := hn
          rw [hsaved.sig d' hd', Option.some.injEq] at hsig
          subst hsig
          obtain ⟨d, hd, hr⟩ := hex d' hd'
          have := hok.impureTypesKnown d hd
          refine ⟨by rw [hr.type_eq]; exact this.1, fun p hp => ?_⟩
          have hm : p.type ∈ d'.params.toList.map (·.type) := List.mem_map_of_mem hp
          rw [← Params.BorrowEq.types_eq hr.params] at hm
          obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
          exact he ▸ this.2.1 q hq
        · rw [hsaved.sigsFrame n fun d' hd' he => hn ⟨d', hd', he⟩] at hsig
          exact hok.sigImpureTypesKnown n sig hsig)
      (hok.builtinSigs.congr hbn)
      (fun d' hd' => by obtain ⟨d, hd, hr⟩ := hex d' hd'; exact hr.ctorArity (hok.ctorArity d hd))
      (fun d' hd' => by obtain ⟨d, hd, hr⟩ := hex d' hd'; exact hr.reuseSizes (hok.reuseSizes d hd))
      (fun d' hd' => by obtain ⟨d, hd, hr⟩ := hex d' hd'; exact hr.resetsDead (hok.resetsDead d hd))
      (fun d' hd' => by
        obtain ⟨d, hd, hr⟩ := hex d' hd'; exact hr.impureTypesKnown (hok.impureTypesKnown d hd))
      (fun d' hd' => by obtain ⟨d, hd, hr⟩ := hex d' hd'; exact hr.casesOk (hok.casesObj d hd))
      (fun d' hd' => by obtain ⟨d, hd, hr⟩ := hex d' hd'; exact hr.cover (hok.covered d hd))
      (fun d' hd' => by
        obtain ⟨d, hd, hr⟩ := hex d' hd'; exact hr.casesTypes (hok.casesImpureTypesKnown d hd))
    savedEq := fun d' hd' => hsaved.sig d' hd'
  }

end Lean.Compiler.LCNF.InferBorrowSpec

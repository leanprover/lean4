module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.FVarIdSet
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.StateT
import all Lean.Compiler.LCNF.Basic

/-!
The monadic `elimDeadVars` pass of `Passes/ElimDead.lean` computes the pure specification of
`Proofs/Infra/Passes/ElimDead/Basic.lean`, in every context and state, without throwing.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF

/-! ## Collecting used variables -/

theorem contains_insert (s : UsedLocalDecls) (x : FVarId)
    : Std.TreeSet.contains (s.insert x) = ElimDeadSpec.Used.insert (Std.TreeSet.contains s) x :=
  FVarIdSet.contains_insert_eq s x

theorem contains_collectLocalDeclsArg (s : UsedLocalDecls) (arg : Arg pu)
    : Std.TreeSet.contains (collectLocalDeclsArg s arg)
      = ElimDeadSpec.collectArg (Std.TreeSet.contains s) arg := by
  cases arg <;> simp [collectLocalDeclsArg, ElimDeadSpec.collectArg, contains_insert]

theorem contains_collectLocalDeclsArgs (s : UsedLocalDecls) (args : Array (Arg pu))
    : Std.TreeSet.contains (collectLocalDeclsArgs s args)
      = ElimDeadSpec.collectArgs (Std.TreeSet.contains s) args := by
  rcases args with ⟨args⟩
  simp only [collectLocalDeclsArgs, ElimDeadSpec.collectArgs, List.foldl_toArray']
  induction args generalizing s with
  | nil => rfl
  | cons a as ih => simp [ih, contains_collectLocalDeclsArg]

theorem contains_collectLocalDeclsLetValue (s : UsedLocalDecls) (e : LetValue pu)
    : Std.TreeSet.contains (collectLocalDeclsLetValue s e)
      = ElimDeadSpec.collectLetValue (Std.TreeSet.contains s) e := by
  cases e <;> simp [collectLocalDeclsLetValue, ElimDeadSpec.collectLetValue, contains_insert,
    contains_collectLocalDeclsArgs]

/-! ## Unfolding the specification -/

theorem ElimDeadSpec.visitFunDecl_eq (d : FunDecl pu) (f : ElimDeadSpec.Used)
    : ElimDeadSpec.visitFunDecl d f
      = (
        ⟨d.fvarId, d.binderName, d.params, d.type, (ElimDeadSpec.Code.elimDead d.value f).1⟩,
        (ElimDeadSpec.Code.elimDead d.value f).2
      ) := by
  cases d; rfl

theorem ElimDeadSpec.Alt.elimDead_eq (alt : Alt pu) (f : ElimDeadSpec.Used)
    : ElimDeadSpec.Alt.elimDead alt f
      = (
        Alt.updateCode alt (ElimDeadSpec.Code.elimDead alt.getCode f).1,
        (ElimDeadSpec.Code.elimDead alt.getCode f).2
      ) := by
  cases alt <;> rfl

theorem ElimDeadSpec.Alts.elimDead_eq (alts : List (Alt pu)) (f : ElimDeadSpec.Used)
    : ElimDeadSpec.Alts.elimDead alts f = List.mapThread ElimDeadSpec.Alt.elimDead alts f := by
  induction alts generalizing f with
  | nil => rfl
  | cons alt alts ih => simp only [ElimDeadSpec.Alts.elimDead, List.mapThread, ih]

/-! ## The pass -/

abbrev ElimDeadVisitFunDeclSpec (d : FunDecl pu) : Prop :=
  ∀ f : ElimDeadSpec.Used,
    ⦃fun (s : UsedLocalDecls) _ _ => Std.TreeSet.contains s = f⦄
    visitFunDecl d
    ⦃fun r (s : UsedLocalDecls) _ _ =>
      r = (ElimDeadSpec.visitFunDecl d f).1
        ∧ Std.TreeSet.contains s = (ElimDeadSpec.visitFunDecl d f).2⦄

abbrev ElimDeadCodeSpec (code : Code pu) : Prop :=
  ∀ f : ElimDeadSpec.Used,
    ⦃fun (s : UsedLocalDecls) _ _ => Std.TreeSet.contains s = f⦄
    code.elimDead
    ⦃fun r (s : UsedLocalDecls) _ _ =>
      r = (ElimDeadSpec.Code.elimDead code f).1
        ∧ Std.TreeSet.contains s = (ElimDeadSpec.Code.elimDead code f).2⦄

theorem Code.elimDead_spec_all : ∀ code : Code pu, ElimDeadCodeSpec code := by
  apply Code.elimDead.induct (motive1 := ElimDeadVisitFunDeclSpec) (motive2 := ElimDeadCodeSpec)
  case case1 =>
    intro funDecl ih f
    have := ih
    vcgen [visitFunDecl]
    all_goals subst_vars
    all_goals simp_all [ElimDeadSpec.visitFunDecl_eq]
  case case5 =>
    intro c ih f
    rcases c with ⟨typeName, resultType, discr, ⟨alts⟩⟩
    have hm
        : ∀ f,
          ⦃fun (s : UsedLocalDecls) _ _ => Std.TreeSet.contains s = f⦄
          (Cases.mk typeName resultType discr ⟨alts⟩).alts.mapMonoM
            (fun alt => do return alt.updateCode (← alt.getCode.elimDead) : Alt pu → M (Alt pu))
          ⦃fun r (s : UsedLocalDecls) _ _ =>
            r = (ElimDeadSpec.Alts.elimDead alts f).1.toArray
              ∧ Std.TreeSet.contains s = (ElimDeadSpec.Alts.elimDead alts f).2⦄ := by
      intro f
      rw [Array.mapMonoM_eq_mapM, ElimDeadSpec.Alts.elimDead_eq]
      refine Array.mapM_StateT_spec
        (fun (s : UsedLocalDecls) t _ => Std.TreeSet.contains s = t)
        ElimDeadSpec.Alt.elimDead _ ⟨alts⟩
        (fun alt halt t => ?_)
        f
      have := ih alt halt
      vcgen
      all_goals subst_vars
      all_goals simp_all [ElimDeadSpec.Alt.elimDead_eq, Cases.alts]
    vcgen [Code.elimDead]
    all_goals subst_vars
    all_goals
      simp_all [ElimDeadSpec.Code.elimDead, contains_insert, Code.updateAlts!, Cases.updateAlts,
        Cases.discr]
  all_goals
    intros
    vcgen [Code.elimDead]
    all_goals subst_vars
    all_goals
      simp_all [ElimDeadSpec.Code.elimDead, contains_collectLocalDeclsLetValue,
        contains_collectLocalDeclsArg, contains_insert, Code.updateCont!, Code.updateFun!,
        ElimDeadSpec.visitFunDecl_eq]
    all_goals
      try rw [← contains_insert]
      exact (contains_collectLocalDeclsArgs _ _).trans (by simp_all)

@[spec]
theorem Code.elimDead_spec (code : Code pu) (f : ElimDeadSpec.Used)
    : ⦃fun (s : UsedLocalDecls) _ _ => Std.TreeSet.contains s = f⦄
      code.elimDead
      ⦃fun r (s : UsedLocalDecls) _ _ =>
        r = (ElimDeadSpec.Code.elimDead code f).1
          ∧ Std.TreeSet.contains s = (ElimDeadSpec.Code.elimDead code f).2⦄ :=
  Code.elimDead_spec_all code f

@[spec]
theorem visitFunDecl_spec (d : FunDecl pu) (f : ElimDeadSpec.Used)
    : ⦃fun (s : UsedLocalDecls) _ _ => Std.TreeSet.contains s = f⦄
      visitFunDecl d
      ⦃fun r (s : UsedLocalDecls) _ _ =>
        r = (ElimDeadSpec.visitFunDecl d f).1
          ∧ Std.TreeSet.contains s = (ElimDeadSpec.visitFunDecl d f).2⦄ := by
  have := Code.elimDead_spec d.value
  vcgen [visitFunDecl]
  all_goals subst_vars
  all_goals simp_all [ElimDeadSpec.visitFunDecl_eq]

theorem Code.elimDead_run'_spec (code : Code pu)
    : ⦃fun _ _ => True⦄
      code.elimDead.run' {}
      ⦃fun r _ _ => r = (ElimDeadSpec.Code.elimDead code fun _ => false).1⦄ :=
  StateTCompilerM.run'_of_triple (Code.elimDead_spec code fun _ => false) {}
    (fun _ _ _ => FVarIdSet.contains_empty_eq)
    (fun _ _ _ _ h => h.1)

@[spec]
theorem Decl.elimDeadVars_spec (decl : Decl pu)
    : ⦃fun _ _ => True⦄
      decl.elimDeadVars
      ⦃fun r _ _ => r = ElimDeadSpec.Decl.elimDeadVars decl⦄ := by
  have :=
    DeclValue.mapCodeM_spec
      (fun code => code.elimDead.run' {})
      (fun code => (ElimDeadSpec.Code.elimDead code fun _ => false).1)
      decl.value
      fun c _ => Code.elimDead_run'_spec c
  vcgen [Decl.elimDeadVars]
  subst_vars
  rfl

theorem elimDeadVars_run_spec (decls : Array (Decl .impure))
    : ⦃fun _ _ => True⦄
      (elimDeadVars (phase := .impure) (occurrence := 0)).run decls
      ⦃fun r _ _ => r = decls.map ElimDeadSpec.Decl.elimDeadVars⦄ :=
  Pass.mkPerDeclaration_run_spec `elimDeadVars .impure Decl.elimDeadVars 0
    ElimDeadSpec.Decl.elimDeadVars Decl.elimDeadVars_spec decls

/-! ## Plain forms -/

theorem Decl.elimDeadVars_run (decl : Decl pu) (ctx : CompilerM.Context) (s : CompilerM.State)
    : ∃ s', decl.elimDeadVars ctx s = .ok (ElimDeadSpec.Decl.elimDeadVars decl, s') :=
  CompilerM.run_of_returns (Decl.elimDeadVars_spec decl) ctx s

theorem elimDeadVars_run
    (decls : Array (Decl .impure)) (ctx : CompilerM.Context) (s : CompilerM.State)
    : ∃ s',
      (elimDeadVars (phase := .impure) (occurrence := 0)).run decls ctx s
        = .ok (decls.map ElimDeadSpec.Decl.elimDeadVars, s') :=
  CompilerM.run_of_returns (elimDeadVars_run_spec decls) ctx s

/-- The result of running the pass is determined by the specification. -/
theorem elimDeadVars_run_eq
    {decls : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    {decls' : Array (Decl .impure)}
    (h : (elimDeadVars (phase := .impure) (occurrence := 0)).run decls ctx s = .ok (decls', s'))
    : decls' = decls.map ElimDeadSpec.Decl.elimDeadVars := by
  obtain ⟨s'', h'⟩ := elimDeadVars_run decls ctx s
  rw [h] at h'
  cases h'
  rfl

end Lean.Compiler.LCNF

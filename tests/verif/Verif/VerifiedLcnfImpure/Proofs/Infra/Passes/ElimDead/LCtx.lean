module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Pass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.LCtxOut
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerState
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import Std.Data.HashMap.Lemmas
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.LCtx

/-!
`elimDeadVars` records its output in the local context: the entries of the binders that it keeps
stay, and the join points that it keeps are updated to their new bodies (`EOut`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.Sem

/-! ## `Code.elimDead` -/

theorem elimDead_binders
    (c : Code .impure) (f : ElimDeadSpec.Used)
    {x : FVarId} (h : x ∈ Code.binders (ElimDeadSpec.Code.elimDead c f).1)
    : x ∈ Code.binders c :=
  (ElimDeadSpec.Code.ed_elimDead c f).binders.subset h

abbrev EAssn := UsedLocalDecls → CompilerM.Context → CompilerM.State → Prop

/-- The local context specification of `Code.elimDead`. -/
abbrev ElimDeadL (c : Code .impure) : Prop :=
  ∀ (f : ElimDeadSpec.Used) (post : Code .impure → EAssn),
    ⦃fun (u : UsedLocalDecls) ctx s =>
      Std.TreeSet.contains u = f ∧ EPre c s
        ∧ ∀ (u' : UsedLocalDecls) s',
          Std.TreeSet.contains u' = (ElimDeadSpec.Code.elimDead c f).2
            → EOut c (ElimDeadSpec.Code.elimDead c f).1 s s'
            → post (ElimDeadSpec.Code.elimDead c f).1 u' ctx s'⦄
    c.elimDead
    ⦃post⦄

/-- The local context specification of `visitFunDecl`. -/
abbrev VisitFunDeclL (d : FunDecl .impure) : Prop :=
  ∀ (f : ElimDeadSpec.Used) (post : FunDecl .impure → EAssn),
    ⦃fun (u : UsedLocalDecls) ctx s =>
      Std.TreeSet.contains u = f ∧ EPre d.value s ∧ (∀ p ∈ d.params.toList, p.type.hasFVar = false)
        ∧ d.fvarId ∉ Code.binders d.value
        ∧ ∀ (u' : UsedLocalDecls) l,
          Std.TreeSet.contains u' = (ElimDeadSpec.Code.elimDead d.value f).2
            → LCtxFrame (fun x => x = d.fvarId ∨ x ∈ Code.binders d.value) s.lctx l
            → Code.InLCtx l (ElimDeadSpec.Code.elimDead d.value f).1
            → (l.funDecls .impure)[d.fvarId]?
              = some
                ⟨d.fvarId, d.binderName, d.params, d.type, (ElimDeadSpec.Code.elimDead d.value f).1⟩
            → post
              ⟨d.fvarId, d.binderName, d.params, d.type, (ElimDeadSpec.Code.elimDead d.value f).1⟩
              u' ctx { s with lctx := l }⦄
    visitFunDecl d
    ⦃post⦄

theorem alts_elimDead_lctx
    : ∀ (alts : List (Alt .impure)),
      (∀ a ∈ alts, ElimDeadL a.getCode)
        → ∀ (f : ElimDeadSpec.Used) (post : List (Alt .impure) → EAssn),
          ⦃fun (u : UsedLocalDecls) ctx s =>
            Std.TreeSet.contains u = f ∧ EPreA alts s
              ∧ ∀ (u' : UsedLocalDecls) s',
                Std.TreeSet.contains u' = (ElimDeadSpec.Alts.elimDead alts f).2
                  → EOutA alts (ElimDeadSpec.Alts.elimDead alts f).1 s s'
                  → post (ElimDeadSpec.Alts.elimDead alts f).1 u' ctx s'⦄
          alts.mapM
            (fun alt => do return alt.updateCode (← alt.getCode.elimDead)
              : Alt .impure → M (Alt .impure))
          ⦃post⦄
  | [], _, f, post => by
    rw [List.mapM_nil]
    vcgen
    rename_i hf _ hpost
    subst hf
    exact hpost _ _ rfl ⟨_, rfl, LCtxFrame.refl _ _, trivial⟩
  | a :: alts, ih, f, post => by
    have ha := ih a List.mem_cons_self f
    have has := alts_elimDead_lctx alts (fun b hb => ih b (List.mem_cons_of_mem _ hb))
    clear ih
    rw [List.mapM_cons]
    vcgen [-Code.elimDead_spec]
    · exact ‹Std.TreeSet.contains _ = f›
    · exact ‹EPreA (a :: alts) _›.head
    · rename_i hp _ u₁ s₁ hu₁ ho
      exact hp.tail ho
    · rename_i u ctx s hf hp hpost u₁ s₁ hu₁ ho u₂ s₂ hu₂ hos
      subst hf
      simp only [ElimDeadSpec.Alts.elimDead, ElimDeadSpec.Alt.elimDead_eq, ← hu₁] at hpost
      exact hpost u₂ s₂ hu₂ (EOutA.cons hp ho (fun x hx => elimDead_binders _ _ hx) hos)

theorem Code.elimDead_lctx_all : ∀ c : Code .impure, ElimDeadL c := by
  apply Code.elimDead.induct (motive1 := VisitFunDeclL) (motive2 := ElimDeadL)
  case case1 =>
    intro d ih f post
    have := ih f
    vcgen [-Code.elimDead_spec, visitFunDecl]
    · exact ‹EPre _ _›
    · rename_i u ctx s hf hp hps hj hpost u₁ s₁ hu₁ ho
      subst hf
      obtain ⟨l, rfl, hfr, hl⟩ := ho
      exact hpost u₁ _ hu₁
        ((hfr.mono fun x hx => .inr hx).trans (LCtxFrame.addFunDecl _ l _ (.inl rfl) fun _ => hps))
        (Code.InLCtx.frame
          (LCtxFrame.addFunDecl (· = d.fvarId) l ⟨d.fvarId, d.binderName, d.params, d.type, _⟩ rfl
            fun _ => hps)
          (fun x hx he => hj (he ▸ elimDead_binders _ _ hx))
          hl)
        (by rw [LCtx.funDecls_addFunDecl]; exact Std.HashMap.getElem?_insert_self)
  case case2 =>
    intro decl k ih f post
    have := ih f
    vcgen [-Code.elimDead_spec, Code.elimDead]
    · exact ‹EPre _ _›.let_k
    · rename_i u ctx s hf hp hpost u₁ s₁ hu₁ ho hc
      subst hf
      rw [hu₁] at hc
      have he
          : ElimDeadSpec.Code.elimDead (.let decl k) (Std.TreeSet.contains u)
            = (
              .let decl (ElimDeadSpec.Code.elimDead k (Std.TreeSet.contains u)).1,
              ElimDeadSpec.collectLetValue (ElimDeadSpec.Code.elimDead k (Std.TreeSet.contains u)).2
                decl.value
            ) := by
        simp only [ElimDeadSpec.Code.elimDead, hc, ite_true]
      rw [he] at hpost
      simp only [Code.updateCont!]
      exact hpost _ _ (by rw [contains_collectLocalDeclsLetValue, hu₁]) (ho.let_keep hp)
    · rename_i u ctx s hf hp hpost u₁ s₁ hu₁ ho hc
      subst hf
      rw [hu₁] at hc
      have he
          : ElimDeadSpec.Code.elimDead (.let decl k) (Std.TreeSet.contains u)
            = ElimDeadSpec.Code.elimDead k (Std.TreeSet.contains u) := by
        simp only [ElimDeadSpec.Code.elimDead, hc, Bool.false_eq_true, ite_false]
      rw [he] at hpost
      have hn := hp.nodup
      simp only [Code.binders, List.nodup_cons] at hn
      exact hpost _ _ hu₁ (ho.let_drop fun h => hn.1 (elimDead_binders _ _ h))
  case case3 => intro _ _ h; cases h
  case case4 =>
    intro decl k ihk ihd f post
    rcases decl with ⟨j, n, ps, t, b⟩
    have := ihk f
    have := ihd
    vcgen [-Code.elimDead_spec, -visitFunDecl_spec, Code.elimDead]
    · exact ‹EPre (.jp _ k) _›.jp.1
    · rename_i hf hp _ u₁ s₁ hu₁ ho _
      subst hf
      exact hp.jp.2.2.2.2.2 _ s₁ ho
    · exact ‹EPre (.jp _ k) _›.jp.2.1 _ ‹_›
    · exact ‹EPre (.jp _ k) _›.jp.2.2.1
    · rename_i u ctx s hf hp hpost u₁ s₁ hu₁ ho hc u₂ l₂ hu₂ hfr hl hj
      subst hf
      simp only [FunDecl.fvarId, FunDecl.value, FunDecl.binderName, FunDecl.params, FunDecl.type]
        at hc hu₂ hfr hl hj ⊢
      obtain ⟨l₁, hs₁, -⟩ := id ho
      subst hs₁
      have he
          : ElimDeadSpec.Code.elimDead (.jp ⟨j, n, ps, t, b⟩ k) (Std.TreeSet.contains u)
            = (
              .jp ⟨j, n, ps, t, (ElimDeadSpec.Code.elimDead b (Std.TreeSet.contains u₁)).1⟩
                (ElimDeadSpec.Code.elimDead k (Std.TreeSet.contains u)).1,
              (ElimDeadSpec.Code.elimDead b (Std.TreeSet.contains u₁)).2
            ) := by
        simp only [ElimDeadSpec.Code.elimDead, ElimDeadSpec.visitFunDecl, FunDecl.fvarId, ← hu₁, hc,
          ite_true]
      rw [he] at hpost
      simp only [Code.updateFun!]
      exact hpost u₂ _ hu₂ (EOut.jp_keep hp ho (fun x hx => elimDead_binders _ _ hx) hfr hl hj)
    · rename_i u ctx s hf hp hpost u₁ s₁ hu₁ ho hc
      subst hf
      simp only [FunDecl.fvarId] at hc
      rw [hu₁] at hc
      have he
          : ElimDeadSpec.Code.elimDead (.jp ⟨j, n, ps, t, b⟩ k) (Std.TreeSet.contains u)
            = ElimDeadSpec.Code.elimDead k (Std.TreeSet.contains u) := by
        simp only [ElimDeadSpec.Code.elimDead, FunDecl.fvarId, hc, Bool.false_eq_true, ite_false]
      rw [he] at hpost
      exact hpost _ _ hu₁ (EOut.jp_drop hp ho fun x hx => elimDead_binders _ _ hx)
  case case5 =>
    intro c ih f post
    rcases c with ⟨tn, rt, discr, ⟨alts⟩⟩
    have hm
        : ∀ (f : ElimDeadSpec.Used) (post : Array (Alt .impure) → EAssn),
          ⦃fun (u : UsedLocalDecls) ctx s =>
            Std.TreeSet.contains u = f ∧ EPreA alts s
              ∧ ∀ (u' : UsedLocalDecls) s',
                Std.TreeSet.contains u' = (ElimDeadSpec.Alts.elimDead alts f).2
                  → EOutA alts (ElimDeadSpec.Alts.elimDead alts f).1 s s'
                  → post (ElimDeadSpec.Alts.elimDead alts f).1.toArray u' ctx s'⦄
          (Cases.mk tn rt discr ⟨alts⟩).alts.mapMonoM
            (fun alt => do return alt.updateCode (← alt.getCode.elimDead)
              : Alt .impure → M (Alt .impure))
          ⦃post⦄ := by
      intro f post
      have :=
        alts_elimDead_lctx alts
          (fun a ha => ih a (by simpa [Cases.alts] using ha))
          f
          (fun r => post r.toArray)
      rw [Array.mapMonoM_eq_mapM, Array.mapM_eq_mapM_toList]
      simp only [Cases.alts]
      vcgen
      · exact ‹Std.TreeSet.contains _ = f›
      · exact ‹EPreA alts _›
      · rename_i hf hp hpost u' s' hu ho; exact hpost u' s' hu ho
    have := hm f
    clear hm ih
    vcgen [-Code.elimDead_spec, Code.elimDead]
    · exact ‹Std.TreeSet.contains _ = f›
    · rename_i hf hp hpost
      have hi := hp.inl
      have hn := hp.nodup
      have ht := hp.types
      simp only [Code.binders, Code.TypesClosed] at hn ht
      exact ⟨hi.2, hn, ht.2⟩
    · rename_i u ctx s hf hp hpost u₁ s₁ hu₁ ho
      subst hf
      simp only [Code.updateAlts!, Cases.updateAlts, Cases.discr]
      have he
          : ElimDeadSpec.Code.elimDead (.cases ⟨tn, rt, discr, ⟨alts⟩⟩) (Std.TreeSet.contains u)
            = (
              .cases
                ⟨tn, rt, discr, ⟨(ElimDeadSpec.Alts.elimDead alts (Std.TreeSet.contains u)).1⟩⟩,
              (ElimDeadSpec.Alts.elimDead alts (Std.TreeSet.contains u)).2.insert discr
            ) :=
        rfl
      rw [he] at hpost
      obtain ⟨l, rfl, hfr, hl⟩ := ho
      exact hpost _ _ (by rw [contains_insert, hu₁])
        ⟨l, rfl, by simpa [Code.binders] using hfr, trivial, hl⟩
  case case6 =>
    intro ps fn args k h ih f post
    have := ih f
    vcgen [-Code.elimDead_spec, Code.elimDead]
    · have hp := ‹EPre (.letValues ps fn args k h) _›
      have hi := hp.inl
      have hn := hp.nodup
      have ht := hp.types
      simp only [Code.binders, Code.TypesClosed, List.nodup_append] at hn ht
      exact ⟨hi.2, hn.2.1, ht.2⟩
    · rename_i u ctx s hf hp hpost u₁ s₁ hu₁ ho
      subst hf
      have he
          : ElimDeadSpec.Code.elimDead (.letValues ps fn args k h) (Std.TreeSet.contains u)
            = (
              .letValues ps fn args (ElimDeadSpec.Code.elimDead k (Std.TreeSet.contains u)).1 h,
              ElimDeadSpec.collectArgs (ElimDeadSpec.Code.elimDead k (Std.TreeSet.contains u)).2
                args
            ) := rfl
      rw [he] at hpost
      simp only [Code.updateCont!]
      obtain ⟨l, rfl, hfr, hl⟩ := ho
      have hi := hp.inl
      have hn := hp.nodup
      simp only [Code.binders, List.nodup_append] at hn
      refine hpost _ _ ?_ ⟨l, rfl, hfr.mono fun x hx => by simp [Code.binders, hx], fun p hp' => ?_, hl⟩
      · show Std.TreeSet.contains (collectLocalDeclsArgs _ _) = _
        rw [contains_collectLocalDeclsArgs, hu₁]
      · have hne : p.fvarId ∉ Code.binders k := fun hk =>
          hn.2.2 p.fvarId (List.mem_map_of_mem hp') p.fvarId hk rfl
        rw [hfr.params _ hne, hfr.lets _ hne]
        exact hi.1 p hp'
  case case7 =>
    intros
    vcgen [-Code.elimDead_spec, Code.elimDead]
    rename_i u ctx s hf hp hpost
    subst hf
    refine hpost _ _ ?_ (EOut.refl hp)
    show Std.TreeSet.contains (collectLocalDeclsArgs _ _) = _
    rw [contains_collectLocalDeclsArgs]
    rfl
  case case8 =>
    intros
    vcgen [-Code.elimDead_spec, Code.elimDead]
    rename_i u ctx s hf hp hpost
    subst hf
    exact hpost _ _ (contains_insert _ _) (EOut.refl hp)
  case case9 =>
    intros
    vcgen [-Code.elimDead_spec, Code.elimDead]
    rename_i u ctx s hf hp hpost
    subst hf
    refine hpost _ _ ?_ (EOut.refl hp)
    show Std.TreeSet.contains (collectLocalDeclsArgs _ _) = _
    rw [contains_collectLocalDeclsArgs, contains_insert]
    rfl
  case case10 =>
    intros
    vcgen [-Code.elimDead_spec, Code.elimDead]
    rename_i u ctx s hf hp hpost
    subst hf
    exact hpost _ _ rfl (EOut.refl hp)
  case case11 | case12 | case13 | case14 | case15 | case16 | case17 =>
    intros
    rename_i ih
    intro f post
    have := ih f
    vcgen [-Code.elimDead_spec, Code.elimDead]
    · have hp := ‹EPre _ _›
      exact ⟨hp.inl.2, by simpa only [Code.binders] using hp.nodup, hp.types.2⟩
    all_goals
      first
      | (
          rename_i u ctx s hf hp hpost u₁ s₁ hu₁ ho hc
          subst hf
          simp only [ElimDeadSpec.Code.elimDead, ← hu₁, hc, ite_true] at hpost
          simp only [Code.updateCont!]
          first
          | exact hpost _ _ (contains_collectLocalDeclsArg _ _)
              (EOut.cont rfl (fun h => ⟨trivial, h⟩) ho)
          | exact hpost _ _ (contains_insert _ _) (EOut.cont rfl (fun h => ⟨trivial, h⟩) ho)
        )
      | (
          rename_i u ctx s hf hp hpost u₁ s₁ hu₁ ho hc
          subst hf
          simp only [ElimDeadSpec.Code.elimDead, ← hu₁, hc, Bool.false_eq_true, ite_false] at hpost
          exact hpost _ _ rfl (EOut.cont rfl (fun h => h) ho)
        )
      | (
          rename_i u ctx s hf hp hpost u₁ s₁ hu₁ ho
          subst hf
          simp only [ElimDeadSpec.Code.elimDead, ← hu₁] at hpost
          simp only [Code.updateCont!]
          exact hpost _ _ (contains_insert _ _) (EOut.cont rfl (fun h => ⟨trivial, h⟩) ho)
        )

/-! ## Declarations and the pass -/

theorem Decl.vars_elimDeadVars
    (decl : Decl .impure) {x : FVarId} (h : x ∈ Decl.vars (ElimDeadSpec.Decl.elimDeadVars decl))
    : x ∈ Decl.vars decl := by
  unfold Decl.vars at *
  rw [List.mem_append] at h ⊢
  rcases h with h | h
  · exact .inl h
  · right
    rcases hv : decl.value with c | e
      <;> simp only [ElimDeadSpec.Decl.value_elimDeadVars, hv, DeclValue.mapCode] at h ⊢
    · exact elimDead_binders _ _ h
    · exact h

/--
Running `Decl.elimDeadVars` on `decl` only modifies local-context entries for the body's binders
and leaves the resulting declaration recorded in the local context.
-/
theorem Decl.elimDeadVars_lctx_binders
    (decl : Decl .impure) (hu : Decl.UniqueBinders decl) (ht : Decl.TypesClosed decl)
    (post : Decl .impure → CompilerM.Assn)
    : ⦃fun ctx s =>
      Decl.InLCtx s.lctx decl
        ∧ ∀ l,
          LCtxFrame (fun x => ∃ c, decl.value = .code c ∧ x ∈ Code.binders c) s.lctx l
            → Decl.InLCtx l (ElimDeadSpec.Decl.elimDeadVars decl)
            → post (ElimDeadSpec.Decl.elimDeadVars decl) ctx { s with lctx := l }⦄
      decl.elimDeadVars
      ⦃post⦄ := by
  rcases decl with ⟨sig, value, r, inl⟩
  cases value with
  | code c =>
    have h := fun (post' : Code .impure → CompilerM.Assn) =>
      StateTCompilerM.run'_of_triple
        (Code.elimDead_lctx_all c (fun _ => false) (fun c' _ ctx s => post' c' ctx s)) {}
        (P' := fun ctx s =>
          EPre c s
            ∧ ∀ s',
              EOut c (ElimDeadSpec.Code.elimDead c fun _ => false).1 s s'
                → post' (ElimDeadSpec.Code.elimDead c fun _ => false).1 ctx s')
        (Q' := fun a ctx s => post' a ctx s)
        (fun _ _ h => ⟨FVarIdSet.contains_empty_eq, h.1, fun _ s' _ ho => h.2 s' ho⟩)
        (fun _ _ _ _ h => h)
    have := h (fun c' ctx s => post ⟨sig, .code c', r, inl⟩ ctx s)
    clear h
    simp only [Decl.elimDeadVars, DeclValue.mapCodeM_code]
    vcgen
    · rename_i hl _
      unfold Decl.UniqueBinders at hu
      exact ⟨((Decl.inLCtx_code rfl).1 hl).2, (List.nodup_append.1 hu).2.1, ht⟩
    · rename_i hl hpost s' ho
      obtain ⟨l, rfl, hfr, hc⟩ := ho
      unfold Decl.UniqueBinders at hu
      have hp : ∀ x ∈ Decl.paramIds ⟨sig, .code c, r, inl⟩, x ∉ Code.binders c := fun x hx hb =>
        (List.nodup_append.1 hu).2.2 x hx x hb rfl
      refine hpost l (hfr.mono fun x hx => ⟨c, rfl, hx⟩)
        ((Decl.inLCtx_code rfl).2 ⟨fun q hq => ?_, hc⟩)
      have hq' := hp q.fvarId (List.mem_map_of_mem hq)
      rw [hfr.params _ hq', hfr.lets _ hq']
      exact hl.1 q hq
  | extern e =>
    simp only [Decl.elimDeadVars, DeclValue.mapCodeM_extern]
    vcgen
    rename_i hl hpost
    exact hpost _ (LCtxFrame.refl _ _) hl

theorem Decl.elimDeadVars_lctx
    (decl : Decl .impure) (hu : Decl.UniqueBinders decl) (ht : Decl.TypesClosed decl)
    (post : Decl .impure → CompilerM.Assn)
    : ⦃fun ctx s =>
      Decl.InLCtx s.lctx decl
        ∧ ∀ l,
          LCtxFrame (· ∈ Decl.vars decl) s.lctx l
            → Decl.InLCtx l (ElimDeadSpec.Decl.elimDeadVars decl)
            → post (ElimDeadSpec.Decl.elimDeadVars decl) ctx { s with lctx := l }⦄
      decl.elimDeadVars
      ⦃post⦄ := by
  refine ⟨fun ctx s ⟨hl, hpost⟩ =>
    (Decl.elimDeadVars_lctx_binders decl hu ht post).le_wp ctx s ⟨hl, fun l hfr h' =>
      hpost l (hfr.mono fun x ⟨c, hc, hx⟩ => by
        unfold Decl.vars; simp [hc, hx]) h'⟩⟩

/--
After `elimDeadVars`, only the local context changed, only at the variables of the input, and it
records the output.
-/
theorem elimDeadVars_run_lctx
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : (elimDeadVars (phase := .impure) (occurrence := 0)).run decls ctx s = .ok (decls', s'))
    (hwf : Decls.WF decls) (htk : ∀ d ∈ decls, Decl.ImpureTypesKnown d)
    (hvars : (decls.toList.map Decl.vars).Pairwise fun xs ys => ∀ x ∈ xs, x ∉ ys)
    (hl : ∀ d ∈ decls, Decl.InLCtx s.lctx d)
    : s' = { s with lctx := s'.lctx }
      ∧ LCtxFrame (fun x => ∃ d ∈ decls, x ∈ Decl.vars d) s.lctx s'.lctx
      ∧ ∀ d' ∈ decls', Decl.InLCtx s'.lctx d' := by
  have ht : ⦃fun _ s₀ => s₀ = s⦄
      (elimDeadVars (phase := .impure) (occurrence := 0)).run decls
      ⦃fun r _ s'' =>
        s'' = { s with lctx := s''.lctx }
          ∧ LCtxFrame (fun x => ∃ d ∈ decls, x ∈ Decl.vars d) s.lctx s''.lctx
          ∧ ∀ d' ∈ r, Decl.InLCtx s''.lctx d'⦄ := by
    unfold elimDeadVars
    rw [Pass.mkPerDeclaration_run]
    exact perDecl_array_lctx _ _
      (fun d _ hx => Decl.vars_elimDeadVars d hx)
      decls
      (fun d hd post =>
        Decl.elimDeadVars_lctx d (hwf.decls d hd).uniqueBinders (htk d hd).typesClosed post)
      hvars s hl
  have := CompilerM.triple_iff.1 ht ctx s rfl
  rw [h] at this
  exact this

end Lean.Compiler.LCNF.Sem

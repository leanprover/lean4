module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.UnboxResults.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.LCtxOut
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
import Std.Data.HashMap.Lemmas
import all Init.Data.Array.BasicAux
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Lean.Compiler.LCNF.Basic

/-!
Specification of `replaceFVars code s true` when `s` maps variables strictly to `.fvar _`
(`SubstIsFVar s`) and `code` has closed types (`Code.TypesClosed`, `Code.SsetTypesClosed`) and
unique binders recorded in `lctx`: it computes `substCode (substVar s) code`, changes only `lctx`
at `Code.binders code`, and records its output in `lctx`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.UnboxResultsSpec

open Sem

theorem normExprImp_of_hasFVar_false (s : FVarSubst .impure) (e : Expr) (t : Bool) (fuel : Nat)
    (he : e.hasFVar = false)
    : normExprImp s e t fuel = e := by
  unfold normExprImp
  rw [normExprImp.go.eq_def]
  simp [he]

theorem normFVarImp_eq (s : FVarSubst .impure) (hs : SubstIsFVar s) (x : FVarId)
    : normFVarImp s x true = .fvar (substVar s x) := by
  unfold normFVarImp substVar
  cases h : s[x]? with
  | none => rfl
  | some a =>
    obtain ⟨y, rfl⟩ := hs x a h
    rfl

theorem normArgImp_eq (s : FVarSubst .impure) (hs : SubstIsFVar s) (a : Arg .impure)
    : normArgImp s a true = substArg (substVar s) a := by
  cases a with
  | erased => simp [normArgImp]
  | fvar x =>
    unfold normArgImp substArg substVar
    cases h : s[x]? with
    | none => simp [h]
    | some a' =>
      obtain ⟨y, rfl⟩ := hs x a' h
      simp [h]
  | type _ hh => nomatch hh

theorem array_mapMono_eq_map {α : Type} (xs : Array α) (f : α → α)
    : xs.mapMono f = xs.map f := by
  unfold Array.mapMono
  rw [Array.mapMonoM_eq_mapM, Array.mapM_eq_mapM_toList]
  have hlist : ∀ l : List α, (l.mapM (fun x => (pure (f x) : Id α))).run = l.map f := by
    intro l
    induction l with
    | nil => rfl
    | cons a l _ => simp [List.mapM_cons]
  rw [Id.run_map, hlist]
  apply Array.ext'; simp

theorem normArgsImp_eq (s : FVarSubst .impure) (hs : SubstIsFVar s) (args : Array (Arg .impure))
    : normArgsImp s args true = args.map (substArg (substVar s)) := by
  unfold normArgsImp
  rw [array_mapMono_eq_map]
  congr 1; funext a; exact normArgImp_eq s hs a

theorem normLetValueImp_eq (s : FVarSubst .impure) (hs : SubstIsFVar s) (v : LetValue .impure)
    : normLetValueImp s v true = substLetValue (substVar s) v := by
  cases v with
  | lit _ | erased => rfl
  | oproj _ x _ | uproj _ x _ | sproj _ _ x _ | reset _ x _ | box _ x _ | unbox x _ | isShared x _ =>
    simp [normLetValueImp, normFVarImp_eq s hs, substLetValue, LetValue.updateProj!,
      LetValue.updateReset!, LetValue.updateBox!, LetValue.updateUnbox!,
      LetValue.updateIsShared!]
  | ctor _ args _ | fap _ args _ | pap _ args _ =>
    simp [normLetValueImp, normArgsImp_eq s hs, substLetValue, LetValue.updateArgs!]
  | fvar f args =>
    simp [normLetValueImp, normFVarImp_eq s hs, normArgsImp_eq s hs, substLetValue,
      LetValue.updateFVar!]
  | reuse f _ _ args _ =>
    simp [normLetValueImp, normFVarImp_eq s hs, normArgsImp_eq s hs, substLetValue,
      LetValue.updateReuse!]
  | proj _ _ _ hh | const _ _ _ hh => nomatch hh

/- `substCode σ` preserves the binders list of impure code. -/
mutual

theorem binders_substCode (σ : FVarId → FVarId)
    : ∀ c : Code .impure, Code.binders (substCode σ c) = Code.binders c
  | .let _ k => by simp [substCode, Code.binders, binders_substCode σ k]
  | .letValues _ _ _ k _ => by simp [substCode, Code.binders, binders_substCode σ k]
  | .returnValues _ _ => rfl
  | .jp ⟨_, _, _, _, b⟩ k => by
    simp [substCode, Code.binders, binders_substCode σ b, binders_substCode σ k]
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => by
    simp [substCode, Code.binders, binders_substAlts σ alts]
  | .jmp _ _ | .return _ | .unreach _ => rfl
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .oset _ _ _ k _ | .setTag _ _ k _
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ => by
    simp [substCode, Code.binders, binders_substCode σ k]
  | .fun _ _ hh => nomatch hh

theorem binders_substAlts (σ : FVarId → FVarId)
    : ∀ alts : List (Alt .impure), Alts.binders (substAlts σ alts) = Alts.binders alts
  | [] => rfl
  | .ctorAlt _ k _ :: alts => by
    simp [substAlts, Alts.binders, Alt.getCode, binders_substCode σ k, binders_substAlts σ alts]
  | .default k :: alts => by
    simp [substAlts, Alts.binders, Alt.getCode, binders_substCode σ k, binders_substAlts σ alts]
  | .alt _ _ _ hh :: _ => nomatch hh

end

private theorem normM_bind_apply
    {α β : Type} (x : NormalizerM .impure true α) (f : α → NormalizerM .impure true β)
    (s : FVarSubst .impure) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (x >>= f) s ctx st =
        match x s ctx st with
        | .ok (a, st₁) => f a s ctx st₁
        | .error e => .error e := by
  simp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
  cases x s ctx st <;> rfl

private theorem normExpr_apply (e : Expr) (s : FVarSubst .impure) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (normExpr e : NormalizerM .impure true Expr) s ctx st = .ok (normExprImp s e true, st) := rfl

private theorem normFVar_apply (x : FVarId) (s : FVarSubst .impure) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (normFVar x : NormalizerM .impure true NormFVarResult) s ctx st = .ok (normFVarImp s x true, st) := rfl

private theorem normArg_apply (a : Arg .impure) (s : FVarSubst .impure) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (normArg a : NormalizerM .impure true (Arg .impure)) s ctx st = .ok (normArgImp s a true, st) := rfl

private theorem normArgs_apply (as : Array (Arg .impure)) (s : FVarSubst .impure) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (normArgs as : NormalizerM .impure true (Array (Arg .impure))) s ctx st = .ok (normArgsImp s as true, st) := rfl

private theorem normParam_apply (p : Param .impure) (s : FVarSubst .impure) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (normParam p : NormalizerM .impure true (Param .impure)) s ctx st =
        let p' := { p with type := normExprImp s p.type true }
        .ok (p', { st with lctx := st.lctx.addParam p' }) := rfl

private theorem normLetDecl_apply (d : LetDecl .impure) (s : FVarSubst .impure) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (normLetDecl d : NormalizerM .impure true (LetDecl .impure)) s ctx st =
        let d' := { d with type := normExprImp s d.type true, value := normLetValueImp s d.value true }
        .ok (d', { st with lctx := st.lctx.addLetDecl d' }) := rfl

private theorem normFunUpdate_apply (d : FunDecl .impure) (ty : Expr) (ps : Array (Param .impure)) (v : Code .impure)
    (s : FVarSubst .impure) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (MonadLiftT.monadLift (d.update ty ps v) : NormalizerM .impure true (FunDecl .impure)) s ctx st =
        let d' : FunDecl .impure := ⟨d.fvarId, d.binderName, ps, ty, v⟩
        .ok (d', { st with lctx := st.lctx.addFunDecl d' }) := rfl

theorem normParams_spec
    (s : FVarSubst .impure) (ps : Array (Param .impure))
    (ht : ∀ p ∈ ps.toList, p.type.hasFVar = false)
    (hnd : (ps.toList.map (·.fvarId)).Nodup)
    (hnolet : ∀ p ∈ ps.toList, (st₀.lctx.letDecls .impure)[p.fvarId]? = none)
    (ctx : CompilerM.Context)
    : ∃ l,
      normParams (m := NormalizerM .impure true) ps s ctx st₀ = .ok (ps, { st₀ with lctx := l })
        ∧ LCtxFrame (· ∈ ps.toList.map (·.fvarId)) st₀.lctx l
        ∧ ∀ p ∈ ps.toList, (l.params .impure)[p.fvarId]? = some p ∧ (l.letDecls .impure)[p.fvarId]? = none := by
  have hlist
      : ∀ (l : List (Param .impure)) (st : CompilerM.State),
        (∀ p ∈ l, p.type.hasFVar = false) → (l.map (·.fvarId)).Nodup →
        (∀ p ∈ l, (st.lctx.letDecls .impure)[p.fvarId]? = none) →
        ∃ lc,
          l.mapM (fun p => (normParam p : NormalizerM .impure true (Param .impure))) s ctx st
            = .ok (l, { st with lctx := lc })
          ∧ LCtxFrame (· ∈ l.map (·.fvarId)) st.lctx lc
          ∧ ∀ p ∈ l, (lc.params .impure)[p.fvarId]? = some p ∧ (lc.letDecls .impure)[p.fvarId]? = none := by
    intro l
    induction l with
    | nil =>
      intro st _ _ _
      exact ⟨st.lctx, rfl, LCtxFrame.refl _ _, nofun⟩
    | cons p l ih =>
      intro st htl hndl hnl
      rw [List.map_cons, List.nodup_cons] at hndl
      have hp_t : p.type.hasFVar = false := htl p List.mem_cons_self
      have hnp : (normParam p : NormalizerM .impure true (Param .impure)) s ctx st =
          .ok (p, { st with lctx := st.lctx.addParam p }) := by
        rw [normParam_apply, normExprImp_of_hasFVar_false s p.type true _ hp_t]
      obtain ⟨lc, hrun, hfr, hmem⟩ := ih { st with lctx := st.lctx.addParam p }
        (fun q hq => htl q (List.mem_cons_of_mem _ hq)) hndl.2
        (fun q hq => hnl q (List.mem_cons_of_mem _ hq))
      refine ⟨lc, ?_, ?_, ?_⟩
      · rw [List.mapM_cons, normM_bind_apply, hnp]
        dsimp only
        rw [normM_bind_apply, hrun]
        rfl
      · exact (LCtxFrame.addParam st.lctx p (fun _ => hp_t)).trans' hfr
          (fun _ h => h ▸ List.mem_cons_self)
          (fun _ h => List.mem_cons_of_mem _ h)
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [hfr.params _ hndl.1, hfr.lets _ hndl.1, LCtx.params_addParam, LCtx.letDecls_addParam]
          exact ⟨Std.HashMap.getElem?_insert_self, hnl q List.mem_cons_self⟩
        · exact hmem q hq
  obtain ⟨lc, hrun, hfr, hmem⟩ := hlist ps.toList st₀ ht hnd hnolet
  refine ⟨lc, ?_, hfr, hmem⟩
  unfold normParams
  rw [Array.mapMonoM_eq_mapM, Array.mapM_eq_mapM_toList]
  show (ps.toList.mapM (fun q => (normParam q : NormalizerM .impure true (Param .impure))) >>= fun l =>
      pure l.toArray) s ctx st₀ = _
  rw [normM_bind_apply, hrun]
  rfl

theorem normCodeImp_spec
    (s : FVarSubst .impure) (hs : SubstIsFVar s)
    (c : Code .impure)
    (htc : Code.TypesClosed c) (hsc : Code.SsetTypesClosed c) (hnd : (Code.binders c).Nodup)
    (ctx : CompilerM.Context) (st₀ : CompilerM.State) (hin : Code.InLCtx st₀.lctx c)
    : ∃ l,
      normCodeImp (t := true) c s ctx st₀ = .ok (substCode (substVar s) c, { st₀ with lctx := l })
        ∧ LCtxFrame (· ∈ Code.binders c) st₀.lctx l
        ∧ Code.InLCtx l (substCode (substVar s) c) := by
  match c with
  | .letValues ps f args k _ =>
    rw [Code.binders, List.nodup_append] at hnd
    have hps_tc : ∀ p ∈ ps.toList, p.type.hasFVar = false := htc.1
    have hps_nolet : ∀ p ∈ ps.toList, (st₀.lctx.letDecls .impure)[p.fvarId]? = none :=
      fun p hp => (hin.1 p hp).2
    obtain ⟨l₁, hrun₁, hfr₁, hps₁⟩ := normParams_spec s ps hps_tc hnd.1 hps_nolet ctx
    have hink₁ : Code.InLCtx l₁ k :=
      Code.InLCtx.frame hfr₁ (fun x hx hmem => hnd.2.2 x hmem x hx rfl) hin.2
    obtain ⟨l₂, hrun₂, hfr₂, hink₂⟩ :=
      normCodeImp_spec s hs k htc.2 hsc.2 hnd.2.1 ctx { st₀ with lctx := l₁ } hink₁
    refine ⟨l₂, ?_, ?_, ?_, hink₂⟩
    · rw [normCodeImp.eq_def]
      dsimp only
      rw [normM_bind_apply, hrun₁]
      dsimp only
      rw [normM_bind_apply, normArgs_apply, normArgsImp_eq s hs]
      dsimp only
      rw [normM_bind_apply, hrun₂]
      rfl
    · exact hfr₁.trans' hfr₂ (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
    · intro p hp
      have hnp : p.fvarId ∉ Code.binders k := fun hk => hnd.2.2 p.fvarId (List.mem_map_of_mem hp) p.fvarId hk rfl
      rw [hfr₂.params _ hnp, hfr₂.lets _ hnp]
      exact hps₁ p hp
  | .returnValues args _ =>
    refine ⟨st₀.lctx, ?_, LCtxFrame.refl _ _, trivial⟩
    rw [normCodeImp.eq_def]
    dsimp only
    rw [normM_bind_apply, normArgs_apply, normArgsImp_eq s hs]
    rfl
  | .let decl k =>
    rw [Code.binders, List.nodup_cons] at hnd
    have hdt : decl.type.hasFVar = false := htc.1
    let decl' : LetDecl .impure := { decl with value := substLetValue (substVar s) decl.value }
    have hnl : (normLetDecl decl : NormalizerM .impure true (LetDecl .impure)) s ctx st₀ =
        .ok (decl', { st₀ with lctx := st₀.lctx.addLetDecl decl' }) := by
      rw [normLetDecl_apply, normExprImp_of_hasFVar_false s decl.type true _ hdt, normLetValueImp_eq s hs]
    have hfr₁ : LCtxFrame (· = decl.fvarId) st₀.lctx (st₀.lctx.addLetDecl decl') :=
      LCtxFrame.addLetDecl st₀.lctx decl' hdt
    have hink₁ : Code.InLCtx (st₀.lctx.addLetDecl decl') k :=
      Code.InLCtx.frame hfr₁ (fun x hx he => hnd.1 (he ▸ hx)) hin.2
    obtain ⟨l₂, hrun₂, hfr₂, hink₂⟩ :=
      normCodeImp_spec s hs k htc.2 hsc.2 hnd.2 ctx { st₀ with lctx := st₀.lctx.addLetDecl decl' } hink₁
    refine ⟨l₂, ?_, ?_, ?_, hink₂⟩
    · rw [normCodeImp.eq_def]
      dsimp only
      rw [normM_bind_apply, hnl]
      dsimp only
      rw [normM_bind_apply, hrun₂]
      simp [pure, ReaderT.pure, StateT.pure, Except.pure, Code.updateLet!, substCode, decl']
    · exact hfr₁.trans' hfr₂ (fun _ h => h ▸ List.mem_cons_self) (fun _ h => List.mem_cons_of_mem _ h)
    · show (l₂.letDecls .impure)[decl.fvarId]? = some decl'
      rw [hfr₂.lets _ hnd.1, LCtx.letDecls_addLetDecl]
      exact Std.HashMap.getElem?_insert_self
  | .jp ⟨j, bn, ps, ty, b⟩ k =>
    have hnd' := hnd
    simp only [Code.binders] at hnd'
    rw [List.nodup_append, List.nodup_append, List.nodup_cons] at hnd'
    obtain ⟨⟨⟨hjP, hP⟩, hB, hPB⟩, hK, hPBK⟩ := hnd'
    have hps_tc : ∀ p ∈ ps.toList, p.type.hasFVar = false := htc.1.2
    have hty_tc : ty.hasFVar = false := htc.1.1
    have hps_nolet : ∀ p ∈ ps.toList, (st₀.lctx.letDecls .impure)[p.fvarId]? = none :=
      fun p hp => (Code.InLCtx.jpParam hin p hp).2
    obtain ⟨l₁, hrun_ps, hfr_ps, hps₁⟩ := normParams_spec s ps hps_tc hP hps_nolet ctx
    have hinb₁ : Code.InLCtx l₁ b :=
      Code.InLCtx.frame hfr_ps (fun x hx hm => hPB x (List.mem_cons_of_mem _ hm) x hx rfl) (Code.InLCtx.jpBody hin)
    obtain ⟨l₂, hrun_b, hfr_b, hinb₂⟩ :=
      normCodeImp_spec s hs b htc.2.1 hsc.2.1 hB ctx { st₀ with lctx := l₁ } hinb₁
    let fd' : FunDecl .impure := ⟨j, bn, ps, ty, substCode (substVar s) b⟩
    have hfr_fd : LCtxFrame (· = j) l₂ (l₂.addFunDecl fd') :=
      LCtxFrame.addFunDecl (· = j) l₂ fd' rfl (fun _ => hps_tc)
    have hfr_b_all : LCtxFrame (fun x => x = j ∨ x ∈ ps.toList.map (·.fvarId) ∨ x ∈ Code.binders b) st₀.lctx (l₂.addFunDecl fd') :=
      (hfr_ps.trans' hfr_b (fun _ h => .inr (.inl h)) (fun _ h => .inr (.inr h))).trans' hfr_fd
        (fun _ h => h) (fun _ h => .inl h)
    have hink₁ : Code.InLCtx (l₂.addFunDecl fd') k := by
      refine Code.InLCtx.frame hfr_b_all (fun x hx hm => ?_) (Code.InLCtx.jpCont hin)
      rcases hm with rfl | hp | hb
      · exact hPBK x (List.mem_append_left _ List.mem_cons_self) x hx rfl
      · exact hPBK x (List.mem_append_left _ (List.mem_cons_of_mem _ hp)) x hx rfl
      · exact hPBK x (List.mem_append_right _ hb) x hx rfl
    obtain ⟨l₃, hrun_k, hfr_k, hink₃⟩ :=
      normCodeImp_spec s hs k htc.2.2 hsc.2.2 hK ctx { st₀ with lctx := l₂.addFunDecl fd' } hink₁
    have hrun_fd : normFunDeclImp (t := true) ⟨j, bn, ps, ty, b⟩ s ctx st₀ =
        .ok (fd', { st₀ with lctx := l₂.addFunDecl fd' }) := by
      rw [normFunDeclImp.eq_def]
      dsimp only [FunDecl.type, FunDecl.params, FunDecl.value]
      rw [normM_bind_apply, normExpr_apply, normExprImp_of_hasFVar_false s ty true _ hty_tc]
      dsimp only
      rw [normM_bind_apply, hrun_ps]
      dsimp only
      rw [normM_bind_apply, hrun_b]
      dsimp only
      exact normFunUpdate_apply ⟨j, bn, ps, ty, b⟩ ty ps (substCode (substVar s) b) s ctx { st₀ with lctx := l₂ }
    refine ⟨l₃, ?_, ?_, ?_⟩
    · rw [normCodeImp.eq_def]
      dsimp only
      rw [normM_bind_apply, hrun_fd]
      dsimp only
      rw [normM_bind_apply, hrun_k]
      simp [pure, ReaderT.pure, StateT.pure, Except.pure, Code.updateFun!, substCode, fd']
    · refine hfr_b_all.trans' hfr_k (fun x hx => ?_) (fun x hx => ?_)
      · simp only [Code.binders, List.mem_append, List.mem_cons]
        rcases hx with rfl | hp | hb
        · exact .inl (.inl (.inl rfl))
        · exact .inl (.inl (.inr hp))
        · exact .inl (.inr hb)
      · exact List.mem_append_right _ hx
    · refine Code.inLCtx_jp.2 ⟨?_, fun q hq => ?_, ?_, hink₃⟩
      · show (l₃.funDecls .impure)[j]? = some fd'
        have hjk : j ∉ Code.binders k := fun hk => hPBK j (List.mem_append_left _ List.mem_cons_self) j hk rfl
        rw [hfr_k.funs j hjk, LCtx.funDecls_addFunDecl]
        exact Std.HashMap.getElem?_insert_self
      · have hqm : q.fvarId ∈ ps.toList.map (·.fvarId) := List.mem_map_of_mem hq
        have hqk : q.fvarId ∉ Code.binders k := fun hk => hPBK _ (List.mem_append_left _ (List.mem_cons_of_mem _ hqm)) _ hk rfl
        have hqj : ¬ q.fvarId = j := fun he => hjP (he ▸ hqm)
        have hqb : q.fvarId ∉ Code.binders b := fun hb => hPB _ (List.mem_cons_of_mem _ hqm) _ hb rfl
        rw [hfr_k.params _ hqk, hfr_k.lets _ hqk, hfr_fd.params _ hqj, hfr_fd.lets _ hqj,
          hfr_b.params _ hqb, hfr_b.lets _ hqb]
        exact hps₁ q hq
      · refine Code.InLCtx.frame hfr_k (fun x hx hk => ?_) ?_
        · dsimp only [FunDecl.value] at hx
          rw [binders_substCode] at hx
          exact hPBK x (List.mem_append_right _ hx) x hk rfl
        · refine Code.InLCtx.frame hfr_fd (fun x hx he => ?_) hinb₂
          dsimp only [FunDecl.value] at hx
          rw [binders_substCode] at hx
          exact hPB j List.mem_cons_self x hx he.symm
  | .return x =>
    refine ⟨st₀.lctx, ?_, LCtxFrame.refl _ _, trivial⟩
    rw [normCodeImp.eq_def]
    dsimp only
    rw [normM_bind_apply, normFVar_apply, normFVarImp_eq s hs]
    simp [withNormFVarResult, pure, ReaderT.pure, StateT.pure, Except.pure, Code.updateReturn!, substCode]
  | .jmp j args =>
    refine ⟨st₀.lctx, ?_, LCtxFrame.refl _ _, trivial⟩
    rw [normCodeImp.eq_def]
    dsimp only
    rw [normM_bind_apply, normFVar_apply, normFVarImp_eq s hs]
    dsimp only [withNormFVarResult]
    rw [normM_bind_apply, normArgs_apply, normArgsImp_eq s hs]
    simp [pure, ReaderT.pure, StateT.pure, Except.pure, Code.updateJmp!, substCode]
  | .unreach ty =>
    refine ⟨st₀.lctx, ?_, LCtxFrame.refl _ _, trivial⟩
    rw [normCodeImp.eq_def]
    dsimp only
    rw [normM_bind_apply, normExpr_apply, normExprImp_of_hasFVar_false s ty true _ htc]
    simp [pure, ReaderT.pure, StateT.pure, Except.pure, Code.updateUnreach!, substCode]
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩ =>
    have hrt : rt.hasFVar = false := htc.1
    have halts
        : ∀ (f : Alt .impure → NormalizerM .impure true (Alt .impure)),
          (∀ info k hh, f (.ctorAlt info k hh) = (do return (Alt.ctorAlt info k hh).updateCode (← normCodeImp k))) →
          (∀ k, f (.default k) = (do return (Alt.default k).updateCode (← normCodeImp k))) →
          ∀ (as : List (Alt .impure)),
          Alts.TypesClosed as → Alts.AllH Head.SsetTypesClosed as → (Alts.binders as).Nodup →
          (∀ a ∈ as, ∀ (ctx : CompilerM.Context) (st : CompilerM.State),
            Code.InLCtx st.lctx a.getCode →
            ∃ l, normCodeImp (t := true) a.getCode s ctx st =
                .ok (substCode (substVar s) a.getCode, { st with lctx := l })
              ∧ LCtxFrame (· ∈ Code.binders a.getCode) st.lctx l
              ∧ Code.InLCtx l (substCode (substVar s) a.getCode)) →
          ∀ (st : CompilerM.State), Alts.InLCtx st.lctx as →
          ∃ l, as.mapM f s ctx st = .ok (substAlts (substVar s) as, { st with lctx := l })
            ∧ LCtxFrame (· ∈ Alts.binders as) st.lctx l
            ∧ Alts.InLCtx l (substAlts (substVar s) as) := by
      intro f hf_ctor hf_def as
      induction as with
      | nil =>
        intro _ _ _ _ st _
        exact ⟨st.lctx, rfl, LCtxFrame.refl _ _, trivial⟩
      | cons a as ihA =>
        intro hatc hasc hand haih st hain
        rw [Alts.binders_cons, List.nodup_append] at hand
        have hstep_a : ∃ l₁,
            f a s ctx st = .ok (Alt.updateCode a (substCode (substVar s) a.getCode), { st with lctx := l₁ })
            ∧ LCtxFrame (· ∈ Code.binders a.getCode) st.lctx l₁
            ∧ Code.InLCtx l₁ (substCode (substVar s) a.getCode) := by
          obtain ⟨l₁, hrun₁, hfr₁, hin₁⟩ := haih a List.mem_cons_self ctx st ((Alts.all_cons ..).1 hain).1
          refine ⟨l₁, ?_, hfr₁, hin₁⟩
          cases a with
          | ctorAlt info k hh =>
            dsimp only [Alt.getCode] at hrun₁
            rw [hf_ctor, normM_bind_apply, hrun₁]
            simp [pure, ReaderT.pure, StateT.pure, Except.pure, Alt.updateCode, Alt.getCode]
          | default k =>
            dsimp only [Alt.getCode] at hrun₁
            rw [hf_def, normM_bind_apply, hrun₁]
            simp [pure, ReaderT.pure, StateT.pure, Except.pure, Alt.updateCode, Alt.getCode]
          | alt _ _ _ hh => nomatch hh
        obtain ⟨l₁, hrun₁, hfr₁, hin₁⟩ := hstep_a
        have hain_as : Alts.InLCtx l₁ as :=
          Alts.InLCtx.frame hfr₁ (fun x hx hmem => hand.2.2 x hmem x hx rfl) ((Alts.all_cons ..).1 hain).2
        have ⟨hatc_as, hasc_as⟩ : Alts.TypesClosed as ∧ Alts.AllH Head.SsetTypesClosed as := by
          cases a with | ctorAlt _ _ _ | default _ => exact ⟨hatc.2, hasc.2⟩ | alt _ _ _ hh => nomatch hh
        obtain ⟨l₂, hrun₂, hfr₂, hin₂⟩ := ihA hatc_as hasc_as hand.2.1
          (fun b hb => haih b (List.mem_cons_of_mem _ hb)) { st with lctx := l₁ } hain_as
        refine ⟨l₂, ?_, ?_, ?_⟩
        · rw [List.mapM_cons, normM_bind_apply, hrun₁]
          dsimp only
          rw [normM_bind_apply, hrun₂]
          cases a with
          | ctorAlt _ _ _ | default _ => rfl
          | alt _ _ _ hh => nomatch hh
        · exact hfr₁.trans' hfr₂
            (fun _ h => by rw [Alts.binders_cons]; exact List.mem_append_left _ h)
            (fun _ h => by rw [Alts.binders_cons]; exact List.mem_append_right _ h)
        · have hin₁' : Code.InLCtx l₂ (substCode (substVar s) a.getCode) :=
            Code.InLCtx.frame hfr₂ (fun x hx hmem => by
              rw [binders_substCode] at hx; exact hand.2.2 x hx x hmem rfl) hin₁
          cases a with
          | ctorAlt _ _ _ | default _ => exact ⟨hin₁', hin₂⟩
          | alt _ _ _ hh => nomatch hh
    have haih : ∀ a ∈ alts, ∀ (ctx : CompilerM.Context) (st : CompilerM.State),
        Code.InLCtx st.lctx a.getCode →
        ∃ l, normCodeImp (t := true) a.getCode s ctx st =
            .ok (substCode (substVar s) a.getCode, { st with lctx := l })
          ∧ LCtxFrame (· ∈ Code.binders a.getCode) st.lctx l
          ∧ Code.InLCtx l (substCode (substVar s) a.getCode) := fun a ha => by
      have ha' : a ∈ (⟨alts⟩ : Array (Alt .impure)) := Array.mem_def.2 ha
      have hatc' : Code.TypesClosed a.getCode :=
        ((Code.typesClosed_cases ⟨tn, rt, d, ⟨alts⟩⟩).1 htc).2 a ha'
      have hasc' : Code.SsetTypesClosed a.getCode := Alts.all_iff.1 hsc.2 a ha
      have hnd' : (Code.binders a.getCode).Nodup := (Code.binders_sublist_of_mem ha').nodup hnd
      have hsz : sizeOf a.getCode < 1 + (1 + sizeOf tn + sizeOf rt + sizeOf d + (1 + sizeOf alts)) := by
        have h1 : sizeOf a.getCode < sizeOf a := by cases a <;> simp [Alt.getCode] <;> omega
        have h2 : sizeOf a < sizeOf alts := List.sizeOf_lt_of_mem ha
        omega
      exact normCodeImp_spec s hs a.getCode hatc' hasc' hnd'
    let fAlt : Alt .impure → NormalizerM .impure true (Alt .impure) := fun alt =>
      match alt with
      | .ctorAlt info k hh => do return (Alt.ctorAlt info k hh).updateCode (← normCodeImp k)
      | .default k => do return (Alt.default k).updateCode (← normCodeImp k)
      | .alt _ _ _ hh => nomatch hh
    obtain ⟨l, hrun, hfr, hin'⟩ := halts fAlt (fun _ _ _ => rfl) (fun _ => rfl)
      alts htc.2 hsc.2 hnd haih st₀ ((Code.inLCtx_cases _).1 hin)
    have hmap : ∀ (f : Alt .impure → NormalizerM .impure true (Alt .impure)),
        (∀ info k hh, f (.ctorAlt info k hh) = fAlt (.ctorAlt info k hh)) →
        (∀ k, f (.default k) = fAlt (.default k)) →
        alts.mapM f = alts.mapM fAlt := fun f h1 h2 => by
      congr 1; funext a; cases a with
      | ctorAlt info k hh => exact h1 info k hh
      | default k => exact h2 k
      | alt _ _ _ hh => nomatch hh
    refine ⟨l, ?_, hfr, (Code.inLCtx_cases _).2 hin'⟩
    rw [normCodeImp.eq_def]
    dsimp only [Cases.resultType, Cases.discr, Cases.alts]
    rw [normM_bind_apply, normExpr_apply, normExprImp_of_hasFVar_false s rt true _ hrt]
    dsimp only
    rw [normM_bind_apply, normFVar_apply, normFVarImp_eq s hs]
    dsimp only [withNormFVarResult]
    rw [normM_bind_apply, Array.mapMonoM_eq_mapM, Array.mapM_eq_mapM_toList]
    dsimp only [Array.toList]
    rw [hmap]
    · rw [map_eq_pure_bind, normM_bind_apply, hrun]
      simp [pure, ReaderT.pure, StateT.pure, Except.pure, Code.updateCases!, substCode]
      rfl
    · intro _ _ _; rfl
    · intro _; rfl
  | .sset x i off y ty k _ =>
    obtain ⟨l, hrun, hfr, hin'⟩ := normCodeImp_spec s hs k htc.2 hsc.2 hnd ctx st₀ hin.2
    refine ⟨l, ?_, hfr, trivial, hin'⟩
    rw [normCodeImp.eq_def]
    dsimp only
    rw [normM_bind_apply, normFVar_apply, normFVarImp_eq s hs]
    dsimp only [withNormFVarResult]
    rw [normM_bind_apply, normFVar_apply, normFVarImp_eq s hs]
    dsimp only [withNormFVarResult]
    rw [normM_bind_apply, normExpr_apply, normExprImp_of_hasFVar_false s ty true _ hsc.1]
    dsimp only
    rw [normM_bind_apply, hrun]
    simp [pure, ReaderT.pure, StateT.pure, Except.pure, Code.updateSset!, substCode]
  | .oset x i y k _ =>
    obtain ⟨l, hrun, hfr, hin'⟩ := normCodeImp_spec s hs k htc.2 hsc.2 hnd ctx st₀ hin.2
    refine ⟨l, ?_, hfr, trivial, hin'⟩
    rw [normCodeImp.eq_def]
    dsimp only
    rw [normM_bind_apply, normFVar_apply, normFVarImp_eq s hs]
    dsimp only [withNormFVarResult]
    rw [normM_bind_apply, normArg_apply, normArgImp_eq s hs]
    dsimp only
    rw [normM_bind_apply, hrun]
    simp [pure, ReaderT.pure, StateT.pure, Except.pure, Code.updateOset!, substCode]
  | .uset x i y k _ =>
    obtain ⟨l, hrun, hfr, hin'⟩ := normCodeImp_spec s hs k htc.2 hsc.2 hnd ctx st₀ hin.2
    refine ⟨l, ?_, hfr, trivial, hin'⟩
    rw [normCodeImp.eq_def]
    dsimp only
    rw [normM_bind_apply, normFVar_apply, normFVarImp_eq s hs]
    dsimp only [withNormFVarResult]
    rw [normM_bind_apply, normFVar_apply, normFVarImp_eq s hs]
    dsimp only [withNormFVarResult]
    rw [normM_bind_apply, hrun]
    simp [pure, ReaderT.pure, StateT.pure, Except.pure, Code.updateUset!, substCode]
  | .setTag x i k _ =>
    obtain ⟨l, hrun, hfr, hin'⟩ := normCodeImp_spec s hs k htc.2 hsc.2 hnd ctx st₀ hin.2
    refine ⟨l, ?_, hfr, trivial, hin'⟩
    rw [normCodeImp.eq_def]
    dsimp only
    rw [normM_bind_apply, normFVar_apply, normFVarImp_eq s hs]
    dsimp only [withNormFVarResult]
    rw [normM_bind_apply, hrun]
    simp [pure, ReaderT.pure, StateT.pure, Except.pure, Code.updateSetTag!, substCode]
  | .inc x n ch p k _ =>
    obtain ⟨l, hrun, hfr, hin'⟩ := normCodeImp_spec s hs k htc.2 hsc.2 hnd ctx st₀ hin.2
    refine ⟨l, ?_, hfr, trivial, hin'⟩
    rw [normCodeImp.eq_def]
    dsimp only
    rw [normM_bind_apply, normFVar_apply, normFVarImp_eq s hs]
    dsimp only [withNormFVarResult]
    rw [normM_bind_apply, hrun]
    simp [pure, ReaderT.pure, StateT.pure, Except.pure, Code.updateInc!, substCode]
  | .dec x n ch p o k _ =>
    obtain ⟨l, hrun, hfr, hin'⟩ := normCodeImp_spec s hs k htc.2 hsc.2 hnd ctx st₀ hin.2
    refine ⟨l, ?_, hfr, trivial, hin'⟩
    rw [normCodeImp.eq_def]
    dsimp only
    rw [normM_bind_apply, normFVar_apply, normFVarImp_eq s hs]
    dsimp only [withNormFVarResult]
    rw [normM_bind_apply, hrun]
    simp [pure, ReaderT.pure, StateT.pure, Except.pure, Code.updateDec!, substCode]
  | .del x k _ =>
    obtain ⟨l, hrun, hfr, hin'⟩ := normCodeImp_spec s hs k htc.2 hsc.2 hnd ctx st₀ hin.2
    refine ⟨l, ?_, hfr, trivial, hin'⟩
    rw [normCodeImp.eq_def]
    dsimp only
    rw [normM_bind_apply, normFVar_apply, normFVarImp_eq s hs]
    dsimp only [withNormFVarResult]
    rw [normM_bind_apply, hrun]
    simp [pure, ReaderT.pure, StateT.pure, Except.pure, Code.updateDel!, substCode]
  | .fun _ _ hh => nomatch hh
termination_by sizeOf c

theorem replaceFVars_spec
    (c : Code .impure) (s : FVarSubst .impure) (hs : SubstIsFVar s)
    (htc : Code.TypesClosed c) (hsc : Code.SsetTypesClosed c) (hnd : (Code.binders c).Nodup)
    (ctx : CompilerM.Context) (st₀ : CompilerM.State) (hin : Code.InLCtx st₀.lctx c)
    : ∃ l,
      replaceFVars c s true ctx st₀ = .ok (substCode (substVar s) c, { st₀ with lctx := l })
        ∧ LCtxFrame (· ∈ Code.binders c) st₀.lctx l
        ∧ Code.InLCtx l (substCode (substVar s) c) :=
  normCodeImp_spec s hs c htc hsc hnd ctx st₀ hin

end Lean.Compiler.LCNF.UnboxResultsSpec

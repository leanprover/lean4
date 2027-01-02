module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.LCtx
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.PropagateBorrow
import all Init.Meta.Defs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Pass

/-!
The local context after `Decl.insertResetReuse` and the pass: `applyOwnedness` records the updated
parameters, and the declarations of the output are recorded in the local context as they are.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem InternalizeSpec ResetReuseProof

/-! ## `applyOwnedness` -/

/-- The facts of `updateParams` turning `ps` into `ps'`. -/
structure UPOut (ps ps' : List (Param .impure)) (s s' : CompilerM.State) : Prop where
  rel : AlphaEqv.ListRel Param.BorrowEq ps ps'
  fr : LCtxFrame (· ∈ ps.map (·.fvarId)) s.lctx s'.lctx
  lets : ∀ x : FVarId, (s'.lctx.letDecls .impure)[x]? = (s.lctx.letDecls .impure)[x]?
  ngen : s'.ngen = s.ngen
  sfr : StoreEq s s'
  recd : ∀ p ∈ ps', (s'.lctx.params .impure)[p.fvarId]? = some p

theorem cm_array_mapM_params
    (ps : Array (Param .impure)) (f : Param .impure → CompilerM (Param .impure))
    (post : Array (Param .impure) → CompilerM.Assn)
    : ⦃fun c s =>
      ((∀ p ∈ ps.toList, ∀ post : Param .impure → CompilerM.Assn,
            ⦃fun c s =>
              (s.lctx.params .impure)[p.fvarId]? = some p
                ∧ ∀ p' s',
                  Param.BorrowEq p p' → LCtxFrame (· = p.fvarId) s.lctx s'.lctx
                    → (∀ x : FVarId, (s'.lctx.letDecls .impure)[x]? = (s.lctx.letDecls .impure)[x]?)
                    → s'.ngen = s.ngen → StoreEq s s'
                    → (s'.lctx.params .impure)[p'.fvarId]? = some p'
                    → post p' c s'⦄
            f p
            ⦃post⦄)
          ∧ (ps.toList.map (·.fvarId)).Nodup)
        ∧ (∀ p ∈ ps.toList, (s.lctx.params .impure)[p.fvarId]? = some p)
        ∧ ∀ ps' s', UPOut ps.toList ps'.toList s s' → post ps' c s'⦄
      ps.mapM f
      ⦃post⦄ := by
  refine ⟨fun c s h =>
    (Array.mapM_pp f ⊥
      (fun l _ s =>
        (∀ p ∈ l, (s.lctx.params .impure)[p.fvarId]? = some p) ∧ (l.map (·.fvarId)).Nodup)
      (fun p _ s => (s.lctx.params .impure)[p.fvarId]? = some p)
      (fun p _ s p' s' =>
        Param.BorrowEq p p' ∧ LCtxFrame (· = p.fvarId) s.lctx s'.lctx
          ∧ (∀ x : FVarId, (s'.lctx.letDecls .impure)[x]? = (s.lctx.letDecls .impure)[x]?)
          ∧ s'.ngen = s.ngen ∧ StoreEq s s' ∧ (s'.lctx.params .impure)[p'.fvarId]? = some p')
      (fun l _ s ps' s' => UPOut l ps' s s')
      (fun _ _ _ _ h => h.1 _ (by simp))
      ?_
      (fun _ _ _ => ⟨trivial, LCtxFrame.refl _ _, fun _ => rfl, rfl, StoreEq.refl _, nofun⟩)
      ?_ ps
      (fun p hp post =>
        ⟨fun c s h' =>
          (h.1.1 p (Array.mem_toList_iff.2 hp) post).le_wp c s
            ⟨h'.1, fun p' s' a b c d e f => h'.2 p' s' ⟨a, b, c, d, e, f⟩⟩⟩)
      post).le_wp c s ⟨⟨h.2.1, h.1.2⟩, h.2.2⟩⟩
  · intro p l _ _ _ _ h ho
    have hpn : p.fvarId ∉ l.map (·.fvarId) := (List.nodup_cons.1 h.2).1
    refine ⟨fun q hq => ?_, (List.nodup_cons.1 h.2).2⟩
    rw [ho.2.1.params _ fun he => hpn (he ▸ List.mem_map_of_mem hq)]
    exact h.1 q (by simp [hq])
  · intro p l _ _ p' _ ps' _ h ⟨hb, hfr, hl, hg, hsf, hr⟩ ho
    have hpn : p.fvarId ∉ l.map (·.fvarId) := (List.nodup_cons.1 h.2).1
    refine ⟨
      ⟨hb, ho.rel⟩,
      hfr.trans' ho.fr (fun x hx => by simp [hx]) (fun x hx => by simp [hx]),
      fun x => (ho.lets x).trans (hl x),
      ho.ngen.trans hg,
      hsf.trans ho.sfr,
      fun q hq => ?_
    ⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · rw [ho.fr.params _ fun he => hpn (by rw [← hb.fvarId]; exact he)]
      exact hr
    · exact ho.recd q hq

private theorem updateParams_lctx
    (values : Std.HashMap FVarId Ownedness)
    (ps : Array (Param .impure)) (hn : (ps.toList.map (·.fvarId)).Nodup)
    (post : Array (Param .impure) → CompilerM.Assn)
    : ⦃fun c s =>
      (∀ p ∈ ps.toList, (s.lctx.params .impure)[p.fvarId]? = some p)
        ∧ ∀ ps' s', UPOut ps.toList ps'.toList s s' → post ps' c s'⦄
      Decl.applyOwnedness.updateParams values ps
      ⦃post⦄ := by
  have hstep : ∀ p ∈ ps.toList, ∀ post' : Param .impure → CompilerM.Assn,
      ⦃fun c s =>
        (s.lctx.params .impure)[p.fvarId]? = some p
          ∧ ∀ q s',
            Param.BorrowEq p q → LCtxFrame (fun y => y = p.fvarId) s.lctx s'.lctx
              → (∀ x : FVarId, (s'.lctx.letDecls .impure)[x]? = (s.lctx.letDecls .impure)[x]?)
              → s'.ngen = s.ngen → StoreEq s s'
              → (s'.lctx.params .impure)[q.fvarId]? = some q → post' q c s'⦄
      (match values[p.fvarId]!.toBorrow with
      | none => pure p
      | some borrow => p.updateBorrow borrow : CompilerM (Param .impure))
      ⦃post'⦄ := fun p _ post' => by
    split
    · vcgen
      rename_i hr h
      exact h _ _ (by cases p; rfl) (LCtxFrame.refl _ _) (fun _ => rfl) rfl (StoreEq.refl _) hr
    · rename_i b _
      vcgen
      · rename_i hr h _
        exact h _ _ (by cases p; rfl) (LCtxFrame.refl _ _) (fun _ => rfl) rfl (StoreEq.refl _) hr
      · rename_i hr h _
        refine h _ _ rfl ?_ (fun _ => rfl) rfl (StoreEq.refl _) ?_
        · exact LCtxFrame.addParam _ { p with borrow := b } fun ht => ht.2.1 _ p hr
        · show ((_ : Std.HashMap FVarId (Param .impure)).insert _ _)[_]? = _
          simp
  unfold Decl.applyOwnedness.updateParams
  exact ⟨fun c s ⟨hr, h⟩ =>
    (cm_array_mapM_params ps _ post).le_wp c s ⟨⟨hstep, by simpa using hn⟩, hr, h⟩⟩

theorem listRel_borrowEq_ids
    : ∀ {ps ps' : List (Param .impure)},
      AlphaEqv.ListRel Param.BorrowEq ps ps' → ps'.map (·.fvarId) = ps.map (·.fvarId)
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h, hs⟩ => by simp only [List.map_cons, h.fvarId, listRel_borrowEq_ids hs]
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

theorem JpParts.psNodup
    {f : FVarId} {bn : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    {s : CompilerM.State} (h : LPre (.jp ⟨f, bn, ps, t, b⟩ k) s)
    : (ps.toList.map (·.fvarId)).Nodup := by
  have hn := h.nodup
  simp only [Code.binders] at hn
  exact (List.nodup_append.1 (List.nodup_append.1 (List.nodup_cons.1 hn).2).1).1

theorem LPre.jp_b_p
    {f : FVarId} {bn : Name} {ps ps' : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    {s s₁ : CompilerM.State}
    (hp : LPre (.jp ⟨f, bn, ps, t, b⟩ k) s) (hu : UPOut ps.toList ps'.toList s s₁)
    : LPre b s₁ := by
  have hj := hp.jp
  exact ⟨
    Code.InLCtx.frame hu.fr (fun x hx h => hj.psb x h hx) hj.pb.inl,
    hj.pb.nodup,
    hu.ngen ▸ hj.pb.fresh,
    hj.pb.norc
  ⟩

/-- The update of a join point after `applyOwnedness` updated its parameters and value. -/
theorem LCtxFrame.jp_pbw
    {f : FVarId} {bn : Name} {ps ps' : Array (Param .impure)} {t : Expr} {b b' k : Code .impure}
    {s s₁ s₂ s₃ : CompilerM.State}
    (hp : LPre (.jp ⟨f, bn, ps, t, b⟩ k) s) (hu : UPOut ps.toList ps'.toList s s₁)
    (hb : LOut b b' s₁ s₂) (hs₃ : s₃.lctx = s₂.lctx.addFunDecl ⟨f, bn, ps', t, b'⟩)
    : LCtxFrame (· = f) s₂.lctx s₃.lctx := by
  have hj := hp.jp
  have l₁ : NGLe s.ngen s₁.ngen := hu.ngen ▸ NGLe.refl _
  have hfun₂ : (s₂.lctx.funDecls .impure)[f]? = some ⟨f, bn, ps, t, b⟩ := by
    rw [hb.fr.funs f ?_, hu.fr.funs f hj.fps]
    · exact hj.fun_eq
    · rintro (h | h)
      · exact hj.fb h
      · exact hj.not_gen l₁ (.inl rfl) h
  rw [hs₃]
  exact LCtxFrame.addFunDecl _ _ ⟨f, bn, ps', t, b'⟩ rfl fun ht =>
    LCtx.TypesClosed.funParams ht (j := f) (d := ⟨f, bn, ps, t, b⟩) hfun₂
      (Params.BorrowEq.types_eq hu.rel)

theorem LPre.jp_k_pbw
    {f : FVarId} {bn : Name} {ps ps' : Array (Param .impure)} {t : Expr} {b b' k : Code .impure}
    {s s₁ s₂ s₃ : CompilerM.State} (hp : LPre (.jp ⟨f, bn, ps, t, b⟩ k) s)
    (hu : UPOut ps.toList ps'.toList s s₁) (hb : LOut b b' s₁ s₂)
    (hs₃ : s₃.lctx = s₂.lctx.addFunDecl ⟨f, bn, ps', t, b'⟩) (hg₃ : s₃.ngen = s₂.ngen)
    : LPre k s₃ := by
  have hj := hp.jp
  have l₁ : NGLe s.ngen s₁.ngen := hu.ngen ▸ NGLe.refl _
  have hw := LCtxFrame.jp_pbw hp hu hb hs₃
  exact ⟨
    Code.InLCtx.frame hw
      (fun x hx he => hj.fk (he ▸ hx))
      (Code.InLCtx.frame hb.fr
        (fun x hx h => h.elim (fun hb' => hj.bk x hb' hx) (hj.not_gen l₁ (.inr (.inr (.inr hx)))))
        (Code.InLCtx.frame hu.fr (fun x hx h => hj.psk x h hx) hj.pk.inl)),
    hj.pk.nodup,
    hg₃ ▸ hj.pk.fresh.mono (l₁.trans hb.ngle),
    hj.pk.norc
  ⟩

/-- `applyOwnedness` on a join point: its parameters, its value, its update, the continuation. -/
theorem LOut.jp_pbwk
    {f : FVarId} {bn : Name} {ps ps' : Array (Param .impure)} {t : Expr} {b b' k k' : Code .impure}
    {s s₁ s₂ s₃ s₄ : CompilerM.State}
    (hp : LPre (.jp ⟨f, bn, ps, t, b⟩ k) s) (hu : UPOut ps.toList ps'.toList s s₁)
    (hb : LOut b b' s₁ s₂) (hs₃ : s₃.lctx = s₂.lctx.addFunDecl ⟨f, bn, ps', t, b'⟩)
    (hg₃ : s₃.ngen = s₂.ngen) (hst₃ : StoreEq s₂ s₃) (hk : LOut k k' s₃ s₄)
    : LOut (.jp ⟨f, bn, ps, t, b⟩ k) (.jp ⟨f, bn, ps', t, b'⟩ k') s s₄ :=
  LOut.jp_bwk_gen hp (listRel_borrowEq_ids hu.rel) hu.fr hu.lets hu.recd hu.ngen hu.sfr hb
    (LCtxFrame.jp_pbw hp hu hb hs₃) (by rw [hs₃]; exact LCtx.funDecls_addFunDecl_self) hg₃ hst₃ hk

private theorem goCode_lctx (values : Std.HashMap FVarId Ownedness)
    : ∀ c (post : Code .impure → CompilerM.Assn),
      ⦃fun ctx s => LPre c s ∧ ∀ c' s', LOut c c' s s' → post c' ctx s'⦄
      Decl.applyOwnedness.goCode values c
      ⦃post⦄ := by
  intro c
  induction c using Decl.applyOwnedness.goCode.induct with
  | case3 _ _ _ k ih | case4 decl k ih | case5 _ _ _ k _ ih | case6 _ _ _ _ _ k _ ih =>
    intro post
    have := ih
    clear ih
    rw [Decl.applyOwnedness.goCode]
    vcgen
    · rename_i hp _; first | exact hp.let | exact hp.letValues | exact hp.sset | exact hp.uset
    · rename_i hp h k' s' hk
      simp only [Code.updateCont!]
      first
      | exact h _ _ (LOut.let hp hk)
      | exact h _ _ (LOut.letValues hp hk)
      | exact h _ _ (LOut.sset hk)
      | exact h _ _ (LOut.uset hk)
  | case7 | case8 | case9 | case10 =>
    intro post
    rw [Decl.applyOwnedness.goCode]
    vcgen
    rename_i hp h
    exact h _ _ (LOut.refl hp)
  | case11 | case12 | case13 | case14 | case15 =>
    intro post
    exact ⟨fun _ _ h => nomatch h.1.norc.root⟩
  | case1 decl k ihv ihk =>
    intro post
    rcases decl with ⟨f, bn, ps₀, t, b⟩
    simp only [FunDecl.value] at ihv
    have hv := ihv
    have hk := ihk
    have hps := fun hn => updateParams_lctx values ps₀ hn
    clear ihv ihk
    rw [Decl.applyOwnedness.goCode]
    simp only [FunDecl.value, FunDecl.params, FunDecl.type]
    vcgen
    · rename_i hp _ q hq; exact (hp.jp.params q hq).1
    · rename_i hp _ s₁ hu; exact hp.jp_b_p hu
    · rename_i hp _ s₁ hu b' s₂ hb
      exact hp.jp_k_pbw (s₃ := { s₂ with lctx := s₂.lctx.addFunDecl ⟨f, bn, ps, t, b'⟩ }) hu hb rfl
        rfl
    · rename_i hp h s₁ hu b' s₂ hb k' s₄ hk
      simp only [Code.updateFun!, FunDecl.fvarId, FunDecl.binderName]
      exact h _ _
        (LOut.jp_pbwk (s₃ := { s₂ with lctx := s₂.lctx.addFunDecl ⟨f, bn, ps, t, b'⟩ }) hp hu hb rfl
          rfl (StoreEq.refl _) hk)
    · rename_i hp _; exact JpParts.psNodup hp
  | case2 cs ih =>
    intro post
    rcases cs with ⟨tn, rt, d, alts⟩
    have hstep : ∀ a ∈ alts, ∀ post' : Alt .impure → CompilerM.Assn,
        ⦃fun c s =>
          (LPre a.getCode s ∧ True)
            ∧ ∀ b s', LOut a.getCode (id b).getCode s s' → True → post' b c s'⦄
        (a.mapCodeM (Decl.applyOwnedness.goCode values))
        ⦃post'⦄ := fun a ha post' => by
      have iha := ih a ha
      clear ih
      rw [Alt.mapCodeM_eq]
      cases a with
      | ctorAlt | default =>
        simp only [Alt.getCode] at iha ⊢
        vcgen
        · rename_i hp _; exact hp
        · grind [Alt.updateCode]
      | alt _ _ _ h => nomatch h
    clear ih
    have hm : ∀ post' : Array (Alt .impure) → CompilerM.Assn,
        ⦃fun c s =>
          LPre (Code.cases ⟨tn, rt, d, alts⟩) s
            ∧ ∀ bs s',
              LOut (Code.cases ⟨tn, rt, d, alts⟩) (Code.cases ⟨tn, rt, d, bs.map id⟩) s s'
                → AlphaEqv.ListRel (fun _ _ => True) alts.toList bs.toList
                → post' bs c s'⦄
        (alts.mapM (·.mapCodeM (Decl.applyOwnedness.goCode values)))
        ⦃post'⦄ := fun post' =>
      ⟨fun c s ⟨hp, h⟩ =>
        (alts_mapM_loutC (E := ⊥) (·.mapCodeM (Decl.applyOwnedness.goCode values)) id
          (fun _ _ _ _ => True)
          (fun _ => True)
          tn rt d
          (fun _ _ _ _ _ _ h _ _ => h)
          alts
          (fun _ _ _ _ _ h _ => h)
          post').le_wp c s ⟨⟨hstep, hp, trivial⟩, h⟩⟩
    rw [Decl.applyOwnedness.goCode, Array.mapMonoM_eq_mapM]
    dsimp only [Cases.alts]
    vcgen [hm]
    · rename_i hp _; exact hp
    · simp_all [Code.updateAlts!, Cases.updateAlts]

/-- `Code.RRCore false` never decreases the number of binders (only `reset` increases it). -/
private theorem Code.RRCore.binders_len_le {R : Resettable} {W : Tokens} {c c' : Code .impure}
    (h : Code.RRCore false R W c c') : (Code.binders c).length ≤ (Code.binders c').length := by
  induction h using Code.RRCore.rec
    (motive_2 := fun _ _ _ alts alts' _ => (Alts.binders alts).length ≤ (Alts.binders alts').length) with
  | reconstruct _ _ hrec _ _ => cases hrec
  | jp _ _ _ _ _ hp _ _ ihb ihk =>
    simp only [Code.binders, hp.fvarIds, List.length_cons, List.length_append]; omega
  | _ => simp_all [Code.binders, Alts.binders]; try omega

/-- A `Code.RRCore false` derivation with empty `W` and no added binders introduces neither `reset` nor `reuse`, hence implies `Code.RRDeadCore false` for any parameters. -/
private theorem Code.RRCore.rrDead_of_no_new_binders
    {R : Resettable} {W : Tokens} {c c' : Code .impure}
    (h : Code.RRCore false R W c c') (hW : ∀ w i, ¬ W w i)
    (hlen : (Code.binders c').length ≤ (Code.binders c).length)
    : ∀ X T JL W', Code.RRDeadCore false X T JL W' c c' := by
  induction h using Code.RRCore.rec
    (motive_2 := fun _ W _ alts alts' _ =>
      (∀ w i, ¬ W w i) → (Alts.binders alts').length ≤ (Alts.binders alts).length →
        ∀ X T JL W', Alts.RRDeadCore false X T JL W' alts alts') with
  | reset _ _ _ _ _ _ hk _ =>
    have := hk.binders_len_le; simp only [Code.binders, List.length_cons] at hlen; omega
  | reuse _ _ _ _ _ hw _ _ _ _ => exact (hW _ _ hw).elim
  | reconstruct _ _ hrec _ _ => cases hrec
  | «let» d _ ih =>
    simp only [Code.binders, List.length_cons] at hlen
    exact fun X T JL W' => .let d (ih hW (by omega) X T JL W')
  | letValues ps f args _ ih =>
    simp only [Code.binders, List.length_append] at hlen
    exact fun X T JL W' => .letValues ps f args (ih hW (by omega) X T JL W')
  | jp j bn ps₁ ps₂ t hp hb hk ihb ihk =>
    have hbl := hb.binders_len_le; have hkl := hk.binders_len_le
    simp only [Code.binders, hp.fvarIds, List.length_cons, List.length_append] at hlen
    exact fun X T JL W' =>
      .jp j bn ps₁ ps₂ t hp (ihb hW (by omega) X T JL W') (ihk hW (by omega) X T _ W')
  | cases tn rt d _ ih => exact fun X T JL W' => .cases tn rt d (ih hW hlen X T JL W')
  | sset x i o y t _ ih => exact fun X T JL W' => .sset x i o y t (ih hW hlen X T JL W')
  | uset x i y _ ih => exact fun X T JL W' => .uset x i y (ih hW hlen X T JL W')
  | «return» x => exact fun _ _ _ _ => .return x
  | returnValues args => exact fun _ _ _ _ => .returnValues args
  | jmp j as => exact fun _ _ _ _ => .jmp j as
  | unreach t => exact fun _ _ _ _ => .unreach t
  | nil => exact .nil
  | ctorAlt i hk ha ihk iha =>
    rename_i hW' hlen' X T JL W'
    have hkl := hk.binders_len_le
    have hal : (Alts.binders _).length ≤ (Alts.binders _).length :=
      (Code.RRCore.cases `a (.bvar 0) _ ha).binders_len_le
    simp only [Alts.binders, List.length_append] at hlen'
    exact .ctorAlt i (ihk hW' (by omega) X T JL W') (iha hW' (by omega) X T JL W')
  | default hk ha ihk iha =>
    rename_i hW' hlen' X T JL W'
    have hkl := hk.binders_len_le
    have hal : (Alts.binders _).length ≤ (Alts.binders _).length :=
      (Code.RRCore.cases `a (.bvar 0) _ ha).binders_len_le
    simp only [Alts.binders, List.length_append] at hlen'
    exact .default (ihk hW' (by omega) X T JL W') (iha hW' (by omega) X T JL W')

private theorem goCode_rrx'
    (values : Std.HashMap FVarId Ownedness) (c : Code .impure)
    (post : Code .impure → CompilerM.Assn)
    : ⦃fun ctx _ =>
      Code.NoRC c ∧ ∀ c' s', (∀ X T JL W, Code.RRDeadCore false X T JL W c c') → post c' ctx s'⦄
      Decl.applyOwnedness.goCode values c
      ⦃post⦄ := by
  refine ⟨fun ctx s h => (goCode_spec values c h.1 post).le_wp ctx s fun c' s' hst _ => ?_⟩
  obtain ⟨hrr, ⟨ts, hf, dr, hperm⟩, -⟩ := hst
  have hts : ts = [] := by
    rcases ts with _ | ⟨t, ts⟩
    · rfl
    · obtain ⟨_, _, _, h'⟩ := hf; obtain ⟨i, h₁, h₂, -⟩ := h' t (by simp); omega
  subst hts
  have hlen : (Code.binders c').length ≤ (Code.binders c).length := by
    have := hperm.length_eq
    simp only [List.length_append, List.append_nil] at this
    omega
  exact h.2 c' s' (hrr.rrDead_of_no_new_binders (fun _ _ h => h.elim) hlen)

theorem LPre.of_upout
    {c : Code .impure} {ps ps' : List (Param .impure)} {s s₁ : CompilerM.State}
    (hp : LPre c s) (hu : UPOut ps ps' s s₁) (hd : ∀ x ∈ ps.map (·.fvarId), x ∉ Code.binders c)
    : LPre c s₁ :=
  ⟨Code.InLCtx.frame hu.fr (fun x hx h => hd x h hx) hp.inl, hp.nodup, hu.ngen ▸ hp.fresh, hp.norc⟩

theorem applyOwnedness_lctx
    (decl : Decl .impure) (c : Code .impure) (hv : decl.value = .code c)
    (values : Std.HashMap FVarId Ownedness) (post : Decl .impure → CompilerM.Assn)
    : ⦃fun ctx s =>
      ((∀ p ∈ decl.params.toList, (s.lctx.params .impure)[p.fvarId]? = some p)
          ∧ (Decl.paramIds decl).Nodup ∧ (∀ x ∈ Decl.paramIds decl, x ∉ Code.binders c) ∧ LPre c s)
        ∧ ∀ ps' c' s₁ s',
          UPOut decl.params.toList ps'.toList s s₁ → LOut c c' s₁ s'
            → (∀ X T JL W, Code.RRDeadCore false X T JL W c c')
            → post { decl with params := ps', value := .code c' } ctx s'⦄
      decl.applyOwnedness values
      ⦃post⦄ := by
  have hc := CompilerM.triple_conj (goCode_lctx values c) (goCode_rrx' values c)
  unfold Decl.applyOwnedness
  simp only [hv]
  have hps := fun hn => updateParams_lctx values decl.params hn
  vcgen
  · rename_i hr _ _ _ _ q hq; exact hr q hq
  · rename_i hn hd hp _ s₁ hu; exact hp.of_upout hu hd
  · rename_i _ _ hp _ _ _; exact hp.norc
  · rename_i h s₁ hu s' ho hrr; exact h _ _ _ _ hu ho hrr
  · rename_i hn _ _ _; exact hn

theorem core_lctx
    (decl : Decl .impure) (c : Code .impure) (hv : decl.value = .code c)
    (post : Decl .impure → RAssn)
    : ⦃fun r ctx s =>
      LPre c s ∧ ∀ c' s', LOut c c' s s' → post { decl with value := .code c' } r ctx s'⦄
      decl.insertResetReuseCore
      ⦃post; fun _ => True⦄ := by
  unfold Decl.insertResetReuseCore
  rw [hv]
  have hc := insertResetReuse_lctx c
  have hcol
      : ∀ (hrc : Code.NoRC c) (post : Unit × Lean.PersistentHashSet FVarId → CompilerM.Assn),
        ⦃fun ctx s => ∀ p, post p ctx s⦄
        (Decl.insertResetReuseCore.collectResets c ∅ : CompilerM _)
        ⦃post⦄ := fun hrc post =>
    ⟨fun ctx s h =>
      (StateTCompilerM.run_triple _ ∅ (collectResets_spec c hrc (fun u st => post (u, st)))).le_wp
        ctx s (fun st' => h _)⟩
  rw [DeclValue.mapCodeM_code]
  vcgen [Spec.withReader_ReaderT]
  all_goals
    first
    | assumption
    | exact ‹LPre c _›.norc
    | (rename_i hp h _ _ _ _ _ ho; exact h _ _ ho)
    | (rename_i hp h _ _ _ ho; exact h _ _ ho)

theorem core_lctx' (d : Decl .impure) (ctx : Context) (post : Decl .impure → CompilerM.Assn)
    : ⦃fun c s =>
      (∃ c₀, d.value = .code c₀ ∧ LPre c₀ s)
        ∧ ∀ c₀ c' s', d.value = .code c₀ → LOut c₀ c' s s' → post { d with value := .code c' } c s'⦄
      (Decl.insertResetReuseCore d ctx : CompilerM _)
      ⦃post; fun _ => True⦄ := by
  refine ⟨fun c s h => ?_⟩
  obtain ⟨⟨c₀, hv, hp⟩, hpost⟩ := h
  exact (readerT_run_triple _ ctx (core_lctx d c₀ hv fun d' _ => post d')).le_wp c s
    ⟨hp, fun c' s' ho => hpost c₀ c' s' hv ho⟩

theorem applyOwnedness_extern
    (decl : Decl .impure) (e : ExternAttrData) (hv : decl.value = .extern e)
    (values : Std.HashMap FVarId Ownedness) (post : Decl .impure → CompilerM.Assn)
    : ⦃post decl⦄ decl.applyOwnedness values ⦃post⦄ := by
  unfold Decl.applyOwnedness
  simp only [hv]
  vcgen with finish

theorem core_extern
    (decl : Decl .impure) (e : ExternAttrData) (hv : decl.value = .extern e)
    (post : Decl .impure → RAssn)
    : ⦃fun r ctx s => post { decl with value := .extern e } r ctx s⦄
      decl.insertResetReuseCore
      ⦃post⦄ := by
  unfold Decl.insertResetReuseCore
  rw [hv, DeclValue.mapCodeM_extern]
  vcgen with finish

/-! ## Declarations -/

/-- The local context facts that `Decl.insertResetReuse` needs of its input `d` in `s`. -/
structure DPreL (d : Decl .impure) (s : CompilerM.State) : Prop where
  inl : Decl.InLCtx s.lctx d
  fresh : NGenFresh s.ngen d

/--
`Decl.insertResetReuse` turning `d` in `s` into `d'` in `s'`: `d'` is recorded in the local context,
only the entries of the variables of `d` and of generated variables changed, and the variables of
`d'` are those of `d` and generated variables.
-/
structure DOutL (d d' : Decl .impure) (s s' : CompilerM.State) : Prop where
  inl : Decl.InLCtx s'.lctx d'
  fr : LCtxFrame (fun x => x ∈ Decl.vars d ∨ GenRange s.ngen s'.ngen x) s.lctx s'.lctx
  ngle : NGLe s.ngen s'.ngen
  vars : ∀ x ∈ Decl.vars d', x ∈ Decl.vars d ∨ GenRange s.ngen s'.ngen x
  st : StoreEq s s'

theorem Decl.vars_code {d : Decl .impure} {c : Code .impure} (hv : d.value = .code c)
    : Decl.vars d = Decl.paramIds d ++ Code.binders c := by
  unfold Decl.vars; rw [hv]

theorem DPreL.lpre
    {d : Decl .impure} {c : Code .impure} {s : CompilerM.State}
    (h : DPreL d s) (hv : d.value = .code c) (hu : Decl.UniqueBinders d) (hrc : Code.NoRC c)
    : LPre c s := by
  unfold Decl.UniqueBinders at hu
  rw [hv] at hu
  exact ⟨
    ((Decl.inLCtx_code hv).1 h.inl).2,
    (List.nodup_append.1 hu).2.1,
    fun x hx => h.fresh x (by rw [Decl.vars_code hv]; exact List.mem_append_right _ hx),
    hrc
  ⟩

theorem DOutL.of_code
    {d : Decl .impure} {c c' : Code .impure} {ps' : Array (Param .impure)}
    {s s₁ s₂ : CompilerM.State} (hv : d.value = .code c) (hu : Decl.UniqueBinders d)
    (hp : DPreL d s) (hup : UPOut d.params.toList ps'.toList s s₁) (ho : LOut c c' s₁ s₂)
    : DOutL d { d with params := ps', value := .code c' } s s₂ := by
  unfold Decl.UniqueBinders at hu
  rw [hv] at hu
  have hP := listRel_borrowEq_ids hup.rel
  have l₁ : NGLe s.ngen s₁.ngen := hup.ngen ▸ NGLe.refl _
  have hfr : NGFresh s.ngen (Decl.vars d) := fun x hx => hp.fresh x hx
  have hpar
      : ∀ x ∈ Decl.paramIds d, ¬(x ∈ Code.binders c ∨ GenRange s₁.ngen s₂.ngen x) := fun x hx h =>
    h.elim
      (fun hb => (List.nodup_append.1 hu).2.2 x hx x hb rfl)
      (hfr.not_genRange l₁ (by rw [Decl.vars_code hv]; exact List.mem_append_left _ hx))
  refine ⟨
    (Decl.inLCtx_code (c := c') rfl).2 ⟨fun q hq => ?_, ho.inl⟩,
    hup.fr.trans' ho.fr (fun x hx => ?_) (fun x hx => ?_),
    l₁.trans ho.ngle,
    fun x hx => ?_,
    hup.sfr.trans ho.st
  ⟩
  · have hq' : q.fvarId ∈ Decl.paramIds d := by
      unfold Decl.paramIds; rw [← hP]; exact List.mem_map_of_mem hq
    rw [ho.fr.params _ (hpar _ hq'), ho.fr.lets _ (hpar _ hq'), hup.lets]
    refine ⟨hup.recd q hq, ?_⟩
    obtain ⟨q₀, hq₀, he⟩ := List.mem_map.1 hq'
    rw [← he]
    exact (((Decl.inLCtx_code hv).1 hp.inl).1 q₀ hq₀).2
  · exact .inl (by rw [Decl.vars_code hv]; exact List.mem_append_left _ hx)
  · rcases hx with hx | hx
    · exact .inl (by rw [Decl.vars_code hv]; exact List.mem_append_right _ hx)
    · exact .inr (GenRange.of_le l₁ (Nat.le_refl _) hx)
  · rw [Decl.vars_code (c := c') rfl] at hx
    rw [Decl.vars_code hv]
    rcases List.mem_append.1 hx with hx | hx
    · grind [Decl.paramIds]
    · rcases ho.fp.genRange hx with hx | hx
      · exact .inl (List.mem_append_right _ hx)
      · exact .inr (GenRange.of_le l₁ (Nat.le_refl _) hx)

theorem DOutL.refl {d : Decl .impure} {s : CompilerM.State} (hp : DPreL d s) : DOutL d d s s :=
  ⟨hp.inl, LCtxFrame.refl _ _, NGLe.refl _, fun _ hx => .inl hx, StoreEq.refl _⟩

theorem DOutL.extern
    {d : Decl .impure} {e : ExternAttrData} {s : CompilerM.State}
    (hv : d.value = .extern e) (hp : DPreL d s)
    : DOutL d { d with value := .extern e } s s := by
  have : ({ d with value := .extern e } : Decl .impure) = d := by cases d; simp_all
  rw [this]
  exact DOutL.refl hp

theorem decl_lctx
    (decl : Decl .impure) (hwf : Decl.WF decl) (hpre : Decl.PreRC decl)
    (post : Decl .impure → CompilerM.Assn)
    : ⦃fun c s => DPreL decl s ∧ ∀ d' s', DOutL decl d' s s' → post d' c s'⦄
      LCNF.Decl.insertResetReuse decl
      ⦃post; fun _ => True⦄ := by
  have hcore := core_lctx'
  unfold LCNF.Decl.insertResetReuse
  rcases hv : decl.value with c | e
  · have hu := hwf.uniqueBinders
    have hrc : Code.NoRC c := by have := Decl.preRC_iff.1 hpre; rw [hv] at this; exact this.1
    have hao := fun values post => applyOwnedness_lctx decl c hv values post
    have hu' := hu
    unfold Decl.UniqueBinders at hu'
    rw [hv] at hu'
    have hd : ∀ x ∈ decl.params.toList.map (·.fvarId), x ∉ Code.binders c := fun x hx hb =>
      (List.nodup_append.1 hu').2.2 x hx x hb rfl
    vcgen
    · exact hpre
    · rename_i hp _ _ q hq; exact (((Decl.inLCtx_code hv).1 hp.inl).1 q hq).1
    · exact (List.nodup_append.1 hu').1
    · rename_i x hx; exact hd x hx
    · rename_i hp _ _; exact hp.lpre hv hu hrc
    · rename_i hp h _ ps' c₁ s₁ s₂ hup ho _
      exact ⟨c₁, rfl, ho.toPre ((hp.lpre hv hu hrc).of_upout hup hd)⟩
    · rename_i hp h _ ps' c₁ s₁ s₂ hup ho _ c₁' c₂ s₃ he ho₂
      cases he
      exact ⟨c₂, rfl, ho₂.toPre (ho.toPre ((hp.lpre hv hu hrc).of_upout hup hd))⟩
    · rename_i hp h _ ps' c₁ s₁ s₂ hup ho _ c₁' c₂ s₃ he ho₂ c₂' c₃ s₄ he₂ ho₃
      cases he
      cases he₂
      exact h _ _ (DOutL.of_code hv hu hp hup ((ho.trans ho₂).trans ho₃))
    · rename_i hp h _; exact h _ _ (DOutL.refl hp)
  · have hao := fun values post => applyOwnedness_extern decl e hv values post
    have hce
        : ∀ (d : Decl .impure),
          d.value = .extern e
            → ∀ ctx (post : Decl .impure → CompilerM.Assn),
              ⦃fun c s => post { d with value := .extern e } c s⦄
              (Decl.insertResetReuseCore d ctx : CompilerM _)
              ⦃post⦄ := fun d he ctx post =>
      readerT_run_triple _ ctx (core_extern d e he fun d' _ => post d')
    have hce₁ := hce decl hv
    have hce₂ := hce { decl with value := .extern e } rfl
    clear hce hcore
    vcgen
    · exact hpre
    · rename_i hp h _; exact h _ _ (DOutL.extern hv hp)
    · rename_i hp h _; exact h _ _ (DOutL.refl hp)

/-! ## The pass -/

/-- The facts of the pass turning the declarations `ds` in `s` into `ds'` in `s'`. -/
structure PassOutL (ds ds' : List (Decl .impure)) (s s' : CompilerM.State) : Prop where
  vars
    : AlphaEqv.ListRel
      (fun d d' => ∀ x ∈ Decl.vars d', x ∈ Decl.vars d ∨ GenRange s.ngen s'.ngen x)
      ds ds'
  inl : ∀ d' ∈ ds', Decl.InLCtx s'.lctx d'
  fr : LCtxFrame (fun x => (∃ d ∈ ds, x ∈ Decl.vars d) ∨ GenRange s.ngen s'.ngen x) s.lctx s'.lctx
  ngle : NGLe s.ngen s'.ngen
  disj : (ds'.map Decl.vars).Pairwise fun xs ys => ∀ x ∈ xs, x ∉ ys
  st : StoreEq s s'

/-- A step on another declaration `d` keeps `DPreL` of `d₂`. -/
theorem DPreL.step
    {d d' d₂ : Decl .impure} {s s₁ : CompilerM.State}
    (hp : DPreL d₂ s) (ho : DOutL d d' s s₁) (hd : ∀ x ∈ Decl.vars d, x ∉ Decl.vars d₂)
    : DPreL d₂ s₁ := ⟨
  Decl.InLCtx.frame ho.fr
    (fun x hx h => h.elim (fun h' => hd x h' hx) (NGenFresh.not_genRange hp.fresh (NGLe.refl _) hx))
    hp.inl,
  NGenFresh.mono hp.fresh ho.ngle
⟩

theorem pass_list_lctx
    (ds : List (Decl .impure))
    (hds : ∀ d ∈ ds, Decl.WF d ∧ Decl.PreRC d)
    (hdisj : (ds.map Decl.vars).Pairwise fun xs ys => ∀ x ∈ xs, x ∉ ys)
    (post : List (Decl .impure) → CompilerM.Assn)
    : ⦃fun c s => (∀ d ∈ ds, DPreL d s) ∧ ∀ ds' s', PassOutL ds ds' s s' → post ds' c s'⦄
      ds.mapM (fun decl => do checkSystem "LCNF compiler"; LCNF.Decl.insertResetReuse decl)
      ⦃post; fun _ => True⦄ := by
  have hgen :=
    perDecl_list_lctx_gen LCNF.Decl.insertResetReuse (fun _ => True)
      (fun _ => True) DPreL StoreEq
      (fun d d' g₁ g₂ => ∀ x ∈ Decl.vars d', x ∈ Decl.vars d ∨ GenRange g₁ g₂ x)
      (fun d₁ d₂ => ∀ x ∈ Decl.vars d₁, x ∉ Decl.vars d₂)
      StoreEq.refl (fun _ _ _ h₁ h₂ => h₁.trans h₂)
      (fun _ _ _ _ _ _ h hl₁ hl₂ x hx => (h x hx).imp id (GenRange.of_le hl₁ hl₂.2))
      (fun _ _ _ _ _ hd hpre _ hng hfr _ => ⟨
        Decl.InLCtx.frame hfr
          (fun x hx h => h.elim (fun h' => hd x h' hx) (NGenFresh.not_genRange hpre.fresh (NGLe.refl _) hx))
          hpre.inl,
        NGenFresh.mono hpre.fresh hng⟩)
      (fun _ _ _ _ _ _ hd hp₁ hps _ _ hl₁ _ hr x hx h => by
        rcases h with ⟨d₃, hd₃, hx₃⟩ | hgr
        · rcases hr x hx with hx | hx
          · exact hd d₃ hd₃ x hx hx₃
          · exact NGenFresh.not_genRange (hps d₃ hd₃).fresh (NGLe.refl _) hx₃ hx
        · rcases hr x hx with hx | hx
          · exact NGenFresh.not_genRange hp₁.fresh hl₁ hx hgr
          · exact GenRange.disj (Nat.le_refl _) hx hgr)
      (fun _ _ _ _ _ _ _ hd hp₁ hp₂ hl₁ _ hr₁ hr₂ x hx hy => by
        rcases hr₁ x hx with hx | hx <;> rcases hr₂ x hy with hy | hy
        · exact hd x hx hy
        · exact NGenFresh.not_genRange hp₁.fresh hl₁ hx hy
        · exact NGenFresh.not_genRange hp₂.fresh (NGLe.refl _) hy hx
        · exact GenRange.disj (Nat.le_refl _) hx hy)
      ds
      (fun d hd post' => ⟨fun c s ⟨_, hp, hpost⟩ =>
        (decl_lctx d (hds d hd).1 (hds d hd).2 post').le_wp c s ⟨hp, fun d' s' ho =>
          hpost d' s' trivial ho.st ho.ngle ho.fr ho.vars ho.inl⟩⟩)
      (List.pairwise_map.1 hdisj) post
  exact ⟨fun c s ⟨hp, hpost⟩ =>
    hgen.le_wp c s ⟨trivial, hp, fun ds' s' ho =>
      hpost ds' s' ⟨ho.rel, ho.inl, ho.fr, ho.ngle, ho.disj, ho.srel⟩⟩⟩

theorem pass_array_lctx
    (decls : Array (Decl .impure)) (hds : ∀ d ∈ decls, Decl.WF d ∧ Decl.PreRC d)
    (hdisj : (decls.toList.map Decl.vars).Pairwise (fun xs ys => ∀ x ∈ xs, x ∉ ys))
    (post : Array (Decl .impure) → CompilerM.Assn)
    : ⦃fun c s =>
      (∀ d ∈ decls, DPreL d s) ∧ ∀ ds' s', PassOutL decls.toList ds'.toList s s' → post ds' c s'⦄
      decls.mapM (fun decl => do checkSystem "LCNF compiler"; LCNF.Decl.insertResetReuse decl)
      ⦃post; fun _ => True⦄ := by
  have :=
    pass_list_lctx decls.toList
      (fun d hd => hds d (Array.mem_toList_iff.1 hd))
      hdisj
      (fun ds => post ds.toArray)
  rw [Array.mapM_eq_mapM_toList]
  vcgen
  · rename_i hp _ d hd; exact hp d (Array.mem_toList_iff.1 hd)
  · rename_i h ds' s' ho; exact h _ _ (by simpa using ho)

/-- `insertResetReuse` on input without resets: the local context facts of the output. -/
theorem resetReuse_run_lctx
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : insertResetReuse.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hpre : ∀ decl ∈ decls, Decl.PreRC decl) (hvars : ExplicitBoxingSpec.VarsDisjoint decls)
    (hs : ∀ decl ∈ decls, DPreL decl s)
    : PassOutL decls.toList decls'.toList s s' := by
  have ht : ⦃fun _ s₀ => s₀ = s⦄
      insertResetReuse.run decls
      ⦃fun r _ s'' => PassOutL decls.toList r.toList s s''; fun _ => True⦄ := by
    unfold LCNF.insertResetReuse
    rw [Pass.mkPerDeclaration_run]
    refine ⟨fun c s₀ h₀ => ?_⟩
    subst h₀
    exact (pass_array_lctx decls
      (fun d hd => ⟨hwf.decls d hd, hpre d hd⟩)
      hvars
      (fun r _ s'' => PassOutL decls.toList r.toList s₀ s'')).le_wp c s₀ ⟨hs, fun _ _ ho => ho⟩
  have := CompilerM.triple_iff.1 ht ctx s rfl
  rw [h] at this
  exact this

end Lean.Compiler.LCNF.ResetReuseSpec

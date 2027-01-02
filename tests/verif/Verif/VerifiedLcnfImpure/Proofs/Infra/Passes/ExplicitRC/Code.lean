module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Dead
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetCtx
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Let
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetOk
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Jmp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Cases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Params
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Jp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Equiv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.InsLive
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Dead
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The output of `explicitRc` on a function body is RC-typed. -/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

theorem CtxInv.ofJpCtx
    {R : FVarId → Prop} {ctx : Context} {K : KCtx} (h : CtxInv R ctx K) (j : FVarId) (Lj : LiveVars)
    : CtxInv R (jpCtx ctx j Lj) K :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩

theorem alts_resetTarget_mem {y : FVarId}
    : ∀ {alts : List (Alt .impure)} {a : Alt .impure},
      a ∈ alts → Code.ResetTarget a.getCode y → Alts.ResetTarget alts y
  | b :: alts, a, ha, h => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · cases a <;> exact .inl h
    · cases b <;> exact .inr (alts_resetTarget_mem ha' h)

theorem treeMap_get!_congr
    {α : Type} [Inhabited α]
    {t t' : FVarIdMap.Tree α} {y : FVarId} (h : Std.TreeMap.get? t' y = Std.TreeMap.get? t y)
    : Std.TreeMap.get! t' y = Std.TreeMap.get! t y := by
  simp only [Std.TreeMap.get!_eq_getElem!, Std.TreeMap.getElem!_eq_get!_getElem?,
    ← Std.TreeMap.get?_eq_getElem?, h]

theorem InfoOk.ofLetCtx
    {ctx : Context} {K : KCtx} (h : InfoOk ctx K)
    {decl : LetDecl .impure} (hx : K decl.fvarId = none)
    : InfoOk (letCtx ctx decl) K := fun y i hy => by
  have h' := FVarIdMap.get?_insert ctx.varMap decl.fvarId y (letVI ctx decl)
  simp only [ne_of_some hx hy, ite_false] at h'
  have : (letCtx ctx decl).varMap.get! y = ctx.varMap.get! y := by
    rw [letCtx_eq, Context.addDerivedLetDecl_varMap]
    exact treeMap_get!_congr h'
  rw [this]
  exact h y i hy

theorem ctxOf_nonPtr
    {K : KCtx} {X B : FVarId → Prop} {n : FVarId → Nat} {pa : FVarId → List FVarId} {y : FVarId}
    (h : K.NonPtr y)
    : (ctxOf K X B n pa).NonPtr y := by
  obtain ⟨i, hi, hk, hob, hig⟩ := h
  exact ⟨⟨.nonref, i.ty, i.ctor?⟩, by simp [ctxOf, hi, hk], rfl, hob, hig⟩

theorem deadEnd_borrowedValue
    {S : Sigs} {sp : Name → Array (Param .impure)} (hS : SigOk S sp)
    {Γ : RcCtx} {L : LiveVars} {x : FVarId} {f : Name} {as : Array (Arg .impure)} {h}
    (hd : LetValue.DeadEnd S Γ (.fap f as h))
    : LetValue.DeadEnd S Γ (borrowedValue L x (.fap f as h)) := by
  rcases borrowedValue_fap L x f as h with ⟨-, he⟩ | ⟨-, -, fB, hm, he⟩ <;> rw [he]
  · exact hd
  obtain ⟨ps, i, p, a, hps, hp, hpt, ha, hn⟩ := hd
  obtain ⟨psB, hpsB, hmap⟩ := hS.borrowed f fB hm ps hps
  have hi := congrArg (·[i]?) hmap
  simp only [List.getElem?_map, Array.getElem?_toList, hp, Option.map_some] at hi
  obtain ⟨pB, hpB, hpBe⟩ := Option.map_eq_some_iff.1 hi
  simp only [Prod.mk.injEq] at hpBe
  exact ⟨psB, i, pB, a, hpsB, hpB, hpBe.2.trans hpt, ha, hn⟩

/--
A `let` that fails at runtime: the structural induction gives the facts about the live
variables, and the output is the `let`, after increments of the arguments of a call.
-/
theorem let_dead_ok_deadInv
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx : Context} {K : KCtx} {E : FVarId → Prop}
    {JK : JPreCtx} {J : RcJCtx} (hS : SigOk S sp) (h : CtxInv R ctx K) (hK : KOk K)
    (hDI : DeadInv ctx K ctx K JK) (hJL : JLOf ctx JK)
    {decl : LetDecl .impure} {k : Code .impure}
    (hpre : Code.RcPre S R retTy rl? JK K E (.let decl k)) (hde : LetValue.DeadEnd S K.toRc decl.value)
    : CodeOk S retTy rl? ctx K E JK J (.let decl k) (codeF sp jpp ctx (.let decl k)).1
      (codeF sp jpp ctx (.let decl k)).2 := by
  obtain ⟨hdl, hdj⟩ := codeF_dead sp h jpp (.let decl k) ctx hpre hDI
  refine ⟨codeF_live sp jpp _ _ hpre hJL, LOk.ofDead h hK hdl, hdj, ?_⟩
  have hx : K decl.fvarId = none := hpre.1
  have hv := hpre.2.1
  have hinfo := h.infoOk.ofLetCtx (decl := decl) hx
  rw [codeF]
  dsimp only
  obtain ⟨x, bn, ty, v⟩ := decl
  generalize codeF sp jpp (letCtx ctx ⟨x, bn, ty, v⟩) k = r
  obtain ⟨k', Lk⟩ := r
  generalize letCtx ctx ⟨x, bn, ty, v⟩ = ctx' at hinfo ⊢
  cases v with
  | oproj i y hh => exact .deadEnd (ctxOf_nonPtr (KCtx.toRc_nonPtr.1 hde))
  | reset n y hh => exact .deadEnd (ctxOf_nonPtr (KCtx.toRc_nonPtr.1 hde))
  | fap f as hh =>
    have hne : as ≠ #[] := by
      obtain ⟨_, _, _, _, _, _, _, ha, -⟩ := hde
      rintro rfl
      simp at ha
    have hlive := args_live hv hne
    simp only [letCodeF, letLiveF, useLetValueF]
    refine rc_incs hinfo hK (fun y hy hp => ?_) (.deadEnd ?_)
    · obtain ⟨i, hi, hnt⟩ := hlive y hy
      have hyx := ne_of_some hx hi
      refine ⟨i, hi, hnt, fun _ => ?_, .inl (hK.possRef y i hi ((hinfo y i hi).possRef.1 hp))⟩
      by_cases hb : ((useArgsF ctx' as Lk).erase x).borrows.contains y = true
      · exact .inl hb
      · refine .inr ?_
        rw [ownCount_eq (by rw [erase_vars, useArgsF_vars]; exact ⟨hyx, .inl hy⟩)
          (by simpa using hb)]
        omega
    · exact (deadEnd_borrowedValue hS hde).mono fun _ hy => ctxOf_nonPtr (KCtx.toRc_nonPtr.1 hy)
  | _ => first | exact hv.elim | simp [LetValue.DeadEnd] at hde

theorem let_dead_ok
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx : Context} {K : KCtx} {E : FVarId → Prop}
    {JK : JPreCtx} {J : RcJCtx} (hS : SigOk S sp) (h : CtxInv R ctx K) (hK : KOk K)
    (hJ : JInv ctx K E JK J jpp) (hJL : JLOf ctx JK)
    {decl : LetDecl .impure} {k : Code .impure}
    (hpre : Code.RcPre S R retTy rl? JK K E (.let decl k)) (hde : LetValue.DeadEnd S K.toRc decl.value)
    : CodeOk S retTy rl? ctx K E JK J (.let decl k) (codeF sp jpp ctx (.let decl k)).1
      (codeF sp jpp ctx (.let decl k)).2 :=
  let_dead_ok_deadInv hS h hK (DeadInv.ofCtxInv h hJ) hJL hpre hde

private theorem Code.RcInsLive.notValBinder {JL : FVarId → FVarId → Prop} {B : FVarId → Prop}
    {pId : FVarId} {c c' : Code .impure} (h : Code.RcInsLive JL B c c')
    : Code.NotValBinder pId c → Code.NotValBinder pId c' := by
  induction h using
    Code.RcInsLive.rec
      (motive_2 := fun _ _ as as' _ => Alts.NotValBinder pId as → Alts.NotValBinder pId as')
  case jp hids _ _ ihb ihk =>
    rintro ⟨hnp, hb, hk⟩
    exact ⟨by rwa [hids], ihb hb, ihk hk⟩
  all_goals grind [Code.NotValBinder, Alts.NotValBinder]

private theorem KCtx.isRef_or_nonPtr_of_refine {K : KCtx} {d : FVarId} {info : CtorInfo}
    {parent : FVarId} (hnt : ∀ i, K d = some i → i.kind ≠ .token)
    (h : (K.refine d info).IsRef parent ∨ (K.refine d info).NonPtr parent)
    : K.IsRef parent ∨ K.NonPtr parent := by
  by_cases hpd : parent = d
  · subst hpd
    unfold KCtx.refine at h
    cases hk : K parent with
    | none => simp [hk, KCtx.IsRef, KCtx.NonPtr] at h
    | some ip =>
      simp only [hk] at h
      cases hki : ip.kind with
      | obj => exact .inl ⟨ip, hk, .inl hki⟩
      | persistent => exact .inl ⟨ip, hk, .inr hki⟩
      | nonref =>
        simp only [hki, KCtx.IsRef, KCtx.NonPtr] at h
        rcases h with ⟨i0, hi0, h1 | h1⟩ | ⟨i0, hi0, h1, h2, h3⟩
        · rw [hk] at hi0; cases hi0; rw [hki] at h1; cases h1
        · rw [hk] at hi0; cases hi0; rw [hki] at h1; cases h1
        · rw [hk] at hi0; cases hi0; exact .inr ⟨ip, hk, hki, h2, h3⟩
      | token => exact absurd hki (hnt ip hk)
  · rcases h with ⟨ip, hip, hki⟩ | ⟨ip, hip, h1, h2, h3⟩
    · rw [KCtx.refine_ne _ hpd] at hip; exact .inl ⟨ip, hip, hki⟩
    · rw [KCtx.refine_ne _ hpd] at hip; exact .inr ⟨ip, hip, h1, h2, h3⟩

private theorem alt_join_parent_ok
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx ctx_a : Context} {K K_a : KCtx}
    {JK : JPreCtx} {J : RcJCtx}
    {j : FVarId} {p : Param .impure} {parent : FVarId} {b : Code .impure} {Lj : LiveVars}
    {backs : FVarId → List FVarId}
    (hS : SigOk S sp) (hK : KOk K) (h_a : CtxInv R ctx_a K_a) (hK_a : KOk K_a)
    (hDI_a : DeadInv ctx_a K_a ctx_a K_a (JK.set j (jpPre JK #[p] b)))
    (hJL_a : JLOf ctx_a (JK.set j (jpPre JK #[p] b)))
    (hJscope_a : ∀ {j' jp' Lj' z}, (JK.set j (jpPre JK #[p] b)) j' = some jp'
      → ctx_a.jpLiveVarMap.get? j' = some Lj' → Lj'.Mem z → (K_a z).isSome)
    (hsub_a : KSub K K_a)
    (hD_a : ctx_a.derivedValMap = ctx.derivedValMap)
    (hU_a : ctx_a.unconditionalBorrows = ctx.unconditionalBorrows)
    (hLj_a : ctx_a.jpLiveVarMap.get? j = some Lj)
    (hparD : parent ∈ ctx.derivedValMap)
    (hbf : BodyFacts ctx K Lj)
    (hlive : ∀ x, Lj.vars.contains x = true ↔ (jpPre JK #[p] b).live x)
    (hLj_par : Lj.Mem parent)
    (hpar_case : (K.IsRef parent ∧ backs = fun x => if x = p.fvarId then [parent] else [])
      ∨ (K.NonPtr parent ∧ backs = fun _ => []))
    {d : LetDecl .impure} {idx : Nat} {hh : Purity.impure = .impure}
    (hdv : d.value = .oproj idx parent hh)
    (hR_d : ¬ R d.fvarId)
    (hpa : Code.RcPre S R retTy rl? (JK.set j (jpPre JK #[p] b)) K_a (fun _ => False)
      (.let d (.jmp j #[.fvar d.fvarId])))
    : let p' : Param .impure := { p with borrow := true }
      let jpp' : FVarId → Array (Param .impure) := fun x => if x == j then #[p'] else jpp x
      let Jk : RcJCtx := fun i =>
        if i = j then some ⟨#[p'], canon K (fun _ => False) Lj ctx.derivedValMap, backs⟩ else J i
      CodeOk S retTy rl? ctx_a K_a (fun _ => False) (JK.set j (jpPre JK #[p] b)) Jk
        (.let d (.jmp j #[.fvar d.fvarId]))
        (codeF sp jpp' ctx_a (.let d (.jmp j #[.fvar d.fvarId]))).1
        (codeF sp jpp' ctx_a (.let d (.jmp j #[.fvar d.fvarId]))).2 := by
  intro p' jpp' Jk
  by_cases hde : LetValue.DeadEnd S K_a.toRc d.value
  · exact let_dead_ok_deadInv hS h_a hK_a hDI_a hJL_a hpa hde
  · have hpar_ref : K.IsRef parent ∧ backs = fun x => if x = p.fvarId then [parent] else [] := by
      rcases hpar_case with h1 | ⟨⟨ip, hip, hk, hob, hig⟩, -⟩
      · exact h1
      · exfalso
        obtain ⟨ip', hip', hty', -, hki', -⟩ := hsub_a parent ip hip
        have hk' : ip'.kind = .nonref := by
          rcases hki' with h1 | h1
          · exact h1.trans hk
          · exact h1.1
        apply hde
        rw [hdv]
        exact KCtx.toRc_nonPtr.2 ⟨ip', hip', hk', hty' ▸ hob, hty' ▸ hig⟩
    obtain ⟨-, hbacks_eq⟩ := hpar_ref
    have hx : K_a d.fvarId = none := hpa.1
    have hv := hpa.2.1
    have hf := CtxInv.letCtx (decl := d) h_a hK_a hx hv hS.builtins hde
    refine let_ok_scope hS h_a hK_a hJscope_a (fun _ h => h.elim)
      (fun y hy => by
        rcases hy with ⟨n, hh', hreset⟩ | hy
        · rw [hdv] at hreset; cases hreset
        · cases hy)
      hpa hde ?_
    have hjpre := hpa.2.2.2.2
    obtain ⟨jp0, hjp0, hsz0, hfit0, hlive0, -⟩ := hjpre
    simp only [JPreCtx.set, ite_true, Option.some.injEq] at hjp0
    subst hjp0
    let ctx' := letCtx ctx_a d
    let K' := letK R K_a d.fvarId d.type d.value
    have hK_x : K d.fvarId = none := by
      cases hkx : K d.fvarId with
      | none => rfl
      | some ix => obtain ⟨ix', hix', -⟩ := hsub_a d.fvarId ix hkx; rw [hx] at hix'; cases hix'
    refine jmp_ok_gen (ps' := #[p']) (backs := backs) hf.1 (hK_a.bindLet hv)
      (by simp [JPreCtx.set]) hsz0 hfit0 hlive0
      (by rw [hf.2.2.2.2.2.1]; exact hLj_a)
      (by simp [Jk])
      (by simp [jpp'])
      rfl rfl hlive hK
      (fun z iz hz => by
        obtain ⟨iz', hiz', hrest⟩ := hsub_a z iz hz
        have hne : z ≠ d.fvarId := ne_of_some hx hiz'
        exact ⟨iz', by rw [KCtx.bind_ne _ _ _ _ _ hne]; exact hiz', hrest⟩)
      hbf.jl
      (fun z hz => by
        obtain ⟨iz, hiz⟩ := Option.isSome_iff_exists.1 hz
        obtain ⟨iz', hiz', -⟩ := hsub_a z iz hiz
        have hne : z ≠ d.fvarId := ne_of_some hx hiz'
        simp only [paOf, hf.2.2.1 z hne, hD_a])
      (fun z hz => by
        rcases hbf.borrowable z hz with hu | ⟨q, hq⟩
        · exact .inl ((hf.2.2.2.2.1 z).2 (.inl (hU_a ▸ hu)))
        · exact .inr ⟨q, hf.2.2.2.2.2.2 q z (hD_a ▸ hq)⟩)
      (fun z hz hu => by
        obtain ⟨iz, hiz⟩ := Option.isSome_iff_exists.1 hz
        obtain ⟨iz', hiz', -⟩ := hsub_a z iz hiz
        have hne : z ≠ d.fvarId := ne_of_some hx hiz'
        rcases (hf.2.2.2.2.1 z).1 hu with hu | ⟨hze, -⟩
        · exact hbf.uc z hz (hU_a ▸ hu)
        · exact absurd hze hne)
      (fun i hi z hpb' ha iz hiz => ?_)
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    have hzx : z = d.fvarId := by
      have ha' : some (Arg.fvar d.fvarId) = some (Arg.fvar z) := ha
      cases ha'; rfl
    subst hzx
    by_cases hpr : d.type.isPossibleRef = true
    · right; right
      have hpar_da : parent ∈ ctx_a.derivedValMap := hD_a ▸ hparD
      have hne_xp : d.fvarId ≠ parent := by
        rintro rfl
        have := (h_a.dm_keys _ hpar_da)
        obtain ⟨ip, hip, -⟩ := this
        rw [hx] at hip; cases hip
      have hrt_x : ctx_a.resetTargets.contains d.fvarId = false := by
        cases hr : ctx_a.resetTargets.contains d.fvarId
        · rfl
        · exact absurd ((h_a.resetTargets d.fvarId).1 hr) hR_d
      have hctx_eq : letCtx ctx_a d
          = (ctx₁Of ctx_a d.fvarId (letVI ctx_a d)).addDerivedValue #[parent] d.fvarId := by
        have hpar_ref_a : K_a.IsRef parent := by
          rw [hdv] at hv hde
          exact hv.2.resolve_right fun hnp => hde (KCtx.toRc_nonPtr.2 hnp)
        obtain ⟨ip_a, hip_a, hki_a⟩ := hpar_ref_a
        obtain ⟨vi_p, hvi_p, hvi_ok⟩ := h_a.vm parent ip_a hip_a
        have hvi_pr : vi_p.isPossibleRef = true :=
          hvi_ok.possRef.2 (by rcases hki_a with h1 | h1 <;> simp [h1])
        rw [letCtx_eq]
        rcases d with ⟨dx, dbn, dty, dv⟩
        dsimp only at hdv hpr hne_xp ⊢
        subst hdv
        unfold Context.addDerivedLetDecl Context.addDerivedLetValue
        simp only [hpr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hvm_p : (ctx₁Of ctx_a dx (letVI ctx_a ⟨dx, dbn, dty, .oproj idx parent hh⟩)).varMap.get? parent
            = some vi_p := by
          simp only [ctx₁Of, FVarIdMap.get?_insert, Ne.symm hne_xp, ↓reduceIte]
          exact hvi_p
        have hfilt : #[parent].filter (fun x =>
              Option.any (·.isPossibleRef)
                ((ctx₁Of ctx_a dx (letVI ctx_a ⟨dx, dbn, dty, .oproj idx parent hh⟩)).varMap.get? x))
            = #[parent] := by
          simp [hvm_p, hvi_pr]
        rw [hfilt]
      obtain ⟨-, hpx, -, -, hcz⟩ :=
        addDerivedValue_derived (ctx₁Of ctx_a d.fvarId (letVI ctx_a d)) #[parent] d.fvarId
          (h_a.not_key hx) (by simp [hne_xp])
      have hpar_x : parentsOf (letCtx ctx_a d).derivedValMap d.fvarId = #[parent] := by
        rw [hctx_eq]; exact hpx
      have hch_x : d.fvarId ∈ childrenOf (letCtx ctx_a d).derivedValMap parent := by
        rw [hctx_eq, hcz parent (Ne.symm hne_xp) d.fvarId]
        exact .inr ⟨rfl, hrt_x, by simp, hpar_da⟩
      have hdead_x : Lj.vars.contains d.fvarId = false := by
        cases hlv : Lj.vars.contains d.fvarId
        · rfl
        · exfalso
          have := hbf.jl.scope d.fvarId (.inl hlv)
          rw [hK_x] at this; cases this
      refine ⟨parent, ?_, hpar_x, hch_x, hLj_par, hdead_x⟩
      simp [hbacks_eq, p']
    · left
      have hpr' : d.type.isPossibleRef = false := Bool.eq_false_iff.2 hpr
      rw [KCtx.bind_self] at hiz
      cases hiz
      simp [hpr']

private theorem cases_join_parent_ok
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx : Context} {K : KCtx} {E : FVarId → Prop}
    {JK : JPreCtx} {J : RcJCtx}
    {j : FVarId} {p : Param .impure} {parent : FVarId} {c : Cases .impure} {b : Code .impure}
    {Lj : LiveVars} {backs : FVarId → List FVarId}
    (hS : SigOk S sp) (h : CtxInv R ctx K) (hK : KOk K) (hJ : JInv ctx K E JK J jpp)
    (hJL : JLOf ctx JK)
    (hparD : parent ∈ ctx.derivedValMap)
    (hbf : BodyFacts ctx K Lj)
    (hlive : ∀ x, Lj.vars.contains x = true ↔ (jpPre JK #[p] b).live x)
    (hLj_par : Lj.Mem parent)
    (hpar_case : (K.IsRef parent ∧ backs = fun x => if x = p.fvarId then [parent] else [])
      ∨ (K.NonPtr parent ∧ backs = fun _ => []))
    (hok : JoinAltsOk (paramsCtx ctx #[p]) j parent c.alts.toList)
    (hpk : Code.RcPre S R retTy rl? (JK.set j (jpPre JK #[p] b)) K (fun _ => False) (.cases c))
    : let p' : Param .impure := { p with borrow := true }
      let jpp' : FVarId → Array (Param .impure) := fun x => if x == j then #[p'] else jpp x
      let Jk : RcJCtx := fun i =>
        if i = j then some ⟨#[p'], canon K (fun _ => False) Lj ctx.derivedValMap, backs⟩ else J i
      CodeOk S retTy rl? (jpCtx ctx j Lj) K (fun _ => False) (JK.set j (jpPre JK #[p] b)) Jk (.cases c)
        (codeF sp jpp' (jpCtx ctx j Lj) (.cases c)).1
        (codeF sp jpp' (jpCtx ctx j Lj) (.cases c)).2 := by
  intro p' jpp' Jk
  rcases c with ⟨tn, rt, discr, ⟨alts⟩⟩
  have hpk' := hpk
  obtain ⟨-, i, hd, hnt, -, halts, -⟩ := hpk'
  have hap := alts_rcPre_mem halts
  have hJ_dum := hJ.insertJp (j := j) (ps := #[p]) hK hbf hlive
  have hDI : DeadInv (jpCtx ctx j Lj) K (jpCtx ctx j Lj) K (JK.set j (jpPre JK #[p] b)) :=
    DeadInv.ofCtxInv (h.ofJpCtx j Lj) hJ_dum
  have hJLk : JLOf (jpCtx ctx j Lj) (JK.set j (jpPre JK #[p] b)) := by
    intro j' y
    rw [jpPre_live]
    simp only [jlOf, jpCtx, jpLive]
    rw [jpMap_get!_insert]
    by_cases hj' : j' = j
    · subst hj'; simp [hlive, jpPre]
    · simp only [hj', ite_false]; exact hJL j' y
  have hrt_pc : (paramsCtx ctx #[p]).resetTargets = ctx.resetTargets := by
    have hpc1 : paramsCtx ctx #[p] = paramCtx ctx p := rfl
    rw [hpc1]; unfold paramCtx; dsimp only; split <;> rfl
  have hres : ∀ alt ∈ alts,
      AltStr sp jpp' (jpCtx ctx j Lj) K (JK.set j (jpPre JK #[p] b)) discr alt
        ∧ AltOk S retTy rl? sp jpp' (jpCtx ctx j Lj) K (fun _ => False)
            (JK.set j (jpPre JK #[p] b)) Jk discr alt := fun alt ha => by
    obtain ⟨d, idx, hh, hac, hdv, hrt_d⟩ := hok alt ha
    have hR_d : ¬ R d.fvarId := by
      rw [hrt_pc] at hrt_d
      intro hR; have := (h.resetTargets d.fvarId).2 hR; rw [hrt_d] at this; cases this
    have hpa := hap alt ha
    match alt, hac, hpa with
    | .ctorAlt info body hh', hac, hpa =>
      simp only [Alt.getCode] at hac
      subst hac
      by_cases hx : i.Excludes info
      · obtain ⟨hdl, hdj⟩ :=
          codeF_dead sp (h.ofJpCtx j Lj) jpp' (.let d (.jmp j #[.fvar d.fvarId]))
            (ctorAltCtx (jpCtx ctx j Lj) discr info) hpa
            (hDI.congr rfl rfl rfl fun _ => refine_isSome)
        exact ⟨
          ⟨
            codeF_live sp jpp' _ _ hpa hJLk,
            LOk.ofDead (h.ofJpCtx j Lj) hK (hdl.congr rfl rfl fun _ => refine_isSome),
            hdj
          ⟩,
          fun hn => absurd hx (hn i hd)
        ⟩
      · have hok_a : AltOk S retTy rl? sp jpp' (jpCtx ctx j Lj) K (fun _ => False)
            (JK.set j (jpPre JK #[p] b)) Jk discr (.ctorAlt info (.let d (.jmp j #[.fvar d.fvarId])) hh') := by
          intro _
          have h_a := (h.ofJpCtx j Lj).refine hd hnt (KInfo.nonref_of_not_excludes hx)
            (KInfo.shape_of_not_excludes hx)
          have hJ_a := hJ_dum.refine (c := info) hd hnt
          exact alt_join_parent_ok (ctx := ctx) hS hK h_a hK.refine
            (DeadInv.ofCtxInv h_a hJ_a) hJLk
            (fun hj' hLj' hz => hJ_a.scope hj' hLj' hz)
            (fun z iz hz => by
              by_cases hzd : z = discr
              · subst hzd
                rw [hd] at hz; cases hz
                cases hki : i.kind with
                | nonref =>
                  exact ⟨i, by simp [KCtx.refine, hd, hki], rfl, Iff.rfl, .inl hki, .inr rfl⟩
                | token => exact absurd hki hnt
                | obj =>
                  refine ⟨{ i with
                    kind := if info.isRef then .obj else .nonref
                    ctor? := i.ctor?.or (some info) },
                    by simp [KCtx.refine, hd, hki, KCtx.set], rfl, Iff.rfl, ?_, ?_⟩
                  · cases info.isRef <;> simp
                  · cases i.ctor? <;> simp
                | persistent =>
                  refine ⟨{ i with
                    kind := if info.isRef then .persistent else .nonref
                    ctor? := i.ctor?.or (some info) },
                    by simp [KCtx.refine, hd, hki, KCtx.set], rfl, Iff.rfl, ?_, ?_⟩
                  · cases info.isRef <;> simp
                  · cases i.ctor? <;> simp
              · exact ⟨iz, by rw [KCtx.refine_ne _ hzd]; exact hz, rfl, Iff.rfl, .inl rfl, .inr rfl⟩)
            rfl rfl (by simp [ctorAltCtx, jpCtx, FVarIdMap.get?_insert])
            hparD hbf hlive hLj_par hpar_case hdv hR_d hpa
        exact ⟨hok_a.str hd hnt (fun _ _ _ he => by cases he; exact hx), hok_a⟩
    | .default body, hac, hpa =>
      simp only [Alt.getCode] at hac
      subst hac
      have hok_a : AltOk S retTy rl? sp jpp' (jpCtx ctx j Lj) K (fun _ => False)
          (JK.set j (jpPre JK #[p] b)) Jk discr (.default (.let d (.jmp j #[.fvar d.fvarId]))) :=
        alt_join_parent_ok (ctx := ctx) hS hK (h.ofJpCtx j Lj) hK hDI hJLk
          (fun hj' hLj' hz => hJ_dum.scope hj' hLj' hz)
          (fun z iz hz => ⟨iz, hz, rfl, Iff.rfl, .inl rfl, .inr rfl⟩)
          rfl rfl (by simp [jpCtx, FVarIdMap.get?_insert])
          hparD hbf hlive hLj_par hpar_case hdv hR_d hpa
      exact ⟨hok_a.str hd hnt (fun _ _ _ he => by cases he), hok_a⟩
    | .alt .., _, hpa => exact hpa.elim
  exact cases_ok (h.ofJpCtx j Lj) hK (fun _ h => h.elim) hpk
    (fun alt ha => (hres alt ha).1) (fun alt ha => (hres alt ha).2)

private theorem allCnt_append (xs ys : List (Arg .impure)) (y : FVarId)
    : allCnt (xs ++ ys) y = allCnt xs y + allCnt ys y := by
  induction xs with
  | nil => simp [allCnt]
  | cons a xs ih => simp [allCnt, ih, Nat.add_assoc]

private theorem allCnt_pos_of_mem {xs : List (Arg .impure)} {y : FVarId} (h : Arg.fvar y ∈ xs)
    : 0 < allCnt xs y := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp only [allCnt, ite_true]; omega
    · have := ih h; simp only [allCnt]; omega

private theorem allCnt_zero_of_not_mem {xs : List (Arg .impure)} {y : FVarId} (h : Arg.fvar y ∉ xs)
    : allCnt xs y = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mem_cons, not_or] at h
    have hne : a ≠ .fvar y := fun e => h.1 e.symm
    simp [allCnt, hne, ih h.2]

private theorem returnValues_ok
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {sp : Name → Array (Param .impure)} {jpp : FVarId → Array (Param .impure)}
    {ctx : Context} {K : KCtx} {E : FVarId → Prop} {JK : JPreCtx} {J : RcJCtx}
    (h : CtxInv R ctx K) (hK : KOk K)
    {args : Array (Arg .impure)} {hh}
    (hpre : Code.RcPre S R retTy rl? JK K E (.returnValues args hh))
    : CodeOk S retTy rl? ctx K E JK J (.returnValues args hh)
        (codeF sp jpp ctx (.returnValues args hh)).1
        (codeF sp jpp ctx (.returnValues args hh)).2 := by
  obtain ⟨rl, objs, t, hrl, hpos, has, hlen, hobjs, it, ht, hnt_t, hsc_t⟩ := hpre
  rw [codeF]
  dsimp only
  let L₀ := addBorrowsF ctx {}
  let L := useArgsF ctx args L₀
  have hL₀ : LOk ctx K L₀ := LOk.addBorrowsF h hK LPre.empty
  have hL₀v : ∀ z, L₀.vars.contains z = false := fun z => by
    simp [L₀, addBorrowsF_vars]
  have hargK : ∀ y, Arg.fvar y ∈ args → ∃ i, K y = some i ∧ i.kind ≠ .token := fun y hy => by
    have hy' : Arg.fvar y ∈ objs ++ [.fvar t] := by rw [← has]; exact Array.mem_toList_iff.2 hy
    rcases List.mem_append.1 hy' with hy' | hy'
    · exact toRc_live (hobjs _ hy').2
    · simp only [List.mem_singleton, Arg.fvar.injEq] at hy'; subst hy'; exact ⟨it, ht, hnt_t⟩
  have hL : LOk ctx K L :=
    LOk.useArgsF h hL₀ (fun y hy => by obtain ⟨i, hi, -⟩ := hargK y hy; simp [hi])
  have hLv : ∀ z, L.vars.contains z = true ↔ Arg.fvar z ∈ args := fun z => by
    simp only [L, useArgsF_vars, hL₀v, Bool.false_eq_true, or_false]
  have hLb_arg : ∀ y, Arg.fvar y ∈ args → L.borrows.contains y = L₀.borrows.contains y := fun y hy => by
    rw [Bool.eq_iff_iff]
    refine ⟨fun h1 => ?_, fun h1 => useArgsF_mono ctx args L₀ y h1⟩
    rcases useArgsF_new ctx args L₀ y h1 with h1 | ⟨-, hsb, -, -⟩
    · exact h1
    · exact absurd hy hsb
  have hkt : it.kind = .nonref := hK.nonref_of_scalar ht (not_isObjTy_of_scalar hsc_t)
  refine ⟨fun z => by rw [hLv]; rfl, hL, fun _ _ _ _ _ hj => hj.elim, ?_⟩
  have hwf₀ : (ctxOf K E (fun z => L₀.borrows.contains z = true) (ownCount L)
      (paOf ctx.derivedValMap)).WF := by
    intro z j n e ps hz hm p hp
    obtain ⟨iz, hiz, -, -⟩ := ctxOf_ty hz
    have hB : L₀.borrows.contains z = true := by
      cases hk : iz.kind with
      | nonref => rw [ctxOf_nonref hiz hk] at hz; cases hz; cases hm
      | persistent => rw [ctxOf_persistent hiz hk] at hz; cases hz; cases hm
      | token => rw [ctxOf_token hiz hk] at hz; split at hz <;> cases hz; cases hm
      | obj =>
        refine Classical.byContradiction fun hB => ?_
        by_cases hn : 0 < ownCount L z
        · rw [ctxOf_owned hiz hk hB hn] at hz; cases hz; cases hm
        · rw [ctxOf_dead hiz hk hB (by omega)] at hz; cases hz
    have hps : ps = paOf ctx.derivedValMap z := by
      cases hk : iz.kind with
      | nonref => rw [ctxOf_nonref hiz hk] at hz; cases hz; cases hm
      | persistent => rw [ctxOf_persistent hiz hk] at hz; cases hz; cases hm
      | token => rw [ctxOf_token hiz hk] at hz; split at hz <;> cases hz; cases hm
      | obj => rw [ctxOf_borrowed hiz hk hB] at hz; cases hz; cases hm; rfl
    subst hps
    have hp' : p ∈ parentsOf ctx.derivedValMap z := by simpa [paOf] using hp
    obtain ⟨jp, hjp, hni, hnt⟩ := h.dm_parents z p (parentsOf_key hp') hp'
    have hpB : L₀.borrows.contains p = true := by
      rcases hL₀.closed z hB p hp' with hv | hb
      · rw [hL₀v] at hv; cases hv
      · exact hb
    obtain ⟨j', hj', hl', hty'⟩ :=
      ctxOf_live (X := E) (B := fun z => L₀.borrows.contains z = true) (n := ownCount L)
        (pa := paOf ctx.derivedValMap) hjp hnt (fun _ => .inl hpB)
    exact ⟨j', hj', hl', by rw [hty'.1]; exact hni⟩
  refine RcTyped.weaken ?_ hwf₀ ?_
  · unfold canon
    refine ctxOf_dropsTo fun z i hz => ⟨fun _ => Iff.rfl, fun hk => ?_⟩
    refine ⟨fun h1 => ⟨useArgsF_mono ctx args L₀ z h1, rfl, rfl⟩,
      fun h1 _ _ => ownCount_of_borrows h1,
      fun h1 h2 hn => ?_,
      fun _ _ => ⟨rfl, fun _ => id⟩⟩
    · exfalso
      by_cases ha : Arg.fvar z ∈ args
      · rw [hLb_arg z ha] at h1; exact h2 h1
      · have hnv : L.vars.contains z = false := Bool.eq_false_iff.2 fun hv => ha ((hLv z).1 hv)
        simp [ownCount, hnv] at hn
  · refine rc_incs h.infoOk hK (fun y hy hp => ?_) ?_
    · obtain ⟨i, hi, hnt⟩ := hargK y hy
      have hvi := h.info hi
      refine ⟨i, hi, hnt, fun hk => ?_, hK.isObj hi (hvi.possRef.1 hp)⟩
      by_cases hB : L₀.borrows.contains y = true
      · exact .inl hB
      · refine .inr ?_
        have hLb : L.borrows.contains y = false := by rw [hLb_arg y hy]; exact Bool.eq_false_iff.2 hB
        rw [ownCount_eq ((hLv y).2 hy) hLb]; omega
    · have hcnt : ∀ y i, K y = some i → i.kind = .obj →
          ownCount L y + incAmt ctx L₀ args (fun _ => true) y = allCnt objs y := by
        intro y i hy hk
        have hyt : y ≠ t := fun e => by subst e; rw [ht] at hy; cases hy; simp [hkt] at hk
        have hall : allCnt args.toList y = allCnt objs y := by
          rw [has, allCnt_append]
          simp [allCnt, Ne.symm hyt]
        by_cases ha : Arg.fvar y ∈ args
        · have hyo : Arg.fvar y ∈ objs := by
            have hy' : Arg.fvar y ∈ objs ++ [.fvar t] := by rw [← has]; exact Array.mem_toList_iff.2 ha
            rcases List.mem_append.1 hy' with hy' | hy'
            · exact hy'
            · simp only [List.mem_singleton, Arg.fvar.injEq] at hy'; exact absurd hy' hyt
          have hpos_y : 0 < allCnt objs y := allCnt_pos_of_mem hyo
          have hp : (ctx.varMap.get! y).isPossibleRef = true := (h.info hy).possRef.2 (by simp [hk])
          have hgnc : getNumConsumptions y args (fun _ => true) = allCnt objs y := by
            rw [getNumConsumptions_all, hall]
          have hbp : isBorrowParamAux y args (fun _ => true) = false := by
            rw [Bool.eq_false_iff]
            intro h'
            obtain ⟨idx, -, -, hf⟩ := (isBorrowParamAux_iff y args (fun _ => true)).1 h'
            simp at hf
          by_cases hB : L₀.borrows.contains y = true
          · have hLb : L.borrows.contains y = true := by rw [hLb_arg y ha]; exact hB
            have hinc : incAmt ctx L₀ args (fun _ => true) y = allCnt objs y := by
              unfold incAmt; rw [ite_eq_left ⟨hp, ha⟩, ite_eq_left (.inr (.inl hB)), hgnc]
            rw [ownCount_of_borrows hLb, hinc, Nat.zero_add]
          · have hLb : L.borrows.contains y = false := by
              rw [hLb_arg y ha]; exact Bool.eq_false_iff.2 hB
            have hinc : incAmt ctx L₀ args (fun _ => true) y = allCnt objs y - 1 := by
              unfold incAmt
              rw [ite_eq_left ⟨hp, ha⟩, ite_eq_right (by simp [hL₀v, hB, hbp]), hgnc]
            rw [ownCount_eq ((hLv y).2 ha) hLb, hinc]
            omega
        · have hyo : Arg.fvar y ∉ objs := fun hm =>
            ha (Array.mem_toList_iff.1 (by rw [has]; exact List.mem_append_left _ hm))
          have hnv : L.vars.contains y = false := Bool.eq_false_iff.2 fun hv => ha ((hLv y).1 hv)
          rw [ownCount_of_not_vars hnv, incAmt_of_not_mem ha, allCnt_zero_of_not_mem hyo]
      have htok : ∀ y i, K y = some i → i.kind = .token →
          ownCount L y + incAmt ctx L₀ args (fun _ => true) y = 0 := by
        intro y i hy hk
        have hna : Arg.fvar y ∉ args := fun ha => by
          obtain ⟨i', hi', hnt⟩ := hargK y ha; rw [hy] at hi'; cases hi'; exact hnt hk
        have hnv : L.vars.contains y = false := Bool.eq_false_iff.2 fun hv => hna ((hLv y).1 hv)
        rw [ownCount_of_not_vars hnv, incAmt_of_not_mem hna]
      have hcon := consumeArgs_ctxOf (K := K) (B := fun z => L₀.borrows.contains z = true)
        (pa := paOf ctx.derivedValMap) objs
        (fun z => E z ∧ incAmt ctx L₀ args (fun _ => true) z = 0)
        (fun z => ownCount L z + incAmt ctx L₀ args (fun _ => true) z)
        fun y hy => by
          have hyo : Arg.fvar y ∈ objs :=
            Classical.byContradiction fun hno => by rw [allCnt_zero_of_not_mem hno] at hy; omega
          obtain ⟨i, hi, hnt⟩ := toRc_live (hobjs _ hyo).2
          refine ⟨i, hi, hnt, fun hk => ?_⟩
          rw [hcnt y i hi hk]
          exact ⟨Nat.le_refl _, .inr hy⟩
      refine RcTyped.returnValues hrl hpos has hlen (fun a ha => ?_)
        (ctxOf_nonref ht hkt) trivial hsc_t hcon ?_
      · rcases Arg.impure_cases a with rfl | ⟨y, rfl⟩
        · trivial
        · obtain ⟨i, hi, hnt⟩ := toRc_live (hobjs _ ha).2
          obtain ⟨j0, hj0, hjo⟩ := (hobjs _ ha).1
          obtain ⟨i', hi', hj0ty⟩ := toRc_some hj0
          rw [hi] at hi'; cases hi'
          obtain ⟨j, hj, -, hjty, -⟩ := ctxOf_live
            (X := fun z => E z ∧ incAmt ctx L₀ args (fun _ => true) z = 0)
            (B := fun z => L₀.borrows.contains z = true)
            (n := fun z => ownCount L z + incAmt ctx L₀ args (fun _ => true) z)
            (pa := paOf ctx.derivedValMap) hi hnt fun hk => by
              rw [hcnt y i hi hk]; exact .inr (allCnt_pos_of_mem ha)
          refine ⟨j, hj, ?_⟩
          unfold Sem.VarInfo.IsObj at hjo ⊢
          rw [hjty, ← hj0ty]; exact hjo
      · refine noOwned_ctxOf fun y i hy hk => ?_
        rcases hk with hk | hk
        · rw [hcnt y i hy hk, Nat.sub_self]
        · rw [htok y i hy hk]; simp

private theorem letValues_ok
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {sp : Name → Array (Param .impure)} {jpp : FVarId → Array (Param .impure)}
    {ctx : Context} {K : KCtx} {E : FVarId → Prop} {JK : JPreCtx} {J : RcJCtx}
    (hS : SigOk S sp) (h : CtxInv R ctx K) (hK : KOk K) (hJ : JInv ctx K E JK J jpp)
    {results : Array (Param .impure)} {f : Name} {args : Array (Arg .impure)} {k : Code .impure} {hh}
    (hpre : Code.RcPre S R retTy rl? JK K E (.letValues results f args k hh))
    (ih : CodeOk S retTy rl? (paramsCtx ctx results) (K.bindParams results.toList)
      (fun _ => False) JK J k
      (codeF sp jpp (paramsCtx ctx results) k).1
      (codeF sp jpp (paramsCtx ctx results) k).2)
    : CodeOk S retTy rl? ctx K E JK J (.letValues results f args k hh)
        (codeF sp jpp ctx (.letValues results f args k hh)).1
        (codeF sp jpp ctx (.letValues results f args k hh)).2 := by
  obtain ⟨hfr, hnd, ⟨rl, hrl, hpos, hts⟩, hbd, hne, ⟨fps, hfps, hsz, hfit, hlive⟩, hk⟩ := hpre
  have hpc : paramsCtx ctx results = results.toList.foldl ExplicitRcModel.paramCtx ctx := by
    unfold paramsCtx; rw [← Array.foldl_toList]
  have hbp := CtxInv.bindParams (R := R) results.toList ctx K hnd (fun p hp => (hfr p hp).1) h hK
  rw [← hpc] at hbp
  obtain ⟨hb', hpf, hKb⟩ := hbp
  have hbf := bodyFacts h hnd (fun p hp => (hfr p hp).1) ih.lok hK
  rw [codeF]
  dsimp only
  generalize hctx' : paramsCtx ctx results = ctx' at ih hb' hpf hbf ⊢
  generalize hK' : K.bindParams results.toList = K' at ih hb' hKb ⊢
  generalize hcodek : codeF sp jpp ctx' k = rk at ih hbf ⊢
  obtain ⟨k', Lrk⟩ := rk
  dsimp only at ih hbf ⊢
  have hLk_eq : (addDecForDeadParamsF ctx' results k' Lrk).2 = eraseAll Lrk results.toList := by
    rw [addDecForDeadParamsF_eq, deadSteps_snd]
  generalize hres_dec : addDecForDeadParamsF ctx' results k' Lrk = r' at hLk_eq ⊢
  obtain ⟨k₁, Lk⟩ := r'
  dsimp only at hLk_eq ⊢
  rw [← hLk_eq] at hbf
  rw [hS.params f fps hfps]
  have hargK : ∀ y, Arg.fvar y ∈ args → ∃ i, K y = some i ∧ i.kind ≠ .token := fun y hy =>
    toRc_live (hlive _ (Array.mem_toList_iff.2 hy))
  have harg_not_res : ∀ y, Arg.fvar y ∈ args → y ∉ results.toList.map (·.fvarId) := fun y hy hm => by
    obtain ⟨i, hi, -⟩ := hargK y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    rw [(hfr p hp).1] at hi; cases hi
  have hnot_res_of_K : ∀ z, (K z).isSome → z ∉ results.toList.map (·.fvarId) := fun z hz hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    rw [(hfr p hp).1] at hz; cases hz
  have hinfo : InfoOk ctx' K := fun y i hy => by
    have hny := hnot_res_of_K y (by simp [hy])
    exact hb'.info (by rw [← hK', KCtx.bindParams_not_mem hny]; exact hy)
  let L := useArgsF ctx' args Lk
  have hLb_arg : ∀ y, Arg.fvar y ∈ args → L.borrows.contains y = Lk.borrows.contains y := fun y hy => by
    rw [Bool.eq_iff_iff]
    refine ⟨fun h1 => ?_, fun h1 => useArgsF_mono ctx' args Lk y h1⟩
    rcases useArgsF_new ctx' args Lk y h1 with h1 | ⟨-, hsb, -, -⟩
    · exact h1
    · exact absurd hy hsb
  have hL_lok : LOk ctx K L := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases hy with hy | hy
      · rcases (useArgsF_vars ctx' args Lk y).1 hy with hy | hy
        · obtain ⟨i, hi, -⟩ := hargK y hy; simp [hi]
        · exact hbf.jl.scope y (.inl hy)
      · rcases useArgsF_new ctx' args Lk y hy with hy | ⟨-, -, ⟨p, hp⟩, -⟩
        · exact hbf.jl.scope y (.inr hy)
        · obtain ⟨iy, hiy, -⟩ := h.dm_keys y (h.dm_child p y ((hpf.children p y).1 hp)).1; simp [hiy]
    · intro y hy p hp
      rcases useArgsF_new ctx' args Lk y hy with hy | ⟨-, -, ⟨q, hq⟩, hpar'⟩
      · exact useArgsF_mem ctx' args Lk p (hbf.jl.closed y hy p (by simpa [paOf] using hp))
      · obtain ⟨iy, hiy, -⟩ := h.dm_keys y (h.dm_child q y ((hpf.children q y).1 hq)).1
        exact hpar' p (by rw [hpf.parents y (hnot_res_of_K y (by simp [hiy]))]; exact hp)
    · intro y hy
      rcases useArgsF_new ctx' args Lk y hy with hy | ⟨-, -, ⟨p, hp⟩, -⟩
      · exact hbf.borrowable y hy
      · exact .inr ⟨p, (hpf.children p y).1 hp⟩
    · intro y hy
      obtain ⟨-, -, iy, hiy, -⟩ := h.uc y hy
      exact useArgsF_mono ctx' args Lk y (hbf.uc y (by simp [hiy]) hy)
    · intro y i hy hu hpr
      exact useArgsF_mono ctx' args Lk y (hbf.jl.unowned y i hy hu hpr)
    · intro y i hy hi
      rcases useArgsF_new ctx' args Lk y hy with hy | ⟨-, -, ⟨p, hp⟩, -⟩
      · exact hbf.jl.noToken y i hy hi
      · obtain ⟨i', hi', hnt⟩ := h.dm_keys y (h.dm_child p y ((hpf.children p y).1 hp)).1
        rw [hi] at hi'; cases hi'; exact hnt
  have hlive_eq : ∀ z, L.vars.contains z = true ↔ Code.LiveIn JK.live (.letValues results f args k hh) z := by
    intro z
    simp only [L, useArgsF_vars, hLk_eq, eraseAll_vars, ih.live, Code.LiveIn]
    exact or_congr Iff.rfl and_comm
  have hjumps_eq : ∀ j jp Lj, JK j = some jp → ctx.jpLiveVarMap.get? j = some Lj
      → Code.JumpsTo (.letValues results f args k hh) j → ∀ z, Lj.Mem z → L.Mem z := by
    intro j jp Lj hj hLj hjt z hz
    have hzK := hJ.scope hj hLj hz
    have hnz := hnot_res_of_K z hzK
    have hzk := ih.jumps j jp Lj hj (by rw [hpf.jp]; exact hLj) hjt z hz
    refine useArgsF_mem ctx' args Lk z ?_
    rw [hLk_eq]
    rcases hzk with hzk | hzk
    · exact .inl ((eraseAll_vars _ _ z).2 ⟨hzk, hnz⟩)
    · exact .inr ((eraseAll_borrows _ _ z).2 ⟨hzk, hnz⟩)
  refine ⟨hlive_eq, hL_lok, hjumps_eq, ?_⟩
  generalize hpred : (fun i : Nat => !(fps[i]!).borrow) = pred
  have hown : ∀ y, ownedCnt fps.toList args.toList y = getNumConsumptions y args pred := fun y => by
    rw [← hpred, getNumConsumptions_owned y args fps hsz]
  have hLk_closed : ∀ z, Lk.borrows.contains z = true → ∀ p ∈ parentsOf ctx.derivedValMap z, Lk.Mem p :=
    fun z hz p hp => hbf.jl.closed z hz p (by simpa [paOf] using hp)
  have hwf_base : ∀ (X : FVarId → Prop) (n : FVarId → Nat),
      (∀ z, ownCount Lk z ≤ n z) →
      (ctxOf K X (fun z => Lk.borrows.contains z = true) n (paOf ctx.derivedValMap)).WF := by
    intro X n hn z j m e ps hz hm p hp
    obtain ⟨iz, hiz, -, -⟩ := ctxOf_ty hz
    have hB : Lk.borrows.contains z = true := by
      cases hk' : iz.kind with
      | nonref => rw [ctxOf_nonref hiz hk'] at hz; cases hz; cases hm
      | persistent => rw [ctxOf_persistent hiz hk'] at hz; cases hz; cases hm
      | token => rw [ctxOf_token hiz hk'] at hz; split at hz <;> cases hz; cases hm
      | obj =>
        refine Classical.byContradiction fun hB => ?_
        by_cases hnz : 0 < n z
        · rw [ctxOf_owned hiz hk' hB hnz] at hz; cases hz; cases hm
        · rw [ctxOf_dead hiz hk' hB (by omega)] at hz; cases hz
    have hps : ps = paOf ctx.derivedValMap z := by
      cases hk' : iz.kind with
      | nonref => rw [ctxOf_nonref hiz hk'] at hz; cases hz; cases hm
      | persistent => rw [ctxOf_persistent hiz hk'] at hz; cases hz; cases hm
      | token => rw [ctxOf_token hiz hk'] at hz; split at hz <;> cases hz; cases hm
      | obj => rw [ctxOf_borrowed hiz hk' hB] at hz; cases hz; cases hm; rfl
    subst hps
    have hp' : p ∈ parentsOf ctx.derivedValMap z := by simpa [paOf] using hp
    obtain ⟨jp, hjp, hni, hnt⟩ := h.dm_parents z p (parentsOf_key hp') hp'
    have hpm := hLk_closed z hB p hp'
    obtain ⟨j', hj', hl', hty'⟩ := ctxOf_live (X := X) (B := fun z => Lk.borrows.contains z = true)
      (n := n) (pa := paOf ctx.derivedValMap) hjp hnt fun hkp => by
        by_cases hpB : Lk.borrows.contains p = true
        · exact .inl hpB
        · refine .inr ?_
          have hpv : Lk.vars.contains p = true := hpm.resolve_right hpB
          have h1 : ownCount Lk p = 1 := ownCount_eq hpv (Bool.eq_false_iff.2 hpB)
          have := hn p; omega
    exact ⟨j', hj', hl', by rw [hty'.1]; exact hni⟩
  have hown_le : ∀ z, ownCount Lk z ≤ ownCount L z := fun z => by
    by_cases hB : L.borrows.contains z = true
    · by_cases hB0 : Lk.borrows.contains z = true
      · simp [ownCount, hB, hB0]
      · by_cases ha : Arg.fvar z ∈ args
        · rw [hLb_arg z ha] at hB; exact absurd hB hB0
        · have hv0 : Lk.vars.contains z = false := by
            cases hv : Lk.vars.contains z
            · rfl
            · exfalso
              rcases useArgsF_new ctx' args Lk z hB with hB0' | ⟨hnv, -, -, -⟩
              · exact hB0 hB0'
              · have : L.vars.contains z = true := (useArgsF_vars ctx' args Lk z).2 (.inr hv)
                -- Wait: hnv is ¬ Lk.vars.contains z = true!
                simp [hv] at hnv
          simp [ownCount, hv0]
    · have hB0 : Lk.borrows.contains z = false :=
        Bool.eq_false_iff.2 fun h1 => hB (useArgsF_mono ctx' args Lk z h1)
      by_cases hv0 : Lk.vars.contains z = true
      · have hv : L.vars.contains z = true := (useArgsF_vars ctx' args Lk z).2 (.inr hv0)
        simp [ownCount, hB, hB0, hv, hv0]
      · simp [ownCount, hv0]
  have hcount : ∀ y i, K y = some i → i.kind = .obj →
      ownedCnt fps.toList args.toList y ≤ ownCount L y + incAmt ctx' Lk args pred y
      ∧ ownCount L y + incAmt ctx' Lk args pred y - ownedCnt fps.toList args.toList y
        = ownCount Lk y + decAmt ctx' Lk args pred y := by
    intro y i hy hk
    rw [hown]
    have hp : (ctx'.varMap.get! y).isPossibleRef = true := (hinfo y i hy).possRef.2 (by simp [hk])
    by_cases ha : Arg.fvar y ∈ args
    · have hLv_y : L.vars.contains y = true := (useArgsF_vars ctx' args Lk y).2 (.inl ha)
      have hLb_y := hLb_arg y ha
      by_cases hB : Lk.borrows.contains y = true
      · have hLb : L.borrows.contains y = true := by rw [hLb_y]; exact hB
        have hinc : incAmt ctx' Lk args pred y = getNumConsumptions y args pred := by
          unfold incAmt; rw [ite_eq_left ⟨hp, ha⟩, ite_eq_left (.inr (.inl hB))]
        have hdec : decAmt ctx' Lk args pred y = 0 := by
          unfold decAmt; rw [ite_eq_right (by simp [hB])]
        rw [ownCount_of_borrows hLb, ownCount_of_borrows hB, hinc, hdec]
        omega
      · have hLb : L.borrows.contains y = false := by rw [hLb_y]; exact Bool.eq_false_iff.2 hB
        have hB' : Lk.borrows.contains y = false := Bool.eq_false_iff.2 hB
        by_cases hvk : Lk.vars.contains y = true
        · have hinc : incAmt ctx' Lk args pred y = getNumConsumptions y args pred := by
            unfold incAmt; rw [ite_eq_left ⟨hp, ha⟩, ite_eq_left (.inl hvk)]
          have hdec : decAmt ctx' Lk args pred y = 0 := by
            unfold decAmt; rw [ite_eq_right (by simp [hvk])]
          rw [ownCount_eq hLv_y hLb, ownCount_eq hvk hB', hinc, hdec]
          omega
        · have hvk' : Lk.vars.contains y = false := Bool.eq_false_iff.2 hvk
          by_cases hbp : isBorrowParamAux y args pred = true
          · have hinc : incAmt ctx' Lk args pred y = getNumConsumptions y args pred := by
              unfold incAmt; rw [ite_eq_left ⟨hp, ha⟩, ite_eq_left (.inr (.inr hbp))]
            have hdec : decAmt ctx' Lk args pred y = 1 := by
              unfold decAmt; rw [ite_eq_left ⟨hp, ha, hbp, hvk', hB'⟩]
            rw [ownCount_eq hLv_y hLb, ownCount_of_not_vars hvk', hinc, hdec]
            omega
          · have hpos_c : 0 < getNumConsumptions y args pred := by
              obtain ⟨idx, hidx, hget⟩ := Array.mem_iff_getElem.1 ha
              have hpr : pred idx = true := by
                cases hp' : pred idx
                · exfalso
                  exact hbp ((isBorrowParamAux_iff y args pred).2
                    ⟨idx, hidx, by rw [getElem!_pos args idx hidx, hget], hp'⟩)
                · rfl
              rw [← hown]
              -- index idx is an owned occurrence of y
              have h1 : 0 < getNumConsumptions y args pred := by
                rw [getNumConsumptions_eq]
                suffices ∀ (l : List Nat) (init : Nat),
                    (∃ j ∈ l, args[j]! = .fvar y ∧ pred j = true) →
                    init < l.foldl (fun num i => if args[i]! = .fvar y ∧ pred i = true then num + 1 else num) init by
                  exact this (List.range args.size) 0
                    ⟨idx, List.mem_range.2 hidx, by rw [getElem!_pos args idx hidx, hget], hpr⟩
                intro l
                induction l with
                | nil => intro _ ⟨_, hm, _⟩; cases hm
                | cons a l ih =>
                  intro init ⟨j, hj, hja, hjp⟩
                  rw [List.foldl_cons]
                  rcases List.mem_cons.1 hj with rfl | hj
                  · rw [ite_eq_left ⟨hja, hjp⟩]
                    have hmono : ∀ (l' : List Nat) (n : Nat),
                        n ≤ l'.foldl (fun num i => if args[i]! = .fvar y ∧ pred i = true then num + 1 else num) n := by
                      intro l'; induction l' with
                      | nil => intro n; exact Nat.le_refl n
                      | cons b l' ih' =>
                        intro n; rw [List.foldl_cons]
                        split
                        · exact Nat.le_trans (Nat.le_succ n) (ih' (n + 1))
                        · exact ih' n
                    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self init) (hmono l (init + 1))
                  · split
                    · exact Nat.lt_trans (Nat.lt_succ_self init) (ih (init + 1) ⟨j, hj, hja, hjp⟩)
                    · exact ih init ⟨j, hj, hja, hjp⟩
              rwa [hown]
            have hinc : incAmt ctx' Lk args pred y = getNumConsumptions y args pred - 1 := by
              unfold incAmt; rw [ite_eq_left ⟨hp, ha⟩, ite_eq_right (by simp [hvk, hB, hbp])]
            have hdec : decAmt ctx' Lk args pred y = 0 := by
              unfold decAmt; rw [ite_eq_right (by simp [hbp])]
            rw [ownCount_eq hLv_y hLb, ownCount_of_not_vars hvk', hinc, hdec]
            omega
    · have hg0 : getNumConsumptions y args pred = 0 := gnc_zero ha
      have hinc : incAmt ctx' Lk args pred y = 0 := incAmt_of_not_mem ha
      have hdec : decAmt ctx' Lk args pred y = 0 := by
        unfold decAmt; rw [ite_eq_right (fun h' => ha h'.2.1)]
      have hLv_eq : L.vars.contains y = Lk.vars.contains y := by
        rw [Bool.eq_iff_iff, useArgsF_vars]; simp [ha]
      have hown_eq : ownCount L y = ownCount Lk y := by
        by_cases hvk : Lk.vars.contains y = true
        · have hB_eq : L.borrows.contains y = Lk.borrows.contains y := by
            rw [Bool.eq_iff_iff]
            refine ⟨fun h1 => ?_, fun h1 => useArgsF_mono ctx' args Lk y h1⟩
            rcases useArgsF_new ctx' args Lk y h1 with h1 | ⟨hnv, -, -, -⟩
            · exact h1
            · simp [hvk] at hnv
          simp [ownCount, hLv_eq, hB_eq]
        · have hvk' : Lk.vars.contains y = false := Bool.eq_false_iff.2 hvk
          have hLv' : L.vars.contains y = false := hLv_eq.trans hvk'
          simp [ownCount, hvk', hLv']
      rw [hg0, hinc, hdec, hown_eq]
      omega
  have htok : ∀ y i, K y = some i → i.kind = .token →
      ownCount L y + incAmt ctx' Lk args pred y - ownedCnt fps.toList args.toList y = ownCount Lk y := by
    intro y i hy hk
    have hna : Arg.fvar y ∉ args := fun ha => by
      obtain ⟨i', hi', hnt⟩ := hargK y ha; rw [hy] at hi'; cases hi'; exact hnt hk
    have hLv_eq : L.vars.contains y = Lk.vars.contains y := by
      rw [Bool.eq_iff_iff, useArgsF_vars]; simp [hna]
    have hLb : L.borrows.contains y = false :=
      Bool.eq_false_iff.2 fun h1 => hL_lok.noToken y i h1 hy hk
    have hLkb : Lk.borrows.contains y = false :=
      Bool.eq_false_iff.2 fun h1 => hbf.jl.noToken y i h1 hy hk
    rw [hown, gnc_zero hna, incAmt_of_not_mem hna]
    simp [ownCount, hLv_eq, hLb, hLkb]
  -- Step 1: weaken L.borrows to Lk.borrows
  refine RcTyped.weaken ?_ (hwf_base E (ownCount L) hown_le) ?_
  · unfold canon
    refine ctxOf_dropsTo fun z i hz => ⟨fun _ => Iff.rfl, fun hk => ?_⟩
    refine ⟨fun h1 => ⟨useArgsF_mono ctx' args Lk z h1, rfl, rfl⟩,
      fun h1 _ _ => ownCount_of_borrows h1,
      fun h1 h2 hn => ?_,
      fun _ _ => ⟨rfl, fun _ => id⟩⟩
    · exfalso
      by_cases ha : Arg.fvar z ∈ args
      · rw [hLb_arg z ha] at h1; exact h2 h1
      · rcases useArgsF_new ctx' args Lk z h1 with h1' | ⟨hnv, -, -, -⟩
        · exact h2 h1'
        · have hLv' : L.vars.contains z = false := by
            rw [Bool.eq_false_iff, ne_eq]; simp only [L, useArgsF_vars]; simp [ha, hnv]
          simp [ownCount, hLv'] at hn
  -- Step 2: addIncBeforeF
  · refine rc_incs hinfo hK (fun y hy hp => ?_) ?_
    · obtain ⟨i, hi, hnt⟩ := hargK y hy
      have hvi := hinfo y i hi
      refine ⟨i, hi, hnt, fun hk => ?_, hK.isObj hi (hvi.possRef.1 hp)⟩
      by_cases hB : Lk.borrows.contains y = true
      · exact .inl hB
      · refine .inr ?_
        have hLb : L.borrows.contains y = false := by
          rw [hLb_arg y hy]; exact Bool.eq_false_iff.2 hB
        rw [ownCount_eq ((useArgsF_vars ctx' args Lk y).2 (.inl hy)) hLb]; omega
    -- Step 3: RcTyped.letValues
    · have hcw := consumeArgsWith_ctxOf (K := K) (B := fun z => Lk.borrows.contains z = true)
        (pa := paOf ctx.derivedValMap) fps.toList args.toList
        (fun z => E z ∧ incAmt ctx' Lk args pred z = 0)
        (fun z => ownCount L z + incAmt ctx' Lk args pred z)
        fun y hy => by
          rw [hown] at hy ⊢
          have ha : Arg.fvar y ∈ args :=
            Classical.byContradiction fun ha => by rw [gnc_zero ha] at hy; omega
          obtain ⟨i, hi, hnt⟩ := hargK y ha
          refine ⟨i, hi, hnt, fun hk => ?_⟩
          have hc := (hcount y i hi hk).1
          rw [hown] at hc
          exact ⟨hc, .inr (by omega)⟩
      have hΓ₁ : ∀ X₁ : FVarId → Prop,
          ctxOf K X₁ (fun z => Lk.borrows.contains z = true)
              (fun z => ownCount L z + incAmt ctx' Lk args pred z - ownedCnt fps.toList args.toList z)
              (paOf ctx.derivedValMap)
            = ctxOf K X₁ (fun z => Lk.borrows.contains z = true)
              (fun z => ownCount Lk z + decAmt ctx' Lk args pred z)
              (paOf ctx.derivedValMap) := fun X₁ =>
        ctxOf_congr fun z i hz => ⟨
          fun hk => ⟨Iff.rfl, (hcount z i hz hk).2, fun _ => rfl, fun _ _ => Iff.rfl⟩,
          fun hk => by
            have hna : Arg.fvar z ∉ args := fun ha => by
              obtain ⟨i', hi', hnt⟩ := hargK z ha; rw [hz] at hi'; cases hi'; exact hnt hk
            have hdec0 : decAmt ctx' Lk args pred z = 0 := by
              unfold decAmt; rw [ite_eq_right (fun h' => hna h'.2.1)]
            rw [htok z i hz hk, hdec0, Nat.add_zero]
        ⟩
      rw [hΓ₁] at hcw
      have hwf₁ := hwf_base
        (fun y => (E y ∧ incAmt ctx' Lk args pred y = 0) ∧ ownedCnt fps.toList args.toList y = 0)
        (fun z => ownCount Lk z + decAmt ctx' Lk args pred z)
        (fun _ => Nat.le_add_right _ _)
      have hbal : BorrowArgsLive
          (ctxOf K
            (fun y => (E y ∧ incAmt ctx' Lk args pred y = 0) ∧ ownedCnt fps.toList args.toList y = 0)
            (fun z => Lk.borrows.contains z = true)
            (fun z => ownCount Lk z + decAmt ctx' Lk args pred z)
            (paOf ctx.derivedValMap))
          fps.toList args.toList := by
        refine borrowArgsLive_of fun p a hpa hpb => ?_
        obtain ⟨i, hi, hp, ha⟩ := zip_idx hpa
        rcases Arg.impure_cases a with rfl | ⟨y, rfl⟩
        · trivial
        · have hy := Arg.mem_of_getElem! ha
          obtain ⟨iy, hiy, hnt⟩ := hargK y hy
          have hbp : isBorrowParamAux y args pred = true :=
            (isBorrowParamAux_iff y args pred).2 ⟨i, hi, ha, by rw [← hpred]; simp [hp, hpb]⟩
          obtain ⟨j, hj, hl, -⟩ := ctxOf_live
            (X := fun y => (E y ∧ incAmt ctx' Lk args pred y = 0) ∧ ownedCnt fps.toList args.toList y = 0)
            (B := fun z => Lk.borrows.contains z = true)
            (n := fun z => ownCount Lk z + decAmt ctx' Lk args pred z)
            (pa := paOf ctx.derivedValMap) hiy hnt fun hk => by
              by_cases hB : Lk.borrows.contains y = true
              · exact .inl hB
              · refine .inr ?_
                by_cases hv : Lk.vars.contains y = true
                · rw [ownCount_eq hv (Bool.eq_false_iff.2 hB)]; omega
                · have hpr : (ctx'.varMap.get! y).isPossibleRef = true :=
                    (hinfo y iy hiy).possRef.2 (by simp [hk])
                  have hd1 : decAmt ctx' Lk args pred y = 1 := by
                    unfold decAmt
                    rw [ite_eq_left ⟨hpr, hy, hbp, Bool.eq_false_iff.2 hv, Bool.eq_false_iff.2 hB⟩]
                  omega
          exact ⟨j, hj, hl⟩
      have hfit' : ArgsFit
          (ctxOf K (fun z => E z ∧ incAmt ctx' Lk args pred z = 0)
            (fun z => Lk.borrows.contains z = true)
            (fun z => ownCount L z + incAmt ctx' Lk args pred z)
            (paOf ctx.derivedValMap))
          fps.toList args.toList := by
        refine argsFit_transfer hfit fun y hy i hi => ?_
        obtain ⟨iK, hiK, hty⟩ := toRc_some hi
        obtain ⟨i', hi', hnt⟩ := hargK y (Array.mem_toList_iff.1 hy)
        rw [hiK] at hi'; cases hi'
        obtain ⟨j, hj, -, hjty, -⟩ := ctxOf_live
          (X := fun z => E z ∧ incAmt ctx' Lk args pred z = 0)
          (B := fun z => Lk.borrows.contains z = true)
          (n := fun z => ownCount L z + incAmt ctx' Lk args pred z)
          (pa := paOf ctx.derivedValMap) hiK hnt fun hk => by
            by_cases hB : Lk.borrows.contains y = true
            · exact .inl hB
            · refine .inr ?_
              have hLb : L.borrows.contains y = false := by
                rw [hLb_arg y (Array.mem_toList_iff.1 hy)]; exact Bool.eq_false_iff.2 hB
              rw [ownCount_eq ((useArgsF_vars ctx' args Lk y).2 (.inl (Array.mem_toList_iff.1 hy))) hLb]
              omega
        exact ⟨j, hj, by rw [hjty, hty]⟩
      -- Step 4: continuation k₁ after addDecAfterFullAppF
      have hbase_k₁ : RcTyped S retTy rl? J
          ((canon K (fun _ => False) Lk ctx.derivedValMap).bindParams (fun _ => []) results.toList)
          k₁ := by
        have hbt := body_typed h hK results hnd (fun p hp => (hfr p hp).1)
          (by rw [hctx', hK']; exact ih.lok) (by rw [hctx', hK']; exact ih.typed)
        rw [hctx', hres_dec] at hbt
        exact hbt
      have hbind_eq : ∀ (n : FVarId → Nat),
          (ctxOf K (fun _ => False) (fun z => Lk.borrows.contains z = true) n
              (paOf ctx.derivedValMap)).bindParams (fun _ => []) results.toList
            = ctxOf K' (fun _ => False) (fun z => Lk.borrows.contains z = true)
              (fun z => if z ∈ results.toList.map (·.fvarId) then 1 else n z)
              (paOf ctx'.derivedValMap) := by
        intro n
        rw [← hK']
        refine bindParams_ctxOf results.toList K _ _ _ hnd (fun p hp => (hfr p hp).1)
          (fun z hz => ⟨Iff.rfl, by simp [hz], by simp only [paOf, (hpf.parents z hz).symm]⟩)
          fun p hp _ => ?_
        have hLk_p : Lk.borrows.contains p.fvarId = false := by
          rw [hLk_eq, Bool.eq_false_iff, ne_eq, eraseAll_borrows]
          exact fun h' => h'.2 (List.mem_map_of_mem hp)
        simp [ModeMatch, (hfr p hp).2, hLk_p, List.mem_map_of_mem hp]
      have hdec_res : ∀ z, z ∈ results.toList.map (·.fvarId) →
          decAmt ctx' Lk args pred z = 0 := fun z hz => by
        unfold decAmt
        rw [ite_eq_right fun h' => harg_not_res z h'.2.1 hz]
      have hwf₂ : ∀ (X : FVarId → Prop) (n : FVarId → Nat),
          (∀ z, ownCount Lk z ≤ n z) →
          (ctxOf K' X (fun z => Lk.borrows.contains z = true) n
            (paOf ctx'.derivedValMap)).WF := by
        intro X n hn z j m e ps hz hm p hp
        obtain ⟨iz, hiz, -, -⟩ := ctxOf_ty hz
        have hB : Lk.borrows.contains z = true := by
          cases hk' : iz.kind with
          | nonref => rw [ctxOf_nonref hiz hk'] at hz; cases hz; cases hm
          | persistent => rw [ctxOf_persistent hiz hk'] at hz; cases hz; cases hm
          | token => rw [ctxOf_token hiz hk'] at hz; split at hz <;> cases hz; cases hm
          | obj =>
            refine Classical.byContradiction fun hB => ?_
            by_cases hnz : 0 < n z
            · rw [ctxOf_owned hiz hk' hB hnz] at hz; cases hz; cases hm
            · rw [ctxOf_dead hiz hk' hB (by omega)] at hz; cases hz
        have hnz : z ∉ results.toList.map (·.fvarId) := fun hm' => by
          rw [hLk_eq, eraseAll_borrows] at hB; exact hB.2 hm'
        have hps : ps = paOf ctx.derivedValMap z := by
          have : ps = paOf ctx'.derivedValMap z := by
            cases hk' : iz.kind with
            | nonref => rw [ctxOf_nonref hiz hk'] at hz; cases hz; cases hm
            | persistent => rw [ctxOf_persistent hiz hk'] at hz; cases hz; cases hm
            | token => rw [ctxOf_token hiz hk'] at hz; split at hz <;> cases hz; cases hm
            | obj => rw [ctxOf_borrowed hiz hk' hB] at hz; cases hz; cases hm; rfl
          rw [this]; simp only [paOf, hpf.parents z hnz]
        subst hps
        have hp' : p ∈ parentsOf ctx.derivedValMap z := by simpa [paOf] using hp
        obtain ⟨jp, hjp, hni, hnt⟩ := h.dm_parents z p (parentsOf_key hp') hp'
        have hnp := hnot_res_of_K p (by simp [hjp])
        have hK'p : K' p = some jp := by rw [← hK', KCtx.bindParams_not_mem hnp]; exact hjp
        have hpm := hLk_closed z hB p hp'
        obtain ⟨j', hj', hl', hty'⟩ := ctxOf_live (K := K') (X := X)
          (B := fun z => Lk.borrows.contains z = true)
          (n := n)
          (pa := paOf ctx'.derivedValMap) hK'p hnt fun _ => by
            by_cases hpB : Lk.borrows.contains p = true
            · exact .inl hpB
            · refine .inr ?_
              have hpv : Lk.vars.contains p = true := hpm.resolve_right hpB
              have h1 : ownCount Lk p = 1 := ownCount_eq hpv (Bool.eq_false_iff.2 hpB)
              have := hn p; omega
        exact ⟨j', hj', hl', by rw [hty'.1]; exact hni⟩
      have hpost : RcTyped S retTy rl? J
          ((ctxOf K (fun _ => False) (fun z => Lk.borrows.contains z = true)
              (fun z => ownCount Lk z + decAmt ctx' Lk args pred z)
              (paOf ctx.derivedValMap)).bindParams (fun _ => []) results.toList)
          (addDecAfterFullAppF ctx' Lk args fps k₁) := by
        rw [hbind_eq]
        unfold canon at hbase_k₁
        rw [hbind_eq] at hbase_k₁
        subst hpred
        have hdecs := rc_decs hb' hKb
          (B := fun z => Lk.borrows.contains z = true)
          (base := fun z => if z ∈ results.toList.map (·.fvarId) then 1 else ownCount Lk z)
          (pa := paOf ctx'.derivedValMap) (L := Lk) (args := args) (ps := fps)
          (fun y hy => by
            unfold decAmt at hy
            split at hy
            · rename_i hc
              obtain ⟨-, ha, -, hv, hb⟩ := hc
              obtain ⟨i, hi, -⟩ := hargK y ha
              have hny := harg_not_res y ha
              refine ⟨i, by rw [← hK', KCtx.bindParams_not_mem hny]; exact hi, fun hk => ?_,
                by simp [hny, ownCount_of_not_vars hv], by simp [hb]⟩
              have huc : y ∈ ctx.unconditionalBorrows := h.pers y i hi hk
              have := hbf.uc y (by simp [hi]) huc
              simp_all
            · omega)
          (fun X m hm => hwf₂ X m fun z => by
            have hz := hm z
            by_cases hzr : z ∈ results.toList.map (·.fvarId)
            · have hnv : Lk.vars.contains z = false := by
                rw [hLk_eq, Bool.eq_false_iff, ne_eq, eraseAll_vars]; exact fun h' => h'.2 hzr
              rw [ownCount_of_not_vars hnv]; exact Nat.zero_le _
            · simpa [hzr] using hz)
          args.size (Nat.le_refl _) (fun _ => False) k₁
          (by
            refine (ctxOf_congr fun z _ _ => ⟨fun _ => ⟨Iff.rfl, rfl, fun _ => rfl, fun _ _ => ?_⟩, fun _ => rfl⟩) ▸ hbase_k₁
            simp)
        have hcongr : ctxOf K' (fun _ => False) (fun z => Lk.borrows.contains z = true)
            (fun z => (if z ∈ results.toList.map (·.fvarId) then 1 else ownCount Lk z)
              + decUpTo ctx' Lk args (fun i => !fps[i]!.borrow) args.size z)
            (paOf ctx'.derivedValMap)
          = ctxOf K' (fun _ => False) (fun z => Lk.borrows.contains z = true)
            (fun z => if z ∈ results.toList.map (·.fvarId) then 1
              else ownCount Lk z + decAmt ctx' Lk args (fun i => !fps[i]!.borrow) z)
            (paOf ctx'.derivedValMap) := by
          refine ctxOf_congr fun z _ _ => ⟨fun _ => ⟨Iff.rfl, ?_, fun _ => rfl, fun _ _ => Iff.rfl⟩, fun _ => ?_⟩
          all_goals
            rw [decUpTo_size]
            by_cases hzr : z ∈ results.toList.map (·.fvarId)
            · simp [hzr, hdec_res z hzr]
            · simp [hzr]
        rwa [← hcongr]
      refine RcTyped.letValues (fun p hp => ⟨ctxOf_none (hfr p hp).1, (hfr p hp).2⟩)
        hnd hrl hpos hts hne hbd hfps hsz hfit' hcw hwf₁ hbal
        (by rw [ctxOf_unexcl]; exact RcCtx.DropsTo.refl _)
        (by
          rw [hbind_eq]
          exact hwf₂ (fun _ => False) _ fun z => by
            by_cases hzr : z ∈ results.toList.map (·.fvarId)
            · have hnv : Lk.vars.contains z = false := by
                rw [hLk_eq, Bool.eq_false_iff, ne_eq, eraseAll_vars]; exact fun h' => h'.2 hzr
              rw [ownCount_of_not_vars hnv]; exact Nat.zero_le _
            · simp only [hzr, ite_false]; exact Nat.le_add_right _ _)
        hpost

theorem codeF_typed
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {sp : Name → Array (Param .impure)}
    (hS : SigOk S sp)
    (jpp : FVarId → Array (Param .impure))
    (c : Code .impure) (ctx : Context) (K : KCtx) (E : FVarId → Prop) (JK : JPreCtx) (J : RcJCtx)
    (h : CtxInv R ctx K) (hK : KOk K) (hJ : JInv ctx K E JK J jpp) (hJL : JLOf ctx JK)
    (hE : EInv ctx K E) (hR : ∀ y, Code.ResetTarget c y → R y)
    (hpre : Code.RcPre S R retTy rl? JK K E c)
    : CodeOk S retTy rl? ctx K E JK J c (codeF sp jpp ctx c).1 (codeF sp jpp ctx c).2 := by
  match c with
  | .let decl k =>
    by_cases hde : LetValue.DeadEnd S K.toRc decl.value
    · exact let_dead_ok hS h hK hJ hJL hpre hde
    have hx : K decl.fvarId = none := hpre.1
    have hf := CtxInv.letCtx (decl := decl) h hK hx hpre.2.1 hS.builtins hde
    exact let_ok hS h hK hJ hE hR hpre hde
      (codeF_typed hS jpp k _ _ _ JK J hf.1 (hK.bindLet hpre.2.1) (hJ.letCtx hx hf)
        (by rw [JLOf, jlOf_eq (letCtx_jp ctx decl)]; exact hJL) (hE.letCtx h hx hf)
        (fun y hy => hR y (.inr hy))
        hpre.2.2.2.2)
  | .letValues results f args k hh =>
    have hpre' := hpre
    obtain ⟨hfr, hnd, -, -, -, -, hk⟩ := hpre'
    have hpc : paramsCtx ctx results = results.toList.foldl ExplicitRcModel.paramCtx ctx := by
      unfold paramsCtx; rw [← Array.foldl_toList]
    have hbp := CtxInv.bindParams (R := R) results.toList ctx K hnd (fun p hp => (hfr p hp).1) h hK
    rw [← hpc] at hbp
    obtain ⟨hb', -, hKb⟩ := hbp
    have ih :=
      codeF_typed hS jpp k (paramsCtx ctx results) (K.bindParams results.toList)
        (fun _ => False) JK J hb' hKb (hJ.params h hK hnd (fun p hp => (hfr p hp).1))
        (by rw [JLOf, jlOf_eq (paramsCtx_jp ctx results)]; exact hJL)
        (fun _ h => h.elim)
        hR hk
    exact letValues_ok hS h hK hJ hpre ih
  | .jp ⟨j, bn, ps, ty, b⟩ k =>
    have hpre' := hpre
    obtain ⟨hjn, hfr, hnd, hjt, hpb, hpk⟩ := hpre'
    have hfr' : ∀ p ∈ ps.toList, K p.fvarId = none := hfr
    have hpc : paramsCtx ctx ps = ps.toList.foldl ExplicitRcModel.paramCtx ctx := by
      unfold paramsCtx; rw [← Array.foldl_toList]
    rcases addJoinParent_cases (paramsCtx ctx ps) ⟨j, bn, ps, ty, b⟩ k with
        hunch | ⟨p, cs, parent, hps, hpb_f, hpr, hrt, hk_eq, hne_cs, hok, hparD_pc, hadd⟩
    · have hctxb : jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k = paramsCtx ctx ps := hunch
      have hbp := CtxInv.bindParams (R := R) ps.toList ctx K hnd hfr' h hK
      rw [← hpc] at hbp
      obtain ⟨hb', -, hKb⟩ := hbp
      have ihb :=
        codeF_typed hS jpp b (paramsCtx ctx ps) (K.bindParams ps.toList)
          (fun _ => False)
          JK J hb' hKb (hJ.params h hK hnd hfr')
          (by rw [JLOf, jlOf_eq (paramsCtx_jp ctx ps)]; exact hJL)
          (fun _ h => h.elim)
          (fun y hy => hR y (.inl hy))
          hpb
      have hps' : jpParamsF ps (codeF sp jpp (paramsCtx ctx ps) b).2 = ps :=
        jpParamsF_eq_of_paramsCtx h hK hnd hfr' ihb.lok
      have hbf := bodyFacts h hnd hfr' ihb.lok hK
      have hLj
          : (addDecForDeadParamsF (paramsCtx ctx ps) ps (codeF sp jpp (paramsCtx ctx ps) b).1
              (codeF sp jpp (paramsCtx ctx ps) b).2).2
            = eraseAll (codeF sp jpp (paramsCtx ctx ps) b).2 ps.toList := by
        rw [addDecForDeadParamsF_eq, deadSteps_snd]
      rw [← hLj] at hbf
      have hlive
          : ∀ x,
            (addDecForDeadParamsF (paramsCtx ctx ps) ps (codeF sp jpp (paramsCtx ctx ps) b).1
                  (codeF sp jpp (paramsCtx ctx ps) b).2).2.vars.contains x
                = true
              ↔ (jpPre JK ps b).live x := by
        intro x
        rw [hLj, eraseAll_vars, ihb.live]
        rfl
      have ihk :=
        codeF_typed hS (fun x => if x == j then ps else jpp x) k (jpCtx ctx j _) K
          (fun _ => False)
          (JK.set j (jpPre JK ps b)) _ (h.ofJpCtx j _) hK (hJ.insertJp hK hbf hlive)
          (by rw [hLj]; exact hJL.jp j ps b ihb.live)
          (fun _ h => h.elim)
          (fun y hy => hR y (.inr hy))
          hpk
      refine jp_ok_gen h hK hJ hpre (fun _ => [])
        (by rw [hctxb]; exact ihb)
        (by rw [hctxb, hps']; exact hbf)
        (fun _ _ _ _ hq => by cases hq)
        (by rw [hctxb, hps']; exact body_typed h hK ps hnd hfr' ihb.lok ihb.typed)
        (by rw [hctxb, hps']; exact ihk)
    · dsimp only [FunDecl.params] at hps
      subst hps
      subst hk_eq
      have hp : K p.fvarId = none := hfr' p (by simp)
      have hrt_pc : (paramsCtx ctx #[p]).resetTargets = ctx.resetTargets := by
        have hpc1 : paramsCtx ctx #[p] = paramCtx ctx p := rfl
        rw [hpc1]; unfold paramCtx; dsimp only; split <;> rfl
      have hR_p : ¬ R p.fvarId := by
        rw [hrt_pc] at hrt
        intro hr; have := (h.resetTargets p.fvarId).2 hr; rw [hrt] at this; cases this
      have hpar_rn : K.IsRef parent ∨ K.NonPtr parent := by
        rcases cs with ⟨tn, rt, discr, ⟨alts⟩⟩
        obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil alts hne_cs
        obtain ⟨d₀, idx₀, hh₀, ha0c, hdv₀, -⟩ := hok a₀ ha₀
        obtain ⟨-, i₀, hd₀, hnt₀, -, halts₀, -⟩ := hpk
        have hap₀ := alts_rcPre_mem halts₀ a₀ ha₀
        cases a₀ with
        | ctorAlt info body h' =>
          simp only [Alt.getCode] at ha0c
          subst ha0c
          have hv₀ := hap₀.2.1
          rw [hdv₀] at hv₀
          exact KCtx.isRef_or_nonPtr_of_refine (fun i1 hi1 => by rw [hd₀] at hi1; cases hi1; exact hnt₀) hv₀.2
        | default body =>
          simp only [Alt.getCode] at ha0c
          subst ha0c
          have hv₀ := hap₀.2.1
          rw [hdv₀] at hv₀
          exact hv₀.2
        | alt _ _ _ _ => exact hap₀.elim
      have hparK : ∃ ip, K parent = some ip ∧ ¬ IsIgnoredTy ip.ty ∧ ip.kind ≠ .token := by
        rcases hpar_rn with ⟨ip, hip, hk1 | hk1⟩ | ⟨ip, hip, hk1, -, hni⟩
        · exact ⟨ip, hip, not_ignored_of_possibleRef (hK.possRef parent ip hip (by simp [hk1])), by simp [hk1]⟩
        · exact ⟨ip, hip, not_ignored_of_possibleRef (hK.possRef parent ip hip (by simp [hk1])), by simp [hk1]⟩
        · exact ⟨ip, hip, hni, by simp [hk1]⟩
      have hne_pp : parent ≠ p.fvarId := by
        obtain ⟨ip, hip, -⟩ := hparK
        exact ne_of_some hp hip
      have hparD : parent ∈ ctx.derivedValMap := by
        have hpc1 : paramsCtx ctx #[p] =
            ({ ctx with idx := ctx.idx + 1, varMap := ctx.varMap.insert p.fvarId (paramVI ctx p) }
              : Context).addDerivedValue #[] p.fvarId := by
          have : paramsCtx ctx #[p] = paramCtx ctx p := rfl
          rw [this]; unfold paramCtx; simp [hpb_f, paramVI]
        rw [hpc1] at hparD_pc
        obtain ⟨hmem1, -⟩ := addDerivedValue_derived
          { ctx with idx := ctx.idx + 1, varMap := ctx.varMap.insert p.fvarId (paramVI ctx p) }
          #[] p.fvarId (h.not_key hp) (by simp)
        exact ((hmem1 parent).1 hparD_pc).resolve_left hne_pp
      have hctxb_eq : jpBodyCtx ctx ⟨j, bn, #[p], ty, b⟩ (.cases cs)
          = (paramCtx ctx p).addDerivedValue #[parent] p.fvarId := by
        unfold jpBodyCtx; dsimp only [FunDecl.params]; rw [hadd]; rfl
      obtain ⟨hinv_b, -, hpx_b, -, -, -, -, hjp_b, -⟩ :=
        CtxInv.jpBodyCtx_parent h hK hp hpb_f hpr hR_p hparK hparD
      have hKb : KOk (K.bindParams [p]) := by
        simp only [KCtx.bindParams]; exact hK.bindParam _ _ _
      have hJb : JInv ((paramCtx ctx p).addDerivedValue #[parent] p.fvarId) (K.bindParams [p])
          (fun _ => False) JK J jpp :=
        hJ.params_parent h hK hp hpb_f hpr hR_p hparK hparD
      have ihb :=
        codeF_typed hS jpp b ((paramCtx ctx p).addDerivedValue #[parent] p.fvarId)
          (K.bindParams [p]) (fun _ => False) JK J
          hinv_b hKb hJb
          (by rw [JLOf, jlOf_eq hjp_b]; exact hJL)
          (fun _ h => h.elim)
          (fun y hy => hR y (.inl hy))
          hpb
      let ctxb := (paramCtx ctx p).addDerivedValue #[parent] p.fvarId
      let b' := (codeF sp jpp ctxb b).1
      let Lb := (codeF sp jpp ctxb b).2
      have hbf := bodyFacts_parent h hK hp hpb_f hpr hR_p hparK hparD ihb.lok
      have hLj_eq : (addDecForDeadParamsF ctxb (jpParamsF #[p] Lb) b' Lb).2 = eraseAll Lb [p] := by
        rw [addDecForDeadParamsF_jpParamsF, addDecForDeadParamsF_eq, deadSteps_snd]
      rw [← hLj_eq] at hbf
      have hlive : ∀ x,
          (addDecForDeadParamsF ctxb (jpParamsF #[p] Lb) b' Lb).2.vars.contains x = true
            ↔ (jpPre JK #[p] b).live x := by
        intro x; rw [hLj_eq, eraseAll_vars, ihb.live]; rfl
      cases hbor : Lb.borrows.contains p.fvarId with
      | false =>
        have hps' : jpParamsF #[p] Lb = #[p] := by simp [jpParamsF, hpb_f, hbor]
        have hbt := body_typed_jp_parent h hK hp hpb_f hpr hR_p hparK hparD ihb.lok ihb.typed
        dsimp only at hbt
        have hbacks_nil : (fun x => if x = p.fvarId && Lb.borrows.contains p.fvarId then [parent] else [])
            = (fun _ => [] : FVarId → List FVarId) := by
          funext x; simp [hbor]
        rw [hbacks_nil] at hbt
        have hbf' : BodyFacts ctx K (addDecForDeadParamsF ctxb #[p] b' Lb).2 := by
          rwa [hps'] at hbf
        have hlive' : ∀ x,
            (addDecForDeadParamsF ctxb #[p] b' Lb).2.vars.contains x = true
              ↔ (jpPre JK #[p] b).live x := by
          simpa [hps'] using hlive
        have hLj_eq' : (addDecForDeadParamsF ctxb #[p] b' Lb).2 = eraseAll Lb [p] := by
          rwa [hps'] at hLj_eq
        have ihk :=
          codeF_typed hS (fun x => if x == j then #[p] else jpp x) (.cases cs)
            (jpCtx ctx j (addDecForDeadParamsF ctxb #[p] b' Lb).2) K (fun _ => False)
            (JK.set j (jpPre JK #[p] b)) _ (h.ofJpCtx j _) hK
            (hJ.insertJp (j := j) (ps := #[p]) hK hbf' hlive')
            (by rw [hLj_eq']; exact hJL.jp j #[p] b ihb.live)
            (fun _ h => h.elim)
            (fun y hy => hR y (.inr hy))
            hpk
        refine jp_ok_gen h hK hJ hpre (fun _ => [])
          (by rw [hctxb_eq]; exact ihb)
          (by rw [hctxb_eq]; exact hbf)
          (fun _ _ _ _ hq => by cases hq)
          (by rw [hctxb_eq]; exact hbt)
          (by rw [hctxb_eq, hps']; exact ihk)
      | true =>
        let p' : Param .impure := { p with borrow := true }
        have hps' : jpParamsF #[p] Lb = #[p'] := by simp [jpParamsF, hpb_f, hbor, p']
        have hLj_par : (addDecForDeadParamsF ctxb (jpParamsF #[p] Lb) b' Lb).2.Mem parent := by
          rw [hLj_eq]
          have hpar_Lb : Lb.Mem parent := ihb.lok.closed p.fvarId hbor parent (by rw [hpx_b]; simp)
          rcases hpar_Lb with hv | hb
          · exact .inl ((eraseAll_vars _ _ _).2 ⟨hv, by simpa using hne_pp⟩)
          · exact .inr ((eraseAll_borrows _ _ _).2 ⟨hb, by simpa using hne_pp⟩)
        have hbt := body_typed_jp_parent h hK hp hpb_f hpr hR_p hparK hparD ihb.lok ihb.typed
        dsimp only at hbt
        have hbacks_par : (fun x => if x = p.fvarId && Lb.borrows.contains p.fvarId then [parent] else [])
            = (fun x => if x = p.fvarId then [parent] else []) := by
          funext x; simp [hbor]
        rw [hbacks_par] at hbt
        rcases hpar_rn with hparRef | hparNP
        · refine jp_ok_gen h hK hJ hpre (fun x => if x = p.fvarId then [parent] else [])
            (by rw [hctxb_eq]; exact ihb)
            (by rw [hctxb_eq]; exact hbf)
            (fun q hq hqb r hr => by
              rw [hctxb_eq, hps'] at hq
              simp only [List.mem_singleton] at hq
              subst hq
              simp only [p', ite_true, List.mem_singleton] at hr
              subst hr
              obtain ⟨ip, hip, hki⟩ := hparRef
              obtain ⟨info, hinfo, -⟩ :=
                canon_live (E := fun _ => False) (ctx := ctx) hK hip
                  (by rcases hki with h1 | h1 <;> simp [h1]) hLj_par
              have hprop : info.IsRef ∧ ¬ info.IsExcl := by
                have hinfo' := hinfo
                unfold canon ctxOf at hinfo'
                rw [hip] at hinfo'
                rcases hki with h1 | h1
                · simp only [h1] at hinfo'
                  split at hinfo'
                  · rw [← Option.some.inj hinfo']; exact ⟨trivial, by rintro ⟨n, b0, hm⟩; simp at hm⟩
                  · split at hinfo'
                    · rw [← Option.some.inj hinfo']; exact ⟨trivial, by rintro ⟨n, b0, hm⟩; simp at hm⟩
                    · cases hinfo'
                · simp only [h1] at hinfo'
                  rw [← Option.some.inj hinfo']; exact ⟨trivial, by rintro ⟨n, b0, hm⟩; simp at hm⟩
              exact ⟨info, by rw [hctxb_eq]; exact hinfo, hprop.1, hprop.2⟩)
            (by rw [hctxb_eq]; exact hbt)
            (by
              rw [hctxb_eq, hps']
              exact cases_join_parent_ok hS h hK hJ hJL hparD
                (by rw [← hps']; exact hbf) (by rw [← hps']; exact hlive)
                (by rw [← hps']; exact hLj_par) (.inl ⟨hparRef, rfl⟩) hok hpk)
        · have hb_nvb : Code.NotValBinder p.fvarId (addDecForDeadParamsF ctxb (jpParamsF #[p] Lb) b' Lb).1 := by
            have hKbp : (K.bindParams [p] p.fvarId).isSome = true := by
              simp [KCtx.bindParams, KCtx.bind_self]
            have h1 : Code.NotValBinder p.fvarId b := Code.RcPre.notValBinder hKbp hpb
            have hJb_live : JLOf ctxb JK := by rw [JLOf, jlOf_eq hjp_b]; exact hJL
            have hJK_b : ∀ j' y, JK.live j' y → (K.bindParams [p] y).isSome := by
              intro j' y ⟨jp', hjp', hy⟩
              have := hJ j'; simp only [hjp'] at this
              obtain ⟨Kj, Lj', Dj, hLj', -, -, hjl, -, hsub, hjlok, -⟩ := this
              have h1' := hjlok.scope y (.inl ((hjl y).2 hy))
              obtain ⟨iy, hiy⟩ := Option.isSome_iff_exists.1 h1'
              obtain ⟨iy', hiy', -⟩ := hsub y iy hiy
              have hne : y ≠ p.fvarId := ne_of_some hp hiy'
              rw [KCtx.bindParams_not_mem (by simpa using hne)]; simp [hiy']
            have h2 := codeF_rcInsLive sp jpp b ctxb hpb hJb_live hJK_b (fun _ _ => True.intro)
            have h3 := ins_deadSteps h2 ctxb [p] ihb.live (fun _ _ => True.intro) hnd
            rw [addDecForDeadParamsF_jpParamsF, addDecForDeadParamsF_eq]
            exact h3.notValBinder h1
          have hJ_clear : clearBackJCtx p.fvarId J = J := by
            refine clearBackJCtx_eq_self fun j' ji hj' => ?_
            have := hJ j'
            cases hjk' : JK j' with
            | none => simp only [hjk'] at this; rw [this] at hj'; cases hj'
            | some jp' =>
              simp only [hjk'] at this
              obtain ⟨Kj, Lj', Dj, -, hJi, -, -, -, hsub, -⟩ := this
              rw [hJi] at hj'; cases hj'
              dsimp only [canon]
              cases hkp : Kj p.fvarId with
              | none => exact ctxOf_none hkp
              | some i0 =>
                obtain ⟨i0', hi0', -⟩ := hsub p.fvarId i0 hkp
                rw [hp] at hi0'; cases hi0'
          have hΓ_clear : clearBackCtx p.fvarId
              ((canon K (fun _ => False) (addDecForDeadParamsF ctxb (jpParamsF #[p] Lb) b' Lb).2
                  ctx.derivedValMap).bindParams (fun x => if x = p.fvarId then [parent] else [])
                (jpParamsF #[p] Lb).toList)
              = (canon K (fun _ => False) (addDecForDeadParamsF ctxb (jpParamsF #[p] Lb) b' Lb).2
                  ctx.derivedValMap).bindParams (fun _ => []) (jpParamsF #[p] Lb).toList := by
            rw [hps']
            funext x
            unfold clearBackCtx
            change (if x = p.fvarId then Option.map clearInfo ((canon K (fun _ => False)
                (addDecForDeadParamsF ctxb #[p'] b' Lb).2 ctx.derivedValMap).bindParams
                (fun x => if x = p.fvarId then [parent] else []) [p'] x) else _) = _
            simp only [RcCtx.bindParams, RcCtx.bind, RcCtx.set, p', hpr, ite_true]
            by_cases hx : x = p.fvarId
            · subst hx; simp [clearInfo, clearMode]
            · simp [hx]
          have hbt_clear : RcTyped S retTy rl? J
              ((canon K (fun _ => False) (addDecForDeadParamsF ctxb (jpParamsF #[p] Lb) b' Lb).2
                  ctx.derivedValMap).bindParams (fun _ => []) (jpParamsF #[p] Lb).toList)
              (addDecForDeadParamsF ctxb (jpParamsF #[p] Lb) b' Lb).1 := by
            have := rcTyped_clearBack (pId := p.fvarId) hbt hb_nvb
            rwa [hJ_clear, hΓ_clear] at this
          refine jp_ok_gen h hK hJ hpre (fun _ => [])
            (by rw [hctxb_eq]; exact ihb)
            (by rw [hctxb_eq]; exact hbf)
            (fun _ _ _ _ hq => by cases hq)
            (by rw [hctxb_eq]; exact hbt_clear)
            (by
              rw [hctxb_eq, hps']
              exact cases_join_parent_ok hS h hK hJ hJL hparD
                (by rw [← hps']; exact hbf) (by rw [← hps']; exact hlive)
                (by rw [← hps']; exact hLj_par) (.inr ⟨hparNP, rfl⟩) hok hpk)
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩ =>
    have hpre' := hpre
    obtain ⟨-, i, hd, hnt, -, halts, -⟩ := hpre'
    have hap := alts_rcPre_mem halts
    have hres
        : ∀ alt ∈ alts,
          AltStr sp jpp ctx K JK d alt ∧ AltOk S retTy rl? sp jpp ctx K E JK J d alt := fun alt ha => by
      have hlt :=
        Sem.sizeOf_lt_cases (tn := tn) (rt := rt) (d := d) (alts := ⟨alts⟩) (a := alt)
          (Array.mem_toList_iff.1 ha)
      have hR' : ∀ y, Code.ResetTarget alt.getCode y → R y := fun y hy =>
        hR y (alts_resetTarget_mem ha hy)
      have hpa := hap alt ha
      match alt, hlt, hR', hpa with
      | .ctorAlt c k hh, hlt, hR', hpa =>
        have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
        by_cases hx : i.Excludes c
        · obtain ⟨hdl, hdj⟩ :=
            codeF_dead sp h jpp k (ctorAltCtx ctx d c) hpa
              ((DeadInv.ofCtxInv h hJ).congr rfl rfl rfl fun _ => refine_isSome)
          exact ⟨
            ⟨
              codeF_live sp jpp k _ hpa hJL,
              LOk.ofDead h hK (hdl.congr rfl rfl fun _ => refine_isSome),
              hdj
            ⟩,
            fun hn => absurd hx (hn i hd)
          ⟩
        · have hok : AltOk S retTy rl? sp jpp ctx K E JK J d (.ctorAlt c k hh) := fun _ =>
            codeF_typed hS jpp k (ctorAltCtx ctx d c) (K.refine d c) E JK J
              (h.refine hd hnt (KInfo.nonref_of_not_excludes hx) (KInfo.shape_of_not_excludes hx))
              hK.refine (hJ.refine hd hnt) hJL hE.refine hR' hpa
          exact ⟨hok.str hd hnt (fun _ _ _ he => by cases he; exact hx), hok⟩
      | .default k, hlt, hR', hpa =>
        have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
        have hok : AltOk S retTy rl? sp jpp ctx K E JK J d (.default k) :=
          codeF_typed hS jpp k ctx K E JK J h hK hJ hJL hE hR' hpa
        exact ⟨hok.str hd hnt (fun _ _ _ he => by cases he), hok⟩
      | .alt .., _, _, hpa => exact hpa.elim
    exact cases_ok h hK hE hpre (fun alt ha => (hres alt ha).1) fun alt ha => (hres alt ha).2
  | .jmp j as =>
    exact jmp_ok h hK hJ hpre
  | .return x =>
    exact ret_ok h hK x hpre
  | .returnValues args hh =>
    exact returnValues_ok h hK hpre
  | .unreach ty =>
    exact unreach_ok h hK ty
  | .sset x i off y ty k hh =>
    exact sset_ok h hK hJ hE hpre
      (codeF_typed hS jpp k ctx K E JK J h hK hJ hJL hE hR hpre.2.2.2.2.2)
  | .uset x i y k hh =>
    exact uset_ok h hK hJ hE hpre
      (codeF_typed hS jpp k ctx K E JK J h hK hJ hJL hE hR hpre.2.2.2.2)
  | .oset .. | .setTag .. | .inc .. | .dec .. | .del .. | .fun .. => exact hpre.elim
termination_by sizeOf c
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *; omega)

end Lean.Compiler.LCNF.ExplicitRcModel

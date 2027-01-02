module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimSharedFast
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.SimMain
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.ParamsFrame
import all Lean.Compiler.LCNF.Basic

/-!
Adequacy of the Heap level with respect to the Impure-level semantics for code that is well-typed in
`RcTypedTok`, the ownership typing with reused tokens.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

variable {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop}

def Args.fvList (as : Array (Arg .impure)) : List FVarId :=
  as.toList.filterMap fun
    | .fvar x => some x
    | _ => none

theorem Args.mem_fvList {as : Array (Arg .impure)} {x : FVarId} (h : Arg.fvar x ∈ as)
    : x ∈ Args.fvList as :=
  List.mem_filterMap.2 ⟨.fvar x, Array.mem_toList_iff.2 h, rfl⟩

/-- The variables that `v` may read. -/
def LetValue.fvList : LetValue .impure → List FVarId
  | .fvar f as => f :: Args.fvList as
  | .ctor _ as _ | .fap _ as _ | .pap _ as _ => Args.fvList as
  | .oproj _ y _
  | .uproj _ y _
  | .sproj _ _ y _
  | .reset _ y _
  | .box _ y _
  | .unbox y _
  | .isShared y _ =>
    [y]
  | .reuse y _ _ as _ => y :: Args.fvList as
  | _ => []

theorem LetValue.mem_fvList {v : LetValue .impure} {x : FVarId} (h : LetValue.fv v x)
    : x ∈ LetValue.fvList v := by
  cases v <;> simp only [LetValue.fv] at h <;> simp only [LetValue.fvList]
  all_goals
    first
    | exact (by subst h; simp)
    | exact Args.mem_fvList h
    | (
        rcases h with rfl | h
        · simp
        · exact List.mem_cons_of_mem _ (Args.mem_fvList h)
      )
    | exact h.elim

mutual

/-- A list of the variables that `Code.fv` may hold for. -/
def Code.fvList : Code .impure → List FVarId
  | .let decl k => LetValue.fvList decl.value ++ Code.fvList k
  | .letValues _ _ as k _ => Args.fvList as ++ Code.fvList k
  | .jp ⟨_, _, _, _, body⟩ k => Code.fvList body ++ Code.fvList k
  | .jmp _ as => Args.fvList as
  | .cases ⟨_, _, d, ⟨alts⟩⟩ => d :: Alts.fvList alts
  | .return y => [y]
  | .returnValues as _ => Args.fvList as
  | .unreach _ => []
  | .oset y _ a k _ => y :: Args.fvList #[a] ++ Code.fvList k
  | .uset y _ z k _ | .sset y _ _ z _ k _ => y :: z :: Code.fvList k
  | .setTag y _ k _ | .inc y _ _ _ k _ | .dec y _ _ _ _ k _ | .del y k _ => y :: Code.fvList k
  | .fun .. => []

def Alts.fvList : List (Alt .impure) → List FVarId
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.fvList k ++ Alts.fvList alts

end

mutual

theorem Code.mem_fvList : ∀ {c : Code .impure} {x : FVarId}, Code.fv c x → x ∈ Code.fvList c
  | .let decl k, x, h => by
    simp only [Code.fv] at h
    simp only [Code.fvList, List.mem_append]
    rcases h with h | ⟨-, h⟩
    · exact .inl (LetValue.mem_fvList h)
    · exact .inr (Code.mem_fvList h)
  | .letValues _ _ as k _, x, h => by
    simp only [Code.fv] at h
    simp only [Code.fvList, List.mem_append]
    rcases h with h | ⟨-, h⟩
    · exact .inl (Args.mem_fvList h)
    · exact .inr (Code.mem_fvList h)
  | .jp ⟨_, _, _, _, body⟩ k, x, h => by
    simp only [Code.fv] at h
    simp only [Code.fvList, List.mem_append]
    rcases h with ⟨-, h⟩ | h
    · exact .inl (Code.mem_fvList h)
    · exact .inr (Code.mem_fvList h)
  | .jmp _ as, x, h => by
    simp only [Code.fv] at h; exact Args.mem_fvList h
  | .cases ⟨_, _, d, ⟨alts⟩⟩, x, h => by
    simp only [Code.fv] at h
    simp only [Code.fvList, List.mem_cons]
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (Alts.mem_fvList h)
  | .return y, x, h => by
    simp only [Code.fv] at h; simp [Code.fvList, h]
  | .returnValues as _, x, h => by
    simp only [Code.fv] at h; exact Args.mem_fvList h
  | .unreach _, x, h => by
    simp [Code.fv] at h
  | .oset y _ a k _, x, h => by
    simp only [Code.fv] at h
    simp only [Code.fvList, List.cons_append, List.mem_cons, List.mem_append]
    rcases h with rfl | h | h
    · exact .inl rfl
    · exact .inr (.inl (Args.mem_fvList (by simp [h])))
    · exact .inr (.inr (Code.mem_fvList h))
  | .uset y _ z k _, x, h
  | .sset y _ _ z _ k _, x, h => by
    simp only [Code.fv] at h
    simp only [Code.fvList, List.mem_cons]
    rcases h with rfl | rfl | h
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (Code.mem_fvList h))
  | .setTag y _ k _, x, h
  | .inc y _ _ _ k _, x, h
  | .dec y _ _ _ _ k _, x, h
  | .del y k _, x, h => by
    simp only [Code.fv] at h
    simp only [Code.fvList, List.mem_cons]
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (Code.mem_fvList h)
  | .fun .., x, h => by simp [Code.fv] at h

theorem Alts.mem_fvList
    : ∀ {alts : List (Alt .impure)} {x : FVarId}, Alts.fv alts x → x ∈ Alts.fvList alts
  | [], x, h => by simp [Alts.fv] at h
  | .ctorAlt _ k _ :: alts, x, h
  | .default k :: alts, x, h
  | .alt _ _ k _ :: alts, x, h => by
    simp only [Alts.fv] at h
    simp only [Alts.fvList, List.mem_append]
    rcases h with h | h
    · exact .inl (Code.mem_fvList h)
    · exact .inr (Alts.mem_fvList h)

end

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}

/-- A `let` that fails at runtime is never reached. -/
theorem sim_deadEndTok
    {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok} {Γ : RcCtx}
    {X : TokCtx} {decl : LetDecl .impure} {k : Code .impure} (hd : LetValue.DeadEnd S Γ decl.value)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.let decl k) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  simp only [impureWp_unfold] at hwp
  refine (Impure.LetValue.wp_deadEnd hd hwp fun y pv ⟨j, hy, hj⟩ hpv => ?_).elim
  obtain ⟨pv', hv, hf⟩ := hX.inv.frame.facts (hX.ctx_g hy) (by simp [VarInfo.IsLive, hj.1])
  have hpv' := hf.hp
  rw [(hX.val_g (hX.domV y (by simp [hy]))).1, hpv] at hpv'
  cases hpv'
  exact hf.nonPtr hj

private theorem evalArgs_getElem?_impure
    {ρp : Impure.ValEnv} : ∀ {as : List (Arg .impure)} {vs : List Impure.Val},
      as.mapM ρp.evalArg = some vs → ∀ {i : Nat} {a : Arg .impure}, as[i]? = some a →
      ∃ pv, ρp.evalArg a = some pv ∧ vs[i]? = some pv
  | [], _, _, _, _, ha => by simp at ha
  | a₀ :: as, vs, hev, 0, a, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hev
    obtain ⟨v, hv, ws, _, rfl⟩ := hev
    exact ⟨v, hv, rfl⟩
  | a₀ :: as, vs, hev, i + 1, a, ha => by
    simp only [List.getElem?_cons_succ] at ha
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hev
    obtain ⟨v, _, ws, hws, rfl⟩ := hev
    exact evalArgs_getElem?_impure hws ha

private theorem hasTys_getElem?_impure
    : ∀ {ps : List (Param .impure)} {vs : List Impure.Val},
      Impure.Val.HasTys ps vs → ∀ {i : Nat} {p : Param .impure} {v : Impure.Val},
      ps[i]? = some p → vs[i]? = some v → v.HasTy p.type
  | [], [], _, _, _, _, hp, _ => by simp at hp
  | p₀ :: ps, v₀ :: vs, ⟨h0, ht⟩, 0, p, v, hp, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hv
    subst hp hv
    exact h0
  | p₀ :: ps, v₀ :: vs, ⟨_, ht⟩, i + 1, p, v, hp, hv =>
    hasTys_getElem?_impure ht (by simpa using hp) (by simpa using hv)

/-- A `letValues` that fails at runtime is never reached. -/
theorem sim_deadEndLetValuesTok
    {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok} {Γ : RcCtx}
    {X : TokCtx} {ps : Array (Param .impure)} {f : Name} {as : Array (Arg .impure)}
    {k : Code .impure} {h} {fps : Array (Param .impure)} {i : Nat} {p : Param .impure}
    {a : Arg .impure}
    (hfps : S.params f = some fps) (hi : fps[i]? = some p) (hty : p.type = ImpureType.object)
    (ha : as[i]? = some a) (hnp : Γ.ArgNonPtr a)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X (.letValues ps f as k h) := by
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX _ _ _ _ _ _ _ hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  let .letValues _ hpeval hcall _ := hwp
  have htys : Impure.Val.HasTys fps.toList _ := hcall.1 fps hfps
  have hpi : fps.toList[i]? = some p := by simpa using hi
  have hai : as.toList[i]? = some a := by simpa using ha
  obtain ⟨pv, hpv, hvi⟩ := evalArgs_getElem?_impure hpeval hai
  have htyv : pv.HasTy ImpureType.object := hty ▸ hasTys_getElem?_impure htys hpi hvi
  cases a with
  | erased =>
    simp only [Impure.ValEnv.evalArg, Option.some.injEq] at hpv
    subst hpv
    exact htyv.elim
  | fvar y =>
    obtain ⟨j, hy, hj⟩ := hnp
    obtain ⟨pv', hv, hf⟩ := hX.inv.frame.facts (hX.ctx_g hy) (by simp [VarInfo.IsLive, hj.1])
    have hpv' := hf.hp
    rw [(hX.val_g (hX.domV y (by simp [hy]))).1] at hpv'
    simp only [Impure.ValEnv.evalArg] at hpv
    rw [hpv] at hpv'
    cases hpv'
    exact ((hf.nonPtr hj).1 htyv).elim
  | type _ h => nomatch h

/-- Simulation of `RcTypedTok` code. -/
theorem RcTypedTok.simGoal
    (hG : Δp.AdmitsConsts consts G) (hcs : ∀ c, consts c → S.params c = some #[])
    (hSrl : S.ResultLayoutsOk)
    {retTy : Expr} {rl? : Option ResultLayout} {V : List FVarId} {J : RcJCtxTok} {Γ : RcCtx}
    {X : TokCtx} {c : Code .impure}
    (ht : RcTypedTok S retTy rl? J Γ X c)
    : SimGoalTok S consts G Init Δp retTy rl? V J Γ X c := by
  induction ht with
  | weaken hd hwf hXd _ ih => exact sim_weakenTok hd hwf hXd ih
  | weakenJ hJ _ ih => exact sim_weakenJTok hJ ih
  | cover hti hfl hfy hyo hcons hwf₁ _ ih => exact sim_coverTok hti hfl hfy hyo hcons hwf₁ ih
  | convert hti hfl hgar _ _ _ ih => exact sim_convertTok hti hfl hgar ih
  | leak hcons hwf _ ih => exact sim_leakTok hcons hwf ih
  | reback hf hzp hz hm hp hpm hig _ ih => exact sim_rebackTok hf hzp hz hm hp hpm hig ih
  | let_ hx hxt hlet hd hwf _ ih => exact sim_letTok hG hcs hSrl hx hxt hlet hd hwf ih
  | deadEnd hd => exact sim_deadEndTok hd
  | letValues hps hnd hrl hpos hty hne hder hfps hsz hfit hcons hwf₁ hbl hd hwf₂ _ ih =>
    exact sim_letValuesTok hcs hps hnd hrl hpos hty hne hder hfps hsz hfit hcons hwf₁ hbl hd hwf₂ ih
  | deadEndLetValues hfps hi hty ha hnp => exact sim_deadEndLetValuesTok hfps hi hty ha hnp
  | isShared hv hdx hdt hty hx hir _ _ ih => exact sim_isSharedTok hv hdx hdt hty hx hir ih
  | isSharedCases ts hv hcd hdx hdt hty hx hm hn _ hpr hts _ _ _ ih₀ ih₁ ihd =>
    exact sim_isSharedCasesTok ts hv hcd hdx hdt hty hx hm hn hpr hts ih₀ ih₁ ihd
  | tokOproj hv hdx hdt hti hfl hjg hty _ ih =>
    exact sim_tokOprojTok hv hdx hdt hti hfl hjg hty ih
  | oset hti hfl hyo hcons hwf hJ _ ih =>
    exact sim_osetTok hti hfl hyo hcons hwf hJ ih
  | setTag hti hfl hcidx hJ _ ih =>
    exact sim_setTagTok hti hfl hcidx hJ ih
  | del hti _ ih =>
    exact sim_delTok hti ih
  | flagCases hd hti hfl _ _ _ ih₀ ih₁ ihd =>
    exact sim_flagCasesTok hd hti hfl ih₀ ih₁ ihd
  | jp ji hJ hps hsub _ hsubT hwf _ _ _ ihb ihk =>
    exact sim_jpTok ji hJ hps hsub hsubT hwf ihb ihk
  | jpDead hJ _ ih =>
    exact sim_jpDeadTok hJ ih
  | jmp hji hkind hlen hfit hcons hbb hd hJT =>
    exact sim_jmpTok hji hkind hlen hfit hcons hbb hd hJT
  | jmpReset hji hkind hps hc _ hcb hA hB hd =>
    exact sim_jmpResetTok hji hkind hps hc hcb hA hB hd
  | jmpReuse hji hkind hps ha hm hfit hd hJT =>
    exact sim_jmpReuseTok hji hkind hps ha hm hfit hd hJT
  | cases hx hl hig hwf _ _ ihc ihd => exact sim_casesTok hx hl hig hwf ihc ihd
  | ret hx hk hcons hno => exact sim_retTok hx hk hcons hno
  | returnValues hrl hpos has hlen hobjs ht hlt hty hcons hno =>
    exact sim_returnValuesTok hrl hpos has hlen hobjs ht hlt hty hcons hno
  | unreach => exact sim_unreachTok
  | inc hx hm hpers hchk hobj _ _ ih => exact sim_incTok hx hm hpers hchk hobj ih
  | dec hx hm hd hwf hpers hchk hobj ho _ ih => exact sim_decTok hx hm hd hwf hpers hchk hobj ho ih
  | uset hx hm hy hly hty hJ _ ih => exact sim_usetTok hx hm hy hly hty hJ ih
  | sset hx hm hy hly hyt hty hJ _ ih => exact sim_ssetTok hx hm hy hly hyt hty hJ ih

end

theorem RcCtx.withGhosts_nil (Γ : RcCtx) : Γ.withGhosts [] = Γ := by
  funext y; simp [RcCtx.withGhosts]

/-- The invariant at the entry of a function body, without tokens. -/
theorem SimInvTok.params
    {Init : Name → Prop} {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {V : List FVarId}
    {ps : Array (Param .impure)} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
    (hinv : SimInv S consts G Init σ₀ R E σ (paramsCtx ps) ρp ρh)
    (hV : ∀ p ∈ ps.toList, p.fvarId ∈ V)
    : SimInvTok S consts G Init σ₀ R E V σ (paramsCtx ps) {} ρp ρh := by
  have hpc
      : ∀ y,
        (paramsCtx ps y).isSome
          → ∃ p ∈ ps.toList,
            y = p.fvarId ∧ paramsCtx ps y = some (RcCtx.paramInfo (fun _ => []) p) := fun y hy => by
    rcases RcCtx.bindParams_apply (backs := fun _ => []) (Γ := fun _ => none) (ps := ps.toList) y
      with h | h
    · simp only [paramsCtx] at hy; rw [h] at hy; cases hy
    · exact h
  refine ⟨
    [],
    ρp,
    ρh,
    ⟨
      List.nodup_nil,
      List.nodup_nil,
      (fun g hg => by simp [Ghosts.ids] at hg),
      (fun _ _ => ⟨rfl, rfl⟩),
      ?_,
      (fun y hy => ?_),
      (fun t ht => by simp at ht),
      (fun t ti h => by cases h),
      (fun g t k h => by simp at h),
      (fun t t' a _ h => by simp at h),
      (fun y q k h => by cases h),
      (fun y b h => by cases h),
      (fun y h => by cases h),
      (fun y i n e ps' hy hm p hp => ?_)
    ⟩
  ⟩
  · have e : Ghosts.ids [] = [] := rfl
    rw [e, RcCtx.withGhosts_nil]
    exact hinv
  · obtain ⟨p, hp, rfl, -⟩ := hpc y hy; exact hV p hp
  · obtain ⟨p', hp', rfl, h⟩ := hpc y (by simp [hy])
    rw [hy] at h
    cases h
    simp only [RcCtx.paramInfo, RcCtx.paramMode] at hm
    split at hm
    · split at hm
      · cases hm; simp at hp
      · cases hm
    · cases hm

/--
A declaration whose body is well-typed in `RcTypedTok` satisfies its derived contract.
-/
theorem Heap.Decl.wp_of_rcTypedTok
    {Δp : Impure.Env} (hG : Δp.AdmitsConsts consts G)
    (hcs : ∀ c, consts c → S.params c = some #[])
    (hSrl : S.ResultLayoutsOk)
    {decl : Decl .impure}
    (hagree : S.params decl.name = some decl.params ∧ borrowedDerived decl.name = none
      ∧ S.ret decl.name = some decl.type)
    (hconst : Decl.IsConst decl → consts decl.name) (htyped : Decl.RcTypedTok S decl)
    (huniq : Decl.UniqueBinders decl)
    (hnull : ∀ c, decl.value = .code c → Code.NullaryIn (NullaryOk S consts consts) c)
    {args : List Heap.Val} {tr : Impure.Trace} {σ : Heap.State} {Q : Heap.Post}
    (hc : Heap.ofImpure S consts G consts Δp decl.name args tr σ Q)
    (hp : ∀ pargs tr Qp, Δp decl.name pargs tr Qp → Impure.Decl.wp S Δp decl pargs tr Qp)
    : Heap.Decl.wp S (Heap.ofImpure S consts G consts Δp) decl args tr σ Q := by
  obtain ⟨hnc, ps, pargs, Qp, E, hps, hΔ, hty, hargs, hheap, hglob, hQ⟩ := hc
  rw [hagree.1, Option.some.injEq] at hps
  subst hps
  have hhtys : Heap.Val.HasTys decl.params.toList args := Heap.Val.hasTys_of_argsOk hty hargs
  have hext : Heap.Call S (Heap.ofImpure S consts G consts Δp) decl.name args tr σ
      (fun t' r σ' => ∃ seg, t' = tr ++ seg ∧ (∀ sig, S decl.name = some sig → r.HasABI sig) ∧ Q seg r σ') :=
    ⟨fun ps' hps' => by rw [hagree.1] at hps'; cases hps'; exact hhtys,
     Q, ⟨hnc, decl.params, pargs, Qp, E, hagree.1, hΔ, hty, hargs, hheap, hglob, hQ⟩,
     fun t' _ _ h habi => ⟨t', rfl, habi, h⟩⟩
  have hlen := hargs.length
  rw [Array.length_toList] at hlen
  have hwp := (hp pargs tr Qp hΔ).2
  unfold Heap.Decl.wp
  unfold Decl.RcTypedTok at htyped
  unfold Decl.UniqueBinders Decl.paramIds at huniq
  refine ⟨hhtys, ?_⟩
  split at hwp
  · rename_i c hv
    rw [hv] at htyped huniq ⊢
    have hpos : 0 < decl.params.size := Nat.pos_of_ne_zero fun h => hnc (hconst ⟨h, c, hv⟩)
    have hnd := List.nodup_append.1 huniq
    let V := decl.params.toList.map (·.fvarId) ++ Code.binders c ++ Code.fvList c
    refine RcTypedTok.simGoal (V := V) hG hcs hSrl htyped
      (SimInvTok.params
        ⟨FrameOk.params hnd.1 hargs hheap hty, FootOk.refl σ _, hglob, Preserve.refl σ E⟩
        fun p hp => by simp [V, List.mem_map_of_mem hp])
      ?_ hnd.2.1 (hnull c hv)
      (fun x hx => by simp [V, Code.mem_fvList hx])
      (fun x hx => by simp [V, hx])
      (fun _ _ h => nomatch h)
      ?_ hwp
    · intro x hx
      rw [Impure.ValEnv.bindAll_apply_of_not_mem (fun hm => hnd.2.2 x hm x hx rfl)]
      rfl
    · refine ⟨fun t' pr ⟨_, _, _, hrl, _⟩ rl hrl_eq => hrl rl hrl_eq, ?_⟩
      intro t' pr r σ' ⟨seg, hseg, hty', hrl_pr, hpr⟩ hrep hkind hheap' hfp hpres hfoot hglob'
      have hrel : S.relevantArgs decl.name args = relevantArgs decl.params.toList args := by
        simp [Sigs.relevantArgs, hagree.1]
      obtain ⟨sig, hsig, hsig_ty⟩ : ∃ sig, S decl.name = some sig ∧ sig.signature.type = decl.type := by
        have hret := hagree.2.2
        simp only [Sigs.ret, Option.map_eq_some_iff] at hret
        exact hret
      have hrl_sig : S.resultLayout decl.name = sig.resultLayout := by
        simp [Sigs.resultLayout, hsig]
      rw [hrl_sig] at hkind
      have hne : args ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
      have ⟨habi, hheap'', hfp'⟩ :
          r.HasABI sig ∧ HeapOk S σ' (E ++ r.addrs) ∧
          ∀ a ∈ r.addrs, Footprint σ (S.relevantArgs decl.name args) a ∨ σ'.Persistent a := by
        cases hrl : sig.resultLayout with
        | none =>
          rw [hrl] at hkind
          obtain ⟨v, rfl, hk⟩ := hkind
          have hhty := Heap.Val.hasTy_of_valRep hty' hk hrep
          refine ⟨by simp only [Heap.RetVal.HasABI, hrl, hsig_ty]; exact ⟨v, rfl, hhty⟩,
            by simpa [Heap.RetVal.addrs, resHandles_eq_addrs hhty] using hheap',
            fun a ha => hrel ▸ hfp a ha fun _ => by
              cases v with
              | ptr b => exact hhty.possibleRef_of_ptr
              | _ => simp [Heap.RetVal.addrs, Heap.Val.addrs] at ha⟩
        | some rl =>
          rw [hrl] at hkind
          obtain ⟨objs, tag, hunp, hlen_objs⟩ := hkind
          have hmulti : ∃ vs, r = .multi vs := by
            cases r with
            | single _ => simp [Heap.RetVal.UnpackMulti] at hunp
            | multi vs => exact ⟨vs, rfl⟩
          obtain ⟨vs, rfl⟩ := hmulti
          refine ⟨by simp only [Heap.RetVal.HasABI, hrl]; exact ⟨objs, tag, hunp, hlen_objs⟩,
            hheap',
            fun a ha => hrel ▸ hfp a ha fun h => by simp [Heap.RetVal.IsSingle] at h⟩
      refine ⟨
        seg,
        hseg,
        fun sig' hsig' => by rw [hsig, Option.some.injEq] at hsig'; subst hsig'; exact habi,
        hQ seg r σ' ⟨
          hpres,
          hrel ▸ hfoot,
          hglob',
          sig,
          pr,
          hsig,
          habi,
          hpr,
          hsig_ty ▸ hty',
          fun rl hrl => hrl_pr rl (by simp [Sigs.resultLayout, hsig, hrl]),
          hrep,
          hfp',
          ?_
        ⟩
      ⟩
      rw [hagree.2.1]
      exact ⟨hheap'', fun h => absurd h hne⟩
  · rename_i hv
    rw [hv]
    exact hext

/--
Adequacy for `RcTypedTok`: if every declaration of `decls` is well-typed in `RcTypedTok` and
satisfies its Impure-level contracts `Δp`, then it satisfies the derived Heap-level contracts, in
states in which all global constants `consts` are initialized.
-/
theorem rc_adequate
    {Δp : Impure.Env} {decls : Array (Decl .impure)}
    (hagree : S.Agrees decls) (hconsts : ∀ decl ∈ decls, Decl.IsConst decl → consts decl.name)
    (hcs : ∀ c, consts c → S.params c = some #[]) (hSrl : S.ResultLayoutsOk)
    (htyped : ∀ decl ∈ decls, Decl.RcTypedTok S decl)
    (huniq : ∀ decl ∈ decls, Decl.UniqueBinders decl)
    (hnull
      : ∀ decl ∈ decls, ∀ c, decl.value = .code c → Code.NullaryIn (NullaryOk S consts consts) c)
    (hG : Δp.AdmitsConsts consts G) (hp : Impure.ModuleOk S Δp decls)
    : Heap.ModuleOk S (Heap.ofImpure S consts G consts Δp) decls := ⟨
  fun decl hdecl _ _ _ _ hc =>
    Heap.Decl.wp_of_rcTypedTok hG hcs hSrl (hagree decl hdecl) (hconsts decl hdecl)
      (htyped decl hdecl) (huniq decl hdecl) (hnull decl hdecl) hc (hp.1 decl hdecl),
  hagree.heapSigAgrees
⟩

end Lean.Compiler.LCNF.Sem

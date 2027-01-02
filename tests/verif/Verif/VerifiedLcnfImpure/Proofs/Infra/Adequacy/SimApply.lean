module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.SimJump
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.ApplyRec
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! Simulation of closure application (`lean_apply_n`). -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-- The objects of the tokens among the variables `xs`. -/
def tokenAddrs (Γ : RcCtx) (ρh : Heap.ValEnv) (xs : List FVarId) : List Addr :=
  xs.flatMap fun z =>
    match Γ z, ρh z with
    | some ⟨.token, _, _⟩, some (.ptr t) => [t]
    | _, _ => []

theorem mem_tokenAddrs
    {Γ : RcCtx} {ρh : Heap.ValEnv} {xs : List FVarId} {t : Addr} (h : t ∈ tokenAddrs Γ ρh xs)
    : ∃ z ∈ xs, ∃ j, Γ z = some j ∧ j.mode = .token ∧ ρh z = some (.ptr t) := by
  obtain ⟨z, hz, ht⟩ := List.mem_flatMap.1 h
  refine ⟨z, hz, ?_⟩
  revert ht
  split
  · grind
  · intro ht; cases ht

theorem tokenAddrs_mem
    {Γ : RcCtx} {ρh : Heap.ValEnv} {xs : List FVarId} {z : FVarId} {j : VarInfo} {t : Addr}
    (hz : z ∈ xs) (hj : Γ z = some j) (hm : j.mode = .token) (ht : ρh z = some (.ptr t))
    : t ∈ tokenAddrs Γ ρh xs := by
  refine List.mem_flatMap.2 ⟨z, hz, ?_⟩
  rcases j with ⟨m, ty, c⟩
  simp only at hm
  subst hm
  simp [hj, ht]

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γ Γ₀ Γ₁ Γ'' : RcCtx} {ρp : Impure.ValEnv}
  {ρh : Heap.ValEnv} {x : FVarId} {ty : Expr} {t : Impure.Trace} {Kp : Impure.Post}
  {K : Impure.Trace → Heap.Val → Heap.State → Prop}

/-- `let x := f as` for a closure `f`. -/
theorem sim_ap
    {Δp : Impure.Env} {f : FVarId} {as : Array (Arg .impure)}
    (hcs : ∀ c, consts c → S.params c = some #[]) (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (hxΓ : Γ x = none) (hty : IsObjTy ty) (hfo : ∃ i, Γ f = some i ∧ i.IsObj)
    (hobj : ∀ a ∈ as.toList, Γ.ArgObj a) (hc₀ : Γ.consume f = some Γ₀)
    (hc₁ : Γ₀.consumeArgs as.toList = some Γ₁)
    (hd : (Γ₁.unexcl.bind x ty (.obj 1 false none)).DropsTo Γ'') (hwf : Γ''.WF)
    (hwp : Impure.LetValue.wp S Δp ρp ty (.fvar f as) t Kp) (hKp : ∀ t r, Kp t r → r.HasTy ty)
    (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S (Heap.ofImpure S consts G Init Δp) ρh ty (.fvar f as) t σ K := by
  obtain ⟨i, hfi, hnt, hoth, -, -⟩ := consumeN_spec hc₀
  have hfobj : i.IsObj := by obtain ⟨i', hi', ho⟩ := hfo; rw [hfi] at hi'; cases hi'; exact ho
  have hfl : i.IsLive := by unfold VarInfo.IsLive; split <;> simp_all
  obtain ⟨pfn, fn, hff⟩ := hinv.frame.facts hfi hfl
  simp only [Impure.LetValue.wp, hff.hp, Option.Holds_bind, Option.Holds_pure, Option.some.injEq,
      exists_eq_left']
    at hwp
  obtain ⟨pvs, hpv, hwp⟩ := hwp
  have hlive : ∀ y, Arg.fvar y ∈ as.toList → ∃ j, Γ y = some j ∧ j.IsLive := fun y hy => by
    obtain ⟨j, hj, hl⟩ := consumeArgs_live hc₁ y hy
    by_cases hyf : y = f
    · subst hyf; exact ⟨i, hfi, hfl⟩
    · exact ⟨j, by rw [← hoth y hyf]; exact hj, hl⟩
  obtain ⟨vs, hvs, hrel⟩ := evalArgs_facts hinv.frame hlive hpv
  obtain ⟨hreps, hvobj, hvfp⟩ := hrel.objs hobj
  have hev : ρh.evalArgs as = some vs := hvs
  simp only [Heap.LetValue.wp, hff.hh, hev, Option.Holds_bind, Option.some.injEq, exists_eq_left']
  obtain ⟨xs, hc, hdom⟩ := hinv.frame.covers
  have hxs : x ∉ xs := fun h => by have := (hdom x).2 h; simp [hxΓ] at this
  have hW₀ : Weak Γ Γ₀ := consumeN_weak hc₀
  have hok₀ := hinv.frame.heap_of_covers hc
  have hok₁ : HeapOk S σ (E ++ frameHandles Γ₀ ρh xs ++ [] ++ fn.addrs) :=
    consume_heap hc₀ hinv.frame.valsOk hff.hh hc (by simpa using hok₀)
  obtain ⟨hok₂, hW₁⟩ :=
    consumeArgs_heap hc₁ (hinv.frame.valsOk.weak hW₀) ((ArgsObjIn.of_argObj hobj).weak hW₀) hvs
      (hW₀.covers hc) (M := fn.addrs) (by simpa using hok₁)
  rw [RcCtx.bind_eq] at hd
  obtain ⟨hW₂, hF₂, hfh₂⟩ := let_prep hinv.frame hxΓ ((hW₀.trans hW₁).trans Γ₁.weak_unexcl) hd hwf
  have hfh : frameHandles (Γ''.set x none) ρh xs = frameHandles Γ₁ ρh xs := by
    rw [hfh₂ xs hxs, RcCtx.unexcl_frameHandles]
  have hc₂ := hW₂.covers hc
  have hnoex : ∀ y j, (Γ''.set x none) y = some j → ¬j.IsExcl := fun y j hy =>
    (let_weak₁ hd).not_excl (fun z k hz => RcCtx.unexcl_not_excl hz) hy
  -- the values of variables that are not tokens cannot reach the objects of tokens
  have hunr
      : ∀ w j' pv v,
        Γ w = some j' → VarFacts σ (Footprint σ₀ R) ρp ρh E w j' pv v
          → ∀ t ∈ tokenAddrs (Γ''.set x none) ρh xs, ¬ σ.Reaches v t := by
    intro w j' pv v hj' hf t ht hr
    obtain ⟨z, -, j, hz, hm, hzt⟩ := mem_tokenAddrs ht
    obtain ⟨c, rfl⟩ := hr.isPtr
    have hig := hf.not_ignored_of_ptr rfl
    obtain ⟨j₀, hj₀, -, -, hle⟩ := hW₂ z j hz
    have hm₀ : j₀.mode = .token := by grind
    obtain ⟨⟨d, htd⟩, hth⟩ := hinv.frame.excl_obj hj₀ (.inr hm₀) hzt
    have hwz : w ≠ z := by rintro rfl; rw [hj₀] at hj'; cases hj'; exact hf.not_token hm₀
    have hct : c ≠ t := by
      rintro rfl; exact hinv.frame.noAlias z j₀ c hj₀ (.inr hm₀) hzt w j' hwz hj' hig hf.hh
    have hn : j'.mode ≠ .nonref := fun hn => by have := hf.mode; rw [hn] at this; exact (this) c rfl
    exact hok₀.unreached (List.mem_append_right _ (mem_frameHandles (hc.2 z (by simp [hj₀])) hth))
      htd (hinv.frame.prot hc hj' hn hf.hh) hct hr
  have hargs : ∀ v ∈ vs, ∀ t ∈ tokenAddrs (Γ''.set x none) ρh xs, ¬ σ.Reaches v t := by
    intro v hv t ht hr
    obtain ⟨a, ha, pv, hfa⟩ := hrel.exists_of_mem v hv
    cases a with
    | erased => obtain ⟨-, rfl⟩ := hfa.1 rfl; obtain ⟨_, h⟩ := hr.isPtr; cases h
    | fvar w =>
      obtain ⟨j', hj', hf⟩ := hfa.2 w rfl
      have hobj' : j'.IsObj := by
        obtain ⟨j'', hj'', ho⟩ := hobj _ ha; rw [hj'] at hj''; cases hj''; exact ho
      exact hunr w j' pv v hj' hf t ht hr
    | type _ h => cases h
  have hheld : Held S consts G Init σ₀ R E (E ++ frameHandles (Γ''.set x none) ρh xs)
      (tokenAddrs (Γ''.set x none) ρh xs) σ (fn :: vs) := by
    refine ⟨
      ?_,
      fun a ha => List.mem_append_left _ ha,
      hinv.foot,
      hinv.glob,
      hinv.pres,
      fun v hv b hr => ?_,
      fun t ht => ?_,
      fun v hv => ?_
    ⟩
    · grind
    · obtain ⟨c, rfl⟩ := hr.isPtr
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hinv.foot.reaches hok₀ ((hff.fp) c rfl) hr
      · exact hinv.foot.reaches hok₀ (hvfp _ hv c rfl) hr
    · obtain ⟨z, hz, j, hzj, hm, hzt⟩ := mem_tokenAddrs ht
      obtain ⟨hd', hth⟩ := hF₂.excl_obj hzj (.inr hm) hzt
      refine ⟨List.mem_append_right _ (mem_frameHandles hz hth), hd', fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hunr f i pfn _ hfi hff t ht
      · exact hargs v hv t ht
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact hff.hty.kindOk.2 hfobj.isObjTy
      · exact hvobj v hv
  refine apply_sim hcs (vs.length + 1) (Nat.lt_succ_self _) hheld (hff.rep) hreps hwp
    fun t' r σ' hpost => ?_
  obtain ⟨hh', ⟨pr, hKpr, hrep'⟩, hpres, hut⟩ := hpost
  have hheap : HeapOk S σ' (E ++ frameHandles (Γ''.set x none) ρh xs ++ r.addrs) := by
    simpa using hh'.heap
  have hF' :=
    hF₂.step hc₂ hheap.of_append hpres fun z j t d hz hex hzt htd => by
      rcases hex with hex | hm
      · exact absurd hex (hnoex z j hz)
      · rw [hut t (tokenAddrs_mem (hc₂.2 z (by simp [hz])) hz hm hzt), htd]
  have hty' := hKp _ pr hKpr
  have hhty := Heap.Val.hasTy_of_valRep hty' (KindOk.of_obj (hh'.obj r List.mem_cons_self) hty) hrep'
  refine hK _ pr r σ' hKpr hhty
    (FieldsKept.of_preserve hF₂ hc₂ hpres) ⟨
    let_finish hF' hc₂ hxs hd hwf ?_ ?_ (fun _ _ _ h => by split at h <;> cases h) ?_ ?_,
    hh'.foot,
    hh'.glob,
    hh'.pres
  ⟩
  · by_cases hpr : ty.isPossibleRef = true
    · cases r <;> simpa [infoHandles, hpr, Heap.Val.addrs] using hheap
    · simpa [infoHandles, hpr] using hheap.of_append
  · refine VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep' hty' hhty
      (fun _ h => by cases h)
      (fun a ha => hh'.reach r List.mem_cons_self a ?_)
      fun _ => ⟨(fun _ => by omega), (fun h => by cases h), fun _ _ h => by cases h⟩
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hh'.alloc_ptr List.mem_cons_self ha)
    rw [ha]
    exact .refl ho
  · grind [VarInfo.IsExcl]
  · intro _ a ha z j hz hex hza
    rcases hex with hex | hm
    · exact hnoex z j hz hex
    · obtain ⟨⟨d, had⟩, hah⟩ := hF'.excl_obj hz (.inr hm) hza
      rw [ha] at hheap
      simp only [Heap.Val.addrs] at hheap
      exact hheap.not_mem had
        (List.mem_append_right E (mem_frameHandles (hc₂.2 z (by simp [hz])) hah))

end

end Lean.Compiler.LCNF.Sem

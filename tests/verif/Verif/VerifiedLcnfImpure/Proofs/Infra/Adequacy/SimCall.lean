module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.CallFrame
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! Simulation of calls of functions and of reads of constants. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γ Γ₁ Γ'' : RcCtx} {ρp : Impure.ValEnv}
  {ρh : Heap.ValEnv} {x : FVarId} {ty : Expr} {t : Impure.Trace} {Kp : Impure.Post}
  {K : Impure.Trace → Heap.Val → Heap.State → Prop}

/-- What holds before a call with arguments `as` for parameters `ps`. -/
structure CallPre
    (S : Sigs) (consts : Name → Prop) (G : Name → Impure.Val → Prop) (Init : Name → Prop)
    (σ₀ σ : Heap.State) (R : List Heap.Val) (E : List Addr) (Γ Γ₁ Γ₂ : RcCtx) (ρp : Impure.ValEnv)
    (ρh : Heap.ValEnv) (x : FVarId) (ps : List (Param .impure)) (as : List (Arg .impure))
    (pvs : List Impure.Val) (vs : List Heap.Val) (xs : List FVarId)
    : Prop where
  hc : Covers Γ₂ xs
  hxs : x ∉ xs
  frame : FrameOk S σ (Footprint σ₀ R) Γ₂ ρp ρh E
  weak₁ : Weak Γ₁ Γ₂
  weak : Weak Γ Γ₂
  noExcl : ∀ y j, Γ₂ y = some j → ¬j.IsExcl
  argsOk : ArgsOk σ (E ++ frameHandles Γ₂ ρh xs) ps pvs vs
  heap : HeapOk S σ (E ++ frameHandles Γ₂ ρh xs ++ ownedArgs ps vs)
  reach : ∀ v ∈ relevantArgs ps vs, ∀ b, σ.Reaches v b → Footprint σ₀ R b ∨ σ.Persistent b
  tok
    : ∀ v ∈ relevantArgs ps vs, ∀ z j t,
      Γ₂ z = some j → j.mode = .token → ρh z = some (.ptr t) → ¬ σ.Reaches v t
  rel : ArgsRel (ArgFacts σ (Footprint σ₀ R) Γ ρp ρh E) as pvs vs
  prot
    : ∀ w j a,
      Γ₁ w = some j → j.mode ≠ .nonref → j.mode ≠ .token → ρh w = some (.ptr a)
        → σ.Prot (E ++ frameHandles Γ₂ ρh xs) a

variable {Δp : Impure.Env} {f : Name} {rt : Expr}

theorem call_pre
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none)
    {ps : List (Param .impure)} {as : List (Arg .impure)} (hlen : ps.length = as.length)
    (hfit : ArgsFit Γ ps as) (hcons : Γ.consumeArgsWith ps as = some Γ₁)
    (hwf₁ : Γ₁.PtrWF ρh) (hbl : BorrowArgsLive Γ₁ ps as)
    {ib : VarInfo} (hd : (Γ₁.unexcl.set x (some ib)).DropsTo Γ'')
    (hwf : Γ''.WF)
    {pvs : List Impure.Val} (htys : Impure.Val.HasTys ps pvs) (hpv : as.mapM ρp.evalArg = some pvs)
    : ∃ vs xs,
      as.mapM ρh.evalArg = some vs
        ∧ CallPre S consts G Init σ₀ σ R E Γ Γ₁ (Γ''.set x none) ρp ρh x ps as pvs vs xs := by
  obtain ⟨xs, hc, hdom⟩ := hinv.frame.covers
  have hxs : x ∉ xs := fun h => by have := (hdom x).2 h; simp [hxΓ] at this
  obtain ⟨vs, hvs, hrel⟩ := evalArgs_facts hinv.frame (consumeArgsWith_live hcons hbl hlen) hpv
  obtain ⟨hokc, hW₁⟩ :=
    consumeArgsWith_heap hcons hinv.frame.valsOk hvs hc (M := [])
      (by simpa using hinv.frame.heap_of_covers hc)
  have hF₁ := hinv.frame.weakP hW₁ hwf₁
  have hWu : Weak Γ Γ₁.unexcl := hW₁.trans Γ₁.weak_unexcl
  obtain ⟨hW₂, hF₂, hfh₂⟩ := let_prep hinv.frame hxΓ hWu hd hwf
  have hfh : frameHandles (Γ''.set x none) ρh xs = frameHandles Γ₁ ρh xs := by
    rw [hfh₂ xs hxs, RcCtx.unexcl_frameHandles]
  have hc₁ := hW₁.covers hc
  have hok₀ := hinv.frame.heap_of_covers hc
  have hprot
      : ∀ w j a,
        Γ₁ w = some j → j.mode ≠ .nonref → j.mode ≠ .token → ρh w = some (.ptr a)
          → σ.Prot (E ++ frameHandles (Γ''.set x none) ρh xs) a := fun w j a hj hn _ ha => by
    rw [hfh]; exact hF₁.prot hc₁ hj hn ha
  refine ⟨
    vs,
    xs,
    hvs,
    ⟨
      hW₂.covers hc,
      hxs,
      hF₂,
      Weak.trans Γ₁.weak_unexcl (let_weak₁ hd),
      hW₂,
      fun y j hy =>
        (Weak.trans Γ₁.weak_unexcl (let_weak₁ hd)
          |> fun _ => (let_weak₁ hd).not_excl (fun z k hz => RcCtx.unexcl_not_excl hz) hy),
      ?_,
      ?_,
      ?_,
      ?_,
      hrel,
      hprot
    ⟩
  ⟩
  · refine argsOk_of hW₁ (fun w j a hj hl hig ha => ?_) htys hrel hfit hbl hlen
    by_cases hn : j.mode = .nonref
    · obtain ⟨pv, hv, hf⟩ := hF₁.facts hj hl
      have := hf.mode
      rw [hn] at this
      rw [hf.hh] at ha
      cases ha
      exact absurd rfl ((this) a)
    · exact hprot w j a hj hn (fun h => by unfold VarInfo.IsLive at hl; rw [h] at hl; exact hl) ha
  · rw [hfh]; simpa using hokc
  · intro v hv b hr
    rcases relevant_facts hrel v hv with rfl | ⟨w, j, pv, -, hj, hig, hf⟩
    · obtain ⟨_, h⟩ := hr.isPtr; cases h
    · obtain ⟨c, rfl⟩ := hr.isPtr
      exact hinv.foot.reaches hok₀ ((hf.fp) c rfl) hr
  · intro v hv z j t hz hm hzt hr
    rcases relevant_facts hrel v hv with rfl | ⟨w, j', pv, -, hj', hig, hf⟩
    · obtain ⟨_, h⟩ := hr.isPtr; cases h
    · obtain ⟨c, rfl⟩ := hr.isPtr
      obtain ⟨j₀, hj₀, -, -, hle⟩ := hW₂ z j hz
      have hm₀ : j₀.mode = .token := by grind
      obtain ⟨⟨d, htd⟩, hth⟩ := hinv.frame.excl_obj hj₀ (.inr hm₀) hzt
      have hwz : w ≠ z := by rintro rfl; rw [hj₀] at hj'; cases hj'; exact hf.not_token hm₀
      have hct : c ≠ t := by
        rintro rfl; exact hinv.frame.noAlias z j₀ c hj₀ (.inr hm₀) hzt w j' hwz hj' hig hf.hh
      have hn : j'.mode ≠ .nonref := fun hn => by
        have := hf.mode; rw [hn] at this; exact (this) c rfl
      exact hok₀.unreached (List.mem_append_right _ (mem_frameHandles (hc.2 z (by simp [hj₀])) hth))
        htd (hinv.frame.prot hc hj' hn hf.hh) hct hr

/--
Shared call setup for `sim_fap` and `sim_fapDerived`: builds the `CallPre` invariant and reduces
`Heap.LetValue.wp` for a non-nullary `.fap` to handling the `ResultOk` postcondition.
-/
private theorem sim_fap_core
    {as : Array (Arg .impure)} {h} {ps : Array (Param .impure)} {ib : VarInfo}
    (hcs : ∀ c, consts c → S.params c = some #[]) (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (hxΓ : Γ x = none) (hne : as ≠ #[]) (hps : S.params f = some ps)
    (hlen : ps.size = as.size) (hfit : ArgsFit Γ ps.toList as.toList)
    (hcons : Γ.consumeArgsWith ps.toList as.toList = some Γ₁) (hwf₁ : Γ₁.WF)
    (hbl : BorrowArgsLive Γ₁ ps.toList as.toList)
    (hd : (Γ₁.unexcl.set x (some ib)).DropsTo Γ'') (hwf : Γ''.WF)
    (hwp : Impure.LetValue.wp S Δp ρp ty (.fap f as h) t Kp)
    (hres : ∀ pvs vs xs (P' : Impure.Post),
      (∀ t' r, P' t' r → (∀ rt, S.ret f = some rt → r.HasTy rt)
        → (∀ rl, S.resultLayout f = some rl → r.HasResultLayout rl) → Kp (t ++ t') r)
        → CallPre S consts G Init σ₀ σ R E Γ Γ₁ (Γ''.set x none) ρp ρh x ps.toList as.toList pvs vs
          xs
        → S.relevantArgs f vs = relevantArgs ps.toList vs
        → ∀ t' rv σ',
          ResultOk S consts G Init f vs (E ++ frameHandles (Γ''.set x none) ρh xs) (P' t') σ rv σ'
            → match S.resultLayout f with
              | none => Option.Holds do
                let .single v := rv | none
                K (t ++ t') v σ'
              | some rl => Option.Holds do
                let (objs, tag) ← rv.UnpackMulti
                objs.length = rl.numObjs ∧
                  σ'.alloc (.ctor { tag, objs, usizes := [], scalars := .empty 0 }) (K (t ++ t')))
    : Heap.LetValue.wp S (Heap.ofImpure S consts G Init Δp) ρh ty (.fap f as h) t σ K := by
  simp only [Impure.LetValue.wp, Option.Holds_bind, Option.Holds_pure] at hwp
  obtain ⟨pvs, hpv, htys, P', hΔ, hP'⟩ := hwp
  obtain ⟨vs, xs, hvs, pre⟩ :=
    call_pre hinv hxΓ (by simpa using hlen) hfit hcons (hwf₁.ptrWF ρh) hbl hd hwf (htys ps hps) hpv
  have hvlen : vs.length = as.size := by have := pre.rel.length; simpa using this.2
  have hvne : vs ≠ [] := fun h =>
    hne (by rw [h] at hvlen; exact Array.eq_empty_of_size_eq_zero hvlen.symm)
  have hev : ρh.evalArgs as = some vs := hvs
  have hnc : ¬ consts f := fun hc => by
    rw [hcs f hc] at hps
    cases hps
    exact hne (Array.eq_empty_of_size_eq_zero (by simpa using hlen.symm))
  have hrel : S.relevantArgs f vs = relevantArgs ps.toList vs := by simp [Sigs.relevantArgs, hps]
  have hcall : Heap.Call S (Heap.ofImpure S consts G Init Δp) f vs t σ (fun t' rv σ' =>
      match S.resultLayout f with
      | none => Option.Holds do
        let .single v := rv | none
        K t' v σ'
      | some rl => Option.Holds do
        let (objs, tag) ← rv.UnpackMulti
        objs.length = rl.numObjs ∧
          σ'.alloc (.ctor { tag, objs, usizes := [], scalars := .empty 0 }) (K t')) :=
    ⟨
      fun ps' hps' => by
        rw [hps] at hps'; cases hps'; exact Heap.Val.hasTys_of_argsOk (htys ps hps) pre.argsOk,
      fun t' => ResultOk S consts G Init f vs (E ++ frameHandles (Γ''.set x none) ρh xs) (P' t') σ,
      ⟨hnc, ps, pvs, P', _, hps, hΔ, htys ps hps, pre.argsOk, pre.heap, hinv.glob, fun _ _ _ h => h⟩,
      fun t' r σ' hr _ => hres pvs vs xs P' hP' pre hrel t' r σ' hr
    ⟩
  dsimp only [Heap.LetValue.wp]
  rw [hev]
  cases vs with
  | nil => exact absurd rfl hvne
  | cons v vs' => exact hcall

/-- `let x := f as` for a function `f` that does not return a derived value. -/
theorem sim_fap
    {as : Array (Arg .impure)} {h} {ps : Array (Param .impure)}
    (hcs : ∀ c, consts c → S.params c = some #[]) (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (hxΓ : Γ x = none) (hne : as ≠ #[]) (hder : borrowedDerived f = none)
    (hps : S.params f = some ps) (hrt : S.ret f = some rt) (hk : IsObjTy rt ↔ IsObjTy ty)
    (hlen : ps.size = as.size) (hfit : ArgsFit Γ ps.toList as.toList)
    (hcons : Γ.consumeArgsWith ps.toList as.toList = some Γ₁) (hwf₁ : Γ₁.WF)
    (hbl : BorrowArgsLive Γ₁ ps.toList as.toList)
    (hd : (Γ₁.unexcl.bind x ty (.obj 1 false none)).DropsTo Γ'') (hwf : Γ''.WF)
    (hwp : Impure.LetValue.wp S Δp ρp ty (.fap f as h) t Kp) (hKp : ∀ t r, Kp t r → r.HasTy ty)
    (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S (Heap.ofImpure S consts G Init Δp) ρh ty (.fap f as h) t σ K := by
  rw [RcCtx.bind_eq] at hd
  refine sim_fap_core hcs hinv hxΓ hne hps hlen hfit hcons hwf₁ hbl hd hwf hwp
    fun pvs vs xs P' hP' pre hrel t' rv σ' hr => ?_
  obtain ⟨hpres, hfoot, hglob', sig, pr, hsig, habi, hpr, hprty, hprrl, hrep, hfpr, hheap⟩ := hr
  have hsig_rt : sig.signature.type = rt := by simpa [Sigs.ret, hsig] using hrt
  rw [hsig_rt] at hprty
  rw [hder] at hheap
  replace hheap := hheap.1
  rw [hrel] at hfoot hfpr
  obtain ⟨hF', hfoot', hpres'⟩ :=
    call_post pre.frame pre.hc pre.noExcl hinv.foot hinv.pres hpres hfoot hheap.of_append
      pre.reach pre.tok
  have hKpr := hP' t' pr hpr (fun _ h => by rw [hrt] at h; cases h; exact hprty)
    (fun rl h => hprrl rl (by simpa [Sigs.resultLayout, hsig] using h))
  have hty := hKp _ pr hKpr
  cases hrl : S.resultLayout f with
  | none =>
    have hsig_rl : sig.resultLayout = none := by simpa [Sigs.resultLayout, hsig] using hrl
    simp only [Heap.RetVal.HasABI, hsig_rl, hsig_rt] at habi
    obtain ⟨r, rfl, hkind⟩ := habi
    simp only [Heap.RetVal.addrs] at hfpr hheap
    have hhty := Heap.Val.hasTy_of_valRep hty (hkind.kindOk.trans hk) hrep
    have hrpr : ∀ a, r = .ptr a → rt.isPossibleRef = true := fun a ha => by
      subst ha; exact hkind.possibleRef_of_ptr
    refine hK _ pr r σ' hKpr hhty (FieldsKept.of_preserve pre.frame pre.hc hpres) ⟨
      let_finish hF' pre.hc pre.hxs hd hwf ?_ ?_ (fun _ _ _ h => by split at h <;> cases h) ?_ ?_,
      hfoot',
      hglob',
      hpres'
    ⟩
    · by_cases hpr : ty.isPossibleRef = true
      · cases r with
        | ptr a =>
          have := hrpr a rfl
          simpa [infoHandles, hpr, this, Heap.Val.addrs] using hheap
        | _ => simpa [infoHandles, hpr] using hheap.of_append
      · simpa [infoHandles, hpr] using hheap.of_append
    · refine VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep hty hhty
        (fun _ h => by cases h)
        (fun a ha => ?_)
        fun _ => ⟨(fun _ => by omega), (fun h => by cases h), fun _ _ h => by cases h⟩
      rcases hfpr a (by simp [ha, Heap.Val.addrs]) with (⟨v, hv, hr⟩ | hn) | hp
      · rcases pre.reach v hv a hr with h | h
        · exact .inl h
        · obtain ⟨d, hd'⟩ := h; exact .inr ⟨d, hpres.2.1 a d hd'⟩
      · exact .inl (hinv.foot.fresh hn)
      · exact .inr hp
    · grind [VarInfo.IsExcl]
    · intro hity a ha z j hz hex hza
      rcases hex with hex | hm
      · exact pre.noExcl z j hz hex
      · obtain ⟨⟨d, had⟩, hah⟩ := hF'.excl_obj hz (.inr hm) hza
        rw [ha] at hheap
        simp only [Heap.Val.addrs] at hheap
        exact hheap.not_mem had
          (List.mem_append_right E (mem_frameHandles (pre.hc.2 z (by simp [hz])) hah))
  | some rl =>
    have hsig_rl : sig.resultLayout = some rl := by simpa [Sigs.resultLayout, hsig] using hrl
    simp only [Heap.RetVal.HasABI, hsig_rl] at habi
    obtain ⟨objs, tag, hunpack, hobjlen⟩ := habi
    obtain ⟨cidx, rfl, hobjs_ne, hcidx_tag, htag_le, hall_obj⟩ :=
      Heap.RetVal.UnpackMulti_eq_some.1 hunpack
    subst hcidx_tag
    obtain ⟨objs', tag', pc, hunpack', rfl, hpc_tag, hpc_us, hpc_sc, hobjs_rep⟩ := hrep
    rw [hunpack] at hunpack'
    cases hunpack'
    simp only [hunpack, Option.Holds_bind, Option.Holds_some, Option.some.injEq, exists_eq_left']
    have haddrs : (Heap.RetVal.multi (objs ++ [Heap.Val.scalar ⟨.uint8, cidx⟩])).addrs =
        objs.flatMap Heap.Val.addrs := by
      simp [Heap.RetVal.addrs, Heap.Val.addrs]
    rw [haddrs] at hfpr hheap
    have hfp_objs : ∀ a ∈ objs.flatMap Heap.Val.addrs, Footprint σ₀ R a ∨ σ'.Persistent a := by
      intro a ha
      rcases hfpr a ha with (⟨v, hv, hr⟩ | hn) | hp
      · rcases pre.reach v hv a hr with h | h
        · exact .inl h
        · obtain ⟨d, hd'⟩ := h; exact .inr ⟨d, hpres.2.1 a d hd'⟩
      · exact .inl (hinv.foot.fresh hn)
      · exact .inr hp
    have hpc_ne : ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0) := by
      rintro ⟨ho, -⟩
      have := hobjs_rep.length
      rw [ho] at this
      exact hobjs_ne (List.eq_nil_of_length_eq_zero this.symm)
    refine ⟨hobjlen, hheap.exists_free, fun a ha => ?_⟩
    let d : Heap.ObjData := .ctor { tag := cidx.toNat, objs, usizes := [], scalars := .empty 0 }
    let σ'' := σ'.set a ⟨1, d⟩
    have hheap'' : HeapOk S σ'' (E ++ frameHandles (Γ''.set x none) ρh xs ++ [a]) :=
      hheap.alloc (d := d) (fun v hv => List.all_eq_true.1 hall_obj v hv) ha trivial
    have hF'' : FrameOk S σ'' (Footprint σ₀ R) (Γ''.set x none) ρp ρh E :=
      hF'.step pre.hc hheap''.of_append (Preserve.alloc ha) fun _ _ b d' _ _ _ hbd => by
        have hba : b ≠ a := by rintro rfl; rw [ha] at hbd; cases hbd
        simp [σ'', hba, hbd]
    have hfoot'' : FootOk σ₀ σ'' R :=
      hfoot'.of_set (hfoot'.fresh ha) fun b hb =>
        hfp_objs b (Heap.Val.mem_flatMap_addrs.2 hb)
    have hglob'' : GlobalsOk σ'' S consts G Init :=
      hglob'.preserve hheap.of_append.of_append (Preserve.alloc ha)
    have hpres'' : Preserve σ₀ σ'' E := hpres'.trans (Preserve.alloc ha)
    have hrep'' : ValRep σ'' (.ctor pc) (.ptr a) := by
      refine .inr ?_
      simp only [ObjRep.ctor_def, hpc_ne, ↓reduceIte]
      refine ⟨{ tag := cidx.toNat, objs, usizes := [], scalars := .empty 0 },
        ⟨a, 1, rfl, by simp [σ'', d]⟩, hpc_tag.symm, ObjsRep.frame_fresh ha hobjs_rep,
        ⟨by simp [hpc_us], by simp [hpc_us]⟩,
        ⟨by simp [hpc_sc], fun _ _ _ h => by simp [hpc_sc, ScalarArea.read?, ScalarArea.empty] at h⟩⟩
    have hhty : (Heap.Val.ptr a).HasTy ty := Heap.Val.hasTy_ptr_of_ctor hty hpc_ne
    have hpr_ty : ty.isPossibleRef = true := hhty.possibleRef_of_ptr
    have hkept'' : FieldsKept (Γ''.set x none) ρh σ σ'' := by
      intro z j b rc c hz hn hnt hzb hbc
      obtain ⟨rc', c', hbc', hobjs'⟩ := FieldsKept.of_preserve pre.frame pre.hc hpres z j b rc c hz hn hnt hzb hbc
      have hba : b ≠ a := by rintro rfl; rw [ha] at hbc'; cases hbc'
      exact ⟨rc', c', by simp [σ'', hba, hbc'], hobjs'⟩
    refine hK _ (.ctor pc) (.ptr a) σ'' hKpr hhty hkept'' ⟨
      let_finish hF'' pre.hc pre.hxs hd hwf
        (by simpa [infoHandles, hpr_ty, Heap.Val.addrs] using hheap'')
        ?_ (fun _ _ _ h => by split at h <;> cases h) ?_ ?_,
      hfoot'',
      hglob'',
      hpres''
    ⟩
    · refine VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep'' hty hhty
        (fun _ h => by cases h)
        (fun a' ha' => by cases ha'; exact .inl (hfoot'.fresh ha))
        fun _ => ⟨(fun _ => by omega), (fun h => by cases h), fun _ _ h => by cases h⟩
    · grind [VarInfo.IsExcl]
    · intro _ a' ha' z j hz hex hza
      cases ha'
      have hsome := hF'.allocated hz hza
      rw [ha] at hsome
      cases hsome

/-- `let x := f as` for a function `f` that returns a value derived from its arguments. -/
theorem sim_fapDerived
    {as : Array (Arg .impure)} {h} {ps : Array (Param .impure)} {idxs : List Nat} {qs : List FVarId}
    (hcs : ∀ c, consts c → S.params c = some #[]) (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (hxΓ : Γ x = none) (hne : as ≠ #[]) (hder : borrowedDerived f = some idxs)
    (hrl : S.resultLayout f = none)
    (hps : S.params f = some ps) (hrt : S.ret f = some rt) (hk : IsObjTy rt ↔ IsObjTy ty)
    (hlen : ps.size = as.size) (hfit : ArgsFit Γ ps.toList as.toList)
    (hcons : Γ.consumeArgsWith ps.toList as.toList = some Γ₁) (hwf₁ : Γ₁.WF)
    (hbl : BorrowArgsLive Γ₁ ps.toList as.toList)
    (hq₁ : ∀ q ∈ qs, ∃ i ∈ idxs, as[i]? = some (.fvar q) ∧ ∃ j, Γ₁ q = some j ∧ j.IsRef)
    (hq₂
      : ∀ i ∈ idxs, ∀ q, as[i]? = some (.fvar q) → q ∈ qs ∨ ∃ j, Γ₁ q = some j ∧ j.mode = .nonref)
    (hd : (Γ₁.unexcl.bind x ty (.obj 0 false (some qs))).DropsTo Γ'') (hwf : Γ''.WF)
    (hwp : Impure.LetValue.wp S Δp ρp ty (.fap f as h) t Kp) (hKp : ∀ t r, Kp t r → r.HasTy ty)
    (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S (Heap.ofImpure S consts G Init Δp) ρh ty (.fap f as h) t σ K := by
  rw [RcCtx.bind_eq] at hd
  have hW₁ : Weak Γ Γ₁ := consumeArgsWith_weak hcons
  have hqx : ∀ q ∈ qs, q ≠ x := fun q hq => by
    obtain ⟨-, -, -, j, hj, -⟩ := hq₁ q hq
    obtain ⟨j₀, hj₀, -⟩ := hW₁ q j hj
    rintro rfl
    rw [hxΓ] at hj₀
    cases hj₀
  refine sim_fap_core hcs hinv hxΓ hne hps hlen hfit hcons hwf₁ hbl hd hwf hwp
    fun pvs vs xs P' hP' pre hrel t' rv σ' hr => ?_
  rw [hrl]
  obtain ⟨hpres, hfoot, hglob', sig, pr, hsig, habi, hpr, hprty, -, hrep, -, hheap⟩ := hr
  have hsig_rl : sig.resultLayout = none := by simpa [Sigs.resultLayout, hsig] using hrl
  have hsig_rt : sig.signature.type = rt := by simpa [Sigs.ret, hsig] using hrt
  simp only [Heap.RetVal.HasABI, hsig_rl, hsig_rt] at habi
  obtain ⟨r, rfl, hkind⟩ := habi
  rw [hsig_rt] at hprty
  rw [hder] at hheap
  obtain ⟨hheap, hderiv⟩ := hheap
  simp only [Heap.RetVal.addrs] at hderiv
  rw [hrel] at hfoot
  obtain ⟨hF', hfoot', hpres'⟩ :=
    call_post pre.frame pre.hc pre.noExcl hinv.foot hinv.pres hpres hfoot hheap pre.reach pre.tok
  have hKpr := hP' t' pr hpr (fun _ h => by rw [hrt] at h; cases h; exact hprty)
    (fun _ h => by rw [hrl] at h; cases h)
  have hty := hKp _ pr hKpr
  have hsrc
      : ∀ a,
        r = .ptr a
          → σ'.Persistent a
            ∨ ∃ q ∈ qs, ∃ b,
              ρh q = some (.ptr b) ∧ σ'.Reaches (.ptr b) a ∧ (Footprint σ₀ R b ∨ σ.Persistent b)
                ∧ σ.Prot (E ++ frameHandles (Γ''.set x none) ρh xs) b
                ∧ ∀ z jz, Γ z = some jz → jz.mode = .token → ρh z ≠ some (.ptr b) := by
    intro a ha
    rcases hderiv a (by simp [ha, Heap.Val.addrs]) with hp | ⟨i, hi, b, hvb, hrb⟩
    · exact .inl hp
    · obtain ⟨arg, p, harg, hfa⟩ := pre.rel.get hvb
      cases arg with
      | erased => obtain ⟨-, h⟩ := hfa.1 rfl; cases h
      | fvar q =>
        obtain ⟨jq, hjq, hfq⟩ := hfa.2 q rfl
        have harg' : as[i]? = some (.fvar q) := by simpa using harg
        rcases hq₂ i hi q harg' with hq | ⟨j, hj, hjm⟩
        · obtain ⟨-, -, -, j, hj, hjr⟩ := hq₁ q hq
          obtain ⟨j₀, hj₀, hty₀, -⟩ := hW₁ q j hj
          rw [hjq] at hj₀
          cases hj₀
          have hjn : j.mode ≠ .nonref := fun hn => by
            unfold VarInfo.IsRef at hjr; rw [hn] at hjr; exact hjr
          have hjt : j.mode ≠ .token := fun hn => by
            unfold VarInfo.IsRef at hjr; rw [hn] at hjr; exact hjr
          have hig₀ : ¬ IsIgnoredTy jq.ty := fun hi' => by
            have hn := hfq.ign hi'
            obtain ⟨j₀', hj₀', -, -, hle⟩ := hW₁ q j hj
            rw [hjq] at hj₀'
            cases hj₀'
            have hpr := hi'.not_possibleRef
            rcases jq with ⟨m₀, _, _⟩
            rcases j with ⟨m', _, _⟩
            simp only at hn hle hjn hjt hpr
            subst hn
            cases m' <;> simp_all
          refine .inr ⟨
            q,
            hq,
            b,
            hfq.hh,
            hrb,
            (hfq.fp) b rfl,
            pre.prot q j b hj hjn hjt hfq.hh,
            fun z jz hz hzt hzb => ?_
          ⟩
          have hqz : q ≠ z := by rintro rfl; rw [hjq] at hz; cases hz; exact hfq.not_token hzt
          exact hinv.frame.noAlias z jz b hz (.inr hzt) hzb q jq hqz hjq hig₀ hfq.hh
        · obtain ⟨j₀, hj₀, hty₀, -, hle⟩ := hW₁ q j hj
          rw [hjq] at hj₀
          cases hj₀
          have hn₀ : jq.mode = .nonref := by grind
          have := hfq.mode
          rw [hn₀] at this
          exact absurd rfl ((this) b)
      | type _ h => nomatch h
  have hhty := Heap.Val.hasTy_of_valRep hty (hkind.kindOk.trans hk) hrep
  refine hK _ pr r σ' hKpr hhty
    (FieldsKept.of_preserve pre.frame pre.hc hpres)
    ⟨let_finish hF' pre.hc pre.hxs hd hwf ?_ ?_ ?_ ?_ ?_, hfoot', hglob', hpres'⟩
  · by_cases hpr : ty.isPossibleRef = true <;> cases r <;> simp [infoHandles, hpr] <;> exact hheap
  · refine VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep hty hhty
      (fun _ h => by cases h)
      (fun a ha => ?_)
      fun _ => ?_
    · rcases hsrc a ha with hp | ⟨q, hq, b, hqb, hrb, hfb, -, -⟩
      · exact .inr hp
      · refine hfoot'.reaches hheap (hfb.imp_right fun ⟨d, hd'⟩ => ⟨d, hpres.2.1 b d hd'⟩) hrb
    · refine ⟨(fun h => by cases h), (fun h => by cases h), fun ps' a hps' ha => ?_⟩
      cases hps'
      rcases hsrc a ha with hp | ⟨q, hq, b, hqb, hrb, -, -, -⟩
      · exact .inl (.inl hp)
      · exact .inr ⟨q, hq, b, by rw [Heap.ValEnv.set_ne _ _ (hqx q hq)]; exact hqb, hrb⟩
  · grind
  · grind [VarInfo.IsExcl]
  · intro hity a ha z j hz hex hza
    rcases hex with hex | hm
    · exact pre.noExcl z j hz hex
    · obtain ⟨⟨d, had⟩, hah⟩ := hF'.excl_obj hz (.inr hm) hza
      have hamem : a ∈ E ++ frameHandles (Γ''.set x none) ρh xs :=
        List.mem_append_right _ (mem_frameHandles (pre.hc.2 z (by simp [hz])) hah)
      rcases hsrc a ha with hp | ⟨q, hq, b, hqb, hrb, -, hpb, hnt⟩
      · exact hp.ne_rc_pos had (by simp)
      · obtain ⟨j₀, hj₀, -, -, hle⟩ := pre.weak z j hz
        have hm₀ : j₀.mode = .token := by grind
        have hba : b ≠ a := by rintro rfl; exact hnt z j₀ hj₀ hm₀ hza
        exact hheap.unreached hamem had (hpb.preserve hpres) hba hrb

/-- `let x := c` for an argument-less call: the value of a constant, or a call. -/
theorem sim_const
    {h}
    (hG : Δp.AdmitsConsts consts G) (hcs : ∀ c, consts c → S.params c = some #[])
    (hSrl : ∀ g, S.params g = some #[] → S.resultLayout g = none)
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (hxΓ : Γ x = none) (hnull : NullaryOk S consts Init f) (hrt : S.ret f = some rt)
    (hk : IsObjTy rt ↔ IsObjTy ty) (hd : (Γ.unexcl.bind x ty .persistent).DropsTo Γ'')
    (hwf : Γ''.WF) (hwp : Impure.LetValue.wp S Δp ρp ty (.fap f #[] h) t Kp)
    (hKp : ∀ t r, Kp t r → r.HasTy ty) (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S (Heap.ofImpure S consts G Init Δp) ρh ty (.fap f #[] h) t σ K := by
  simp only [Impure.LetValue.wp, Impure.ValEnv.evalArgs, List.mapM_nil, Option.pure_def,
      Option.Holds_bind, Option.some.injEq, exists_eq_left']
    at hwp
  obtain ⟨-, P', hΔ, hP'⟩ := hwp
  simp only [Heap.LetValue.wp, Heap.ValEnv.evalArgs, List.mapM_nil, Option.pure_def]
  rw [RcCtx.bind_eq] at hd
  have hmode
      : ∀ v : Heap.Val,
        (∀ a, v = .ptr a → σ.Persistent a) → ty.isPossibleRef = true
          → ModeOk σ ρh E v .persistent := fun v hv _ =>
    hv
  cases hgf : σ.globals f with
  | some v =>
    obtain ⟨hcf, hpv, rt', pv, hrt', hkv, hGpv, hpvty, hrep⟩ := hinv.glob.2 f v hgf
    rw [hrt] at hrt'
    cases hrt'
    have hrl : S.resultLayout f = none := hSrl f (hcs f hcf)
    have hKpv : Kp t pv := by
      have := hP' [] pv (hG f t P' hcf hΔ pv hGpv)
        (fun _ h => by rw [hrt] at h; cases h; exact hpvty)
        (fun _ h => by rw [hrl] at h; cases h)
      rwa [List.append_nil] at this
    have hhty := Heap.Val.hasTy_of_valRep (hKp _ _ hKpv) (hkv.kindOk.trans hk) hrep
    refine hK _ _ _ _ hKpv hhty (FieldsKept.refl _ _ _)
      (let_pure hinv hxΓ Γ.weak_unexcl (RcCtx.unexcl_frameHandles Γ ρh) hd hwf
        (VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep (hKp _ _ hKpv)
          hhty
          (fun _ h => by cases h)
          (fun a ha => .inr (hpv a ha))
          (fun hpr => hmode v hpv hpr))
        ?_ ?_ ?_)
    · intro a ha
      exfalso
      by_cases hpr : ty.isPossibleRef = true <;> cases v <;> simp [infoHandles, hpr] at ha
    · intro n e ps hm; by_cases hpr : ty.isPossibleRef = true <;> simp [hpr] at hm
    · refine ⟨fun hex => ?_, fun _ a ha z j hz hex hza => ?_⟩
      · exfalso; by_cases hpr : ty.isPossibleRef = true <;> simp [VarInfo.IsExcl, hpr] at hex
      · obtain ⟨⟨d, had⟩, -⟩ := hinv.frame.excl_obj hz hex hza
        exact (hpv a ha).ne_rc_pos had (by simp)
  | none =>
    have hnc : ¬ consts f ∧ S.params f = some #[] := by
      rcases hnull with hi | h'
      · have := hinv.glob.1 f hi; rw [hgf] at this; cases this
      · exact h'
    have hrl : S.resultLayout f = none := hSrl f hnc.2
    obtain ⟨vs, xs, hvs, pre⟩ :=
      call_pre (ps := []) (as := []) hinv hxΓ rfl trivial rfl hinv.frame.wf trivial hd hwf
        (pvs := []) trivial rfl
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs
    subst hvs
    have hrel : S.relevantArgs f [] = relevantArgs [] [] := by simp [Sigs.relevantArgs, hnc.2]
    refine ⟨
      fun ps' hps' => by rw [hnc.2] at hps'; cases hps'; trivial,
      fun t' => ResultOk S consts G Init f [] (E ++ frameHandles (Γ''.set x none) ρh xs) (P' t') σ,
      ⟨
        hnc.1,
        #[],
        [],
        P',
        _,
        hnc.2,
        hΔ,
        trivial,
        pre.argsOk,
        pre.heap,
        hinv.glob,
        fun _ _ _ h => h
      ⟩,
      fun t' rv σ' hr _ => ?_
    ⟩
    rw [hrl]
    obtain ⟨hpres, hfoot, hglob', sig, pr, hsig, habi, hpr, hprty, -, hrep, -, hheap⟩ := hr
    have hsig_rl : sig.resultLayout = none := by simpa [Sigs.resultLayout, hsig] using hrl
    have hsig_rt : sig.signature.type = rt := by simpa [Sigs.ret, hsig] using hrt
    simp only [Heap.RetVal.HasABI, hsig_rl, hsig_rt] at habi
    obtain ⟨r, rfl, hkind⟩ := habi
    rw [hsig_rt] at hprty
    have hres
        : HeapOk S σ' (E ++ frameHandles (Γ''.set x none) ρh xs)
          ∧ ∀ a, r = .ptr a → σ'.Persistent a := by
      cases hder : borrowedDerived f with
      | none =>
        rw [hder] at hheap
        exact ⟨hheap.1.of_append, fun a ha => hheap.2 rfl a (by simp [Heap.RetVal.addrs, ha, Heap.Val.addrs])⟩
      | some idxs =>
        rw [hder] at hheap
        exact ⟨hheap.1, fun a ha =>
          (hheap.2 a (by simp [Heap.RetVal.addrs, ha, Heap.Val.addrs])).resolve_right
            fun ⟨_, _, _, h, _⟩ => by simp at h⟩
    rw [hrel] at hfoot
    obtain ⟨hF', hfoot', hpres'⟩ :=
      call_post pre.frame pre.hc pre.noExcl hinv.foot hinv.pres hpres hfoot hres.1 pre.reach pre.tok
    have hKpr := hP' t' pr hpr (fun _ h => by rw [hrt] at h; cases h; exact hprty)
      (fun _ h => by rw [hrl] at h; cases h)
    have hhty := Heap.Val.hasTy_of_valRep (hKp _ _ hKpr) (hkind.kindOk.trans hk) hrep
    refine hK _ pr r σ' hKpr hhty (FieldsKept.of_preserve pre.frame pre.hc hpres) ⟨
      let_finish hF' pre.hc pre.hxs hd hwf ?_ ?_ (fun _ _ _ h => by split at h <;> cases h) ?_ ?_,
      hfoot',
      hglob',
      hpres'
    ⟩
    · by_cases hpr : ty.isPossibleRef = true <;> cases r <;> simp [infoHandles, hpr]
        <;> exact hres.1
    · exact VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep
        (hKp _ _ hKpr) hhty
        (fun _ h => by cases h)
        (fun a ha => .inr (hres.2 a ha))
        fun _ => hres.2
    · intro hex
      exfalso
      by_cases hpr : ty.isPossibleRef = true <;> simp [VarInfo.IsExcl, hpr] at hex
    · intro _ a ha z j hz hex hza
      obtain ⟨⟨d, had⟩, -⟩ := hF'.excl_obj hz hex hza
      exact (hres.2 a ha).ne_rc_pos had (by simp)

private theorem hasTys_of_resultLayout
    : ∀ {ps : List (Param .impure)} {objs : List Heap.Val} {cidx : BitVec ScalarTy.uint8.width},
      ps.map (·.type) = List.replicate objs.length ImpureType.tobject ++ [ImpureType.uint8]
        → objs.all Heap.Val.isObj = true
        → Heap.Val.HasTys ps (objs ++ [.scalar ⟨.uint8, cidx⟩])
  | [p], [], cidx, hty, _ => by
    simp only [List.map_cons, List.map_nil, List.length_nil, List.replicate_zero, List.nil_append,
      List.cons.injEq, and_true] at hty
    exact ⟨by rw [hty]; exact Heap.Val.hasTy_scalar (t := .uint8) rfl, trivial⟩
  | p :: ps, v :: objs, cidx, hty, hall => by
    simp only [List.map_cons, List.length_cons, List.replicate_succ, List.cons_append,
      List.cons.injEq] at hty
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact ⟨by rw [hty.1]; exact hall.1, hasTys_of_resultLayout hty.2 hall.2⟩
  | [], _, _, hty, _ => by simp at hty
  | _ :: _ :: _, [], _, hty, _ => by simp at hty

def ValsRep (σ : Heap.State) : List Impure.Val → List Heap.Val → Prop
  | [], [] => True
  | pv :: pvs, v :: vs => ValRep σ pv v ∧ ValsRep σ pvs vs
  | _, _ => False

private theorem ValsRep.append {σ : Heap.State}
    : ∀ {pvs₁ pvs₂ : List Impure.Val} {vs₁ vs₂ : List Heap.Val},
      ValsRep σ pvs₁ vs₁ → ValsRep σ pvs₂ vs₂ → ValsRep σ (pvs₁ ++ pvs₂) (vs₁ ++ vs₂)
  | [], _, [], _, _, h2 => h2
  | _ :: _, _, _ :: _, _, ⟨h1, hr⟩, h2 => ⟨h1, ValsRep.append hr h2⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim

private theorem objsRep_to_valsRep {σ : Heap.State}
    : ∀ {pvs : List Impure.Val} {vs : List Heap.Val},
      ObjsRep σ pvs vs → ValsRep σ pvs vs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨.inr h1, objsRep_to_valsRep h2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- Binding a list of fresh owned parameters into a frame without exclusive variables. -/
theorem FrameOk.bindOwnedParams
    {Fp : Addr → Prop}
    : ∀ {ps : List (Param .impure)} {pvs : List Impure.Val} {vs : List Heap.Val} {Δ : RcCtx}
        {ρp : Impure.ValEnv} {ρh : Heap.ValEnv} {xs : List FVarId},
      (∀ p ∈ ps, p.borrow = false) → (ps.map (·.fvarId)).Nodup
        → Impure.Val.HasTys ps pvs → Heap.Val.HasTys ps vs → ValsRep σ pvs vs
        → (∀ a ∈ vs.flatMap Heap.Val.addrs, Fp a ∨ σ.Persistent a)
        → FrameOk S σ Fp Δ ρp ρh E → Covers Δ xs → (∀ p ∈ ps, p.fvarId ∉ xs)
        → HeapOk S σ (E ++ frameHandles Δ ρh xs ++ vs.flatMap Heap.Val.addrs)
        → (∀ z j, Δ z = some j → ¬j.IsExcl)
        → FrameOk S σ Fp (Δ.bindParams (fun _ => []) ps) (ρp.bindAll ps pvs) (ρh.bindAll ps vs) E
  | [], [], [], _, _, _, _, _, _, _, _, _, _, hF, _, _, _, _ => hF
  | [], _ :: _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _
  | _ :: _, [], _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => h.elim
  | [], [], _ :: _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => h.elim
  | p :: ps, pv :: pvs, v :: vs, Δ, ρp, ρh, xs, hnb, hnd, ⟨hty, htys⟩, ⟨hhty, hhtys⟩,
      ⟨hrep, hreps⟩, hfp, hF, hc, hfresh, hok, hnoex => by
    have hpb : p.borrow = false := hnb p (by simp)
    rw [List.map_cons, List.nodup_cons] at hnd
    have hpx : p.fvarId ∉ xs := hfresh p (by simp)
    have hpΔ : Δ p.fvarId = none := by
      cases h : Δ p.fvarId with
      | none => rfl
      | some _ => exact absurd (hc.2 _ (by simp [h])) hpx
    have hneΔ : ∀ y, (Δ y).isSome → y ≠ p.fvarId := fun y hy h => by subst h; simp [hpΔ] at hy
    have hbind : Δ.bind p.fvarId p.type (if p.borrow then .obj 0 false (some []) else .obj 1 false none)
        = Δ.set p.fvarId (some (RcCtx.paramInfo (fun _ => []) p)) := rfl
    have hset : ∀ y, y ≠ p.fvarId → (Δ.set p.fvarId (some (RcCtx.paramInfo (fun _ => []) p))) y = Δ y :=
      fun y hy => RcCtx.set_ne _ _ hy
    simp only [List.flatMap_cons] at hok
    have hhead : HeapOk S σ (E ++ frameHandles Δ ρh xs ++ v.addrs) := by
      rw [← List.append_assoc] at hok; exact hok.of_append
    have hF' : FrameOk S σ Fp (Δ.set p.fvarId (some (RcCtx.paramInfo (fun _ => []) p)))
        (ρp.set p.fvarId pv) (ρh.set p.fvarId v) E := by
      refine hF.bind hc hpx ?_ ?_ ?_ ?_ ?_ ?_
      · rw [varHandles_set_same]
        have hih : infoHandles (RcCtx.paramInfo (fun _ => []) p) v = resHandles p.type v := by
          unfold infoHandles RcCtx.paramInfo RcCtx.paramMode resHandles
          by_cases hpr : p.type.isPossibleRef = true <;> cases v <;> simp [hpb, hpr, Heap.Val.addrs]
        rw [hih, resHandles_eq_addrs hhty]
        exact hhead
      · refine VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep hty hhty
          (fun _ h => by cases h)
          (fun a ha => hfp a (by simp [ha, Heap.Val.addrs]))
          fun _ => by
            unfold RcCtx.paramMode
            simp only [hpb, Bool.false_eq_true, ↓reduceIte]
            exact ⟨(fun _ => by omega), (fun h => by cases h), fun _ _ h => by cases h⟩
      · intro y j n e ps' a hy hm ha q hq
        by_cases hyp : y = p.fvarId
        · subst hyp
          simp only [RcCtx.set_same, Option.some.injEq] at hy; subst hy
          simp only [RcCtx.paramInfo, RcCtx.paramMode, hpb, Bool.false_eq_true, ↓reduceIte] at hm
          split at hm <;> cases hm
        · rw [RcCtx.set_ne _ _ hyp] at hy
          rw [Heap.ValEnv.set_ne _ _ hyp] at ha
          obtain ⟨k, hk, hkl, hki⟩ := hF.wf y j n e ps' a hy hm ha q hq
          exact ⟨k, by rw [RcCtx.set_ne _ _ (hneΔ q (by simp [hk]))]; exact hk, hkl, hki⟩
      · intro n e ps' _ hm _ q hq
        simp only [RcCtx.paramInfo, RcCtx.paramMode, hpb, Bool.false_eq_true, ↓reduceIte] at hm
        split at hm <;> cases hm
      · intro hex
        exfalso
        rcases hex with ⟨n, b, hm⟩ | hm <;>
          simp only [RcCtx.paramInfo, RcCtx.paramMode, hpb, Bool.false_eq_true, ↓reduceIte] at hm <;>
          split at hm <;> cases hm
      · intro _ a ha z j hz hex hza
        rcases hex with hex | hm
        · exact hnoex z j hz hex
        · obtain ⟨⟨d, had⟩, hah⟩ := hF.excl_obj hz (.inr hm) hza
          rw [ha] at hhead
          simp only [Heap.Val.addrs] at hhead
          exact hhead.not_mem had (List.mem_append_right E (mem_frameHandles (hc.2 z (by simp [hz])) hah))
    rw [RcCtx.bindParams, Impure.ValEnv.bindAll_cons, Heap.ValEnv.bindAll_cons]
    dsimp only
    rw [hbind]
    refine FrameOk.bindOwnedParams (fun q hq => hnb q (by simp [hq])) hnd.2 htys hhtys hreps
      (fun a ha => hfp a (by simp [ha])) hF' (xs := p.fvarId :: xs)
      ⟨List.nodup_cons.2 ⟨hpx, hc.1⟩, fun y hy => by
        by_cases hyp : y = p.fvarId
        · subst hyp; simp
        · rw [hset y hyp] at hy; exact List.mem_cons_of_mem _ (hc.2 y hy)⟩
      (fun q hq h => by
        rcases List.mem_cons.1 h with h | h
        · exact hnd.1 (h ▸ List.mem_map_of_mem hq)
        · exact hfresh q (by simp [hq]) h)
      ?_ ?_
    · rw [frameHandles_cons,
        frameHandles_congr (Γ' := Δ) (ρh' := ρh) fun y hy => by
          have hyp : y ≠ p.fvarId := fun h => hpx (h ▸ hy)
          simp only [varHandles, hset y hyp, Heap.ValEnv.set_ne _ _ hyp]]
      rw [varHandles_set_same]
      have hih : infoHandles (RcCtx.paramInfo (fun _ => []) p) v = resHandles p.type v := by
        unfold infoHandles RcCtx.paramInfo RcCtx.paramMode resHandles
        by_cases hpr : p.type.isPossibleRef = true <;> cases v <;> simp [hpb, hpr, Heap.Val.addrs]
      rw [hih, resHandles_eq_addrs hhty]
      exact hok.perm (List.perm_iff_count.2 fun c => by simp only [List.count_append]; omega)
    · intro z jz hz
      by_cases hzp : z = p.fvarId
      · subst hzp
        rw [RcCtx.set_same, Option.some.injEq] at hz; subst hz
        intro ⟨n, b, hm⟩
        simp only [RcCtx.paramInfo, RcCtx.paramMode, hpb, Bool.false_eq_true, ↓reduceIte] at hm
        split at hm <;> cases hm
      · rw [hset z hzp] at hz; exact hnoex z jz hz

/-- `letValues ps := f as`: the step, turning `Impure.ValuesCall` into `Heap.ValuesCall`. -/
theorem letValues_step
    {ps : Array (Param .impure)} {as : Array (Arg .impure)} {rl : ResultLayout}
    {fps : Array (Param .impure)} {Γ₂ : RcCtx} {pvs : List Impure.Val}
    {Kpv : Impure.Trace → List Impure.Val → Prop} {Khv : Impure.Trace → List Heap.Val → Heap.State → Prop}
    (hcs : ∀ c, consts c → S.params c = some #[])
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (hps : ∀ p ∈ ps.toList, Γ p.fvarId = none ∧ p.borrow = false)
    (hnd : (ps.toList.map (·.fvarId)).Nodup)
    (hrl : S.resultLayout f = some rl) (_hpos : 0 < rl.numObjs)
    (hty : ps.toList.map (·.type) = rl.types.toList)
    (hne : as ≠ #[]) (hder : borrowedDerived f = none) (hfps : S.params f = some fps)
    (hsz : fps.size = as.size) (hfit : ArgsFit Γ fps.toList as.toList)
    (hcons : Γ.consumeArgsWith fps.toList as.toList = some Γ₁)
    (hwf₁ : Γ₁.WF) (hbl : BorrowArgsLive Γ₁ fps.toList as.toList)
    (hd : (Γ₁.unexcl.bindParams (fun _ => []) ps.toList).DropsTo Γ₂) (hwf₂ : Γ₂.WF)
    (hpeval : ρp.evalArgs as = some pvs)
    (hcall : Impure.ValuesCall S Δp ps.toList f pvs t Kpv)
    (hK : ∀ t' prvs rvs σ',
      Kpv t' prvs → prvs.length = ps.size → rvs.length = ps.size
        → FieldsKept Γ₁.unexcl ρh σ σ'
        → SimInv S consts G Init σ₀ R E σ' Γ₂ (ρp.bindAll ps.toList prvs) (ρh.bindAll ps.toList rvs)
        → Khv t' rvs σ')
    : ∃ vs, ρh.evalArgs as = some vs
      ∧ Heap.ValuesCall S (Heap.ofImpure S consts G Init Δp) ps.toList f vs t σ Khv := by
  obtain ⟨htys, P', hΔ, hP'⟩ := hcall
  obtain ⟨xs, hc, hdom⟩ := hinv.frame.covers
  have hps_xs : ∀ p ∈ ps.toList, p.fvarId ∉ xs := fun p hp h => by
    have := (hdom p.fvarId).2 h
    rw [(hps p hp).1] at this; simp at this
  obtain ⟨vs, hvs, hrel⟩ :=
    evalArgs_facts hinv.frame (consumeArgsWith_live hcons hbl (by simpa using hsz)) hpeval
  obtain ⟨hokc, hW₁⟩ :=
    consumeArgsWith_heap hcons hinv.frame.valsOk hvs hc (M := [])
      (by simpa using hinv.frame.heap_of_covers hc)
  have hF₁ := hinv.frame.weak hW₁ hwf₁
  have hWu : Weak Γ Γ₁.unexcl := hW₁.trans Γ₁.weak_unexcl
  have hwf_u : Γ₁.unexcl.WF := fun y i n e qs hy hm p hp => by
    simp only [RcCtx.unexcl, Option.map_eq_some_iff] at hy
    obtain ⟨⟨mi, tyi, ci⟩, hi₀, hi⟩ := hy
    cases mi with
    | obj n₀ e₀ b₀ =>
      simp only at hi; subst hi; simp only [Mode.obj.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      obtain ⟨⟨mj, tyj, cj⟩, hj, hjl, hji⟩ := hwf₁ y _ _ _ qs hi₀ rfl p hp
      cases mj with
      | obj nj ej bj => exact ⟨⟨.obj nj false bj, tyj, cj⟩, by simp [RcCtx.unexcl, hj], trivial, hji⟩
      | nonref | persistent | token => exact ⟨_, by simp [RcCtx.unexcl, hj], hjl, hji⟩
    | nonref | persistent | token =>
      simp only at hi; subst hi; cases hm
  have hFu := hinv.frame.weak hWu hwf_u
  have hcu := hWu.covers hc
  have hfh : frameHandles Γ₁.unexcl ρh xs = frameHandles Γ₁ ρh xs := RcCtx.unexcl_frameHandles Γ₁ ρh xs
  have hok₀ := hinv.frame.heap_of_covers hc
  have hprot
      : ∀ w j a,
        Γ₁ w = some j → j.mode ≠ .nonref → j.mode ≠ .token → ρh w = some (.ptr a)
          → σ.Prot (E ++ frameHandles Γ₁.unexcl ρh xs) a := fun w j a hj hn _ ha => by
    rw [hfh]; exact hF₁.prot (hW₁.covers hc) hj hn ha
  have hargsOk : ArgsOk σ (E ++ frameHandles Γ₁.unexcl ρh xs) fps.toList pvs vs := by
    refine argsOk_of hW₁ (fun w j a hj hl hig ha => ?_) (htys fps hfps) hrel hfit hbl (by simpa using hsz)
    by_cases hn : j.mode = .nonref
    · obtain ⟨pv, hv, hf⟩ := hF₁.facts hj hl
      have := hf.mode; rw [hn] at this; rw [hf.hh] at ha; cases ha; exact absurd rfl (this a)
    · exact hprot w j a hj hn (fun h => by unfold VarInfo.IsLive at hl; rw [h] at hl; exact hl) ha
  have hheapPre : HeapOk S σ (E ++ frameHandles Γ₁.unexcl ρh xs ++ ownedArgs fps.toList vs) := by
    rw [hfh]; simpa using hokc
  have hreach : ∀ v ∈ relevantArgs fps.toList vs, ∀ b, σ.Reaches v b → Footprint σ₀ R b ∨ σ.Persistent b := by
    intro v hv b hr
    rcases relevant_facts hrel v hv with rfl | ⟨w, j, pv, -, hj, hig, hf⟩
    · obtain ⟨_, h⟩ := hr.isPtr; cases h
    · obtain ⟨c, rfl⟩ := hr.isPtr; exact hinv.foot.reaches hok₀ (hf.fp c rfl) hr
  have htok : ∀ v ∈ relevantArgs fps.toList vs, ∀ z j t,
      Γ₁.unexcl z = some j → j.mode = .token → ρh z = some (.ptr t) → ¬ σ.Reaches v t := by
    intro v hv z j t hz hm hzt hr
    rcases relevant_facts hrel v hv with rfl | ⟨w, j', pv, -, hj', hig, hf⟩
    · obtain ⟨_, h⟩ := hr.isPtr; cases h
    · obtain ⟨c, rfl⟩ := hr.isPtr
      obtain ⟨j₀, hj₀, -, -, hle⟩ := hWu z j hz
      have hm₀ : j₀.mode = .token := by grind
      obtain ⟨⟨d, htd⟩, hth⟩ := hinv.frame.excl_obj hj₀ (.inr hm₀) hzt
      have hwz : w ≠ z := by rintro rfl; rw [hj₀] at hj'; cases hj'; exact hf.not_token hm₀
      have hct : c ≠ t := by
        rintro rfl; exact hinv.frame.noAlias z j₀ c hj₀ (.inr hm₀) hzt w j' hwz hj' hig hf.hh
      have hn : j'.mode ≠ .nonref := fun hn => by
        have := hf.mode; rw [hn] at this; exact this c rfl
      exact hok₀.unreached (List.mem_append_right _ (mem_frameHandles (hc.2 z (by simp [hj₀])) hth))
        htd (hinv.frame.prot hc hj' hn hf.hh) hct hr
  have hnc : ¬ consts f := fun hc' => by
    rw [hcs f hc'] at hfps; cases hfps
    exact hne (Array.eq_empty_of_size_eq_zero (by simpa using hsz.symm))
  have hrel_eq : S.relevantArgs f vs = relevantArgs fps.toList vs := by simp [Sigs.relevantArgs, hfps]
  refine ⟨vs, hvs, ?_⟩
  simp only [Heap.ValuesCall, hrl, Option.Holds_bind, Option.Holds_some, Option.some.injEq,
    exists_eq_left']
  refine ⟨
    fun ps' hps' => by
      rw [hfps] at hps'; cases hps'; exact Heap.Val.hasTys_of_argsOk (htys fps hfps) hargsOk,
    fun t' => ResultOk S consts G Init f vs (E ++ frameHandles Γ₁.unexcl ρh xs) (P' t') σ,
    ⟨hnc, fps, pvs, P', _, hfps, hΔ, htys fps hfps, hargsOk, hheapPre, hinv.glob, fun _ _ _ h => h⟩,
    fun t' rv σ' hr _ => ?_
  ⟩
  obtain ⟨hpres, hfoot, hglob', sig, pr, hsig, habi, hpr, hprty, hprrl, hrep, hfpr, hheap⟩ := hr
  have hsig_rl : sig.resultLayout = some rl := by simpa [Sigs.resultLayout, hsig] using hrl
  simp only [Heap.RetVal.HasABI, hsig_rl] at habi
  obtain ⟨objs, tag, hunpack, hobjlen⟩ := habi
  obtain ⟨cidx, rfl, hobjs_ne, hcidx_tag, htag_le, hall_obj⟩ :=
    Heap.RetVal.UnpackMulti_eq_some.1 hunpack
  obtain ⟨objs', tag', pc, hunpack', rfl, hpc_tag, hpc_us, hpc_sc, hobjs_rep⟩ := hrep
  rw [hunpack] at hunpack'; cases hunpack'
  rw [hder] at hheap; replace hheap := hheap.1
  rw [hrel_eq] at hfoot hfpr
  have hKpr := hP' t' (.ctor pc) hpr
    (fun rt hrt => by
      have : sig.signature.type = rt := by simpa [Sigs.ret, hsig] using hrt
      exact this ▸ hprty)
    (fun rl' hrl' => hprrl rl' (by simpa [Sigs.resultLayout, hsig] using hrl'))
  have hpc_ne : pc.objs ≠ [] := fun h =>
    hobjs_ne (List.eq_nil_of_length_eq_zero (by rw [← hobjs_rep.length, h]; rfl))
  have hpc_tag_le : pc.tag ≤ maxCtorTag := hpc_tag ▸ htag_le
  have htag_bv : BitVec.ofNat ScalarTy.uint8.width pc.tag = cidx := by
    rw [hpc_tag, ← hcidx_tag]; simp
  have hp_unpack : (Impure.Val.ctor pc).unpackUnboxedRet = some (pc.objs ++ [.scalar ⟨.uint8, cidx⟩]) := by
    rw [← htag_bv]
    exact Impure.Val.unpackUnboxedRet_eq_some.2 ⟨pc, rfl, hpc_tag_le, hpc_ne, hpc_us, hpc_sc, rfl⟩
  simp only [hp_unpack, Option.Holds_bind, Option.Holds_pure, Option.some.injEq,
    exists_eq_left'] at hKpr
  obtain ⟨hplen, hptys, hKpv⟩ := hKpr
  let rvs : List Heap.Val := objs ++ [.scalar ⟨.uint8, cidx⟩]
  let prvs : List Impure.Val := pc.objs ++ [.scalar ⟨.uint8, cidx⟩]
  have hty_list : ps.toList.map (·.type) = List.replicate objs.length ImpureType.tobject ++ [ImpureType.uint8] := by
    rw [hty, hobjlen]; simp [ResultLayout.types]
  have hhtys : Heap.Val.HasTys ps.toList rvs := hasTys_of_resultLayout hty_list hall_obj
  have hrlen : rvs.length = ps.toList.length := hhtys.length_eq
  have haddrs : (Heap.RetVal.multi rvs).addrs = rvs.flatMap Heap.Val.addrs := rfl
  rw [haddrs] at hfpr hheap
  have hnoex : ∀ z j, Γ₁.unexcl z = some j → ¬j.IsExcl := fun z j hz => RcCtx.unexcl_not_excl hz
  obtain ⟨hF', hfoot', hpres'⟩ :=
    call_post hFu hcu hnoex hinv.foot hinv.pres hpres hfoot hheap.of_append hreach htok
  have hfp_rvs : ∀ a ∈ rvs.flatMap Heap.Val.addrs, Footprint σ₀ R a ∨ σ'.Persistent a := by
    intro a ha
    rcases hfpr a ha with (⟨v, hv, hr⟩ | hn) | hp
    · rcases hreach v hv a hr with h | h
      · exact .inl h
      · obtain ⟨d, hd'⟩ := h; exact .inr ⟨d, hpres.2.1 a d hd'⟩
    · exact .inl (hinv.foot.fresh hn)
    · exact .inr hp
  have hreps_all : ValsRep σ' prvs rvs :=
    (objsRep_to_valsRep hobjs_rep).append ⟨.inl ⟨_, rfl, rfl⟩, trivial⟩
  have hF_bound : FrameOk S σ' (Footprint σ₀ R) (Γ₁.unexcl.bindParams (fun _ => []) ps.toList)
      (ρp.bindAll ps.toList prvs) (ρh.bindAll ps.toList rvs) E :=
    FrameOk.bindOwnedParams (fun p hp => (hps p hp).2) hnd hptys hhtys hreps_all hfp_rvs
      hF' hcu hps_xs hheap hnoex
  have hF₂ : FrameOk S σ' (Footprint σ₀ R) Γ₂ (ρp.bindAll ps.toList prvs) (ρh.bindAll ps.toList rvs) E :=
    hF_bound.weak hd.weak hwf₂
  simp only [hunpack, Option.Holds_pure, Option.some.injEq, exists_eq_left']
  exact ⟨hobjlen, hrlen, hhtys, hK _ prvs rvs σ' hKpv (by simpa [prvs] using hplen) (by simpa using hrlen)
    (FieldsKept.of_preserve hFu hcu hpres) ⟨hF₂, hfoot', hglob', hpres'⟩⟩

end

end Lean.Compiler.LCNF.Sem

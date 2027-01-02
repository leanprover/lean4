module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.SimJump
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.ApplyHeap
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The call of the function of a closure. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem Sigs.ObjConv.params
    {S : Sigs} {f : Name} {ps : Array (Param .impure)}
    (h : S.ObjConv f) (hps : S.params f = some ps)
    : ∀ p ∈ ps.toList, IsObjTy p.type := by
  obtain ⟨⟨ps', hps', h⟩, -⟩ := h
  rw [hps] at hps'
  cases hps'
  exact h

/--
The references kept by the caller for the borrowed parameters and those not of a possible
reference type.
-/
def keptHandles : List (Param .impure) → List Heap.Val → List Addr
  | p :: ps, v :: vs =>
    (if p.borrow || !p.type.isPossibleRef then v.addrs else []) ++ keptHandles ps vs
  | _, _ => []

theorem handles_split
    : ∀ (ps : List (Param .impure)) (vs : List Heap.Val),
      ps.length = vs.length
        → (vs.flatMap Heap.Val.addrs).Perm (ownedArgs ps vs ++ keptHandles ps vs)
  | [], [], _ => by simp [ownedArgs, keptHandles]
  | p :: ps, v :: vs, h => by
    have ih := handles_split ps vs (by simpa using h)
    simp only [List.flatMap_cons, ownedArgs, keptHandles]
    refine List.perm_iff_count.2 fun c => ?_
    have := List.perm_iff_count.1 ih c
    simp only [List.count_append] at this ⊢
    split <;> simp <;> omega
  | [], _ :: _, h
  | _ :: _, [], h => by
    simp at h

theorem ArgsOk.mono_E {σ : Heap.State} {E E' : List Addr} (hE : ∀ a ∈ E, a ∈ E')
    : ∀ {ps : List (Param .impure)} {pvs : List Impure.Val} {vs : List Heap.Val},
      ArgsOk σ E ps pvs vs → ArgsOk σ E' ps pvs vs
  | [], [], [], h => h
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, fun hb hp a ha => (h3 hb hp a ha).mono hE, ArgsOk.mono_E hE h4⟩
  | [], _ :: _, _, h
  | [], [], _ :: _, h
  | _ :: _, [], _, h
  | _ :: _, _ :: _, [], h => by
    simp [ArgsOk] at h

theorem closure_argsOk {σ : Heap.State} {E' : List Addr}
    : ∀ {ps : List (Param .impure)} {pvs : List Impure.Val} {vs : List Heap.Val},
      Impure.Val.HasTys ps pvs → ObjsRep σ pvs vs → (∀ v ∈ vs, v.isObj) → (∀ p ∈ ps, IsObjTy p.type)
        → ps.length = vs.length → (∀ a ∈ keptHandles ps vs, (σ.heap a).isSome)
        → ArgsOk σ (E' ++ keptHandles ps vs) ps pvs vs
  | [], [], [], _, _, _, _, _, _ => trivial
  | p :: ps, pv :: pvs, v :: vs, ⟨hpvty, htys⟩, ⟨hr, hrs⟩, hobj, hty, hl, hk => by
    have hsub : ∀ a ∈ keptHandles ps vs, a ∈ keptHandles (p :: ps) (v :: vs) := fun a ha => by
      simp only [keptHandles, List.mem_append]; exact .inr ha
    refine ⟨
      .inr hr,
      Heap.Val.hasTy_of_valRep hpvty (KindOk.of_obj (hobj v (by simp)) (hty p (by simp))) (.inr hr),
      fun hb _ a ha => ?_,
      ArgsOk.mono_E
        (fun a ha => by
          rcases List.mem_append.1 ha with ha | ha
          · exact List.mem_append_left _ ha
          · exact List.mem_append_right _ (hsub a ha))
        (closure_argsOk htys hrs
          (fun w hw => hobj w (by simp [hw]))
          (fun q hq => hty q (by simp [hq]))
          (by simpa using hl)
          (fun a ha => hk a (hsub a ha)))
    ⟩
    have hm : a ∈ keptHandles (p :: ps) (v :: vs) := by simp [keptHandles, hb, ha, Heap.Val.addrs]
    exact .of_mem (List.mem_append_right _ hm) (hk a hm)
  | [], _ :: _, _, _, h, _, _, hl, _
  | [], [], _ :: _, _, h, _, _, hl, _
  | _ :: _, [], _, _, h, _, _, hl, _
  | _ :: _, _ :: _, [], _, h, _, _, hl, _ => by
    have h1 := h.length; simp only [List.length_cons, List.length_nil] at hl h1; omega

theorem mem_of_mem_relevantArgs
    : ∀ {ps : List (Param .impure)} {vs : List Heap.Val} {v : Heap.Val},
      v ∈ relevantArgs ps vs → v ∈ vs
  | p :: ps, w :: vs, v, h => by
    by_cases hig : IsIgnoredTy p.type
    · rw [relevantArgs_cons_of_ignored hig] at h
      exact List.mem_cons_of_mem _ (mem_of_mem_relevantArgs h)
    · rw [relevantArgs_cons_of_not_ignored hig] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_relevantArgs h)
  | [], _, _, h
  | _ :: _, [], _, h => by
    simp [relevantArgs] at h

/-- Paths in the new state from a protected object are paths in the old state. -/
theorem Heap.State.Reaches.back
    {σ σ' : Heap.State} {H : List Addr} (hok : HeapOk S σ H) (hp : Preserve σ σ' H)
    : ∀ {s x : Addr}, σ.Prot H s → σ'.Reaches (.ptr s) x → σ.Reaches (.ptr s) x := by
  intro s x hs h
  generalize hv : Heap.Val.ptr s = v at h
  induction h generalizing s with
  | refl _ =>
    cases hv
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hs.isSome
    exact .refl ho
  | @child y oy' w z hy hw hz ih =>
    cases hv
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hs.isSome
    obtain ⟨o'', ho'', hd⟩ := hp.2.2 _ o ho hs
    rw [hy] at ho''
    cases ho''
    have hw' : w ∈ o.data.children := hd ▸ hw
    obtain ⟨c, rfl⟩ := hz.isPtr
    have hcs :=
      (hok.children _ o _ ho
        (by
          rcases hs with hp' | hl
          · exact .inr (hp'.rc ho)
          · exact .inl hl)
        hw').2 c rfl
    obtain ⟨oc, hoc⟩ := Option.isSome_iff_exists.1 hcs
    exact .child ho hw' (ih (hs.reaches hok (.child ho hw' (.refl hoc))) rfl)

section

variable {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}

/-- What holds after a call through a closure that produced the segment `t`. -/
structure ClosureRet
    (S : Sigs) (consts : Name → Prop) (G : Name → Impure.Val → Prop) (Init : Name → Prop)
    (σ₀ : Heap.State) (R : List Heap.Val) (E E' U : List Addr) (f : Name) (P' : Impure.Post)
    (σ₁ : Heap.State) (t : Impure.Trace) (r : Heap.Val) (σ₂ : Heap.State)
    : Prop where
  val : ∃ pr, P' t pr ∧ (∀ rt, S.ret f = some rt → pr.HasTy rt)
    ∧ (∀ rl, S.resultLayout f = some rl → pr.HasResultLayout rl) ∧ ValRep σ₂ pr r
  obj : r.isObj
  heap : HeapOk S σ₂ (E' ++ r.addrs)
  pres : Preserve σ₁ σ₂ E'
  foot : FootOk σ₀ σ₂ R
  glob : GlobalsOk σ₂ S consts G Init
  pres₀ : Preserve σ₀ σ₂ E
  untouched : ∀ t ∈ U, σ₂.heap t = σ₁.heap t ∧ ∀ a, r = .ptr a → ¬ σ₂.Reaches (.ptr a) t
  fp : ∀ a, r = .ptr a → Footprint σ₀ R a ∨ σ₂.Persistent a

theorem call_closure
    {Δp : Impure.Env}
    (hcs : ∀ c, consts c → S.params c = some #[])
    {σ₀ σ₁ : Heap.State} {R : List Heap.Val} {E E' U : List Addr} {f : Name}
    {ps : Array (Param .impure)} {vs : List Heap.Val} {pvs : List Impure.Val} {t : Impure.Trace}
    {P' : Impure.Post} {K : Heap.Post}
    (hps : S.params f = some ps) (hcl : S.ObjConv f ∧ borrowedDerived f = none) (hvs : vs ≠ [])
    (htys : Impure.Val.HasTys ps.toList pvs) (hΔ : Δp f pvs t P') (hreps : ObjsRep σ₁ pvs vs)
    (hobj : ∀ v ∈ vs, v.isObj) (hok : HeapOk S σ₁ (E' ++ vs.flatMap Heap.Val.addrs))
    (hsub : ∀ a ∈ E, a ∈ E') (hfoot : FootOk σ₀ σ₁ R) (hglob : GlobalsOk σ₁ S consts G Init)
    (hpres : Preserve σ₀ σ₁ E)
    (hreach : ∀ v ∈ vs, ∀ b, σ₁.Reaches v b → Footprint σ₀ R b ∨ σ₁.Persistent b)
    (hU : ∀ t ∈ U, (σ₁.heap t).isSome ∧ ¬ σ₁.Persistent t ∧ ∀ v ∈ vs, ¬ σ₁.Reaches v t)
    (hK : ∀ t' r σ₂, ClosureRet S consts G Init σ₀ R E E' U f P' σ₁ t' r σ₂ → K (t ++ t') (.single r) σ₂)
    : Heap.Call S (Heap.ofImpure S consts G Init Δp) f vs t σ₁ K := by
  have hpobj := hcl.1.params hps
  obtain ⟨rt, hrt, hrto, hrl⟩ := hcl.1.2
  have hder := hcl.2
  have hlen : ps.toList.length = vs.length := by
    have h1 := hreps.length
    have h2 := htys.length_eq
    omega
  have hnc : ¬ consts f := fun hc => by grind
  have hrel : S.relevantArgs f vs = relevantArgs ps.toList vs := by simp [Sigs.relevantArgs, hps]
  have hkept : ∀ a ∈ keptHandles ps.toList vs, (σ₁.heap a).isSome := fun a ha =>
    hok.handles a
      (List.mem_append_right _
        ((handles_split ps.toList vs hlen).symm.subset (List.mem_append_right _ ha)))
  have hargsOk := closure_argsOk (E' := E') htys hreps hobj hpobj hlen hkept
  refine ⟨
    fun ps' hps' => by rw [hps] at hps'; cases hps'; exact Heap.Val.hasTys_of_argsOk htys hargsOk,
    fun t' => ResultOk S consts G Init f vs (E' ++ keptHandles ps.toList vs) (P' t') σ₁,
    ⟨
      hnc,
      ps,
      pvs,
      P',
      _,
      hps,
      hΔ,
      htys,
      hargsOk,
      hok.perm (by
        rw [List.append_assoc]
        exact List.Perm.append_left _
          ((handles_split ps.toList vs hlen).trans List.perm_append_comm)),
      hglob,
      fun _ _ _ h => h
    ⟩,
    fun t' rv σ₂ hr _ => ?_
  ⟩
  obtain ⟨hpres', hfoot', hglob', sig, pr, hsig, habi, hpr, hprty, hprrl, hrep, hfpr, hheap⟩ := hr
  have hsig_rl : sig.resultLayout = none := by simpa [Sigs.resultLayout, hsig] using hrl
  have hsig_rt : sig.signature.type = rt := by simpa [Sigs.ret, hsig] using hrt
  simp only [Heap.RetVal.HasABI, hsig_rl] at habi
  obtain ⟨r, rfl, hkind⟩ := habi
  rw [hsig_rt] at hkind hprty
  rw [hder] at hheap
  replace hheap := hheap.1
  rw [hrel] at hfoot' hfpr
  simp only [Heap.RetVal.addrs] at hfpr hheap
  have hrepv : ValRep σ₂ pr r := hrep
  have hrobj : r.isObj = true := hkind.kindOk.2 hrto
  have hpresE' : Preserve σ₁ σ₂ E' := hpres'.mono fun _ h => List.mem_append_left _ h
  have hR
      : ∀ v ∈ relevantArgs ps.toList vs, ∀ b, σ₁.Reaches v b → Footprint σ₀ R b ∨ σ₁.Persistent b :=
    fun v hv => hreach v (mem_of_mem_relevantArgs hv)
  have hfoot₂ : FootOk σ₀ σ₂ R := hfoot.trans hfoot' hR hpres'.2.1
  have hunch : ∀ t ∈ U, σ₂.heap t = σ₁.heap t := fun t ht => by
    obtain ⟨hs, -, hn⟩ := hU t ht
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hs
    rw [ho]
    exact hfoot'.unchanged t o ho fun hfp => by
      rcases hfp with ⟨v, hv, hr⟩ | hn'
      · exact hn v (mem_of_mem_relevantArgs hv) hr
      · rw [ho] at hn'; cases hn'
  refine hK t' r σ₂ ⟨
    ⟨pr, hpr,
      (fun _ h => by rw [hrt] at h; cases h; exact hprty),
      (fun _ h => by rw [hrl] at h; cases h),
      hrepv⟩,
    hrobj,
    hheap.weaken (M := keptHandles ps.toList vs)
      (List.perm_iff_count.2 fun c => by simp only [List.count_append]; omega),
    hpresE',
    hfoot₂,
    hglob',
    hpres.trans (hpresE'.mono hsub),
    fun t ht => ⟨hunch t ht, fun a ha hreach' => ?_⟩,
    fun a ha => ?_
  ⟩
  · obtain ⟨hs, hnp, -⟩ := hU t ht
    have hfp_a : Footprint σ₁ (relevantArgs ps.toList vs) a ∨ σ₂.Persistent a :=
      hfpr a (by simp [ha, Heap.Val.addrs])
    rcases hfoot'.reaches hheap hfp_a hreach' with (⟨v, hv, hr⟩ | hn) | hp
    · exact (hU t ht).2.2 v (mem_of_mem_relevantArgs hv) hr
    · rw [hn] at hs; cases hs
    · obtain ⟨d, hd⟩ := hp; rw [hunch t ht] at hd; exact hnp ⟨d, hd⟩
  · have hfp_a : Footprint σ₁ (relevantArgs ps.toList vs) a ∨ σ₂.Persistent a :=
      hfpr a (by simp [ha, Heap.Val.addrs])
    rcases hfp_a with (⟨v, hv, hr⟩ | hn) | hp
    · rcases hR v hv a hr with h | h
      · exact .inl h
      · obtain ⟨d, hd⟩ := h; exact .inr ⟨d, hpres'.2.1 a d hd⟩
    · exact .inl (hfoot.fresh hn)
    · exact .inr hp

end

end Lean.Compiler.LCNF.Sem

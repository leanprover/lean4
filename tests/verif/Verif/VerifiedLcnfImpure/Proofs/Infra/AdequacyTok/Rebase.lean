module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.SimMain
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.ParamsFrame
import all Lean.Compiler.LCNF.Basic

/-!
Running a step of the simulation of `RcTyped` code as if a function had just started with the
values of the frame as its arguments: the step then leaves everything that the frame does not reach
unchanged, which keeps the objects of reused tokens intact.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

section

variable {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}

/-- The footprint of a frame can be changed to any one containing the pointers of its variables. -/
theorem FrameOk.refp
    {σ : Heap.State} {Fp Fp' : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
    {E : List Addr} (hF : FrameOk S σ Fp Γ ρp ρh E)
    (h : ∀ x i a, Γ x = some i → ρh x = some (.ptr a) → Fp' a ∨ σ.Persistent a)
    : FrameOk S σ Fp' Γ ρp ρh E := by
  refine ⟨hF.heap, fun x i hx => ?_, hF.wf, hF.ranked, hF.noAlias⟩
  by_cases ht : i.mode = .token
  · obtain ⟨tc, hv, h1, h2, h3, h4⟩ := (VarOk_token ht).1 (hF.vars x i hx)
    refine (VarOk_token ht).2 ⟨tc, hv, h1, h2, h3, fun a ha => ⟨(h4 a ha).1, ?_⟩⟩
    obtain ⟨⟨d, hd⟩, -⟩ := h4 a ha
    rcases h x i a hx (ha ▸ h2) with h' | ⟨d', hd'⟩
    · exact h'
    · rw [hd] at hd'; cases hd'
  · obtain ⟨pv, hv, hf⟩ := (VarOk_ne ht).1 (hF.vars x i hx)
    exact VarOk.of_facts ⟨
      hf.hp,
      hf.hh,
      hf.rep,
      hf.ty,
      hf.hty,
      hf.ign,
      hf.shape,
      fun a ha => h x i a hx (ha ▸ hf.hh),
      hf.mode
    ⟩

def frameVals (ρh : Heap.ValEnv) (xs : List FVarId) : List Heap.Val := xs.filterMap ρh

theorem mem_frameVals {ρh : Heap.ValEnv} {xs : List FVarId} {v : Heap.Val}
    : v ∈ frameVals ρh xs ↔ ∃ x ∈ xs, ρh x = some v := by
  simp [frameVals]

variable
  {σ₀ σ σ' : Heap.State} {R : List Heap.Val} {E : List Addr} {Γ Γ' : RcCtx} {ρp ρp' : Impure.ValEnv}
  {ρh ρh' : Heap.ValEnv} {xs : List FVarId}

/-- The simulation invariant for a function that just started with the values of the frame. -/
theorem SimInv.rebase
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxs : ∀ x, (Γ x).isSome ↔ x ∈ xs)
    : SimInv S consts G Init σ (frameVals ρh xs) E σ Γ ρp ρh := by
  refine ⟨
    hinv.frame.refp fun x i a hx ha => .inl (.inl ⟨.ptr a, ?_, ?_⟩),
    FootOk.refl σ _,
    hinv.glob,
    Preserve.refl σ E
  ⟩
  · exact mem_frameVals.2 ⟨x, (hxs x).1 (by simp [hx]), ha⟩
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hinv.frame.allocated hx ha)
    exact .refl ho

/-- Everything reachable from the frame is in the footprint of the function or persistent. -/
theorem SimInv.frameVals_reach
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxs : ∀ x, (Γ x).isSome ↔ x ∈ xs)
    : ∀ v ∈ frameVals ρh xs, ∀ a, σ.Reaches v a → Footprint σ₀ R a ∨ σ.Persistent a := by
  intro v hv a hr
  obtain ⟨x, hx, hxv⟩ := mem_frameVals.1 hv
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 ((hxs x).2 hx)
  obtain ⟨b, rfl⟩ := hr.isPtr
  obtain ⟨ys, hc, -⟩ := hinv.frame.covers
  have hok := hinv.frame.heap_of_covers hc
  refine hinv.foot.reaches hok ?_ hr
  by_cases ht : i.mode = .token
  · obtain ⟨tc, hv', -, hh, -, hu⟩ := (VarOk_token ht).1 (hinv.frame.vars x i hi)
    rw [hxv] at hh
    cases hh
    exact .inl (hu b rfl).2
  · obtain ⟨pv, hv', hf⟩ := (VarOk_ne ht).1 (hinv.frame.vars x i hi)
    exact hf.fp b (by have := hf.hh; rw [hxv] at this; exact (Option.some.inj this).symm)

/-- Returning from a rebased step to the invariant of the function. -/
theorem SimInv.unbase
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxs : ∀ x, (Γ x).isSome ↔ x ∈ xs)
    (hinv' : SimInv S consts G Init σ (frameVals ρh xs) E σ' Γ' ρp' ρh')
    : SimInv S consts G Init σ₀ R E σ' Γ' ρp' ρh' := by
  have hR := hinv.frameVals_reach hxs
  have hp : ∀ a d, σ.heap a = some ⟨0, d⟩ → σ'.heap a = some ⟨0, d⟩ := hinv'.pres.2.1
  refine ⟨
    hinv'.frame.refp fun x i a hx ha => ?_,
    hinv.foot.trans hinv'.foot hR hp,
    hinv'.glob,
    hinv.pres.trans hinv'.pres
  ⟩
  by_cases ht : i.mode = .token
  · obtain ⟨tc, hv, -, hh, -, hu⟩ := (VarOk_token ht).1 (hinv'.frame.vars x i hx)
    rw [ha] at hh
    cases hh
    rcases (hu a rfl).2 with ⟨v, hv, hr⟩ | hn
    · exact (hR v hv a hr).imp_right fun ⟨d, hd⟩ => ⟨d, hp a d hd⟩
    · exact .inl (hinv.foot.fresh hn)
  · obtain ⟨pv, hv, hf⟩ := (VarOk_ne ht).1 (hinv'.frame.vars x i hx)
    rcases hf.fp a (by have := hf.hh; rw [ha] at this; exact (Option.some.inj this).symm) with
      (⟨v, hv, hr⟩ | hn) | hpers
    · exact (hR v hv a hr).imp_right fun ⟨d, hd⟩ => ⟨d, hp a d hd⟩
    · exact .inl (hinv.foot.fresh hn)
    · exact .inr hpers

end

/--
A path in the new heap to an object outside of the footprint and not persistent existed before.
-/
theorem FootOk.reaches_back
    {σ σ' : Heap.State} {R' : List Heap.Val} {H : List Addr} {a : Addr}
    (hf : FootOk σ σ' R') (hok : HeapOk S σ' H) (ha : ¬(Footprint σ R' a ∨ σ'.Persistent a))
    : ∀ {v}, σ'.Reaches v a → σ.Reaches v a := by
  intro v hr
  induction hr with
  | @refl b o hb =>
    cases h : σ.heap b with
    | none => exact absurd (.inl (.inr h)) ha
    | some o₀ => exact .refl h
  | @child b o w c hb hw hr ih =>
    have hbf : ¬ Footprint σ R' b := fun hfb => by
      obtain ⟨d, rfl⟩ := hr.isPtr
      exact ha (hf.reaches hok (hf.closed b o d hfb hb hw) hr)
    cases h : σ.heap b with
    | none => exact absurd (.inr h) hbf
    | some o₀ =>
      have := hf.unchanged b o₀ h hbf
      rw [hb] at this
      cases this
      exact .child h hw (ih ha)

end Lean.Compiler.LCNF.Sem

module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.JumpFrame
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! Simulation of `jmp`. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

section

variable {S : Sigs}

private theorem hasTys_of_argsRel
    {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
    {E : List Addr}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)}
        {pvs : List Impure.Val} {vs : List Heap.Val},
      ArgsRel (ArgFacts σ Fp Γ ρp ρh E) as pvs vs → ArgsFit Γ ps as
        → Impure.Val.HasTys ps pvs → Heap.Val.HasTys ps vs
  | [], [], [], [], _, _, _ => trivial
  | p :: ps, a :: as, pv :: pvs, v :: vs, ⟨hf, hr⟩, ⟨hfi, hfis⟩, ⟨ht, hts⟩ => by
    refine ⟨?_, hasTys_of_argsRel hr hfis hts⟩
    cases a with
    | erased =>
      obtain ⟨rfl, rfl⟩ := hf.1 rfl
      exact Heap.Val.hasTy_of_valRep (σ := σ) ht (KindOk.of_obj rfl hfi) (.inr rfl)
    | fvar y =>
      obtain ⟨i, hi, hfy⟩ := hf.2 y rfl
      obtain ⟨i', hi', hiff, -⟩ := hfi
      rw [hi] at hi'; cases hi'
      exact Heap.Val.hasTy_of_valRep ht (hfy.hty.kindOk.trans hiff) hfy.rep
    | type _ h => nomatch h
  | [], _ :: _, [], _, hr, _, _ => hr.elim
  | [], _ :: _, _ :: _, _, _, _, ht => ht.elim
  | _ :: _, [], [], _, _, _, ht => ht.elim
  | _ :: _, [], _ :: _, _, hr, _, _ => hr.elim
  | _ :: _, _ :: _, [], _, hr, _, _ => hr.elim
  | _ :: _, _ :: _, _ :: _, [], hr, _, _ => hr.elim

/--
Simulates a jump to a join point by evaluating its arguments and building both the target frame
and the heap-level argument typing.
-/
theorem jmp_step
    {σ : Heap.State} {Fp : Addr → Prop} {Γ Γ₁ Γj : RcCtx} {ρp ρp' : Impure.ValEnv}
    {ρh ρh' : Heap.ValEnv} {E : List Addr} {ps : Array (Param .impure)}
    {backs : FVarId → List FVarId} {as : Array (Arg .impure)} {pvs : List Impure.Val}
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    (hlen : ps.size = as.size) (hfit : ArgsFit Γ ps.toList as.toList)
    (hcons : Γ.consumeArgsWith ps.toList as.toList = some Γ₁)
    (hbb : BorrowArgsBacked Γ₁ backs ps.toList as.toList) (hd : Γ₁.DropsTo Γj)
    (hwfc : Γj.WF) (hnd : (ps.toList.map (·.fvarId)).Nodup)
    (hpc : ∀ p ∈ ps.toList, Γj p.fvarId = none)
    (hbk : ∀ p ∈ ps.toList,
      p.borrow → ∀ q ∈ backs p.fvarId, ∃ j, Γj q = some j ∧ j.IsRef ∧ ¬j.IsExcl)
    (hag : ∀ x, (Γj x).isSome → ρp x = ρp' x ∧ ρh x = ρh' x)
    (hpv : ρp.evalArgs as = some pvs)
    : ∃ vs,
      ρh.evalArgs as = some vs ∧ pvs.length = ps.size ∧ vs.length = ps.size
        ∧ (Impure.Val.HasTys ps.toList pvs
          → Heap.Val.HasTys ps.toList vs
            ∧ FrameOk S σ Fp (Γj.bindParams backs ps.toList)
              (ρp'.bindAll ps.toList pvs) (ρh'.bindAll ps.toList vs) E) := by
  have hW₁ : Weak Γ Γ₁ := consumeArgsWith_weak hcons
  have hWj : Weak Γ Γj := hW₁.trans hd.weak
  have hlive₁
      : ∀ p ∈ ps.toList,
        p.borrow → ∀ q ∈ backs p.fvarId, Γ₁.Live q := fun p hp hb q hq => by
    obtain ⟨k, hk, hkr, -⟩ := hbk p hp hb q hq
    have h := hd q
    rw [hk] at h
    cases h₁ : Γ₁ q with
    | none => rw [h₁] at h; exact h.elim
    | some i =>
      rw [h₁] at h
      obtain ⟨-, -, hm⟩ := h
      refine ⟨i, h₁, ?_⟩
      unfold VarInfo.IsRef at hkr
      unfold VarInfo.IsLive
      rcases i with ⟨mi, _, _⟩
      rcases k with ⟨mk, _, _⟩
      cases mi <;> cases mk <;> simp_all
  obtain ⟨vs, hvs, hrel⟩ :=
    evalArgs_facts hF
      (consumeArgsWith_live hcons (borrowArgsLive_of_backed hlive₁ hbb) (by simpa using hlen)) hpv
  have hlens := hrel.length
  refine ⟨vs, hvs, by simpa [hlen] using hlens.1, by simpa [hlen] using hlens.2,
    fun htys => ⟨hasTys_of_argsRel hrel hfit htys, ?_⟩⟩
  obtain ⟨xs, hc, -⟩ := hF.covers
  obtain ⟨hokc, -⟩ :=
    consumeArgsWith_heap hcons hF.valsOk hvs hc (M := [])
      (by simpa using hF.heap_of_covers hc)
  have hFj : FrameOk S σ Fp Γj ρp' ρh' E :=
    (hF.weak hWj hwfc).congr_env fun x hx => hag x hx
  let xs' := xs.filter fun y => (Γj y).isSome
  have hc' : Covers Γj xs' := ⟨
    hc.1.sublist List.filter_sublist,
    fun y hy => List.mem_filter.2 ⟨hc.2 y (hWj.isSome hy), by simpa using hy⟩
  ⟩
  have hfh : frameHandles Γj ρh' xs' = frameHandles Γ₁ ρh xs := by
    rw [← frameHandles_filter,
      hd.frameHandles_eq ρh xs fun y _ i hi hn hpr => hF.nonref_noptr' hW₁ hi hn]
    refine frameHandles_congr fun y _ => ?_
    cases hy : Γj y with
    | none => simp [varHandles, hy]
    | some _ => simp only [varHandles, (hag y (by simp [hy])).2]
  refine FrameOk.bindParams hF hW₁ hc hrel hfit hbb htys hnd hFj hc'
    (fun p hp hm => by
      have := (List.mem_filter.1 hm).2
      rw [hpc p hp] at this
      cases this)
    (by rw [hfh]; simpa using hokc) ?_ ?_
  · intro p hp hb q hq
    obtain ⟨k, hk, hkr, hkx⟩ := hbk p hp hb q hq
    exact ⟨k, hk, hkr, hkx, ((hag q (by simp [hk])).2).symm, hWj.isSome (by simp [hk])⟩
  · intro z jz hz hex
    obtain ⟨j₀, hj₀, hinfo⟩ := hWj z jz hz
    have hle := hinfo.2.2
    refine ⟨j₀, hj₀, ?_, ((hag z (by simp [hz])).2).symm⟩
    rcases hex with hex | hm
    · exact .inl (InfoLe.isExcl hinfo hex)
    · right
      rcases j₀ with ⟨m₀, _, _⟩
      rcases jz with ⟨mz, _, _⟩
      simp only at hm hle ⊢
      subst hm
      cases m₀ <;> simp_all

end

end Lean.Compiler.LCNF.Sem

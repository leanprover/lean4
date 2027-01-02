module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.SimReset
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The frame around a call: the contract of the callee from the arguments, and the frame after it
returns.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem let_weak₁
    {Γ₁ Γ'' : RcCtx} {x : FVarId} {ib : VarInfo} (hd : (Γ₁.set x (some ib)).DropsTo Γ'')
    : Weak Γ₁ (Γ''.set x none) := by
  intro y j hy
  have hyx : y ≠ x := by rintro rfl; simp at hy
  rw [RcCtx.set_ne _ _ hyx] at hy
  have h := hd y
  rw [RcCtx.set_ne _ _ hyx, hy] at h
  cases h₁ : Γ₁ y with
  | none => rw [h₁] at h; exact h.elim
  | some i₁ => exact ⟨i₁, rfl, hd.infoLe (x := y) (by rw [RcCtx.set_ne _ _ hyx, h₁]) hy⟩

theorem RcCtx.unexcl_not_excl {Γ : RcCtx} {y : FVarId} {j : VarInfo} (h : Γ.unexcl y = some j)
    : ¬j.IsExcl := by
  rw [RcCtx.unexcl_apply] at h
  cases hy : Γ y with
  | none => rw [hy] at h; cases h
  | some i =>
    rw [hy] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rcases i with ⟨m, ty, c⟩
    cases m <;> simp [VarInfo.IsExcl]

theorem Weak.not_excl
    {Γ Γ' : RcCtx} (hW : Weak Γ Γ') (h : ∀ y j, Γ y = some j → ¬j.IsExcl)
    {y : FVarId} {j : VarInfo} (hy : Γ' y = some j)
    : ¬j.IsExcl := by
  obtain ⟨i, hi, hle⟩ := hW y j hy
  exact fun hex => h y i hi (hle.isExcl hex)

theorem relevantArgs_cons_of_ignored
    {p : Param .impure} {ps : List (Param .impure)} {v : Heap.Val} {vs : List Heap.Val}
    (h : IsIgnoredTy p.type)
    : relevantArgs (p :: ps) (v :: vs) = relevantArgs ps vs := by
  simp [relevantArgs, h]

theorem relevantArgs_cons_of_not_ignored
    {p : Param .impure} {ps : List (Param .impure)} {v : Heap.Val} {vs : List Heap.Val}
    (h : ¬ IsIgnoredTy p.type)
    : relevantArgs (p :: ps) (v :: vs) = v :: relevantArgs ps vs := by
  simp [relevantArgs, h]

/-- The values of the arguments at parameters that are not of an ignored type. -/
theorem relevant_facts
    {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
    {E : List Addr}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)} {pvs : List Impure.Val}
        {vs : List Heap.Val},
      ArgsRel (ArgFacts σ Fp Γ ρp ρh E) as pvs vs
        → ∀ v ∈ relevantArgs ps vs,
          v = .erased
            ∨ ∃ w j pv,
              Arg.fvar w ∈ as ∧ Γ w = some j ∧ ¬ IsIgnoredTy j.ty ∧ VarFacts σ Fp ρp ρh E w j pv v
  | [], _, _, _, _ => by simp [relevantArgs]
  | p :: ps, a :: as, pv :: pvs, v :: vs, ⟨h₁, h₂⟩ => by
    intro w hw
    by_cases hig : IsIgnoredTy p.type
    · rw [relevantArgs_cons_of_ignored hig] at hw
      rcases relevant_facts h₂ w hw with h | ⟨w', j, pv', hw', hj, hig', hf⟩
      · exact .inl h
      · exact .inr ⟨w', j, pv', by simp [hw'], hj, hig', hf⟩
    · rw [relevantArgs_cons_of_not_ignored hig] at hw
      rcases List.mem_cons.1 hw with rfl | hw
      · cases a with
        | erased => exact .inl (h₁.1 rfl).2
        | fvar y =>
          obtain ⟨j, hj, hf⟩ := h₁.2 y rfl
          by_cases hj' : IsIgnoredTy j.ty
          · exact .inl (hf.rep.eq_erased_of_ignored hj' hf.ty)
          · exact .inr ⟨y, j, pv, by simp, hj, hj', hf⟩
        | type _ h => nomatch h
      · rcases relevant_facts h₂ w hw with h | ⟨w', j, pv', hw', hj, hig', hf⟩
        · exact .inl h
        · exact .inr ⟨w', j, pv', by simp [hw'], hj, hig', hf⟩
  | _ :: _, [], pvs, vs, h => by cases pvs <;> cases vs <;> simp_all [ArgsRel, relevantArgs]
  | _ :: _, _ :: _, [], vs, h => by cases vs <;> exact h.elim
  | _ :: _, _ :: _, _ :: _, [], h => by simp [relevantArgs]

theorem consumeArgsWith_live {Γ Γ₁ : RcCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      Γ.consumeArgsWith ps as = some Γ₁ → BorrowArgsLive Γ₁ ps as → ps.length = as.length
        → ∀ w, Arg.fvar w ∈ as → ∃ i, Γ w = some i ∧ i.IsLive
  | p :: ps, a :: as, h, hb, hl, w, hw => by
    simp only [RcCtx.consumeArgsWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨Γ₀, h₀, h₁⟩ := h
    have hW₀ : Weak Γ Γ₀ := by
      split at h₀
      · cases h₀; exact .refl _
      · exact consumeArg_weak h₀
    have hW₁ : Weak Γ₀ Γ₁ := consumeArgsWith_weak h₁
    have lift
        : ∀ {Γa Γb : RcCtx},
          Weak Γa Γb
            → ∀ i,
              Γb w = some i → i.IsLive → ∃ i', Γa w = some i' ∧ i'.IsLive := fun hW i hi hl => by
      obtain ⟨i', hi', -, -, hle⟩ := hW w i hi
      refine ⟨i', hi', ?_⟩
      unfold VarInfo.IsLive at hl ⊢
      rcases i with ⟨m, _, _⟩
      rcases i' with ⟨m', _, _⟩
      cases m <;> cases m' <;> simp_all
    rcases List.mem_cons.1 hw with rfl | hw
    · by_cases hpb : p.borrow = true
      · obtain ⟨i, hi, hil⟩ := hb.1 hpb
        obtain ⟨i₀, hi₀, hl₀⟩ := lift hW₁ i hi hil
        exact lift hW₀ i₀ hi₀ hl₀
      · simp only [hpb, Bool.false_eq_true, ↓ reduceIte, RcCtx.consumeArg, RcCtx.consume] at h₀
        obtain ⟨i, hi, ht, -⟩ := consumeN_spec h₀
        exact ⟨i, hi, by unfold VarInfo.IsLive; split <;> simp_all⟩
    · obtain ⟨i₀, hi₀, hl₀⟩ := consumeArgsWith_live h₁ hb.2 (by simpa using hl) w hw
      exact lift hW₀ i₀ hi₀ hl₀
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _, [], _, _, _, w, hw => by simp at hw

/-- The arguments of a call satisfy `ArgsOk` for the callers' references `E'`. -/
theorem argsOk_of
    {σ : Heap.State} {Fp : Addr → Prop} {Γ Γ₁ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
    {E E' : List Addr} (hW : Weak Γ Γ₁)
    (hprot
      : ∀ w j a, Γ₁ w = some j → j.IsLive → ¬ IsIgnoredTy j.ty → ρh w = some (.ptr a) → σ.Prot E' a)
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)} {pvs : List Impure.Val}
        {vs : List Heap.Val},
      Impure.Val.HasTys ps pvs → ArgsRel (ArgFacts σ Fp Γ ρp ρh E) as pvs vs → ArgsFit Γ ps as
        → BorrowArgsLive Γ₁ ps as → ps.length = as.length
        → ArgsOk σ E' ps pvs vs
  | p :: ps, a :: as, pv :: pvs, v :: vs, ⟨hty, htys⟩, ⟨h₁, h₂⟩, ⟨f₁, f₂⟩, ⟨b₁, b₂⟩, hl => by
    refine ⟨?_, ?_, ?_, argsOk_of hW hprot htys h₂ f₂ b₂ (by simpa using hl)⟩
    · cases a with
      | erased => obtain ⟨rfl, rfl⟩ := h₁.1 rfl; exact .inr rfl
      | fvar w =>
        obtain ⟨j, hj, hf⟩ := h₁.2 w rfl
        exact hf.rep
      | type _ h => nomatch h
    · cases a with
      | erased =>
        obtain ⟨rfl, rfl⟩ := h₁.1 rfl
        exact Heap.Val.hasTy_of_valRep (σ := σ) hty (KindOk.of_obj rfl f₁) (.inr rfl)
      | fvar w =>
        obtain ⟨j, hj, hf⟩ := h₁.2 w rfl
        obtain ⟨i, hi, hk, -⟩ := f₁
        rw [hj] at hi
        cases hi
        exact Heap.Val.hasTy_of_valRep hty (hf.hty.kindOk.trans hk) hf.rep
      | type _ h => nomatch h
    · intro hb hpr a' ha'
      cases a with
      | erased => obtain ⟨-, rfl⟩ := h₁.1 rfl; cases ha'
      | fvar w =>
        obtain ⟨j, hj, hf⟩ := h₁.2 w rfl
        obtain ⟨i, hi, -⟩ := f₁
        rw [hj] at hi
        cases hi
        obtain ⟨j₁, hj₁, hl₁⟩ := b₁ hb
        obtain ⟨j₀, hj₀, hty, -⟩ := hW w j₁ hj₁
        rw [hj] at hj₀
        cases hj₀
        exact hprot w j₁ a' hj₁ hl₁ (fun h => hf.not_ignored_of_ptr ha' (hty ▸ h)) (ha' ▸ hf.hh)
      | type _ h => nomatch h
  | [], [], [], [], _, _, _, _, _ =>
    trivial
  | [], _ :: _, _, _, _, _, _, _, hl
  | _ :: _, [], _, _, _, _, _, _, hl => by
    simp at hl
  | _, [], _ :: _, _, _, h, _, _, _
  | _, [], [], _ :: _, _, h, _, _, _
  | _, _ :: _, [], _, _, h, _, _, _
  | _, _ :: _, _ :: _, [], _, h, _, _, _ =>
    h.elim

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γ Γ₂ : RcCtx} {ρp : Impure.ValEnv}
  {ρh : Heap.ValEnv}

/--
The frame after a call that keeps what `E ++ frameHandles Γ₂ ρh xs` protects and only touches
the footprint of `R'`.
-/
theorem call_post
    {xs : List FVarId} {σ' : Heap.State} {R' : List Heap.Val}
    (hF₂ : FrameOk S σ (Footprint σ₀ R) Γ₂ ρp ρh E) (hc : Covers Γ₂ xs)
    (hnex : ∀ y j, Γ₂ y = some j → ¬j.IsExcl) (hfoot : FootOk σ₀ σ R) (hpres₀ : Preserve σ₀ σ E)
    (hpres : Preserve σ σ' (E ++ frameHandles Γ₂ ρh xs)) (hf : FootOk σ σ' R')
    (hok' : HeapOk S σ' (E ++ frameHandles Γ₂ ρh xs))
    (hR : ∀ v ∈ R', ∀ b, σ.Reaches v b → Footprint σ₀ R b ∨ σ.Persistent b)
    (htok
      : ∀ v ∈ R', ∀ z j t, Γ₂ z = some j → j.mode = .token → ρh z = some (.ptr t) → ¬ σ.Reaches v t)
    : FrameOk S σ' (Footprint σ₀ R) Γ₂ ρp ρh E ∧ FootOk σ₀ σ' R ∧ Preserve σ₀ σ' E := by
  have hpresE : Preserve σ σ' E := hpres.mono fun _ h => List.mem_append_left _ h
  refine ⟨
    hF₂.step hc hok' hpres fun z j t d hz hex ht htd => ?_,
    hfoot.trans hf hR hpres.2.1,
    hpres₀.trans hpresE
  ⟩
  rcases hex with hex | hm
  · exact absurd hex (hnex z j hz)
  · exact hf.unchanged t _ htd fun hfp => by
      rcases hfp with ⟨v, hv, hr⟩ | hn
      · exact htok v hv z j t hz hm ht hr
      · rw [htd] at hn; cases hn

end

end Lean.Compiler.LCNF.Sem

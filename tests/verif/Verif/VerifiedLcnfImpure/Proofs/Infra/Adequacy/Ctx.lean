module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Frame
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The references that the operations of the ownership typing on contexts (consuming references,
`DropsTo`, `unexcl`) release or keep.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-! ## Types -/

theorem IsIgnoredTy.isObjTy {ty : Expr} (h : IsIgnoredTy ty) : IsObjTy ty := by
  rcases h with rfl | rfl <;> simp [IsObjTy]

theorem VarInfo.IsObj.isObjTy {i : VarInfo} (h : i.IsObj) : IsObjTy i.ty := by
  rcases h with h | h | h
  · exact isObjTy_of_possibleRef h
  · rw [h]; simp [IsObjTy]
  · rw [h]; simp [IsObjTy]

/-! ## Context values -/

/--
The values of the non-token variables in `Γ`, capturing their type compatibility, non-pointer
invariants, and persistence without referencing the full frame.
-/
def RcCtx.ValsOk (σ : Heap.State) (Γ : RcCtx) (ρh : Heap.ValEnv) : Prop :=
  ∀ y i,
    Γ y = some i → i.mode ≠ .token
      → ∃ hv,
        ρh y = some hv ∧ hv.HasTy i.ty ∧ (i.mode = .nonref → ∀ a, hv ≠ .ptr a)
          ∧ (i.mode = .persistent → ∀ a, hv = .ptr a → σ.Persistent a)

theorem FrameOk.valsOk
    {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
    {E : List Addr} (hF : FrameOk S σ Fp Γ ρp ρh E)
    : Γ.ValsOk σ ρh := by
  intro y i hy ht
  obtain ⟨pv, hv, hf⟩ := (VarOk_ne ht).1 (hF.vars y i hy)
  refine ⟨hv, hf.hh, hf.hty, fun hm => ?_, fun hm => ?_⟩
  · have := hf.mode; rw [hm] at this; exact this
  · have := hf.mode; rw [hm] at this; exact this

/-! ## Weakenings -/

theorem RcCtx.DropsTo.varHandles_eq
    {Γ Γ' : RcCtx} (hd : Γ.DropsTo Γ')
    (ρh : Heap.ValEnv) (x : FVarId)
    (hnp : ∀ i,
      Γ x = some i → i.mode = .nonref → i.ty.isPossibleRef = true → ∀ a, ρh x ≠ some (.ptr a))
    : varHandles Γ ρh x = varHandles Γ' ρh x := by
  have h := hd x
  cases hx : Γ x with
  | none =>
    cases hx' : Γ' x with
    | none => simp [varHandles, hx, hx']
    | some _ => rw [hx, hx'] at h; exact h.elim
  | some i =>
    cases hx' : Γ' x with
    | none =>
      rw [hx, hx'] at h
      rcases i with ⟨m, ty, c⟩
      simp only [varHandles, hx, hx']
      cases m <;> simp only at h <;> try exact h.elim
      all_goals rcases ρh x with _ | (_ | _ | _) <;> simp_all
    | some i' =>
      rw [hx, hx'] at h
      obtain ⟨-, -, hm⟩ := h
      rcases i with ⟨m, ty, c⟩
      rcases i' with ⟨m', ty', c'⟩
      simp only [varHandles, hx, hx']
      cases m <;> cases m' <;> simp only at hm <;> try exact hm.elim
      case obj.obj => obtain ⟨rfl, -⟩ := hm; rcases ρh x with _ | (_ | _ | _) <;> rfl
      case nonref.obj =>
        rcases hv : ρh x with _ | (_ | _ | a) <;> try rfl
        exact absurd hv (hnp _ hx rfl hm.1 a)
      all_goals rcases ρh x with _ | (_ | _ | _) <;> rfl

theorem RcCtx.DropsTo.frameHandles_eq
    {Γ Γ' : RcCtx} (hd : Γ.DropsTo Γ')
    (ρh : Heap.ValEnv) (xs : List FVarId)
    (hnp : ∀ y ∈ xs, ∀ i,
      Γ y = some i → i.mode = .nonref → i.ty.isPossibleRef = true → ∀ a, ρh y ≠ some (.ptr a))
    : frameHandles Γ ρh xs = frameHandles Γ' ρh xs :=
  frameHandles_congr fun y hy => hd.varHandles_eq ρh y (hnp y hy)

theorem RcCtx.unexcl_frameHandles (Γ : RcCtx) (ρh : Heap.ValEnv) (xs : List FVarId)
    : frameHandles Γ.unexcl ρh xs = frameHandles Γ ρh xs := by
  refine frameHandles_congr fun y _ => ?_
  simp only [varHandles, RcCtx.unexcl_apply]
  cases hy : Γ y with
  | none => rfl
  | some i =>
    rcases i with ⟨m, ty, c⟩
    cases m <;> rcases ρh y with _ | (_ | _ | _) <;> rfl

/-! ## Consuming references -/

/-- The references that consuming `k` references of `x` releases. -/
def consumedH (Γ : RcCtx) (ρh : Heap.ValEnv) (x : FVarId) (k : Nat) : List Addr :=
  match Γ x, ρh x with
  | some ⟨.obj .., _, _⟩, some (.ptr a) => List.replicate k a
  | _, _ => []

theorem consumeN_handles
    {Γ Γ₁ : RcCtx} {x : FVarId} {k : Nat} (h : Γ.consumeN x k = some Γ₁)
    (ρh : Heap.ValEnv)
    {xs : List FVarId} (hnd : xs.Nodup) (hx : x ∈ xs)
    : (frameHandles Γ ρh xs).Perm (frameHandles Γ₁ ρh xs ++ consumedH Γ ρh x k) := by
  obtain ⟨i, hxi, ht, hoth, hnp, hobj⟩ := consumeN_spec h
  have hu :=
    frameHandles_update (Γ := Γ) (Γ' := Γ₁) (ρh := ρh) (ρh' := ρh) (x := x)
      (fun y hy => by simp only [varHandles, hoth y hy])
      hnd hx
  have hv : (varHandles Γ ρh x).Perm (varHandles Γ₁ ρh x ++ consumedH Γ ρh x k) := by
    rcases i with ⟨m, ty, c⟩
    cases m with
    | nonref => rw [hnp (.inl rfl)]; simp [consumedH, hxi]
    | persistent => rw [hnp (.inr rfl)]; simp [consumedH, hxi]
    | token => exact absurd rfl ht
    | obj n e b =>
      obtain ⟨hk, h₁⟩ := hobj n e b rfl
      by_cases hnb : n - k = 0 ∧ b = none
      · have : Mode.obj? (n - k) b = none := by simp [Mode.obj?, hnb]
        rw [this] at h₁
        simp only [varHandles, consumedH, hxi, h₁, Option.map_none]
        rcases ρh x with _ | (_ | _ | a) <;> simp
        rw [show n = k by omega]
      · have : Mode.obj? (n - k) b = some (.obj (n - k) false b) := by simp [Mode.obj?, hnb]
        rw [this] at h₁
        simp only [varHandles, consumedH, hxi, h₁, Option.map_some]
        rcases ρh x with _ | (_ | _ | a) <;> simp
        omega
  rw [List.perm_iff_count] at hu hv ⊢
  intro a
  have h1 := hu a
  have h2 := hv a
  simp only [List.count_append] at h1 h2 ⊢
  omega

theorem RcCtx.ValsOk.weak
    {σ : Heap.State} {Γ Γ' : RcCtx} {ρh : Heap.ValEnv} (hv : Γ.ValsOk σ ρh) (hW : Weak Γ Γ')
    : Γ'.ValsOk σ ρh := by
  intro y i' hy' ht'
  obtain ⟨i, hy, hty, -, hle⟩ := hW y i' hy'
  have ht : i.mode ≠ .token := fun h => by grind
  obtain ⟨hv', h1, h2, h3, h4⟩ := hv y i hy ht
  refine ⟨hv', h1, hty ▸ h2, fun hm => ?_, fun hm => ?_⟩ <;> grind

/-- Consuming a reference of `y` to pass its value `v`. -/
theorem consume_heap
    {σ : Heap.State} {Γ Γ₁ : RcCtx} {ρh : Heap.ValEnv} {y : FVarId} {v : Heap.Val}
    {xs : List FVarId} {L M : List Addr} (h : Γ.consumeN y 1 = some Γ₁) (hvals : Γ.ValsOk σ ρh)
    (hyv : ρh y = some v) (hc : Covers Γ xs) (hok : HeapOk S σ (L ++ frameHandles Γ ρh xs ++ M))
    : HeapOk S σ (L ++ frameHandles Γ₁ ρh xs ++ M ++ v.addrs) := by
  obtain ⟨i, hyi, ht, hoth, hnp, hobj⟩ := consumeN_spec h
  have hperm := consumeN_handles h ρh hc.1 (hc.2 y (by simp [hyi]))
  obtain ⟨hv', h1, -, h3, h4⟩ := hvals y i hyi ht
  rw [hyv] at h1
  cases h1
  rcases i with ⟨m, ty, c⟩
  cases m with
  | nonref =>
    rw [hnp (.inl rfl)]
    have h3 := h3 rfl
    cases v <;> simp_all [Heap.Val.addrs]
  | persistent =>
    rw [hnp (.inr rfl)]
    cases v with
    | ptr a => simpa [Heap.Val.addrs] using hok.add_persistent' (h4 rfl a rfl)
    | _ => simpa [Heap.Val.addrs] using hok
  | token =>
    exact absurd rfl ht
  | obj n e b =>
    refine hok.perm ?_
    have hc' : consumedH Γ ρh y 1 = v.addrs := by
      simp only [consumedH, hyi, hyv]; cases v <;> simp [Heap.Val.addrs]
    rw [← hc']
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine (List.Perm.append_right _ hperm).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

/-- The arguments `as` are objects in `Γ`, wherever they are still in scope. -/
def ArgsObjIn (Γ : RcCtx) (as : List (Arg .impure)) : Prop :=
  ∀ y, Arg.fvar y ∈ as → ∀ i, Γ y = some i → i.IsObj

theorem ArgsObjIn.weak
    {Γ Γ' : RcCtx} {as : List (Arg .impure)} (h : ArgsObjIn Γ as) (hW : Weak Γ Γ')
    : ArgsObjIn Γ' as := by
  intro y hy i' hi'
  obtain ⟨i, hi, hty, -⟩ := hW y i' hi'
  have := h y hy i hi
  unfold VarInfo.IsObj at this ⊢
  rw [hty]
  exact this

theorem ArgsObjIn.of_argObj {Γ : RcCtx} {as : List (Arg .impure)} (h : ∀ a ∈ as, Γ.ArgObj a)
    : ArgsObjIn Γ as := by
  intro y hy i hi
  obtain ⟨j, hj, hjo⟩ := h _ hy
  rw [hi] at hj
  cases hj
  exact hjo

theorem consumeArgs_heap {σ : Heap.State} {ρh : Heap.ValEnv} {xs : List FVarId} {L : List Addr}
    : ∀ {as : List (Arg .impure)} {Γ Γ₁ : RcCtx} {vs : List Heap.Val} {M : List Addr},
      Γ.consumeArgs as = some Γ₁ → Γ.ValsOk σ ρh → ArgsObjIn Γ as → as.mapM ρh.evalArg = some vs
        → Covers Γ xs → HeapOk S σ (L ++ frameHandles Γ ρh xs ++ M)
        → HeapOk S σ (L ++ frameHandles Γ₁ ρh xs ++ M ++ vs.flatMap Heap.Val.addrs) ∧ Weak Γ Γ₁
  | [], Γ, Γ₁, vs, M, h, _, _, hev, _, hok => by
    simp only [RcCtx.consumeArgs, Option.some.injEq] at h
    subst h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hev
    subst hev
    exact ⟨by simpa using hok, Weak.refl _⟩
  | a :: as, Γ, Γ₁, vs, M, h, hvals, hobj, hev, hc, hok => by
    simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨Γ₀, h₀, h₁⟩ := h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq]
      at hev
    obtain ⟨v, hv, vs', hvs', rfl⟩ := hev
    have step : HeapOk S σ (L ++ frameHandles Γ₀ ρh xs ++ (M ++ v.addrs)) ∧ Weak Γ Γ₀ := by
      cases a with
      | erased =>
        simp only [RcCtx.consumeArg, Option.some.injEq] at h₀
        subst h₀
        simp only [Heap.ValEnv.evalArg, Option.some.injEq] at hv
        subst hv
        exact ⟨by simpa [Heap.Val.erased, Heap.Val.addrs] using hok, Weak.refl _⟩
      | fvar y =>
        simp only [RcCtx.consumeArg, RcCtx.consume] at h₀
        simp only [Heap.ValEnv.evalArg] at hv
        refine ⟨?_, consumeN_weak h₀⟩
        rw [← List.append_assoc]
        exact consume_heap h₀ hvals hv hc hok
      | type _ h => nomatch h
    have hW₀ := step.2
    obtain ⟨hok', hW₁⟩ :=
      consumeArgs_heap h₁ (hvals.weak hW₀)
        (fun y hy i hi => (hobj.weak hW₀) y (by simp [hy]) i hi)
        hvs' (hW₀.covers hc) step.1
    refine ⟨?_, hW₀.trans hW₁⟩
    simpa [List.flatMap_cons, List.append_assoc] using hok'

theorem consumeArgsWith_heap {σ : Heap.State} {ρh : Heap.ValEnv} {xs : List FVarId} {L : List Addr}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)} {Γ Γ₁ : RcCtx} {vs : List Heap.Val}
        {M : List Addr},
      Γ.consumeArgsWith ps as = some Γ₁ → Γ.ValsOk σ ρh → as.mapM ρh.evalArg = some vs → Covers Γ xs
        → HeapOk S σ (L ++ frameHandles Γ ρh xs ++ M)
        → HeapOk S σ (L ++ frameHandles Γ₁ ρh xs ++ M ++ ownedArgs ps vs) ∧ Weak Γ Γ₁
  | p :: ps, a :: as, Γ, Γ₁, vs, M, h, hvals, hev, hc, hok => by
    simp only [RcCtx.consumeArgsWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨Γ₀, h₀, h₁⟩ := h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq]
      at hev
    obtain ⟨v, hv, vs', hvs', rfl⟩ := hev
    have step
        : HeapOk S σ
            (L ++ frameHandles Γ₀ ρh xs
              ++ (M ++ (if p.borrow || !p.type.isPossibleRef then [] else v.addrs)))
          ∧ Weak Γ Γ₀ := by
      by_cases hb : p.borrow = true
      · simp only [hb, ↓ reduceIte, Option.some.injEq] at h₀
        subst h₀
        exact ⟨by simpa [hb] using hok, Weak.refl _⟩
      · simp only [hb, Bool.false_eq_true, ↓ reduceIte] at h₀
        cases a with
        | erased =>
          simp only [RcCtx.consumeArg, Option.some.injEq] at h₀
          subst h₀
          simp only [Heap.ValEnv.evalArg, Option.some.injEq] at hv
          subst hv
          refine ⟨?_, Weak.refl _⟩
          split <;> simpa [Heap.Val.erased, Heap.Val.addrs] using hok
        | fvar y =>
          simp only [RcCtx.consumeArg, RcCtx.consume] at h₀
          simp only [Heap.ValEnv.evalArg] at hv
          refine ⟨?_, consumeN_weak h₀⟩
          by_cases hpr : p.type.isPossibleRef = true
          · simp only [hb, hpr, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓ reduceIte]
            rw [← List.append_assoc]
            exact consume_heap h₀ hvals hv hc hok
          · simp only [hpr, Bool.not_false, Bool.or_true, ↓ reduceIte, List.append_nil]
            have hperm :=
              consumeN_handles h₀ ρh hc.1
                (by obtain ⟨i, hi, -⟩ := consumeN_spec h₀; exact hc.2 y (by simp [hi]))
            exact hok.weaken (M := consumedH Γ ρh y 1) (by
              simp only [List.append_assoc]
              refine List.Perm.append_left _ ((List.Perm.append_right _ hperm).trans ?_)
              simp only [List.append_assoc]
              exact List.Perm.append_left _ List.perm_append_comm)
        | type _ h => nomatch h
    have hW₀ := step.2
    obtain ⟨hok', hW₁⟩ := consumeArgsWith_heap h₁ (hvals.weak hW₀) hvs' (hW₀.covers hc) step.1
    refine ⟨?_, hW₀.trans hW₁⟩
    simpa [ownedArgs, List.append_assoc] using hok'
  | [], as, Γ, Γ₁, vs, M, h, _, _, _, hok => by
    simp only [RcCtx.consumeArgsWith, Option.some.injEq] at h
    subst h
    exact ⟨by simpa [ownedArgs] using hok, Weak.refl _⟩
  | _ :: _, [], Γ, Γ₁, vs, M, h, _, hev, _, hok => by
    simp only [RcCtx.consumeArgsWith, Option.some.injEq] at h
    subst h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hev
    subst hev
    exact ⟨by simpa [ownedArgs] using hok, Weak.refl _⟩

end Lean.Compiler.LCNF.Sem

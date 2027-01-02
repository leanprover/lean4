module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Lean.Compiler.LCNF.Basic

/-!
The operations of the ownership typing on contexts (consuming references, `unexcl`, `DropsTo` and
the context change of a `let`) only weaken the context, and the variables that the arguments of a
call or jump read are in scope.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

@[simp]
theorem RcCtx.set_same (Γ : RcCtx) (x : FVarId) (i : Option VarInfo) : Γ.set x i x = i := by
  simp [RcCtx.set]

theorem RcCtx.set_ne (Γ : RcCtx) {x y : FVarId} (i : Option VarInfo) (h : y ≠ x)
    : Γ.set x i y = Γ y := by
  simp [RcCtx.set, h]

/-! ## Weakening -/

/--
`i'` knows less than `i` and holds at most the references of `i`. A `nonref` variable of a
possible-reference type holds no pointer, so it may become non-exclusive `obj` or `persistent`.
-/
def InfoLe (i i' : VarInfo) : Prop :=
  i'.ty = i.ty ∧ (i'.ctor? = none ∨ i'.ctor? = i.ctor?)
    ∧ match i.mode, i'.mode with
      | .obj n e b, .obj n' e' b' =>
        n' ≤ n ∧ (e' = true → e = true ∧ n' = n) ∧ (b' = b ∨ b' = none)
          ∧ (b' = none → b = none ∧ n' = n ∨ 0 < n')
      | .nonref, .obj n' e' b' =>
        i.ty.isPossibleRef = true ∧ e' = false ∧ (b' = none → 0 < n')
      | .nonref, .persistent =>
        i.ty.isPossibleRef = true
      | .nonref, .nonref
      | .persistent, .persistent
      | .token, .token =>
        True
      | _, _ => False

theorem InfoLe.refl (i : VarInfo) : InfoLe i i := by
  refine ⟨rfl, .inr rfl, ?_⟩
  rcases i with ⟨m, ty, c⟩
  cases m <;> simp_all

theorem InfoLe.trans {i₁ i₂ i₃ : VarInfo} (h₁ : InfoLe i₁ i₂) (h₂ : InfoLe i₂ i₃)
    : InfoLe i₁ i₃ := by
  obtain ⟨ht₁, hc₁, hm₁⟩ := h₁
  obtain ⟨ht₂, hc₂, hm₂⟩ := h₂
  refine ⟨ht₂.trans ht₁, ?_, ?_⟩ <;> grind

theorem InfoLe.isExcl {i i' : VarInfo} (h : InfoLe i i') (hex : i'.IsExcl) : i.IsExcl := by
  obtain ⟨-, -, hm⟩ := h
  obtain ⟨n, b, hb⟩ := hex
  rcases i with ⟨m, ty, c⟩
  rw [hb] at hm
  cases m with
  | obj n₀ e₀ b₀ =>
    obtain ⟨-, he, -⟩ := hm
    obtain ⟨he₀, -⟩ := he rfl
    exact ⟨n₀, b₀, by simp [he₀]⟩
  | nonref => exact absurd hm.2.1 (by simp)
  | _ => exact hm.elim

theorem InfoLe.token {i i' : VarInfo} (h : InfoLe i i') (ht : i'.mode = .token)
    : i.mode = .token := by
  grind [InfoLe]

theorem InfoLe.of_token {i i' : VarInfo} (h : InfoLe i i') (ht : i.mode = .token)
    : i'.mode = .token := by
  grind [InfoLe]

theorem InfoLe.isRef {i i' : VarInfo} (h : InfoLe i i') (hr : i'.IsRef)
    : i.IsRef ∨ i.ty.isPossibleRef = true := by
  obtain ⟨-, -, hm⟩ := h
  rcases i with ⟨m, ty, c⟩
  rcases i' with ⟨m', ty', c'⟩
  simp only [VarInfo.IsRef] at hr hm ⊢
  cases m <;> cases m' <;> simp_all

/-- Every variable of `Γ'` is a variable of `Γ` with weaker information. -/
def Weak (Γ Γ' : RcCtx) : Prop := ∀ x i', Γ' x = some i' → ∃ i, Γ x = some i ∧ InfoLe i i'

section

variable {Γ Γ' Γ₁ : RcCtx} {x : FVarId}

theorem Weak.refl (Γ : RcCtx) : Weak Γ Γ := fun _ i hx => ⟨i, hx, InfoLe.refl _⟩

theorem Weak.trans {Γ₁ Γ₂ Γ₃ : RcCtx} (h₁ : Weak Γ₁ Γ₂) (h₂ : Weak Γ₂ Γ₃) : Weak Γ₁ Γ₃ := by
  intro x i₃ hx
  obtain ⟨i₂, hx₂, hi₂⟩ := h₂ x i₃ hx
  obtain ⟨i₁, hx₁, hi₁⟩ := h₁ x i₂ hx₂
  exact ⟨i₁, hx₁, hi₁.trans hi₂⟩

theorem Weak.isSome (h : Weak Γ Γ') (hx : (Γ' x).isSome) : (Γ x).isSome := by
  obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.1 hx
  obtain ⟨i, hi, -⟩ := h x i' hi'
  simp [hi]

theorem Weak.dom (h : Weak Γ Γ') (hx : Γ x = none) : Γ' x = none := by
  cases e : Γ' x with
  | none => rfl
  | some i => obtain ⟨_, h', -⟩ := h x i e; rw [hx] at h'; cases h'

theorem Weak.set_none (Γ : RcCtx) (x : FVarId) : Weak Γ (Γ.set x none) := fun y i hy => by
  by_cases hyx : y = x
  · subst hyx; simp at hy
  · rw [RcCtx.set_ne _ _ hyx] at hy; exact ⟨i, hy, InfoLe.refl _⟩

/-! ## The operations on contexts -/

open Classical in
noncomputable def refInfo (info : CtorInfo) (i : VarInfo) : VarInfo :=
  if i.mode = .nonref then
    i
  else {
    i with
    mode := if info.isRef then i.mode else .nonref
    ctor? := i.ctor?.or (some info)
  }

theorem refine_apply (Γ : RcCtx) (x : FVarId) (info : CtorInfo) (y : FVarId)
    : Γ.refine x info y = if y = x then (Γ x).map (refInfo info) else Γ y := by
  unfold RcCtx.refine
  cases e : Γ x with
  | none => by_cases hy : y = x <;> simp [hy, e]
  | some i =>
    rcases i with ⟨m, ty, c⟩
    cases m <;> by_cases hy : y = x <;> simp [RcCtx.set, hy, e, refInfo]

theorem refine_dom {Γ : RcCtx} {x : FVarId} {info : CtorInfo} (y : FVarId)
    : ((Γ.refine x info) y).isSome = (Γ y).isSome := by
  grind [refine_apply]

theorem RcCtx.DropsTo.infoLe
    (hd : Γ.DropsTo Γ') {i i' : VarInfo} (hx : Γ x = some i) (hx' : Γ' x = some i')
    : InfoLe i i' := by
  have h := hd x
  rw [hx, hx'] at h
  obtain ⟨hty, hc, hm⟩ := h
  refine ⟨hty, hc, ?_⟩
  rcases i with ⟨m, ty, c⟩
  rcases i' with ⟨m', ty', c'⟩
  cases m <;> cases m' <;> simp only at hm ⊢ <;> try exact hm.elim
  all_goals try trivial
  rename_i n e b n' e' b'
  obtain ⟨rfl, he, hb⟩ := hm
  refine ⟨Nat.le_refl _, fun h => ⟨he h, rfl⟩, ?_, fun h => ?_⟩ <;> grind

theorem RcCtx.DropsTo.weak (hd : Γ.DropsTo Γ') : Weak Γ Γ' := by
  intro x i' hx'
  have h := hd x
  rw [hx'] at h
  cases hx : Γ x with
  | none => rw [hx] at h; exact h.elim
  | some i => exact ⟨i, rfl, hd.infoLe hx hx'⟩

theorem RcCtx.unexcl_apply (Γ : RcCtx) (x : FVarId)
    : Γ.unexcl x
      = (Γ x).map fun i =>
        match i.mode with
        | .obj n _ b => { i with mode := .obj n false b }
        | _ => i :=
  rfl

theorem RcCtx.weak_unexcl (Γ : RcCtx) : Weak Γ Γ.unexcl := by
  intro x i' hx'
  rw [RcCtx.unexcl_apply] at hx'
  cases hx : Γ x with
  | none => rw [hx] at hx'; cases hx'
  | some i =>
    rw [hx] at hx'
    simp only [Option.map_some, Option.some.injEq] at hx'
    subst hx'
    refine ⟨i, rfl, ?_⟩
    rcases i with ⟨m, ty, c⟩
    cases m <;> refine ⟨rfl, .inr rfl, ?_⟩
    case obj n e b =>
      exact ⟨Nat.le_refl _, (fun h => by cases h), Or.inl rfl, fun hb => Or.inl ⟨hb, rfl⟩⟩
    all_goals trivial

theorem consumeN_spec {k : Nat} (h : Γ.consumeN x k = some Γ₁)
    : ∃ i,
      Γ x = some i ∧ i.mode ≠ .token ∧ (∀ y, y ≠ x → Γ₁ y = Γ y)
        ∧ ((i.mode = .nonref ∨ i.mode = .persistent) → Γ₁ = Γ)
        ∧ ∀ n e b,
          i.mode = .obj n e b
            → k ≤ n
              ∧ Γ₁ x = (Mode.obj? (n - k) b).map ({ mode := ·, ty := i.ty, ctor? := i.ctor? }) := by
  unfold RcCtx.consumeN at h
  split at h
  · grind
  · grind
  · rename_i n e back ty c hx
    split at h
    · cases h
      refine ⟨
        _,
        hx,
        by simp,
        fun y hy => RcCtx.set_ne _ _ hy,
        fun h => by simp at h,
        fun n' e' b' hm => ?_
      ⟩
      cases hm
      exact ⟨‹_›, by simp⟩
    · cases h
  · cases h

theorem consumeN_weak {k : Nat} (h : Γ.consumeN x k = some Γ₁) : Weak Γ Γ₁ := by
  obtain ⟨i, hx, ht, hoth, hnp, hobj⟩ := consumeN_spec h
  intro y j hy
  by_cases hyx : y = x
  · subst hyx
    rcases i with ⟨m, ty, c⟩
    cases m with
    | nonref => rw [hnp (.inl rfl)] at hy; rw [hx] at hy; cases hy; exact ⟨_, hx, InfoLe.refl _⟩
    | persistent => rw [hnp (.inr rfl)] at hy; rw [hx] at hy; cases hy; exact ⟨_, hx, InfoLe.refl _⟩
    | token => exact absurd rfl ht
    | obj n e b =>
      obtain ⟨hk, hy'⟩ := hobj n e b rfl
      rw [hy] at hy'
      unfold Mode.obj? at hy'
      split at hy'
      · cases hy'
      · rename_i hnb
        simp only [Option.map_some, Option.some.injEq] at hy'
        subst hy'
        refine ⟨_, hx, rfl, .inr rfl, ?_⟩
        exact ⟨
          Nat.sub_le _ _,
          (fun h => by cases h),
          Or.inl rfl,
          fun hb => Or.inr (by subst hb; simp at hnb; omega)
        ⟩
  · exact ⟨j, (hoth y hyx) ▸ hy, InfoLe.refl _⟩

def ownedCallArgs : List (Param .impure) → List (Arg .impure) → List (Arg .impure)
  | p :: ps, a :: as => if p.borrow then ownedCallArgs ps as else a :: ownedCallArgs ps as
  | _, _ => []

theorem RcCtx.consumeArgsWith_eq
    : ∀ (Γ : RcCtx) (ps : List (Param .impure)) (as : List (Arg .impure)),
      Γ.consumeArgsWith ps as = Γ.consumeArgs (ownedCallArgs ps as)
  | _, [], _
  | _, _ :: _, [] =>
    rfl
  | Γ, p :: ps, a :: as => by
    by_cases hp : p.borrow <;> simp [RcCtx.consumeArgsWith, RcCtx.consumeArgs, ownedCallArgs, hp,
      RcCtx.consumeArgsWith_eq]

theorem mem_ownedCallArgs
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)} {a : Arg .impure},
      a ∈ ownedCallArgs ps as → a ∈ as
  | p :: ps, b :: as, a, h => by
    unfold ownedCallArgs at h
    split at h
    · exact .tail _ (mem_ownedCallArgs h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .head _
      · exact .tail _ (mem_ownedCallArgs h)
  | [], _, _, h
  | _ :: _, [], _, h => by
    simp [ownedCallArgs] at h

theorem consumeArg_weak {a : Arg .impure} (h : Γ.consumeArg a = some Γ₁) : Weak Γ Γ₁ := by
  cases a with
  | fvar x => exact consumeN_weak h
  | _ => cases h; exact .refl _

theorem consumeArgs_weak
    : ∀ {Γ Γ₁ : RcCtx} {as : List (Arg .impure)}, Γ.consumeArgs as = some Γ₁ → Weak Γ Γ₁
  | _, _, [], h => by cases h; exact .refl _
  | _, _, a :: as, h => by
    simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, h₀, h₁⟩ := h
    exact (consumeArg_weak h₀).trans (consumeArgs_weak h₁)

theorem consumeArgsWith_weak
    {ps : List (Param .impure)} {as : List (Arg .impure)} (h : Γ.consumeArgsWith ps as = some Γ₁)
    : Weak Γ Γ₁ :=
  consumeArgs_weak (RcCtx.consumeArgsWith_eq Γ ps as ▸ h)

variable {S : Sigs} {ty : Expr} {v : LetValue .impure}

/-- A `let` only weakens the other variables. -/
theorem LetTyped.weak (h : LetTyped S Γ x ty v Γ') : Weak Γ (Γ'.set x none) := by
  have hb : ∀ {Δ : RcCtx} {m c}, Weak Γ Δ → Weak Γ ((Δ.bind x ty m c).set x none) := by
    intro Δ m c hW
    have : (Δ.bind x ty m c).set x none = Δ.set x none := by
      funext y
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [RcCtx.bind, RcCtx.set_ne _ _ hyx]
    rw [this]
    exact hW.trans (Weak.set_none _ x)
  cases h with
  | lit | erased | oproj | uproj | sproj | unbox | box => exact hb (Weak.refl Γ)
  | const => exact hb Γ.weak_unexcl
  | ctor _ _ _ _ hc | pap _ _ _ hc => exact hb (consumeArgs_weak hc)
  | fap _ _ _ _ _ _ _ _ hc | fapDerived _ _ _ _ _ _ _ _ hc =>
    exact hb ((consumeArgsWith_weak hc).trans (RcCtx.weak_unexcl _))
  | ap _ _ _ hc₀ hc₁ =>
    exact hb (((consumeN_weak hc₀).trans (consumeArgs_weak hc₁)).trans (RcCtx.weak_unexcl _))
  | reset _ _ _ hc => exact hb (consumeN_weak hc)
  | reuse _ _ _ _ _ _ _ hc => exact hb ((Weak.set_none Γ _).trans (consumeArgs_weak hc))

theorem LetTyped.none_of_none
    (h : LetTyped S Γ x ty v Γ') {z : FVarId} (hz : Γ z = none) (hzx : z ≠ x)
    : Γ' z = none := by
  simpa [RcCtx.set_ne _ _ hzx] using h.weak.dom hz

/-! ## Arguments -/

theorem argsFit_dom
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      ArgsFit Γ ps as → ps.length = as.length → ∀ {y : FVarId}, Arg.fvar y ∈ as → (Γ y).isSome
  | [], [], _, _, _, hy => by cases hy
  | [], _ :: _, _, hl, _, _
  | _ :: _, [], _, hl, _, _ => by
    simp at hl
  | p :: ps, a :: as, ⟨h1, h2⟩, hl, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨i, hi, -⟩ := h1; simp [hi]
    · exact argsFit_dom h2 (by simpa using hl) hy

theorem argsFit_transfer
    : ∀ {pl : List (Param .impure)} {al : List (Arg .impure)},
      ArgsFit Γ pl al
        → (∀ y, Arg.fvar y ∈ al → ∀ i, Γ y = some i → ∃ i', Γ' y = some i' ∧ i'.ty = i.ty)
        → ArgsFit Γ' pl al
  | [], _, _, _
  | _ :: _, [], _, _ =>
    trivial
  | p :: pl, a :: al, ⟨h1, h2⟩, ht => by
    refine ⟨?_, argsFit_transfer h2 fun y hy => ht y (.tail _ hy)⟩
    cases a with
    | fvar y =>
      obtain ⟨i, hi, hh⟩ := h1
      obtain ⟨i', hi', hty⟩ := ht y (.head _) i hi
      exact ⟨i', hi', by rw [hty]; exact hh⟩
    | _ => exact h1

theorem RcCtx.BackedBy.live
    {ps : List FVarId} (hps : ∀ q ∈ ps, Γ.Live q) {w : FVarId} (h : Γ.BackedBy ps w)
    : Γ.Live w := by
  cases h with
  | mem hm => exact hps _ hm
  | nonref hx hm => exact ⟨_, hx, by unfold VarInfo.IsLive; rw [hm]; trivial⟩
  | persistent hx hm => exact ⟨_, hx, by unfold VarInfo.IsLive; rw [hm]; trivial⟩
  | obj hx hm _ => exact ⟨_, hx, by unfold VarInfo.IsLive; rw [hm]; trivial⟩

theorem borrowArgsLive_of_backed {backs : FVarId → List FVarId}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      (∀ p ∈ ps, p.borrow → ∀ q ∈ backs p.fvarId, Γ.Live q) → BorrowArgsBacked Γ backs ps as
        → BorrowArgsLive Γ ps as
  | p :: ps, a :: as, hps, ⟨h₁, h₂⟩ => by
    refine ⟨fun hb => ?_, borrowArgsLive_of_backed (fun q hq => hps q (by simp [hq])) h₂⟩
    cases a with
    | fvar w => exact (h₁ hb).live (hps p (by simp) hb)
    | _ => trivial
  | [], _, _, _
  | _ :: _, [], _, _ =>
    trivial

end

theorem dt_trans {Γ₁ Γ₂ Γ₃ : RcCtx} (h₁ : Γ₁.DropsTo Γ₂) (h₂ : Γ₂.DropsTo Γ₃) : Γ₁.DropsTo Γ₃ := by
  intro x
  have a := h₁ x
  have b := h₂ x
  revert a b
  cases e₁ : Γ₁ x with
  | none =>
    cases e₂ : Γ₂ x with
    | none => cases e₃ : Γ₃ x <;> simp
    | some _ => simp
  | some i₁ =>
    rcases i₁ with ⟨m₁, t₁, c₁⟩
    cases e₂ : Γ₂ x with
    | none =>
      cases e₃ : Γ₃ x with
      | none => intro a _; exact a
      | some _ => simp
    | some i₂ =>
      rcases i₂ with ⟨m₂, t₂, c₂⟩
      intro a b
      obtain ⟨ht₁, hc₁, hm₁⟩ := a
      simp only at ht₁ hc₁ hm₁
      subst ht₁
      revert b
      cases e₃ : Γ₃ x with
      | none =>
        intro b
        cases m₁ <;> cases m₂ <;> simp_all
      | some i₃ =>
        rcases i₃ with ⟨m₃, t₃, c₃⟩
        intro b
        obtain ⟨ht₂, hc₂, hm₂⟩ := b
        simp only at ht₂ hc₂ hm₂
        subst ht₂
        refine ⟨rfl, ?_, ?_⟩ <;> grind

end Lean.Compiler.LCNF.Sem

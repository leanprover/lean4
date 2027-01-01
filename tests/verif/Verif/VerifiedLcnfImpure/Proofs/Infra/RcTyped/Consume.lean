module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Ctx
import all Lean.Compiler.LCNF.Semantics.Generic.Sigs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Lean.Compiler.LCNF.Basic

/-!
Consuming a list of arguments one at a time only depends on how often each variable occurs in it
(`consumeArgs_iff`), so the order does not matter (`consumeArgs_perm`). A context from which the
arguments are consumed is well-formed if the result is (`consumeArgs_wf_back`), and the context can
be weakened beforehand so that the result is well-formed and drops to a given well-formed weakening
of the result (`consumeArgs_weaken`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType Classical

/-- The entry of a variable after `k` of its references are consumed one at a time, if possible. -/
def consPt : Option VarInfo → Nat → Option (Option VarInfo)
  | o, 0 => some o
  | none, _ + 1 => none
  | some ⟨.nonref, ty, c⟩, _ + 1 => some (some ⟨.nonref, ty, c⟩)
  | some ⟨.persistent, ty, c⟩, _ + 1 => some (some ⟨.persistent, ty, c⟩)
  | some ⟨.token, _, _⟩, _ + 1 => none
  | some ⟨.obj n _ b, ty, c⟩, k + 1 =>
    if k + 1 ≤ n then
      some ((Mode.obj? (n - (k + 1)) b).map ({ mode := ·, ty, ctor? := c }))
    else
      none

noncomputable def argCnt (as : List (Arg .impure)) (y : FVarId) : Nat :=
  as.countP fun a => decide (a = .fvar y)

theorem argCnt_cons (a : Arg .impure) (as : List (Arg .impure)) (y : FVarId)
    : argCnt (a :: as) y = argCnt [a] y + argCnt as y := by
  simp only [argCnt, List.countP_cons, List.countP_nil]; omega

theorem argCnt_perm {as as' : List (Arg .impure)} (h : as.Perm as') (y : FVarId)
    : argCnt as y = argCnt as' y :=
  h.countP_eq _

theorem obj?_eq (n : Nat) (b : Option (List FVarId))
    : Mode.obj? n b = if n = 0 ∧ b = none then none else some (.obj n false b) :=
  rfl

theorem consPt_add
    : ∀ (o : Option VarInfo) (j k : Nat), consPt o (j + k) = (consPt o j).bind fun o' => consPt o' k
  | o, 0, k => by simp [consPt]
  | none, j + 1, k => by rw [show j + 1 + k = (j + k) + 1 by omega]; simp [consPt]
  | some ⟨.nonref, ty, c⟩, j + 1, k
  | some ⟨.persistent, ty, c⟩, j + 1, k => by
    rw [show j + 1 + k = (j + k) + 1 by omega]; cases k <;> simp [consPt]
  | some ⟨.token, ty, c⟩, j + 1, k => by
    rw [show j + 1 + k = (j + k) + 1 by omega]; simp [consPt]
  | some ⟨.obj n e b, ty, c⟩, j + 1, k => by
    rw [show j + 1 + k = (j + k) + 1 by omega]
    cases k with
    | zero =>
      simp only [consPt]
      split <;> simp
    | succ k =>
      simp only [consPt, obj?_eq]
      by_cases hj : j + 1 ≤ n
      · grind
      · simp [hj, show ¬(j + (k + 1) + 1 ≤ n) by omega]

theorem consumeN_one_iff {Γ Γ' : RcCtx} {x : FVarId}
    : Γ.consumeN x 1 = some Γ' ↔ consPt (Γ x) 1 = some (Γ' x) ∧ ∀ y, y ≠ x → Γ' y = Γ y := by
  unfold RcCtx.consumeN
  split
  · grind [consPt, Option.some.injEq]
  · grind [consPt, Option.some.injEq]
  · rename_i n e b ty c hx
    rw [hx]
    simp only [consPt]
    split
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨by simp [RcCtx.set], fun y hy => by simp [RcCtx.set, hy]⟩
      · grind [RcCtx.set]
    · simp
  · rename_i h1 h2 h3
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩
      cases hx : Γ x with
      | none => rw [hx] at h; simp [consPt] at h
      | some i =>
        rcases i with ⟨m, ty, c⟩
        cases m with
        | nonref => exact absurd hx (h1 ty c)
        | persistent => exact absurd hx (h2 ty c)
        | obj n e b => exact absurd hx (h3 n e b ty c)
        | token => rw [hx] at h; simp [consPt] at h

theorem consumeArg_iff {Γ Γ' : RcCtx} {a : Arg .impure}
    : Γ.consumeArg a = some Γ' ↔ ∀ y, consPt (Γ y) (argCnt [a] y) = some (Γ' y) := by
  cases a with
  | fvar x =>
    simp only [RcCtx.consumeArg, RcCtx.consume, consumeN_one_iff, argCnt, List.countP_cons,
      List.countP_nil, Arg.fvar.injEq]
    constructor
    · grind [consPt]
    · intro h
      refine ⟨by simpa using h x, fun y hy => ?_⟩
      have := h y
      simp only [show ¬ x = y from fun e => hy e.symm, decide_false, Bool.false_eq_true,
          ↓ reduceIte, Nat.zero_add, consPt, Option.some.injEq]
        at this
      exact this.symm
  | _ =>
    simp only [RcCtx.consumeArg, Option.some.injEq, argCnt, List.countP_cons, List.countP_nil,
      reduceCtorEq, decide_false, Bool.false_eq_true, ↓ reduceIte, Nat.add_zero, consPt]
    constructor
    · rintro rfl _; rfl
    · intro h; funext y; exact h y

/-- Consuming arguments only depends on how often each variable occurs. -/
theorem consumeArgs_iff
    : ∀ {Γ Γ₁ : RcCtx} {as : List (Arg .impure)},
      Γ.consumeArgs as = some Γ₁ ↔ ∀ y, consPt (Γ y) (argCnt as y) = some (Γ₁ y)
  | Γ, Γ₁, [] => by
    simp only [RcCtx.consumeArgs, Option.some.injEq, argCnt, List.countP_nil, consPt]
    constructor
    · rintro rfl _; rfl
    · intro h; funext y; exact h y
  | Γ, Γ₁, a :: as => by
    simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨Γ', h1, h2⟩ y
      rw [argCnt_cons, consPt_add, consumeArg_iff.1 h1 y, Option.bind_some]
      exact consumeArgs_iff.1 h2 y
    · intro h
      have hs
          : ∀ y, ∃ o,
            consPt (Γ y) (argCnt [a] y) = some o ∧ consPt o (argCnt as y) = some (Γ₁ y) := by
        intro y
        have := h y
        rw [argCnt_cons, consPt_add] at this
        obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 this
        exact ⟨o, h1, h2⟩
      let f := fun y => Classical.choose (hs y)
      have hf : ∀ y, _ := fun y => Classical.choose_spec (hs y)
      exact ⟨f, consumeArg_iff.2 fun y => (hf y).1, consumeArgs_iff.2 fun y => (hf y).2⟩

theorem consumeArgs_perm {Γ : RcCtx} {as as' : List (Arg .impure)} (h : as.Perm as')
    : Γ.consumeArgs as = Γ.consumeArgs as' := by
  apply Option.ext
  intro Γ₁
  rw [consumeArgs_iff, consumeArgs_iff]
  simp only [argCnt_perm h]

theorem consumeArgs_append
    : ∀ {Γ : RcCtx} {as bs : List (Arg .impure)},
      Γ.consumeArgs (as ++ bs) = Γ.consumeArgs as >>= (·.consumeArgs bs)
  | Γ, [], bs => by simp [RcCtx.consumeArgs]
  | Γ, a :: as, bs => by
    simp only [List.cons_append, RcCtx.consumeArgs, Option.bind_eq_bind]
    cases Γ.consumeArg a with
    | none => rfl
    | some Γ' => simp only [Option.bind_some]; exact consumeArgs_append

theorem consumeArg_wf_back
    {Γ Γ' : RcCtx} {a : Arg .impure} (h : Γ.consumeArg a = some Γ') (hwf : Γ'.WF)
    : Γ.WF := by
  have hpt := consumeArg_iff.1 h
  have back
      : ∀ q j', Γ' q = some j' → ∃ j, Γ q = some j ∧ (j'.IsLive → j.IsLive) ∧ j.ty = j'.ty := by
    intro q j' hq
    have := hpt q
    rw [hq] at this
    generalize argCnt [a] q = k at this
    cases e : Γ q with
    | none => rw [e] at this; cases k <;> simp [consPt] at this
    | some j =>
      refine ⟨j, rfl, ?_⟩
      rw [e] at this
      rcases j with ⟨m, ty, c⟩
      cases k with
      | zero => simp only [consPt, Option.some.injEq] at this; subst this; exact ⟨id, rfl⟩
      | succ k =>
        cases m <;> simp only [consPt, Option.some.injEq, reduceCtorEq] at this
        · subst this; exact ⟨id, rfl⟩
        · split at this
          · simp only [Option.some.injEq] at this
            obtain ⟨m', -, rfl⟩ := Option.map_eq_some_iff.1 this
            exact ⟨fun _ => trivial, rfl⟩
          · cases this
        · subst this; exact ⟨id, rfl⟩
  intro y i n e ps hy hm p hp
  have := hpt y
  rw [hy] at this
  generalize argCnt [a] y = k at this
  rcases i with ⟨m, ty, c⟩
  simp only at hm
  subst hm
  have hy' : ∃ n' e', Γ' y = some ⟨.obj n' e' (some ps), ty, c⟩ := by
    cases k with
    | zero => simp only [consPt, Option.some.injEq] at this; exact ⟨n, e, this.symm⟩
    | succ k =>
      simp only [consPt] at this
      split at this
      · simp only [Option.some.injEq] at this
        refine ⟨n - (k + 1), false, ?_⟩
        rw [← this]
        simp [obj?_eq]
      · cases this
  obtain ⟨n', e', hy'⟩ := hy'
  obtain ⟨j', hj', hl', hig'⟩ := hwf y _ n' e' ps hy' rfl p hp
  obtain ⟨j, hj, hl, hty⟩ := back p j' hj'
  exact ⟨j, hj, hl hl', by rw [hty]; exact hig'⟩

theorem consumeArgs_wf_back
    : ∀ {Γ Δ : RcCtx} {as : List (Arg .impure)}, Γ.consumeArgs as = some Δ → Δ.WF → Γ.WF
  | _, _, [], h, hwf => by cases h; exact hwf
  | _, _, a :: as, h, hwf => by
    simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨Γ', h1, h2⟩ := h
    exact consumeArg_wf_back h1 (consumeArgs_wf_back h2 hwf)

/--
The entry of a variable before consuming, weakened for the entry `o₂` after consuming and weakening.
-/
def wknPt (o o₂ : Option VarInfo) : Option VarInfo :=
  match o with
  | some ⟨.obj n e b, ty, c⟩ =>
    match o₂ with
    | none => if n = 0 then none else some ⟨.obj n e none, ty, c⟩
    | some ⟨.obj _ _ none, _, _⟩ => some ⟨.obj n e none, ty, c⟩
    | _ => some ⟨.obj n e b, ty, c⟩
  | o => o

/--
`Γ` where the variables that `Γ₂` drops are dropped or unbacked, and those that `Γ₂` unbacks are
unbacked.
-/
noncomputable def wkn (Γ Γ₂ : RcCtx) : RcCtx := fun y => wknPt (Γ y) (Γ₂ y)

/-- `DropsTo` at one variable. -/
def DropPt (o o' : Option VarInfo) : Prop :=
  match o, o' with
  | some i, none =>
    match i.mode with
    | .obj n _ _ => n = 0
    | .token => False
    | _ => True
  | some i, some i' =>
    i'.ty = i.ty ∧ (i'.ctor? = none ∨ i'.ctor? = i.ctor?)
      ∧ match i.mode, i'.mode with
        | .obj n e b, .obj n' e' b' =>
          n' = n ∧ (e' = true → e = true) ∧ (b' = b ∨ (0 < n ∧ b' = none))
        | .nonref, .obj n' e' b' =>
          i.ty.isPossibleRef = true ∧ e' = false ∧ (b' = none → 0 < n')
        | .nonref, .persistent =>
          i.ty.isPossibleRef = true
        | .nonref, .nonref
        | .persistent, .persistent
        | .token, .token =>
          True
        | _, _ => False
  | none, none => True
  | none, some _ => False

theorem dropsTo_iff {Γ Γ' : RcCtx} : Γ.DropsTo Γ' ↔ ∀ x, DropPt (Γ x) (Γ' x) := Iff.rfl

theorem dropPt_refl (o : Option VarInfo) : DropPt o o := by
  have := RcCtx.DropsTo.refl (fun _ => o) (FVarId.mk .anonymous)
  exact this

theorem wkn_pt
    {o o₂ : Option VarInfo} {k : Nat} {o₁ : Option VarInfo}
    (h : consPt o k = some o₁) (hd : DropPt o₁ o₂)
    : ∃ o',
      consPt (wknPt o o₂) k = some o' ∧ DropPt o' o₂
        ∧ (∀ i n e ps,
          o' = some i → i.mode = .obj n e (some ps)
            → ∃ i₂ n₂ e₂, o₂ = some i₂ ∧ i₂.mode = .obj n₂ e₂ (some ps))
        ∧ DropPt o (wknPt o o₂) := by
  rcases o with _ | ⟨m, ty, c⟩
  · refine ⟨o₁, h, hd, fun i n e ps hi hm => ?_, trivial⟩
    cases k <;> simp [consPt] at h
    subst h
    cases hi
  cases m with
  | nonref | persistent =>
    refine ⟨o₁, h, hd, fun i n e ps hi hm => ?_, dropPt_refl _⟩
    cases k <;> simp only [consPt, Option.some.injEq] at h <;> subst h <;> cases hi <;> cases hm
  | token =>
    refine ⟨o₁, h, hd, fun i n e ps hi hm => ?_, dropPt_refl _⟩
    cases k <;> simp [consPt] at h
    subst h
    cases hi
    cases hm
  | obj n e b =>
    -- the entry after consumption
    have ho₁
        : (k = 0 ∧ o₁ = some ⟨.obj n e b, ty, c⟩)
          ∨ (0 < k ∧ k ≤ n ∧ o₁ = (Mode.obj? (n - k) b).map ({ mode := ·, ty, ctor? := c })) := by
      cases k with
      | zero => simp only [consPt, Option.some.injEq] at h; exact .inl ⟨rfl, h.symm⟩
      | succ k =>
        simp only [consPt] at h
        split at h
        · simp only [Option.some.injEq] at h; exact .inr ⟨by omega, by omega, h.symm⟩
        · cases h
    rcases o₂ with _ | ⟨m₂, ty₂, c₂⟩
    · -- dropped
      by_cases hn : n = 0
      · subst hn
        have hk : k = 0 := by rcases ho₁ with ⟨h1, -⟩ | ⟨h1, h2, -⟩ <;> omega
        subst hk
        refine ⟨none, ?_, ?_, ?_, ?_⟩
        · simp [consPt, wknPt]
        · exact trivial
        · intro _ _ _ _ h; cases h
        · show DropPt _ (if 0 = 0 then none else _); simp only [↓ reduceIte]; exact rfl
      · rcases ho₁ with ⟨rfl, rfl⟩ | ⟨hk, hkn, rfl⟩
        · exact absurd hd hn
        · have hnk : n = k := by
            rw [obj?_eq] at hd
            split at hd
            · rename_i h; omega
            · simp only [Option.map_some, DropPt] at hd; omega
          subst hnk
          refine ⟨none, ?_, ?_, ?_, ?_⟩
          · show consPt (if n = 0 then none else _) n = _
            simp only [hn, ↓ reduceIte]
            cases n with
            | zero => omega
            | succ n => simp [consPt, obj?_eq]
          · exact trivial
          · intro _ _ _ _ h; cases h
          · grind [consPt, DropPt, wknPt]
    · cases m₂ with
      | obj n₂ e₂ b₂ =>
        cases b₂ with
        | none =>
          rcases ho₁ with ⟨rfl, rfl⟩ | ⟨hk, hkn, rfl⟩
          · obtain ⟨h1, h2, h3, h4, h5⟩ := hd
            refine ⟨some ⟨.obj n e none, ty, c⟩, rfl, ⟨h1, h2, h3, h4, .inl rfl⟩, ?_, ?_⟩
            · intro _ _ _ _ h hm; cases h; cases hm
            · refine ⟨rfl, .inr rfl, rfl, id, ?_⟩
              rcases h5 with h5 | h5
              · exact .inl h5
              · exact .inr ⟨h5.1, rfl⟩
          · rw [obj?_eq] at hd
            split at hd
            · cases hd
            · rename_i hne
              simp only [Option.map_some, DropPt] at hd
              obtain ⟨h1, h2, h3, h4, h5⟩ := hd
              have hpos : 0 < n - k := by grind
              refine ⟨some ⟨.obj (n - k) false none, ty, c⟩, ?_, ⟨h1, h2, h3, h4, .inl rfl⟩, ?_, ?_⟩
              · cases k with
                | zero => omega
                | succ k => simp [consPt, wknPt, hkn, obj?_eq, show n - (k + 1) ≠ 0 by omega]
              · intro _ _ _ _ h hm; cases h; cases hm
              · exact ⟨rfl, .inr rfl, rfl, id, .inr ⟨by omega, rfl⟩⟩
        | some ps₂ =>
          refine ⟨o₁, h, hd, fun i n' e' ps hi hm => ?_, dropPt_refl _⟩
          subst hi
          rcases ho₁ with ⟨rfl, h'⟩ | ⟨hk, hkn, h'⟩
          · grind [consPt, DropPt, wknPt]
          · grind [consPt, DropPt, wknPt]
      | nonref | persistent | token =>
        refine ⟨o₁, h, hd, fun i n' e' ps hi hm => ?_, dropPt_refl _⟩
        subst hi
        exfalso
        rcases ho₁ with ⟨rfl, h'⟩ | ⟨hk, hkn, h'⟩
        · cases h'; exact hd.2.2
        · grind [consPt, DropPt, wknPt]

/--
Before consuming the arguments `as`, the context can be weakened so that the result is well-formed
and drops to the well-formed weakening `Γ₂` of the result of consuming them from `Γ`.
-/
theorem consumeArgs_weaken
    {Γ Γ₁ Γ₂ : RcCtx} {as : List (Arg .impure)}
    (h : Γ.consumeArgs as = some Γ₁) (hd : Γ₁.DropsTo Γ₂) (hwf : Γ₂.WF)
    : ∃ Δ, Γ.DropsTo (wkn Γ Γ₂) ∧ (wkn Γ Γ₂).consumeArgs as = some Δ ∧ Δ.WF ∧ Δ.DropsTo Γ₂ := by
  have hpt := consumeArgs_iff.1 h
  have hp := fun y => wkn_pt (o₂ := Γ₂ y) (hpt y) (hd y)
  let Δ := fun y => Classical.choose (hp y)
  have hΔ : ∀ y, _ := fun y => Classical.choose_spec (hp y)
  have hdΔ : RcCtx.DropsTo Δ Γ₂ := fun y => (hΔ y).2.1
  refine ⟨Δ, fun y => (hΔ y).2.2.2, consumeArgs_iff.2 fun y => (hΔ y).1, ?_, hdΔ⟩
  intro y i n e ps hy hm q hq
  obtain ⟨i₂, n₂, e₂, h₂, hm₂⟩ := (hΔ y).2.2.1 i n e ps hy hm
  obtain ⟨j₂, hj₂, hl₂, hig₂⟩ := hwf y i₂ n₂ e₂ ps h₂ hm₂ q hq
  have := hdΔ q
  rw [hj₂] at this
  cases e' : Δ q with
  | none => rw [e'] at this; cases this
  | some j =>
    rw [e'] at this
    obtain ⟨hty, -, hmm⟩ := this
    refine ⟨j, rfl, ?_, by rw [← hty]; exact hig₂⟩
    unfold VarInfo.IsLive at hl₂ ⊢
    rcases j with ⟨m, _, _⟩
    rcases j₂ with ⟨m₂, _, _⟩
    simp only at hmm hl₂ ⊢
    cases m <;> cases m₂ <;> simp_all

end Lean.Compiler.LCNF.Sem

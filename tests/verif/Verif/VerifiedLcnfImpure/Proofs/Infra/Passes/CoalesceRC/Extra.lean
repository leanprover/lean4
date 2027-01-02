module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Spec
import all Lean.Compiler.LCNF.Semantics.Generic.Sigs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Consume
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Consume
import all Lean.Compiler.LCNF.Basic

/-!
Contexts with extra references: `addE E Γ` gives each variable `x` of object mode `E x` more
references than in `Γ`, without exclusivity. A variable whose extra references are only consumed
after a dead end may leave the input scope while the output still holds it, so the output context
is any `OutCtx E Γ`. Consuming references, weakening, binding and the typing of `let` values carry
over to output contexts.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.CoalSpec

open ImpureType Sem

def addInfo (k : Nat) : VarInfo → VarInfo
  | ⟨.obj n _ b, ty, c⟩ => ⟨.obj (n + k) false b, ty, c⟩
  | i => i

def addI (k : Nat) (i : VarInfo) : VarInfo := if k = 0 then i else addInfo k i

/-- `Γ` with `E x` extra references for each variable `x` of object mode. -/
def addE (E : FVarId → Nat) (Γ : RcCtx) : RcCtx := fun x => (Γ x).map (addI (E x))

section
variable {k : Nat} {i : VarInfo}

@[simp]
theorem addI_zero (i : VarInfo) : addI 0 i = i := rfl

@[simp]
theorem addI_zero_fun : addI 0 = id := rfl

@[simp]
theorem addI_ty : (addI k i).ty = i.ty := by
  unfold addI
  split
  · rfl
  · rcases i with ⟨m, ty, c⟩; cases m <;> rfl

@[simp]
theorem addI_ctor : (addI k i).ctor? = i.ctor? := by
  unfold addI
  split
  · rfl
  · rcases i with ⟨m, ty, c⟩; cases m <;> rfl

theorem addI_mode
    : (addI k i).mode = i.mode
      ∨ ∃ n e b, i.mode = .obj n e b ∧ (addI k i).mode = .obj (n + k) false b := by
  unfold addI
  split
  · exact .inl rfl
  · rcases i with ⟨m, ty, c⟩; cases m <;> simp [addInfo]

@[simp]
theorem addI_nonref : (addI k i).mode = .nonref ↔ i.mode = .nonref := by
  rcases addI_mode (k := k) (i := i) with h | ⟨n, e, b, h1, h2⟩ <;> simp_all

@[simp]
theorem addI_persistent : (addI k i).mode = .persistent ↔ i.mode = .persistent := by
  rcases addI_mode (k := k) (i := i) with h | ⟨n, e, b, h1, h2⟩ <;> simp_all

@[simp]
theorem addI_token : (addI k i).mode = .token ↔ i.mode = .token := by
  rcases addI_mode (k := k) (i := i) with h | ⟨n, e, b, h1, h2⟩ <;> simp_all

@[simp]
theorem addI_isLive : (addI k i).IsLive ↔ i.IsLive := by
  unfold VarInfo.IsLive
  rcases addI_mode (k := k) (i := i) with h | ⟨n, e, b, h1, h2⟩ <;> simp_all

@[simp]
theorem addI_isRef : (addI k i).IsRef ↔ i.IsRef := by
  unfold VarInfo.IsRef
  rcases addI_mode (k := k) (i := i) with h | ⟨n, e, b, h1, h2⟩ <;> simp_all

@[simp]
theorem addI_isObj : (addI k i).IsObj ↔ i.IsObj := by simp [VarInfo.IsObj]

@[simp]
theorem addI_nonPtr : (addI k i).NonPtr ↔ i.NonPtr := by simp [VarInfo.NonPtr]

@[simp]
theorem addI_isPtr : (addI k i).IsPtr ↔ i.IsPtr := by simp [VarInfo.IsPtr]

end

theorem addE_zero (Γ : RcCtx) : addE (fun _ => 0) Γ = Γ := by funext x; simp [addE]

theorem addE_wf {E : FVarId → Nat} {Γ : RcCtx} (h : Γ.WF) : (addE E Γ).WF := by
  intro x i n e ps hx hm p hp
  simp only [addE, Option.map_eq_some_iff] at hx
  obtain ⟨i₀, hx₀, rfl⟩ := hx
  have hm₀ : ∃ n₀ e₀, i₀.mode = .obj n₀ e₀ (some ps) := by
    rcases addI_mode (k := E x) (i := i₀) with h' | ⟨n', e', b', h1, h2⟩
    · exact ⟨n, e, h' ▸ hm⟩
    · rw [h2] at hm; cases hm; exact ⟨n', e', h1⟩
  obtain ⟨n₀, e₀, hm₀⟩ := hm₀
  obtain ⟨j, hj, hl, hig⟩ := h x i₀ n₀ e₀ ps hx₀ hm₀ p hp
  exact ⟨addI (E p) j, by simp [addE, hj], by simpa using hl, by simpa using hig⟩

theorem dropPt_add {o o' : Option VarInfo} (h : DropPt o o') (k : Nat) (hk : 0 < k → o' ≠ none)
    : DropPt (o.map (addI k)) (o'.map (addI k)) := by
  by_cases hk0 : k = 0
  · subst hk0; simpa using h
  have hk' : 0 < k := Nat.pos_of_ne_zero hk0
  rcases o with _ | ⟨m, ty, c⟩ <;> rcases o' with _ | ⟨m', ty', c'⟩
  · trivial
  · exact h.elim
  · exact absurd rfl (hk hk')
  · grind [addI, DropPt, addInfo]

theorem addE_some {E : FVarId → Nat} {Γ : RcCtx} {x : FVarId} {i : VarInfo} (h : Γ x = some i)
    : addE E Γ x = some (addI (E x) i) := by
  simp [addE, h]

theorem addE_some_inv
    {E : FVarId → Nat} {Γ : RcCtx} {x : FVarId} {i : VarInfo} (h : addE E Γ x = some i)
    : ∃ i₀, Γ x = some i₀ ∧ i = addI (E x) i₀ := by
  grind [addE, Option.map_eq_some_iff]

/-! ## Output contexts -/

/-- What the output may still hold of a variable outside the input scope. -/
def Junk (i : VarInfo) : Prop := i.mode = .token ∨ ∃ n, i.mode = .obj (n + 1) false none

/-- What the output keeps of `j` when the input drops it. -/
def junkify (j : VarInfo) : Option VarInfo :=
  match j.mode with
  | .obj (n + 1) _ _ => some { j with mode := .obj (n + 1) false none }
  | .token => some j
  | _ => none

/-- `OutCtx` at one variable with `k` extra references. -/
def OutPt (k : Nat) (o o' : Option VarInfo) : Prop :=
  match o with
  | some i => o' = some (addI k i)
  | none => o' = none ∨ 0 < k ∧ ∃ j, o' = some j ∧ Junk j

/--
`Γo` is an output context of the input context `Γ` with `E x` extra references of each `x`: outside
the input scope it only holds variables with extra references.
-/
def OutCtx (E : FVarId → Nat) (Γ Γo : RcCtx) : Prop := ∀ x, OutPt (E x) (Γ x) (Γo x)

theorem outCtx_addE (E : FVarId → Nat) (Γ : RcCtx) : OutCtx E Γ (addE E Γ) := fun x => by
  cases h : Γ x <;> simp [OutPt, addE, h]

theorem junkify_junk {j : VarInfo} (h : Junk j) : junkify j = some j := by
  rcases j with ⟨m, ty, c⟩
  rcases h with h | ⟨n, h⟩ <;> simp only at h <;> subst h <;> simp [junkify]

theorem junk_of_junkify {j j' : VarInfo} (h : junkify j = some j') : Junk j' := by
  rcases j with ⟨m, ty, c⟩
  unfold junkify at h
  split at h <;> cases h <;> simp_all [Junk]

theorem dropPt_junkify (j : VarInfo) : DropPt (some j) (junkify j) := by
  rcases j with ⟨m, ty, c⟩
  cases m with
  | obj n e b => cases n <;> simp [junkify, DropPt]
  | _ => simp [junkify, DropPt]

theorem outPt_obj? {k n : Nat} {b : Option (List FVarId)} {ty : Expr} {c : Option CtorInfo}
    : OutPt k ((Mode.obj? n b).map ({ mode := ·, ty, ctor? := c }))
      ((Mode.obj? (n + k) b).map ({ mode := ·, ty, ctor? := c })) := by
  by_cases hk : k = 0
  · subst hk; cases h : Mode.obj? n b <;> simp [OutPt]
  · simp only [obj?_eq]
    by_cases h0 : n = 0 ∧ b = none
    · obtain ⟨rfl, rfl⟩ := h0
      simp only [OutPt, Nat.zero_add, and_self, ↓ reduceIte, hk, false_and, Option.map_none,
        Option.map_some]
      exact .inr ⟨by omega, _, rfl, .inr ⟨k - 1, by simp; omega⟩⟩
    · have h1 : ¬(n + k = 0 ∧ b = none) := fun h => hk (by omega)
      simp [OutPt, h0, addI, addInfo, hk]

theorem RcCtx.set_self (Γ : RcCtx) (x : FVarId) : Γ.set x (Γ x) = Γ := by
  funext y; by_cases e : y = x <;> simp [RcCtx.set, e]

namespace OutCtx
variable {E : FVarId → Nat} {Γ Γo : RcCtx}

theorem get (h : OutCtx E Γ Γo) {x : FVarId} {i : VarInfo} (hx : Γ x = some i)
    : Γo x = some (addI (E x) i) := by
  have := h x; rw [hx] at this; exact this

theorem none_of_zero (h : OutCtx E Γ Γo) {x : FVarId} (hx : Γ x = none) (hE : E x = 0)
    : Γo x = none := by
  have := h x; rw [hx] at this; simpa [OutPt, hE] using this

theorem eq_of_zero (h : OutCtx E Γ Γo) (hE : ∀ x, E x = 0) : Γo = Γ := by
  funext x
  have := h x
  rw [hE] at this
  cases hx : Γ x <;> simp_all [OutPt]

theorem wf (h : OutCtx E Γ Γo) (hwf : Γ.WF) : Γo.WF := by
  intro x i n e ps hx hm p hp
  have hx' := h x
  cases h0 : Γ x with
  | none =>
    rw [h0] at hx'
    rcases hx' with h1 | ⟨-, j, h1, hj⟩ <;> rw [hx] at h1 <;> cases h1
    rcases hj with hj | ⟨n', hj⟩ <;> rw [hj] at hm <;> cases hm
  | some i₀ =>
    rw [h0] at hx'
    have : addE E Γ x = some i := by rw [addE_some h0, ← hx', hx]
    obtain ⟨j, hj, hl, hig⟩ := addE_wf hwf x i n e ps this hm p hp
    obtain ⟨j₀, hj₀, rfl⟩ := addE_some_inv hj
    exact ⟨_, h.get hj₀, hl, hig⟩

theorem set
    (h : OutCtx E Γ Γo)
    {E' : FVarId → Nat} {x : FVarId} {o o' : Option VarInfo}
    (hoff : ∀ y, y ≠ x → E y = E' y) (ho : OutPt (E' x) o o')
    : OutCtx E' (Γ.set x o) (Γo.set x o') := fun y => by
  by_cases e : y = x
  · subst e; simpa [RcCtx.set] using ho
  · have := h y; simp only [RcCtx.set, e, ↓ reduceIte]; rw [← hoff y e]; exact this

theorem congr
    (h : OutCtx E Γ Γo)
    {E' : FVarId → Nat} {x : FVarId}
    (hoff : ∀ y, y ≠ x → E y = E' y) (hx : OutPt (E' x) (Γ x) (Γo x))
    : OutCtx E' Γ Γo := by
  have := h.set hoff hx
  rwa [RcCtx.set_self, RcCtx.set_self] at this

theorem bind
    (h : OutCtx E Γ Γo) {x : FVarId} {ty : Expr} {m : Mode} {c : Option CtorInfo} (hx : E x = 0)
    : OutCtx E (Γ.bind x ty m c) (Γo.bind x ty m c) :=
  h.set (fun _ _ => rfl) (by simp [OutPt, hx])

theorem bindParams
    {backs : FVarId → List FVarId}
    : ∀ {Γ Γo : RcCtx} {ps : List (Param .impure)},
      OutCtx E Γ Γo → (∀ p ∈ ps, E p.fvarId = 0)
        → OutCtx E (Γ.bindParams backs ps) (Γo.bindParams backs ps)
  | _, _, [], h, _ => h
  | _, _, p :: ps, h, hps => by
    simp only [RcCtx.bindParams]
    exact bindParams (h.bind (hps p List.mem_cons_self))
      (fun q hq => hps q (List.mem_cons_of_mem _ hq))

theorem unexcl (h : OutCtx E Γ Γo) : OutCtx E Γ.unexcl Γo.unexcl := fun x => by
  have := h x
  simp only [RcCtx.unexcl]
  cases hx : Γ x with
  | none =>
    rw [hx] at this
    rcases this with h1 | ⟨hp, j, h1, hj⟩
    · simp [OutPt, h1]
    · rw [h1]
      refine .inr ⟨hp, _, rfl, ?_⟩
      rcases hj with hj | ⟨n, hj⟩ <;> simp [hj, Junk]
  | some i =>
    rw [hx] at this
    rw [this]
    simp only [Option.map_some, OutPt, Option.some.injEq]
    rcases i with ⟨m, ty, c⟩
    cases m <;> by_cases hE : E x = 0 <;> simp [addI, addInfo, hE]

theorem dropsTo (h : OutCtx E Γ Γo) {Γ' : RcCtx} (hd : Γ.DropsTo Γ')
    : ∃ Γo', Γo.DropsTo Γo' ∧ OutCtx E Γ' Γo' := by
  refine ⟨
    fun x =>
      match Γ' x with
      | some i => some (addI (E x) i)
      | none => (Γo x).bind junkify,
    fun x => ?_,
    fun x => ?_
  ⟩
  · show DropPt _ _
    have hx := h x
    have hdx := hd x
    cases h1 : Γ' x with
    | some i' =>
      simp only [h1]
      cases h0 : Γ x with
      | none => rw [h0, h1] at hdx; exact hdx.elim
      | some i =>
        rw [h0] at hx
        rw [hx]
        rw [h0, h1] at hdx
        exact dropPt_add (o := some i) (o' := some i') hdx (E x) (by simp)
    | none =>
      simp only [h1]
      cases h0 : Γo x with
      | none => trivial
      | some j => exact dropPt_junkify j
  · cases h1 : Γ' x with
    | some i' => simp [OutPt, h1]
    | none =>
      simp only [OutPt, h1]
      have hx := h x
      have hdx := hd x
      cases h0 : Γ x with
      | none =>
        rw [h0] at hx
        rcases hx with h2 | ⟨hp, j, h2, hj⟩
        · simp [h2]
        · exact .inr ⟨hp, j, by simp [h2, junkify_junk hj], hj⟩
      | some i =>
        rw [h0] at hx
        rw [h0, h1] at hdx
        rw [hx]
        cases hj : junkify (addI (E x) i) with
        | none => exact .inl (by simp [hj])
        | some j =>
          refine .inr ⟨?_, j, by simp [hj], junk_of_junkify hj⟩
          rcases i with ⟨m, ty, c⟩
          by_cases hE : E x = 0
          · cases m <;> simp_all [junkify, addI]
          · exact Nat.pos_of_ne_zero hE

/-- Consuming `d + n` references of `x` in the output, of which `d` are extra ones. -/
theorem consumeN_shift
    (h : OutCtx E Γ Γo)
    {E' : FVarId → Nat} {Γ₁ : RcCtx} {x : FVarId} {n d : Nat}
    (hc : Γ.consumeN x n = some Γ₁) (hoff : ∀ y, y ≠ x → E y = E' y) (hx : E x = E' x + d)
    : ∃ Γo₁, Γo.consumeN x (d + n) = some Γo₁ ∧ OutCtx E' Γ₁ Γo₁ := by
  unfold RcCtx.consumeN at hc ⊢
  cases hy : Γ x with
  | none => rw [hy] at hc; cases hc
  | some i =>
    rw [hy] at hc
    rw [h.get hy]
    rcases i with ⟨m, ty, c⟩
    cases m with
    | nonref | persistent =>
      cases hc
      refine ⟨Γo, by simp [addI, addInfo], h.congr hoff ?_⟩
      rw [hy, h.get hy]
      simp [OutPt, addI, addInfo]
    | token =>
      cases hc
    | obj n₀ e b =>
      simp only at hc
      split at hc
      · rename_i hk
        cases hc
        have hΓo : (addI (E x) ⟨.obj n₀ e b, ty, c⟩).mode = .obj (n₀ + E x) (e && E x == 0) b := by
          by_cases hE : E x = 0 <;> simp [addI, addInfo, hE]
        refine ⟨
          Γo.set x ((Mode.obj? (n₀ - n + E' x) b).map ({ mode := ·, ty, ctor? := c })),
          ?_,
          h.set hoff outPt_obj?
        ⟩
        rcases i' : addI (E x) ⟨.obj n₀ e b, ty, c⟩ with ⟨m', ty', c'⟩
        rw [i'] at hΓo
        simp only at hΓo
        subst hΓo
        have : ty' = ty ∧ c' = c := by
          have h1 := congrArg VarInfo.ty i'
          have h2 := congrArg VarInfo.ctor? i'
          simp at h1 h2
          exact ⟨h1.symm, h2.symm⟩
        obtain ⟨rfl, rfl⟩ := this
        simp only [show d + n ≤ n₀ + E x by omega, ↓ reduceIte]
        congr 4
        omega
      · cases hc

theorem consumeN
    (h : OutCtx E Γ Γo) {Γ₁ : RcCtx} {x : FVarId} {n : Nat} (hc : Γ.consumeN x n = some Γ₁)
    : ∃ Γo₁, Γo.consumeN x n = some Γo₁ ∧ OutCtx E Γ₁ Γo₁ := by
  simpa using h.consumeN_shift hc (fun _ _ => rfl) (d := 0) rfl

theorem consumeArg
    (h : OutCtx E Γ Γo) {Γ₁ : RcCtx} {a : Arg .impure} (hc : Γ.consumeArg a = some Γ₁)
    : ∃ Γo₁, Γo.consumeArg a = some Γo₁ ∧ OutCtx E Γ₁ Γo₁ := by
  cases a with
  | fvar y => exact h.consumeN hc
  | _ => cases hc; exact ⟨Γo, rfl, h⟩

theorem consumeArgs
    : ∀ {Γ Γo Γ₁ : RcCtx} {as : List (Arg .impure)},
      OutCtx E Γ Γo → Γ.consumeArgs as = some Γ₁
        → ∃ Γo₁, Γo.consumeArgs as = some Γo₁ ∧ OutCtx E Γ₁ Γo₁
  | _, Γo, _, [], h, hc => by cases hc; exact ⟨Γo, rfl, h⟩
  | _, _, _, a :: as, h, hc => by
    simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc ⊢
    obtain ⟨Γ', h1, h2⟩ := hc
    obtain ⟨Γo', h1', ho'⟩ := h.consumeArg h1
    obtain ⟨Γo₁, h2', ho₁⟩ := consumeArgs ho' h2
    exact ⟨Γo₁, ⟨Γo', h1', h2'⟩, ho₁⟩

theorem consumeArgsWith
    (h : OutCtx E Γ Γo)
    {Γ₁ : RcCtx} {ps : List (Param .impure)} {as : List (Arg .impure)}
    (hc : Γ.consumeArgsWith ps as = some Γ₁)
    : ∃ Γo₁, Γo.consumeArgsWith ps as = some Γo₁ ∧ OutCtx E Γ₁ Γo₁ := by
  rw [RcCtx.consumeArgsWith_eq] at hc ⊢; exact consumeArgs h hc

/-- Not consuming the `n` references of `x` that become extra ones. -/
theorem consumeN_keep
    (h : OutCtx E Γ Γo)
    {E' : FVarId → Nat} {Γ₁ : RcCtx} {x : FVarId} {n : Nat}
    (hc : Γ.consumeN x n = some Γ₁) (hoff : ∀ y, y ≠ x → E y = E' y) (hx : E' x = E x + n)
    : ∃ Γo₁, Γo.DropsTo Γo₁ ∧ OutCtx E' Γ₁ Γo₁ := by
  unfold RcCtx.consumeN at hc
  cases hy : Γ x with
  | none => rw [hy] at hc; cases hc
  | some i =>
    rw [hy] at hc
    rcases i with ⟨m, ty, c⟩
    cases m with
    | nonref | persistent =>
      cases hc
      refine ⟨Γo, RcCtx.DropsTo.refl _, h.congr hoff ?_⟩
      rw [hy, h.get hy]
      simp [OutPt, addI, addInfo]
    | token =>
      cases hc
    | obj n₀ e b =>
      simp only at hc
      split at hc
      · rename_i hk
        cases hc
        refine ⟨
          Γo.set x ((Mode.obj? (n₀ - n + E' x) b).map ({ mode := ·, ty, ctor? := c })),
          fun y => ?_,
          h.set hoff outPt_obj?
        ⟩
        show DropPt _ _
        by_cases e' : y = x
        · subst e'
          rw [h.get hy]
          simp only [RcCtx.set, ↓ reduceIte, show n₀ - n + E' y = n₀ + E y by omega, obj?_eq]
          by_cases hE : E y = 0 <;> split <;> simp_all [DropPt, addI, addInfo] <;> omega
        · simp only [RcCtx.set, e', ↓ reduceIte]; exact dropPt_refl _
      · cases hc

theorem argObj (h : OutCtx E Γ Γo) {a : Arg .impure} (ha : Γ.ArgObj a) : Γo.ArgObj a := by
  cases a with
  | fvar y => obtain ⟨i, hi, ho⟩ := ha; exact ⟨_, h.get hi, by simpa using ho⟩
  | _ => trivial

theorem live (h : OutCtx E Γ Γo) {y : FVarId} (hy : Γ.Live y) : Γo.Live y := by
  obtain ⟨i, hi, ho⟩ := hy; exact ⟨_, h.get hi, by simpa using ho⟩

theorem argLive (h : OutCtx E Γ Γo) {a : Arg .impure} (ha : Γ.ArgLive a) : Γo.ArgLive a := by
  cases a with
  | fvar y => exact h.live ha
  | _ => trivial

theorem nonPtr (h : OutCtx E Γ Γo) {y : FVarId} (hy : Γ.NonPtr y) : Γo.NonPtr y := by
  obtain ⟨j, hj, hn⟩ := hy; exact ⟨_, h.get hj, addI_nonPtr.2 hn⟩

theorem argNonPtr (h : OutCtx E Γ Γo) {a : Arg .impure} (ha : Γ.ArgNonPtr a) : Γo.ArgNonPtr a := by
  cases a with
  | fvar y => exact h.nonPtr ha
  | _ => exact ha

theorem argFits (h : OutCtx E Γ Γo) {a : Arg .impure} {ty : Expr} (ha : ArgFits Γ a ty)
    : ArgFits Γo a ty := by
  cases a with
  | fvar y => obtain ⟨i, hi, ho⟩ := ha; exact ⟨_, h.get hi, by simpa using ho⟩
  | _ => exact ha

theorem argsFit (h : OutCtx E Γ Γo)
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)}, ArgsFit Γ ps as → ArgsFit Γo ps as
  | [], _, _
  | _ :: _, [], _ =>
    trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h.argFits h1, h.argsFit h2⟩

theorem borrowArgsLive (h : OutCtx E Γ Γo)
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      BorrowArgsLive Γ ps as → BorrowArgsLive Γo ps as
  | [], _, _
  | _ :: _, [], _ =>
    trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨fun hb => h.argLive (h1 hb), h.borrowArgsLive h2⟩

theorem deadEnd (h : OutCtx E Γ Γo) {S : Sigs} {v : LetValue .impure} (hd : LetValue.DeadEnd S Γ v)
    : LetValue.DeadEnd S Γo v :=
  hd.mono fun _ => h.nonPtr

/-- The typing of a `let` value carries over to the output context. -/
theorem letTyped
    (h : OutCtx E Γ Γo)
    {S : Sigs} {Γ' : RcCtx} {x : FVarId} {ty : Expr} {v : LetValue .impure}
    (hl : LetTyped S Γ x ty v Γ') (hx : E x = 0)
    : ∃ Γo', LetTyped S Γo x ty v Γo' ∧ OutCtx E Γ' Γo' := by
  cases hl with
  | lit h1 => exact ⟨_, .lit h1, h.bind hx⟩
  | erased h1 => exact ⟨_, .erased h1, h.bind hx⟩
  | ctor h1 h2 h3 h4 h5 =>
    obtain ⟨_, hc, ho⟩ := h.consumeArgs h5
    exact ⟨_, .ctor h1 (fun a ha => h.argObj (h2 a ha)) h3 h4 hc, ho.bind hx⟩
  | oproj h1 h2 h3 =>
    exact ⟨_, .oproj h1 (h.get h2) (by simpa using h3), h.bind hx⟩
  | uproj h1 h2 h3 =>
    exact ⟨_, .uproj h1 (h.get h2) (by simpa using h3), h.bind hx⟩
  | sproj h1 h2 h3 =>
    exact ⟨_, .sproj h1 (h.get h2) (by simpa using h3), h.bind hx⟩
  | unbox h1 h2 h3 h4 =>
    exact ⟨_, .unbox h1 (h.get h2) (by simpa using h3) (by simpa using h4), h.bind hx⟩
  | box h1 h2 h3 h4 h5 =>
    exact ⟨_, .box h1 h2 (h.get h3) (by simpa using h4) (by simpa using h5), h.bind hx⟩
  | const h1 h2 h3 =>
    exact ⟨_, .const h1 h2 h3, h.unexcl.bind hx⟩
  | fap h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    obtain ⟨_, hc, ho⟩ := h.consumeArgsWith h9
    exact ⟨
      _,
      .fap h1 h2 h3 h4 h5 h6 h7 (h.argsFit h8) hc (ho.wf h10) (ho.borrowArgsLive h11),
      ho.unexcl.bind hx
    ⟩
  | fapDerived h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    obtain ⟨_, hc, ho⟩ := h.consumeArgsWith h9
    refine ⟨
      _,
      .fapDerived h1 h2 h3 h4 h5 h6 h7 (h.argsFit h8) hc (ho.wf h10) (ho.borrowArgsLive h11)
        (fun q hq => ?_)
        (fun i hi q hq => ?_),
      ho.unexcl.bind hx
    ⟩
    · obtain ⟨i, hi, ha, j, hj, hr⟩ := h12 q hq
      exact ⟨i, hi, ha, _, ho.get hj, by simpa using hr⟩
    · rcases h13 i hi q hq with h | ⟨j, hj, hm⟩
      · exact .inl h
      · exact .inr ⟨_, ho.get hj, by simpa using hm⟩
  | pap h1 hc h2 h3 =>
    obtain ⟨_, hc', ho⟩ := h.consumeArgs h3
    exact ⟨_, .pap h1 hc (fun a ha => h.argObj (h2 a ha)) hc', ho.bind hx⟩
  | ap h1 h2 h3 h4 h5 h6 =>
    obtain ⟨i, hi, ho⟩ := h2
    obtain ⟨_, hc₀, ho₀⟩ := h.consumeN h4
    obtain ⟨_, hc₁, ho₁⟩ := ho₀.consumeArgs h5
    exact ⟨
      _,
      .ap h1 ⟨_, h.get hi, by simpa using ho⟩ (fun a ha => h.argObj (h3 a ha)) hc₀ hc₁ (ho₁.wf h6),
      ho₁.unexcl.bind hx
    ⟩
  | @reset n y hh i m e b Γ₁ h1 h2 h3 h4 =>
    obtain ⟨_, hc, ho⟩ := h.consumeN h4
    refine ⟨_, ?_, ho.bind hx⟩
    rcases addI_mode (k := E y) (i := i) with hm | ⟨n', e', b', hm1, hm2⟩
    · exact .reset h1 (h.get h2) (hm.trans h3) hc
    · rw [h3] at hm1
      cases hm1
      exact .reset (m := m + E y) h1 (h.get h2) (by rw [hm2]; congr 1; omega) hc
  | reuse h1 h2 h3 h4 h5 h6 h7 h8 =>
    obtain ⟨_, hc, ho⟩ :=
      (h.set (o := none) (o' := none) (fun _ _ => rfl) (by simp [OutPt])).consumeArgs h8
    exact ⟨
      _,
      .reuse h1 (h.get h2) (by simpa using h3) h4 h5 h6 (fun a ha => h.argObj (h7 a ha)) hc,
      ho.bind hx
    ⟩

end OutCtx

end Lean.Compiler.LCNF.CoalSpec

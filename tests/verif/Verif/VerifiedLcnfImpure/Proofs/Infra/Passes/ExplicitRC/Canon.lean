module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
import all Lean.Compiler.LCNF.Basic

/-!
Ownership contexts built from a typing context `K`: `ctxOf K X B n pa` gives each object variable
`x` of `K` `n x` references, backing by `pa x` if `B x` (it is borrowed), and exclusivity if `X x`.
The contexts in which `explicitRc` output is typed have this form, and the instructions it inserts
change them in simple ways.
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

variable
  {α : Type} {x : FVarId} {K : KCtx} {X B X' B' : FVarId → Prop} {n n' : FVarId → Nat}
  {pa pa' : FVarId → List FVarId}

noncomputable def ctxOf
    (K : KCtx) (X B : FVarId → Prop) (n : FVarId → Nat) (pa : FVarId → List FVarId)
    : RcCtx := fun x =>
  match K x with
  | none => none
  | some i =>
    match i.kind with
    | .nonref => some ⟨.nonref, i.ty, i.ctor?⟩
    | .persistent => some ⟨.persistent, i.ty, i.ctor?⟩
    | .token => if 0 < n x then some ⟨.token, i.ty, i.ctor?⟩ else none
    | .obj =>
      if B x then
        some ⟨.obj (n x) false (some (pa x)), i.ty, i.ctor?⟩
      else if 0 < n x then
        some ⟨.obj (n x) (decide (X x)) none, i.ty, i.ctor?⟩
      else
        none

section

variable {K : KCtx} {X B : FVarId → Prop} {n : FVarId → Nat} {pa : FVarId → List FVarId}

variable {x : FVarId} {i : KInfo}

theorem ctxOf_none (h : K x = none) : ctxOf K X B n pa x = none := by simp [ctxOf, h]

theorem ctxOf_nonref (h : K x = some i) (hk : i.kind = .nonref)
    : ctxOf K X B n pa x = some ⟨.nonref, i.ty, i.ctor?⟩ := by
  simp [ctxOf, h, hk]

theorem ctxOf_persistent (h : K x = some i) (hk : i.kind = .persistent)
    : ctxOf K X B n pa x = some ⟨.persistent, i.ty, i.ctor?⟩ := by
  simp [ctxOf, h, hk]

theorem ctxOf_token (h : K x = some i) (hk : i.kind = .token)
    : ctxOf K X B n pa x = if 0 < n x then some ⟨.token, i.ty, i.ctor?⟩ else none := by
  simp [ctxOf, h, hk]

theorem ctxOf_borrowed (h : K x = some i) (hk : i.kind = .obj) (hb : B x)
    : ctxOf K X B n pa x = some ⟨.obj (n x) false (some (pa x)), i.ty, i.ctor?⟩ := by
  simp [ctxOf, h, hk, hb]

theorem ctxOf_owned (h : K x = some i) (hk : i.kind = .obj) (hb : ¬ B x) (hn : 0 < n x)
    : ctxOf K X B n pa x = some ⟨.obj (n x) (decide (X x)) none, i.ty, i.ctor?⟩ := by
  simp [ctxOf, h, hk, hb, hn]

theorem ctxOf_dead (h : K x = some i) (hk : i.kind = .obj) (hb : ¬ B x) (hn : n x = 0)
    : ctxOf K X B n pa x = none := by
  simp [ctxOf, h, hk, hb, hn]

theorem ctxOf_token_dead (h : K x = some i) (hk : i.kind = .token) (hn : n x = 0)
    : ctxOf K X B n pa x = none := by
  simp [ctxOf, h, hk, hn]

theorem ctxOf_ty {j : VarInfo} (h : ctxOf K X B n pa x = some j)
    : ∃ i, K x = some i ∧ j.ty = i.ty ∧ j.ctor? = i.ctor? := by
  grind [ctxOf]

theorem ctxOf_mode_token {j : VarInfo} (h : ctxOf K X B n pa x = some j)
    : j.mode = .token ↔ ∃ i, K x = some i ∧ i.kind = .token := by
  grind [ctxOf]

end

/-- Update one entry of a function. -/
def upd (f : FVarId → α) (x : FVarId) (a : α) : FVarId → α := fun y => if y = x then a else f y

@[simp]
theorem upd_self (f : FVarId → α) (x : FVarId) (a : α) : upd f x a x = a := by simp [upd]

theorem upd_ne (f : FVarId → α) {y : FVarId} (a : α) (h : y ≠ x) : upd f x a y = f y := by
  simp [upd, h]

@[simp]
theorem upd_eq_self (f : FVarId → α) (x : FVarId) : upd f x (f x) = f := by
  funext y; by_cases h : y = x <;> simp [upd, h]

/-! ## Congruence -/

theorem ctxOf_congr_at
    (x : FVarId)
    (h : ∀ i,
      K x = some i
        → (i.kind = .obj
            → (B x ↔ B' x) ∧ n x = n' x ∧ (B x → pa x = pa' x) ∧ (¬ B x → 0 < n x → (X x ↔ X' x)))
          ∧ (i.kind = .token → n x = n' x))
    : ctxOf K X B n pa x = ctxOf K X' B' n' pa' x := by
  cases hk : K x with
  | none => simp [ctxOf_none hk]
  | some i =>
    have hx := h i hk
    cases hki : i.kind with
    | nonref => rw [ctxOf_nonref hk hki, ctxOf_nonref hk hki]
    | persistent => rw [ctxOf_persistent hk hki, ctxOf_persistent hk hki]
    | token => rw [ctxOf_token hk hki, ctxOf_token hk hki, hx.2 hki]
    | obj =>
      obtain ⟨h1, h2, h3, h4⟩ := hx.1 hki
      by_cases hB : B x
      · rw [ctxOf_borrowed hk hki hB, ctxOf_borrowed hk hki (h1.1 hB), h2, h3 hB]
      · grind [ctxOf]

theorem ctxOf_congr_ne {y : FVarId} (h : y ≠ x) (Y : Prop) (m : Nat)
    : ctxOf K (upd X x Y) B (upd n x m) pa y = ctxOf K X B n pa y :=
  ctxOf_congr_at y fun _ _ => ⟨fun _ => by simp [upd_ne _ _ h], fun _ => by simp [upd_ne _ _ h]⟩

/-- `ctxOf` only reads `X`, `B`, `n`, `pa` at object variables and `n` at tokens. -/
theorem ctxOf_congr
    (h : ∀ x i,
      K x = some i
        → (i.kind = .obj
            → (B x ↔ B' x) ∧ n x = n' x ∧ (B x → pa x = pa' x) ∧ (¬ B x → 0 < n x → (X x ↔ X' x)))
          ∧ (i.kind = .token → n x = n' x))
    : ctxOf K X B n pa = ctxOf K X' B' n' pa' :=
  funext fun x => ctxOf_congr_at x (h x)

/-! ## Consumption -/

theorem ctxOf_upd_irrel
    {i : KInfo} (hx : K x = some i) (hk : i.kind = .nonref ∨ i.kind = .persistent)
    (Y : Prop) (m : Nat)
    : ctxOf K (upd X x Y) B (upd n x m) pa = ctxOf K X B n pa := by
  refine ctxOf_congr fun y j hj => ⟨fun hk' => ?_, fun hk' => ?_⟩
  · grind [ctxOf, upd]
  · grind [ctxOf, upd]

theorem RcCtx.set_ext
    {Γ Γ' : RcCtx} {a : Option VarInfo} (hx : Γ' x = a) (hy : ∀ y, y ≠ x → Γ' y = Γ y)
    : Γ.set x a = Γ' := by
  grind [RcCtx.set]

theorem consumeN_ctxOf
    {i : KInfo} {k : Nat}
    (hx : K x = some i) (ht : i.kind ≠ .token) (hobj : i.kind = .obj → k ≤ n x ∧ (B x ∨ 0 < n x))
    : (ctxOf K X B n pa).consumeN x k
      = some (ctxOf K (upd X x False) B (upd n x (n x - k)) pa) := by
  cases hki : i.kind with
  | nonref => rw [RcCtx.consumeN, ctxOf_nonref hx hki, ctxOf_upd_irrel hx (.inl hki)]
  | persistent => rw [RcCtx.consumeN, ctxOf_persistent hx hki, ctxOf_upd_irrel hx (.inr hki)]
  | token => exact absurd hki ht
  | obj =>
    obtain ⟨hk, hb⟩ := hobj hki
    have hne
        : ∀ y, y ≠ x → ctxOf K (upd X x False) B (upd n x (n x - k)) pa y = ctxOf K X B n pa y :=
      fun y hy => ctxOf_congr_ne hy _ _
    rw [RcCtx.consumeN]
    by_cases hB : B x
    · rw [ctxOf_borrowed hx hki hB]
      simp only [hk, ↓ reduceIte, Option.some.injEq]
      refine RcCtx.set_ext ?_ hne
      rw [ctxOf_borrowed hx hki hB, Mode.obj?]
      simp
    · have hn : 0 < n x := hb.resolve_left hB
      rw [ctxOf_owned hx hki hB hn]
      simp only [hk, ↓ reduceIte, Option.some.injEq]
      refine RcCtx.set_ext ?_ hne
      by_cases hz : n x - k = 0
      · rw [ctxOf_dead hx hki hB (by simp [hz]), Mode.obj?]; simp [hz]
      · rw [ctxOf_owned hx hki hB (by simp; omega), Mode.obj?]; simp [hz]

/-! ## Instructions -/

def _root_.Lean.Compiler.LCNF.Sem.KInfo.IsPtr (i : KInfo) : Prop :=
  i.ty = ImpureType.object ∨ ∃ c, i.ctor? = some c ∧ c.isRef

def _root_.Lean.Compiler.LCNF.Sem.KInfo.IsObj (i : KInfo) : Prop :=
  i.ty.isPossibleRef ∨ i.ty = ImpureType.tagged ∨ i.ty = ImpureType.void

section

variable
  {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtx} {K : KCtx}
  {X B : FVarId → Prop} {n : FVarId → Nat} {pa : FVarId → List FVarId}

theorem rc_inc
    {x : FVarId} {i : KInfo} {m : Nat} {check persistent : Bool} {k : Code .impure} {h}
    (hx : K x = some i) (htok : i.kind ≠ .token) (hobj : i.kind = .obj → B x ∨ 0 < n x)
    (hnr : i.kind = .nonref → check = true) (hpers : persistent = true → i.kind ≠ .obj)
    (hptr : check = false → i.IsPtr) (hobjty : i.IsObj) (hm : 0 < m)
    (hk : RcTyped S retTy rl? J (ctxOf K (upd X x False) B (upd n x (n x + m)) pa) k)
    : RcTyped S retTy rl? J (ctxOf K X B n pa) (.inc x m check persistent k h) := by
  cases hki : i.kind with
  | token => exact absurd hki htok
  | nonref =>
    refine RcTyped.inc (ctxOf_nonref hx hki) ⟨hobjty, hnr hki, rfl⟩
      (fun _ => .inr rfl)
      (fun hc => hptr hc)
      hobjty hm ?_
    rw [ctxOf_upd_irrel hx (.inl hki)] at hk
    rwa [RcCtx.set_ext (by rw [ctxOf_nonref hx hki]) (fun _ _ => rfl)]
  | persistent =>
    refine
      RcTyped.inc (ctxOf_persistent hx hki) rfl (fun _ => .inl rfl) (fun hc => hptr hc) hobjty hm ?_
    rw [ctxOf_upd_irrel hx (.inr hki)] at hk
    rwa [RcCtx.set_ext (by rw [ctxOf_persistent hx hki]) (fun _ _ => rfl)]
  | obj =>
    have hne
        : ∀ y, y ≠ x → ctxOf K (upd X x False) B (upd n x (n x + m)) pa y = ctxOf K X B n pa y :=
      fun y hy => ctxOf_congr_ne hy _ _
    by_cases hB : B x
    · refine RcTyped.inc (ctxOf_borrowed hx hki hB) rfl
        (fun hp => absurd hki (hpers hp))
        (fun hc => hptr hc)
        hobjty hm ?_
      rwa [RcCtx.set_ext (Γ' := ctxOf K (upd X x False) B (upd n x (n x + m)) pa) ?_ hne]
      rw [ctxOf_borrowed hx hki hB]
      simp
    · have hn : 0 < n x := (hobj hki).resolve_left hB
      refine RcTyped.inc (ctxOf_owned hx hki hB hn) rfl
        (fun hp => absurd hki (hpers hp))
        (fun hc => hptr hc)
        hobjty hm ?_
      rwa [RcCtx.set_ext (Γ' := ctxOf K (upd X x False) B (upd n x (n x + m)) pa) ?_ hne]
      rw [ctxOf_owned hx hki hB (by simp; omega)]
      simp

theorem rc_dec
    {x : FVarId} {i : KInfo} {check persistent : Bool} {objs? : Option Nat} {k : Code .impure} {h}
    (hx : K x = some i) (htok : i.kind = .token → n x = 1 ∧ check = true ∧ objs? = none)
    (hobj : i.kind = .obj → 1 ≤ n x ∧ (B x ∨ 0 < n x))
    (hnr : i.kind = .nonref → check = true ∧ objs? = none)
    (hpers : persistent = true → i.kind ≠ .obj ∧ i.kind ≠ .token) (hptr : check = false → i.IsPtr)
    (hobjty : i.kind ≠ .token → i.IsObj)
    (hobjs : ∀ s, objs? = some s → ∃ c, i.ctor? = some c ∧ c.isRef ∧ c.size = s)
    (hwf : (ctxOf K (upd X x False) B (upd n x (n x - 1)) pa).WF)
    (hk : RcTyped S retTy rl? J (ctxOf K (upd X x False) B (upd n x (n x - 1)) pa) k)
    : RcTyped S retTy rl? J (ctxOf K X B n pa) (.dec x 1 check persistent objs? k h) := by
  have hset
      : (ctxOf K X B n pa).set x (ctxOf K (upd X x False) B (upd n x (n x - 1)) pa x)
        = ctxOf K (upd X x False) B (upd n x (n x - 1)) pa :=
    RcCtx.set_ext rfl (fun y hy => ctxOf_congr_ne hy _ _)
  cases hki : i.kind with
  | token =>
    obtain ⟨hn, hc, ho⟩ := htok hki
    have hΓ : ctxOf K X B n pa x = some ⟨.token, i.ty, i.ctor?⟩ := by
      rw [ctxOf_token hx hki, hn]; simp
    have hd : ctxOf K (upd X x False) B (upd n x (n x - 1)) pa x = none :=
      ctxOf_token_dead hx hki (by simp [hn])
    rw [hd] at hset
    refine RcTyped.dec hΓ ⟨rfl, hc, ho, hset.symm⟩ (RcCtx.DropsTo.refl _) hwf
      (fun hp => absurd hki (hpers hp).2)
      (fun hc' => by rw [hc] at hc'; cases hc')
      (fun hm => absurd rfl hm)
      (fun s hs => by simp_all)
      hk
  | nonref =>
    obtain ⟨hc, ho⟩ := hnr hki
    rw [ctxOf_upd_irrel hx (.inl hki)] at hwf hk
    exact RcTyped.dec (ctxOf_nonref hx hki) ⟨hobjty (by simp [hki]), hc, ho, rfl⟩
      (RcCtx.DropsTo.refl _) hwf
      (fun _ => .inr rfl)
      (fun hc' => hptr hc')
      (fun _ => hobjty (by simp [hki]))
      (fun s hs => by simp_all)
      hk
  | persistent =>
    have hc :=
      consumeN_ctxOf (X := X) (B := B) (n := n) (pa := pa) (k := 1) hx (by simp [hki])
        (fun h => by simp [hki] at h)
    have hΓ := ctxOf_persistent (X := X) (B := B) (n := n) (pa := pa) hx hki
    refine RcTyped.dec (Γ₁ := ctxOf K (upd X x False) B (upd n x (n x - 1)) pa) hΓ ?_
      (RcCtx.DropsTo.refl _) hwf
      (fun _ => .inl rfl)
      (fun hc' => hptr hc')
      (fun _ => hobjty (by simp [hki]))
      hobjs hk
    exact hc
  | obj =>
    have hc :=
      consumeN_ctxOf (X := X) (B := B) (n := n) (pa := pa) (k := 1) hx (by simp [hki])
        (fun _ => hobj hki)
    by_cases hB : B x
    · have hΓ := ctxOf_borrowed (X := X) (n := n) (pa := pa) hx hki hB
      refine RcTyped.dec (Γ₁ := ctxOf K (upd X x False) B (upd n x (n x - 1)) pa) hΓ ?_
        (RcCtx.DropsTo.refl _) hwf
        (fun hp => absurd hki (hpers hp).1)
        (fun hc' => hptr hc')
        (fun _ => hobjty (by simp [hki]))
        hobjs hk
      exact hc
    · have hn : 0 < n x := (hobj hki).2.resolve_left hB
      have hΓ := ctxOf_owned (X := X) (pa := pa) hx hki hB hn
      refine RcTyped.dec (Γ₁ := ctxOf K (upd X x False) B (upd n x (n x - 1)) pa) hΓ ?_
        (RcCtx.DropsTo.refl _) hwf
        (fun hp => absurd hki (hpers hp).1)
        (fun hc' => hptr hc')
        (fun _ => hobjty (by simp [hki]))
        hobjs hk
      exact hc

end

/-! ## Weakening, binding, and calls -/

theorem ctxOf_dropsTo
    (h : ∀ z i,
      K z = some i
        → (i.kind = .token → (0 < n z ↔ 0 < n' z))
          ∧ (i.kind = .obj
            → (B' z → B z ∧ n' z = n z ∧ pa' z = pa z) ∧ (B z → ¬ B' z → n' z = 0 → n z = 0)
              ∧ (B z → ¬ B' z → 0 < n' z → n' z = n z ∧ ¬ X' z)
              ∧ (¬ B z → ¬ B' z → n' z = n z ∧ (0 < n z → X' z → X z))))
    : (ctxOf K X B n pa).DropsTo (ctxOf K X' B' n' pa') := by
  intro z
  cases hk : K z with
  | none => simp [ctxOf_none hk]
  | some i =>
    obtain ⟨ht, ho⟩ := h z i hk
    cases hki : i.kind with
    | nonref => simp [ctxOf_nonref hk hki]
    | persistent => simp [ctxOf_persistent hk hki]
    | token =>
      rw [ctxOf_token hk hki, ctxOf_token hk hki]
      have := ht hki
      by_cases hn : 0 < n z
      · rw [ite_eq_left hn, ite_eq_left (this.1 hn)]; simp
      · rw [ite_eq_right hn, ite_eq_right (fun h' => hn (this.2 h'))]; trivial
    | obj =>
      obtain ⟨h1, h2, h3, h4⟩ := ho hki
      by_cases hB : B z <;> by_cases hB' : B' z
      · obtain ⟨-, hn, hpa⟩ := h1 hB'
        rw [ctxOf_borrowed hk hki hB, ctxOf_borrowed hk hki hB']
        simp [hn, hpa]
      · rw [ctxOf_borrowed hk hki hB]
        by_cases hn' : 0 < n' z
        · obtain ⟨he, hX⟩ := h3 hB hB' hn'
          rw [ctxOf_owned hk hki hB' hn']
          refine ⟨rfl, .inr rfl, he, by simp [hX], .inr ⟨by omega, rfl⟩⟩
        · rw [ctxOf_dead hk hki hB' (by omega)]
          exact h2 hB hB' (by omega)
      · exact absurd (h1 hB').1 hB
      · obtain ⟨hn, hX⟩ := h4 hB hB'
        by_cases hn0 : 0 < n z
        · rw [ctxOf_owned hk hki hB hn0, ctxOf_owned hk hki hB' (hn ▸ hn0)]
          refine ⟨rfl, .inr rfl, hn, fun he => ?_, .inl rfl⟩
          simp only [decide_eq_true_eq] at he ⊢
          exact hX hn0 he
        · rw [ctxOf_dead hk hki hB (by omega), ctxOf_dead hk hki hB' (by omega)]; trivial

theorem ctxOf_unexcl : (ctxOf K X B n pa).unexcl = ctxOf K (fun _ => False) B n pa := by
  grind [ctxOf, RcCtx.unexcl]

/-- The mode `m` of a new variable agrees with `ctxOf` data at it. -/
def ModeMatch (m : Mode) (kind : RcKind) (X B : Prop) (n : Nat) (pa : List FVarId) : Prop :=
  match m with
  | .nonref => kind = .nonref
  | .persistent => kind = .persistent
  | .token => kind = .token ∧ n = 1
  | .obj c e none => kind = .obj ∧ ¬B ∧ 0 < c ∧ n = c ∧ (X ↔ e = true)
  | .obj c e (some qs) => kind = .obj ∧ B ∧ c = n ∧ e = false ∧ pa = qs

theorem ctxOf_bind
    {ty : Expr} {m : Mode} {kind : RcKind} {c : Option CtorInfo} {u : Prop}
    (hx : K x = none) (hm : ty.isPossibleRef = true → ModeMatch m kind (X' x) (B' x) (n' x) (pa' x))
    (hoff : ∀ z, z ≠ x → (X' z ↔ X z) ∧ (B' z ↔ B z) ∧ n' z = n z ∧ pa' z = pa z)
    : (ctxOf K X B n pa).bind x ty m c = ctxOf (K.bind x ty kind c u) X' B' n' pa' := by
  funext z
  simp only [RcCtx.bind, RcCtx.set]
  by_cases hz : z = x
  · subst hz
    simp only [ite_true]
    have hK
        : (K.bind z ty kind c u) z
          = some ⟨if ty.isPossibleRef then kind else .nonref, ty, c, u⟩ := by
      simp [KCtx.bind, KCtx.set]
    by_cases hp : ty.isPossibleRef = true
    · have hmm := hm hp
      simp only [hp, ite_true] at hK ⊢
      cases m with
      | nonref => rw [ctxOf_nonref hK hmm]
      | persistent => rw [ctxOf_persistent hK hmm]
      | token => rw [ctxOf_token hK hmm.1, hmm.2]; simp
      | obj c' e b =>
        cases b with
        | none =>
          obtain ⟨hk, hB, hc, hn, hX⟩ := hmm
          rw [ctxOf_owned hK hk hB (by omega)]
          simp [hn, hX]
        | some qs =>
          obtain ⟨hk, hB, hc, he, hpa⟩ := hmm
          rw [ctxOf_borrowed hK hk hB]
          simp [hc, he, hpa]
    · simp only [hp, Bool.false_eq_true, ite_false] at hK ⊢
      rw [ctxOf_nonref hK rfl]
  · simp only [hz, ite_false]
    have hK : (K.bind x ty kind c u) z = K z := by simp [KCtx.bind, KCtx.set, hz]
    obtain ⟨h1, h2, h3, h4⟩ := hoff z hz
    refine ctxOf_congr_at (K := K) z (fun i hi =>
        ⟨fun _ => ⟨h2.symm, h3.symm, fun _ => h4.symm, fun _ _ => h1.symm⟩, fun _ => h3.symm⟩)
      |>.trans ?_
    simp only [ctxOf, hK]

end Lean.Compiler.LCNF.ExplicitRcModel

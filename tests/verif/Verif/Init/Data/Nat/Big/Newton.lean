module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Karatsuba
import Init.Internal.Order.While

/-! Correctness of Newton division and `divMod`. -/

namespace Nat.Big

/--
Proves a property of a `while` loop in `Id` from an invariant that each continuing step preserves
while decreasing a measure, and that implies the property when the loop stops.
-/
public theorem Loop.forIn_id_induct {β : Type} {f : Unit → β → Id (ForInStep β)} (μ : β → Nat)
    (inv : β → Prop) (Q : β → Prop)
    (step : ∀ b, inv b → match (f () b).run with
      | .done b' => Q b'
      | .yield b' => inv b' ∧ μ b' < μ b)
    (b : β) (hb : inv b) : Q (forIn Lean.Loop.mk b f).run := by
  induction h : μ b using Nat.strongRecOn generalizing b with
  | _ n ih =>
    show Q (Id.run (Lean.Loop.forIn Lean.Loop.mk b f))
    rw [Lean.Loop.forIn_eq_of_monadTail]
    have hs := step b hb
    revert hs
    cases f () b with
    | done b' => exact id
    | yield b' =>
      intro hs
      exact ih _ (h ▸ hs.2) b' hs.1 rfl

/--
The flat order on `Res β` with an invalid bottom element, under which `>>=` is monotone in the
continuation. It makes `while` loops in `Res` unfoldable.
-/
public instance : Lean.Order.MonadTail Res where
  instCCPO β := inferInstanceAs
    (Lean.Order.CCPO (Lean.Order.FlatOrder (b := (⟨Classical.ofNonempty, False⟩ : Res β))))
  bind_mono_right {_ _ a f₁ f₂} _ h := by
    have h' := h a.get
    change Lean.Order.FlatOrder.rel _ _ at h'
    change Lean.Order.FlatOrder.rel _ _
    generalize hf : f₁ a.get = r at h'
    cases h' with
    | bot =>
      have : a >>= f₁ = ⟨Classical.ofNonempty, False⟩ := by
        change Res.mk _ _ = _
        rw [hf]
        simp only [and_false]
      rw [this]
      exact .bot
    | refl =>
      have : a >>= f₁ = a >>= f₂ := by
        change Res.mk _ _ = Res.mk _ _
        rw [hf, ← hf]
      rw [this]
      exact .refl

/-- One-step unfolding of a `while` loop in `Res`. -/
public theorem Loop.forIn_res {β : Type} {f : Unit → β → Res (ForInStep β)} (b : β) :
    (forIn Lean.Loop.mk b f).get = (match (f () b).get with
      | .done b' => b'
      | .yield b' => (forIn Lean.Loop.mk b' f).get) ∧
    ((forIn Lean.Loop.mk b f).ok ↔ (f () b).ok ∧ match (f () b).get with
      | .done _ => True
      | .yield b' => (forIn Lean.Loop.mk b' f).ok) := by
  haveI : Nonempty β := ⟨b⟩
  show (Lean.Loop.forIn Lean.Loop.mk b f).get = _ ∧ ((Lean.Loop.forIn Lean.Loop.mk b f).ok ↔ _)
  unfold Lean.Loop.forIn
  rw [repeatM.Internal.eq_of_monadTail]
  unfold repeatM.body
  simp only [Res.bind_get, Res.bind_ok]
  cases (f () b).get <;> simp <;> exact ⟨rfl, fun _ => Iff.rfl⟩

/--
Proves a property of the result of a `while` loop in `Res` that does not run out of memory, from an
invariant that each continuing step preserves while decreasing a measure.
-/
public theorem Loop.forIn_res_induct {β : Type} {f : Unit → β → Res (ForInStep β)} (μ : β → Nat)
    (inv : β → Prop) (Q : β → Prop)
    (step : ∀ b, inv b → (f () b).ok → match (f () b).get with
      | .done b' => Q b'
      | .yield b' => inv b' ∧ μ b' < μ b)
    (b : β) (hb : inv b) (hok : (forIn Lean.Loop.mk b f).ok) : Q (forIn Lean.Loop.mk b f).get := by
  induction h : μ b using Nat.strongRecOn generalizing b with
  | _ n ih =>
    obtain ⟨hg, ho⟩ := Loop.forIn_res (f := f) b
    rw [ho] at hok
    rw [hg]
    have hs := step b hb hok.1
    have hok2 := hok.2
    revert hs hok2
    cases (f () b).get with
    | done b' => exact fun hs _ => hs
    | yield b' =>
      intro hs hok2
      exact ih _ (h ▸ hs.2) b' hs.1 hok2 rfl

/--
Proves that a `while` loop in `Res` does not run out of memory from an invariant that each
continuing step preserves while decreasing a measure, and under which no step runs out of memory.
-/
public theorem Loop.forIn_res_ok {β : Type} {f : Unit → β → Res (ForInStep β)} (μ : β → Nat)
    (inv : β → Prop)
    (step : ∀ b, inv b → (f () b).ok ∧ match (f () b).get with
      | .done _ => True
      | .yield b' => inv b' ∧ μ b' < μ b)
    (b : β) (hb : inv b) : (forIn Lean.Loop.mk b f).ok := by
  induction h : μ b using Nat.strongRecOn generalizing b with
  | _ n ih =>
    rw [(Loop.forIn_res (f := f) b).2]
    have hs := step b hb
    refine ⟨hs.1, ?_⟩
    have hs2 := hs.2
    revert hs2
    cases (f () b).get with
    | done b' => exact fun _ => trivial
    | yield b' =>
      intro hs
      exact ih _ (h ▸ hs.2) b' hs.1 rfl

public theorem val_one : (ofUInt64 1).val = 1 ∧ (ofUInt64 1).IsNorm := by
  have := val_ofUInt64 1
  simpa using this

public theorem div_mod_of_eq {a b Q R : Nat} (hb : 0 < b) (h : a = Q * b + R) (hR : R < b) :
    a / b = Q ∧ a % b = R := by
  subst h
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hR, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR]

public theorem cmp_gt_iff (x y : BigNat) (hx : x.IsNorm) (hy : y.IsNorm) :
    (cmp x y == .gt) = true ↔ y.val < x.val := by
  rw [cmp_spec x y hx hy]
  constructor
  · intro h; exact Nat.compare_eq_gt.mp (by simpa using h)
  · intro h; simp [Nat.compare_eq_gt.mpr h]

public theorem cmp_ne_lt_iff (x y : BigNat) (hx : x.IsNorm) (hy : y.IsNorm) :
    (cmp x y != .lt) = true ↔ y.val ≤ x.val := by
  rw [cmp_spec x y hx hy]
  constructor
  · intro h
    have : compare x.val y.val ≠ .lt := by simpa using h
    exact Nat.not_lt.mp (fun h' => this (Nat.compare_eq_lt.mpr h'))
  · intro h
    have : compare x.val y.val ≠ .lt := fun h' => Nat.not_lt.mpr h (Nat.compare_eq_lt.mp h')
    simpa using this

public theorem newtonDown_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hbpos : 0 < b.val) (q qb : BigNat) (hq : q.IsNorm) (hqb : qb.IsNorm)
    (hinv : qb.val = q.val * b.val) (hgt : a.val < qb.val) :
    (newtonDown a b q qb).1.val = a.val / b.val ∧
      (newtonDown a b q qb).2.val = a.val % b.val ∧
      (newtonDown a b q qb).1.IsNorm ∧ (newtonDown a b q qb).2.IsNorm := by
  obtain ⟨v1, n1⟩ := val_one
  unfold newtonDown
  simp only [Id.run_bind, Id.run_pure]
  apply Loop.forIn_id_induct (Q := fun s : BigNat × BigNat => s.1.val = a.val / b.val ∧
      (sub a s.2).val = a.val % b.val ∧ s.1.IsNorm ∧ (sub a s.2).IsNorm)
    (fun s => s.2.val)
    (fun s => s.1.IsNorm ∧ s.2.IsNorm ∧ s.2.val = s.1.val * b.val ∧ a.val < s.2.val + b.val)
    _ (q, qb) ⟨hq, hqb, hinv, show a.val < qb.val + b.val by omega⟩
  rintro ⟨q, qb⟩ ⟨hq, hqb, hinv, hlt⟩
  dsimp only at hq hqb hinv hlt ⊢
  by_cases hc : (cmp qb a == .gt) = true
  · simp only [hc, ↓reduceIte, Id.run_pure]
    have hgt : a.val < qb.val := (cmp_gt_iff _ _ hqb ha).mp hc
    have hq1 : 1 ≤ q.val := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hinv; omega)
    obtain ⟨vq', nq'⟩ : (sub q (ofUInt64 1)).val = q.val - 1 ∧ (sub q (ofUInt64 1)).IsNorm := by
      have := val_sub q (ofUInt64 1) hq n1; rwa [v1] at this
    obtain ⟨vqb', nqb'⟩ := val_sub qb b hqb hb
    refine ⟨⟨nq', nqb', by rw [vqb', vq', hinv, Nat.sub_mul, Nat.one_mul], ?_⟩, ?_⟩ <;> omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
    have hle : qb.val ≤ a.val := Nat.not_lt.mp (fun h => hc ((cmp_gt_iff _ _ hqb ha).mpr h))
    obtain ⟨vr, nr⟩ := val_sub a qb ha hqb
    obtain ⟨hd, hm⟩ := div_mod_of_eq (a := a.val) (b := b.val) (Q := q.val)
      (R := a.val - qb.val) hbpos (by omega) (by omega)
    exact ⟨hd.symm, by rw [vr, hm], hq, nr⟩

public theorem newtonUp_spec (a b : BigNat) (hb : b.IsNorm)
    (hbpos : 0 < b.val) (q r : BigNat) (hq : q.IsNorm) (hr : r.IsNorm)
    (hinv : q.val * b.val + r.val = a.val) (hok : (newtonUp b q r).ok) :
    (newtonUp b q r).get.1.val = a.val / b.val ∧ (newtonUp b q r).get.2.val = a.val % b.val ∧
      (newtonUp b q r).get.1.IsNorm ∧ (newtonUp b q r).get.2.IsNorm := by
  obtain ⟨v1, n1⟩ := val_one
  unfold newtonUp at *
  simp only [Res.bind_get, Res.bind_ok, Res.pure_get, Res.pure_ok, and_true] at *
  revert hok
  apply Loop.forIn_res_induct (Q := fun s : BigNat × BigNat => s.1.val = a.val / b.val ∧
    s.2.val = a.val % b.val ∧ s.1.IsNorm ∧ s.2.IsNorm) (fun s => s.2.val)
    (fun s => s.1.IsNorm ∧ s.2.IsNorm ∧ s.1.val * b.val + s.2.val = a.val) _ (q, r) ⟨hq, hr, hinv⟩
  rintro ⟨q, r⟩ ⟨hq, hr, hinv⟩
  dsimp only at hq hr hinv ⊢
  by_cases hc : (cmp r b != .lt) = true
  · simp only [hc, ↓reduceIte, Res.bind_get, Res.bind_ok, Res.pure_get, Res.pure_ok, and_true]
    intro hok
    have hge : b.val ≤ r.val := (cmp_ne_lt_iff _ _ hr hb).mp hc
    obtain ⟨vq', nq'⟩ := val_add q (ofUInt64 1) hok
    obtain ⟨vr', nr'⟩ := val_sub r b hr hb
    refine ⟨⟨nq', nr', ?_⟩, ?_⟩
    · rw [vq', vr', v1, Nat.add_mul, Nat.one_mul]
      omega
    · rw [vr']; omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Res.pure_get]
    intro _
    have hlt : r.val < b.val := Nat.not_le.mp (fun h => hc ((cmp_ne_lt_iff _ _ hr hb).mpr h))
    obtain ⟨hd, hm⟩ := div_mod_of_eq hbpos hinv.symm hlt
    exact ⟨hd.symm, hm.symm, hq, hr⟩

/-- `newtonUp` does not run out of memory if the dividend has room for a few more digits. -/
public theorem newtonUp_ok (a b : BigNat) (hb : b.IsNorm) (hfit : (a.n + 3) * 8 ≤ maxBytes)
    (hbpos : 0 < b.val) (q r : BigNat) (hq : q.IsNorm) (hr : r.IsNorm)
    (hinv : q.val * b.val + r.val = a.val) : (newtonUp b q r).ok := by
  obtain ⟨v1, n1⟩ := val_one
  have s1 : (ofUInt64 1).n ≤ 1 := (ofUInt64 1).n_le_of_val_lt n1 1 (by rw [v1]; decide)
  unfold newtonUp
  simp only [Res.bind_ok, Res.pure_ok, and_true]
  apply Loop.forIn_res_ok (fun s : BigNat × BigNat => s.2.val)
    (fun s => s.1.IsNorm ∧ s.2.IsNorm ∧ s.1.val * b.val + s.2.val = a.val) _ (q, r) ⟨hq, hr, hinv⟩
  rintro ⟨q, r⟩ ⟨hq, hr, hinv⟩
  dsimp only at hq hr hinv ⊢
  by_cases hc : (cmp r b != .lt) = true
  · simp only [hc, ↓reduceIte, Res.bind_get, Res.bind_ok, Res.pure_get, Res.pure_ok, and_true]
    have hge : b.val ≤ r.val := (cmp_ne_lt_iff _ _ hr hb).mp hc
    have hqa : q.val ≤ a.val := by
      have : q.val ≤ q.val * b.val := Nat.le_mul_of_pos_right _ hbpos
      omega
    have sq : q.n ≤ a.n := q.n_le_of_val_lt hq _ (Nat.lt_of_le_of_lt hqa a.val_lt)
    have hok := add_ok q (ofUInt64 1) (by omega)
    obtain ⟨vq', nq'⟩ := val_add q (ofUInt64 1) hok
    obtain ⟨vr', nr'⟩ := val_sub r b hr hb
    refine ⟨hok, ⟨nq', nr', ?_⟩, ?_⟩
    · rw [vq', vr', v1, Nat.add_mul, Nat.one_mul]
      omega
    · rw [vr']; omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Res.pure_ok, Res.pure_get, and_self]

public theorem newtonFinish_spec (a b q : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hq : q.IsNorm)
    (hbpos : 0 < b.val) (hok : (newtonFinish a b q).ok) :
    (newtonFinish a b q).get.1.val = a.val / b.val ∧
      (newtonFinish a b q).get.2.val = a.val % b.val ∧
      (newtonFinish a b q).get.1.IsNorm ∧ (newtonFinish a b q).get.2.IsNorm := by
  revert hok
  unfold newtonFinish
  split
  · simp only [Res.bind_get, Res.bind_ok]
    split
    · next hc =>
      intro ⟨hok1, _⟩
      obtain ⟨vqb, nqb⟩ := val_mul q b hq hb hok1
      exact newtonDown_spec a b ha hb hbpos q _ hq nqb vqb ((cmp_gt_iff _ _ nqb ha).mp hc)
    · next hc =>
      intro ⟨hok1, hok2⟩
      obtain ⟨vqb, nqb⟩ := val_mul q b hq hb hok1
      have hle : (mul q b).get.val ≤ a.val :=
        Nat.not_lt.mp (fun h => hc ((cmp_gt_iff _ _ nqb ha).mpr h))
      obtain ⟨vr, nr⟩ := val_sub a (mul q b).get ha nqb
      exact newtonUp_spec a b hb hbpos q _ hq nr (by rw [vr, ← vqb]; omega) hok2
  · exact divModBasecase_spec a b ha hb

public theorem newtonFinish_ok (a b q : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hq : q.IsNorm)
    (hfit : (a.n + 3) * 8 ≤ maxBytes) (hbpos : 0 < b.val) : (newtonFinish a b q).ok := by
  unfold newtonFinish
  split
  · next hs =>
    simp only [Res.bind_ok]
    have hok1 := mul_ok q b hq hb (by omega)
    refine ⟨hok1, ?_⟩
    obtain ⟨vqb, nqb⟩ := val_mul q b hq hb hok1
    split
    · trivial
    · next hc =>
      have hle : (mul q b).get.val ≤ a.val :=
        Nat.not_lt.mp (fun h => hc ((cmp_gt_iff _ _ nqb ha).mpr h))
      obtain ⟨vr, nr⟩ := val_sub a (mul q b).get ha nqb
      exact newtonUp_ok a b hb hfit hbpos q _ hq nr (by rw [vr, ← vqb]; omega)
  · exact divModBasecase_ok a b (by omega)

public theorem divModNewton_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hbpos : 0 < b.val)
    (hok : (divModNewton a b).ok) :
    (divModNewton a b).get.1.val = a.val / b.val ∧ (divModNewton a b).get.2.val = a.val % b.val ∧
      (divModNewton a b).get.1.IsNorm ∧ (divModNewton a b).get.2.IsNorm := by
  unfold divModNewton at *
  simp only [Res.bind_get, Res.bind_ok] at *
  exact newtonFinish_spec a b _ ha hb (val_shiftRight _ _).2 hbpos hok.2.2

public theorem bitLen_eq_zero (b : BigNat) (h : b.n = 0) : bitLen b = 0 := by
  have : b.usize = 0 := USize.toNat_inj.mp (by rw [b.usize_toNat, h]; rfl)
  unfold bitLen
  simp [this]

public theorem pos_of_newton (b : BigNat) (hb : b.IsNorm)
    (h : (bitLen b ≥ 24576 && bitLen a ≥ bitLen b + 24576) = true) : 0 < b.val := by
  have hbn : 0 < b.n := by
    rcases Nat.eq_zero_or_pos b.n with h0 | h0
    · rw [bitLen_eq_zero b h0] at h
      have e : (24576 : USize).toNat = 24576 := by
        rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]
      simp at h
      have := congrArg USize.toNat h.1
      rw [e] at this
      simp at this
    · exact h0
  exact Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (b.pow_le_val hb hbn)

/--
`divMod` computes quotient and remainder (with `a / 0 = 0` and `a % 0 = a`) unless it runs out of
memory.
-/
public theorem divMod_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hok : (divMod a b).ok) :
    (divMod a b).get.1.val = a.val / b.val ∧ (divMod a b).get.2.val = a.val % b.val ∧
      (divMod a b).get.1.IsNorm ∧ (divMod a b).get.2.IsNorm := by
  revert hok
  unfold divMod
  dsimp only
  split
  · next h => exact divModNewton_spec a b ha hb (pos_of_newton b hb h)
  · exact divModBasecase_spec a b ha hb

end Nat.Big

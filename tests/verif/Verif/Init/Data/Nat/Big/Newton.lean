module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Karatsuba
import Init.Internal.Order.While
public import Std.WP

/-! Correctness of Newton division and `divMod`. -/

namespace Lean.Runtime.Big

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

open Std.WP Lean.Order in
/--
Interprets `Res` for `vcgen`: a valid result satisfies the normal postcondition, and an invalid one
(out of memory) the exception postcondition. The exception postcondition `True` gives partial
correctness, and `False` additionally requires that the program stays valid.
-/
public instance Res.wpInst {α : Type} : WP (Res α) α Prop (Unit → Prop) where
  trans x := PredTrans.mk (fun post eposts => (x.ok → post x.get) ∧ (¬x.ok → eposts ()))
    fun hpost heposts h => ⟨fun hok => hpost _ (h.1 hok), fun hok => heposts () (h.2 hok)⟩

open Std.WP in
public instance : MonadicWP Res Prop (Unit → Prop) := ⟨fun _ => Res.wpInst⟩

open Std.WP Lean.Order in
public theorem Res.wp_apply_eq {α : Type} (x : Res α) (post : α → Prop) (eposts : Unit → Prop) :
    wp x post eposts = ((x.ok → post x.get) ∧ (¬x.ok → eposts ())) := by
  simp only [WP.wp, WP.trans, PredTrans.apply_mk]

open Std.WP Lean.Order in
public instance : MonadicWP.IsLaxDistrib Res where
  pure_le _ _ _ h := by
    rw [PredTrans.apply_Pure_pure] at h
    rw [WP.trans_apply_eq, Res.wp_apply_eq]
    exact ⟨fun _ => h, fun h' => absurd trivial h'⟩
  bind_le x _ _ _ h := by
    simp only [PredTrans.apply_Bind_bind, WP.trans_apply_eq, Res.wp_apply_eq] at h ⊢
    exact ⟨fun hok => (h.1 hok.1).1 hok.2, fun hok => Classical.byCases (p := x.ok)
      (fun h1 => (h.1 h1).2 fun h2 => hok ⟨h1, h2⟩) h.2⟩

open Std.WP in
/-- A partial correctness triple gives the property of a result that does not run out of memory. -/
public theorem Res.of_triple {α : Type} {x : Res α} {P : α → Prop}
    (h : ⦃ True ⦄ x ⦃ P; fun _ => True ⦄) : x.ok → P x.get :=
  ((Res.wp_apply_eq ..).mp (h.le_wp trivial)).1

open Std.WP in
/--
A triple with the exception postcondition `False` shows that a program does not run out of memory.
-/
public theorem Res.ok_of_triple {α : Type} {x : Res α}
    (h : ⦃ True ⦄ x ⦃ fun _ => True; fun _ => False ⦄) : x.ok :=
  Classical.byContradiction ((Res.wp_apply_eq ..).mp (h.le_wp trivial)).2

open Std.WP in
public theorem Id.of_triple {α : Type} {x : Id α} {P : α → Prop} (h : ⦃ True ⦄ x ⦃ P ⦄) :
    P x.run :=
  (Id.wp_apply_eq x P _).mp (h.le_wp trivial)

public theorem usize_bne_zero_iff (m : BigNat) (h : m.IsNorm) :
    (m.usize != 0) = true ↔ 0 < m.val := by
  have hn : (m.usize != 0) = true ↔ 0 < m.n := by
    rw [bne_iff_ne, ne_eq, ← USize.toNat_inj, m.usize_toNat]; simp; omega
  rw [hn]
  refine ⟨fun h0 => Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (m.pow_le_val h h0), fun hv => ?_⟩
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [BigNat.val, h0] at hv
  simp [BigNat.valUpTo] at hv

public theorem val_mod_lt (x y : BigNat) (hy : y.IsNorm) (hc : (y.usize != 0) = true) :
    x.val % y.val < y.val :=
  Nat.mod_lt _ ((usize_bne_zero_iff y hy).mp hc)

grind_pattern val_mod_lt => x.val % y.val, y.usize

grind_pattern BigNat.n_le_of_val_le => a.n, b.n

public theorem le_of_mul_add_eq {q b r a : Nat} (hb : 0 < b) (h : q * b + r = a) : q ≤ a := by
  have := Nat.le_mul_of_pos_right q hb
  omega

public theorem val_one : (ofUInt64 1).val = 1 ∧ (ofUInt64 1).IsNorm := by
  have := val_ofUInt64 1
  simpa using this

open Std.WP in
public theorem add_one_triple (x : BigNat) (E : Unit → Prop) :
    ⦃ ¬(add x (ofUInt64 1)).ok → E () ⦄ add x (ofUInt64 1)
    ⦃ fun r => r.val = x.val + 1 ∧ r.IsNorm; E ⦄ :=
  ⟨fun hE => (Res.wp_apply_eq ..).mpr ⟨fun hok => val_one.1 ▸ val_add x _ hok, hE⟩⟩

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

public theorem div_mod_of_le_lt {a b q : Nat} (hb : 0 < b) (h1 : q * b ≤ a) (h2 : a < q * b + b) :
    a / b = q ∧ a % b = a - q * b :=
  div_mod_of_eq hb (by omega) (by omega)

set_option experimental.vcgen true

open Std.WP in
public theorem newtonDown_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hbpos : 0 < b.val) (q qb : BigNat) (hq : q.IsNorm) (hqb : qb.IsNorm)
    (hinv : qb.val = q.val * b.val) (hgt : a.val < qb.val) :
    (newtonDown a b q qb).1.val = a.val / b.val ∧
      (newtonDown a b q qb).2.val = a.val % b.val ∧
      (newtonDown a b q qb).1.IsNorm ∧ (newtonDown a b q qb).2.IsNorm := by
  obtain ⟨v1, n1⟩ := val_one
  unfold newtonDown
  apply Id.of_triple (P := fun s : BigNat × BigNat => s.1.val = a.val / b.val ∧
    s.2.val = a.val % b.val ∧ s.1.IsNorm ∧ s.2.IsNorm)
  vcgen invariants
  | inv1 => WhileInvariant.mk fun exit (s : BigNat × BigNat) =>
      s.1.IsNorm ∧ s.2.IsNorm ∧ s.2.val = s.1.val * b.val ∧ a.val < s.2.val + b.val ∧
        (exit = true → s.2.val ≤ a.val)
  | inv2 => .ofMeasure fun (s : BigNat × BigNat) => s.2.val
  with finish [cmp_gt_iff, val_sub, Nat.sub_one_mul, div_mod_of_le_lt]

open Std.WP in
public theorem newtonUp_spec (a b : BigNat) (hb : b.IsNorm)
    (hbpos : 0 < b.val) (q r : BigNat) (hq : q.IsNorm) (hr : r.IsNorm)
    (hinv : q.val * b.val + r.val = a.val) (hok : (newtonUp b q r).ok) :
    (newtonUp b q r).get.1.val = a.val / b.val ∧ (newtonUp b q r).get.2.val = a.val % b.val ∧
      (newtonUp b q r).get.1.IsNorm ∧ (newtonUp b q r).get.2.IsNorm := by
  refine Res.of_triple (P := fun s : BigNat × BigNat => s.1.val = a.val / b.val ∧
    s.2.val = a.val % b.val ∧ s.1.IsNorm ∧ s.2.IsNorm) ?_ hok
  vcgen [newtonUp, add_one_triple] invariants
  | inv1 => WhileInvariant.mk fun exit (s : BigNat × BigNat) =>
      s.1.IsNorm ∧ s.2.IsNorm ∧ s.1.val * b.val + s.2.val = a.val ∧ (exit = true → s.2.val < b.val)
  | inv2 => .ofMeasure fun (s : BigNat × BigNat) => s.2.val
  with finish [cmp_ne_lt_iff, val_sub, Nat.add_one_mul, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt, Nat.add_mul_div_right, Nat.div_eq_of_lt]

open Std.WP in
/-- `newtonUp` does not run out of memory if the dividend has room for a few more digits. -/
public theorem newtonUp_ok (a b : BigNat) (hb : b.IsNorm) (hfit : (a.n + 3) * 8 ≤ maxBytes)
    (hbpos : 0 < b.val) (q r : BigNat) (hq : q.IsNorm) (hr : r.IsNorm)
    (hinv : q.val * b.val + r.val = a.val) : (newtonUp b q r).ok := by
  obtain ⟨v1, n1⟩ := val_one
  have s1 : (ofUInt64 1).n ≤ 1 := (ofUInt64 1).n_le_of_val_lt n1 1 (by rw [v1]; decide)
  apply Res.ok_of_triple
  vcgen [newtonUp, add_one_triple] invariants
  | inv1 => WhileInvariant.mk fun _ (s : BigNat × BigNat) =>
      s.1.IsNorm ∧ s.2.IsNorm ∧ s.1.val * b.val + s.2.val = a.val
  | inv2 => .ofMeasure fun (s : BigNat × BigNat) => s.2.val
  with finish [cmp_ne_lt_iff, val_sub, add_ok, le_of_mul_add_eq, Nat.add_one_mul]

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

open Std.WP in
public theorem divMod_triple (x y : BigNat) (E : Unit → Prop) :
    ⦃ x.IsNorm ∧ y.IsNorm ∧ (¬(divMod x y).ok → E ()) ⦄ divMod x y
    ⦃ fun r => r.1.val = x.val / y.val ∧ r.2.val = x.val % y.val ∧ r.1.IsNorm ∧ r.2.IsNorm;
      E ⦄ :=
  ⟨fun ⟨hx, hy, hE⟩ => (Res.wp_apply_eq ..).mpr ⟨divMod_spec x y hx hy, hE⟩⟩

end Lean.Runtime.Big

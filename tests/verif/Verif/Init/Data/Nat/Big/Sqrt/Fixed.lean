module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Sqrt.Word
public import Verif.Init.Data.Nat.Big.Div.Basecase

/-! Correctness of the square roots of six, eight and ten digits held in local variables. -/

namespace Lean.Runtime.Big

/-! ## Fixed sizes -/

public theorem mulAdd_eq (a b c k : UInt64) :
    (mulAdd a b c k).1.toNat + (mulAdd a b c k).2.toNat * 2 ^ 64 =
      a.toNat * b.toNat + c.toNat + k.toNat := by
  obtain ⟨h1, h2⟩ := toNat_mulAdd a b c k
  rw [h1, h2]
  have := Nat.div_add_mod (a.toNat * b.toNat + c.toNat + k.toNat) (2 ^ 64)
  lia

public theorem u64_beq0 (x : UInt64) : (x == 0) = true ↔ x.toNat = 0 := by
  simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]

public theorem u64_bne0 (x : UInt64) : (x != 0) = true ↔ x.toNat ≠ 0 := by
  simp only [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]

/-- The bounds of a trial quotient digit within one of `W / V`, by multiplication. -/
public theorem trial_mul_bounds {q W V : Nat} (hV : 0 < V) (hlo : W / V ≤ q) (hhi : q ≤ W / V + 1) :
    q * V ≤ W + V ∧ W < q * V + V := by
  have h1 := Nat.mul_le_mul_right V hhi
  have h2 := Nat.mul_le_mul_right V hlo
  have h3 := Nat.div_mul_le_self W V
  have h4 := Nat.div_add_mod W V
  have h5 := Nat.mod_lt W hV
  rw [Nat.add_mul, Nat.one_mul] at h1
  rw [Nat.mul_comm] at h4
  constructor <;> lia

public theorem div3by2_spec (x2 x1 x0 t1 t0 : UInt64) (ht : 2 ^ 63 ≤ t1.toNat)
    (hx : x2.toNat * 2 ^ 64 + x1.toNat < t1.toNat * 2 ^ 64 + t0.toNat) :
    (div3by2 x2 x1 x0 t1 t0).1.toNat * (t1.toNat * 2 ^ 64 + t0.toNat) +
        ((div3by2 x2 x1 x0 t1 t0).2.1.toNat * 2 ^ 64 + (div3by2 x2 x1 x0 t1 t0).2.2.toNat) =
      x2.toNat * 2 ^ 128 + x1.toNat * 2 ^ 64 + x0.toNat ∧
    (div3by2 x2 x1 x0 t1 t0).2.1.toNat * 2 ^ 64 + (div3by2 x2 x1 x0 t1 t0).2.2.toNat <
      t1.toNat * 2 ^ 64 + t0.toNat := by
  have hx0 := x0.toNat_lt; have hx1 := x1.toNat_lt; have hx2 := x2.toNat_lt
  have ht0 := t0.toNat_lt; have ht1 := t1.toNat_lt
  obtain ⟨hqB, hlo, hhi⟩ := trial_spec t1 t0 x0 x2 x1 0 0 0 (t1.toNat * 2 ^ 64 + t0.toNat)
    (x2.toNat * 2 ^ 128 + x1.toNat * 2 ^ 64 + x0.toNat) (by simp) (by simp) (by simp; lia)
    (by simp) (by rw [base_eq]; lia) (by simp; lia)
  obtain ⟨h1, h2⟩ := trial_mul_bounds (by lia) hlo hhi
  have hP : (trial x2 x1 x0 t1 t0).toNat * (t1.toNat * 2 ^ 64 + t0.toNat) =
      (trial x2 x1 x0 t1 t0).toNat * t1.toNat * 2 ^ 64 + (trial x2 x1 x0 t1 t0).toNat * t0.toNat := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
  unfold div3by2
  dsimp only
  generalize trial x2 x1 x0 t1 t0 = q at *
  have m0 := mulAdd_eq q t0 0 0
  generalize mulAdd q t0 0 0 = p0 at *
  have m1 := mulAdd_eq q t1 p0.2 0
  generalize mulAdd q t1 p0.2 0 = p1 at *
  obtain ⟨s0, b0⟩ := subb_spec x0 p0.1 0 (by simp)
  generalize subb x0 p0.1 0 = d0 at *
  obtain ⟨s1, b1⟩ := subb_spec x1 p1.1 d0.2 b0
  generalize subb x1 p1.1 d0.2 = d1 at *
  obtain ⟨s2, b2⟩ := subb_spec x2 p1.2 d1.2 b1
  generalize subb x2 p1.2 d1.2 = d2 at *
  obtain ⟨a0, c0⟩ := addc_spec d0.1 t0 0 (by simp)
  generalize addc d0.1 t0 0 = e0 at *
  obtain ⟨a1, c1⟩ := addc_spec d1.1 t1 e0.2 c0
  generalize addc d1.1 t1 e0.2 = e1 at *
  simp only [UInt64.toNat_zero, Nat.add_zero] at *
  have := d0.1.toNat_lt; have := d1.1.toNat_lt; have := d2.1.toNat_lt
  have := e0.1.toNat_lt; have := e1.1.toNat_lt
  have := p0.1.toNat_lt; have := p0.2.toNat_lt; have := p1.1.toNat_lt; have := p1.2.toNat_lt
  by_cases hneg : d2.2.toNat = 0
  · have hb : (d2.2 != 0) = false := by
      rw [Bool.eq_false_iff]; exact fun h => (u64_bne0 _).mp h hneg
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    constructor <;> lia
  · have hb : (d2.2 != 0) = true := (u64_bne0 _).mpr hneg
    simp only [hb, ↓reduceIte]
    have hq1 : 1 ≤ q.toNat := by lia
    rw [toNat_sub_of_le' q 1 (by simpa using hq1), UInt64.toNat_one, Nat.sub_one_mul]
    have hPV : t1.toNat * 2 ^ 64 + t0.toNat ≤ q.toNat * (t1.toNat * 2 ^ 64 + t0.toNat) :=
      Nat.le_mul_of_pos_left _ hq1
    generalize q.toNat * (t1.toNat * 2 ^ 64 + t0.toNat) = P at *
    generalize q.toNat * t1.toNat = A at *
    generalize q.toNat * t0.toNat = C at *
    have hs : x2.toNat * 2 ^ 128 + x1.toNat * 2 ^ 64 + x0.toNat + d2.2.toNat * 2 ^ 192 =
        P + d0.1.toNat + d1.1.toNat * 2 ^ 64 + d2.1.toNat * 2 ^ 128 := by lia
    have h21 : d2.2.toNat = 1 := by lia
    have hd2 : d2.1.toNat = 2 ^ 64 - 1 := by lia
    have he : e1.2.toNat = 1 := by lia
    refine ⟨by lia, by lia⟩

public theorem div4by3_spec (x3 x2 x1 x0 t2 t1 t0 : UInt64) (ht : 2 ^ 63 ≤ t2.toNat)
    (hx : x3.toNat * 2 ^ 128 + x2.toNat * 2 ^ 64 + x1.toNat <
      t2.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat) :
    (div4by3 x3 x2 x1 x0 t2 t1 t0).q.toNat * (t2.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat) +
        ((div4by3 x3 x2 x1 x0 t2 t1 t0).r2.toNat * 2 ^ 128 +
          (div4by3 x3 x2 x1 x0 t2 t1 t0).r1.toNat * 2 ^ 64 +
          (div4by3 x3 x2 x1 x0 t2 t1 t0).r0.toNat) =
      x3.toNat * 2 ^ 192 + x2.toNat * 2 ^ 128 + x1.toNat * 2 ^ 64 + x0.toNat ∧
    (div4by3 x3 x2 x1 x0 t2 t1 t0).r2.toNat * 2 ^ 128 +
        (div4by3 x3 x2 x1 x0 t2 t1 t0).r1.toNat * 2 ^ 64 +
        (div4by3 x3 x2 x1 x0 t2 t1 t0).r0.toNat <
      t2.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat := by
  have hx0 := x0.toNat_lt; have hx1 := x1.toNat_lt; have hx2 := x2.toNat_lt
  have hx3 := x3.toNat_lt
  have ht0 := t0.toNat_lt; have ht1 := t1.toNat_lt; have ht2 := t2.toNat_lt
  obtain ⟨hqB, hlo, hhi⟩ := trial_spec t2 t1 x1 x3 x2 1 t0.toNat x0.toNat
    (t2.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat)
    (x3.toNat * 2 ^ 192 + x2.toNat * 2 ^ 128 + x1.toNat * 2 ^ 64 + x0.toNat) (by simp; lia)
    (by simpa using ht0) (by simp; lia) (by simpa using hx0) (by rw [base_eq]; lia) (by simp; lia)
  obtain ⟨h1, h2⟩ := trial_mul_bounds (by lia) hlo hhi
  have hP : (trial x3 x2 x1 t2 t1).toNat * (t2.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat) =
      (trial x3 x2 x1 t2 t1).toNat * t2.toNat * 2 ^ 128 +
        (trial x3 x2 x1 t2 t1).toNat * t1.toNat * 2 ^ 64 + (trial x3 x2 x1 t2 t1).toNat * t0.toNat := by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  unfold div4by3
  dsimp only
  generalize trial x3 x2 x1 t2 t1 = q at *
  have m0 := mulAdd_eq q t0 0 0
  generalize mulAdd q t0 0 0 = p0 at *
  have m1 := mulAdd_eq q t1 p0.2 0
  generalize mulAdd q t1 p0.2 0 = p1 at *
  have m2 := mulAdd_eq q t2 p1.2 0
  generalize mulAdd q t2 p1.2 0 = p2 at *
  obtain ⟨s0, b0⟩ := subb_spec x0 p0.1 0 (by simp)
  generalize subb x0 p0.1 0 = d0 at *
  obtain ⟨s1, b1⟩ := subb_spec x1 p1.1 d0.2 b0
  generalize subb x1 p1.1 d0.2 = d1 at *
  obtain ⟨s2, b2⟩ := subb_spec x2 p2.1 d1.2 b1
  generalize subb x2 p2.1 d1.2 = d2 at *
  obtain ⟨s3, b3⟩ := subb_spec x3 p2.2 d2.2 b2
  generalize subb x3 p2.2 d2.2 = d3 at *
  obtain ⟨a0, c0⟩ := addc_spec d0.1 t0 0 (by simp)
  generalize addc d0.1 t0 0 = e0 at *
  obtain ⟨a1, c1⟩ := addc_spec d1.1 t1 e0.2 c0
  generalize addc d1.1 t1 e0.2 = e1 at *
  obtain ⟨a2, c2⟩ := addc_spec d2.1 t2 e1.2 c1
  generalize addc d2.1 t2 e1.2 = e2 at *
  simp only [UInt64.toNat_zero, Nat.add_zero] at *
  have := d0.1.toNat_lt; have := d1.1.toNat_lt; have := d2.1.toNat_lt; have := d3.1.toNat_lt
  have := e0.1.toNat_lt; have := e1.1.toNat_lt; have := e2.1.toNat_lt
  have := p0.1.toNat_lt; have := p0.2.toNat_lt; have := p1.1.toNat_lt; have := p1.2.toNat_lt
  have := p2.1.toNat_lt; have := p2.2.toNat_lt
  by_cases hneg : d3.2.toNat = 0
  · have hb : (d3.2 != 0) = false := by
      rw [Bool.eq_false_iff]; exact fun h => (u64_bne0 _).mp h hneg
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    generalize q.toNat * (t2.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat) = P at *
    generalize q.toNat * t2.toNat = A2 at *
    generalize q.toNat * t1.toNat = A1 at *
    generalize q.toNat * t0.toNat = A0 at *
    constructor <;> lia
  · have hb : (d3.2 != 0) = true := (u64_bne0 _).mpr hneg
    simp only [hb, ↓reduceIte]
    have hq1 : 1 ≤ q.toNat := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      rw [h0] at m0 m1 m2
      lia
    rw [toNat_sub_of_le' q 1 (by simpa using hq1), UInt64.toNat_one, Nat.sub_one_mul]
    have hPV : t2.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat ≤
        q.toNat * (t2.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat) :=
      Nat.le_mul_of_pos_left _ hq1
    generalize q.toNat * (t2.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat) = P at *
    generalize q.toNat * t2.toNat = A2 at *
    generalize q.toNat * t1.toNat = A1 at *
    generalize q.toNat * t0.toNat = A0 at *
    have h31 : d3.2.toNat = 1 := by lia
    have hd3 : d3.1.toNat = 2 ^ 64 - 1 := by lia
    have he : e2.2.toNat = 1 := by lia
    constructor <;> lia

public theorem reduce2_spec (r2 r1 r0 t1 t0 : UInt64)
    (hr : r2.toNat * 2 ^ 128 + r1.toNat * 2 ^ 64 + r0.toNat ≤ 2 * (t1.toNat * 2 ^ 64 + t0.toNat))
    (hbad : (reduce2 r2 r1 r0 t1 t0).bad = false) :
    (reduce2 r2 r1 r0 t1 t0).b1.toNat * 2 ^ 64 + (reduce2 r2 r1 r0 t1 t0).b0.toNat <
        t1.toNat * 2 ^ 64 + t0.toNat ∧
      r2.toNat * 2 ^ 128 + r1.toNat * 2 ^ 64 + r0.toNat =
        (if (reduce2 r2 r1 r0 t1 t0).ge = true then t1.toNat * 2 ^ 64 + t0.toNat else 0) +
          ((reduce2 r2 r1 r0 t1 t0).b1.toNat * 2 ^ 64 + (reduce2 r2 r1 r0 t1 t0).b0.toNat) := by
  have := r0.toNat_lt; have := r1.toNat_lt; have := r2.toNat_lt
  have := t0.toNat_lt; have := t1.toNat_lt
  unfold reduce2 at hbad ⊢
  dsimp only at hbad ⊢
  obtain ⟨s0, b0⟩ := subb_spec r0 t0 0 (by simp)
  obtain ⟨s1, b1⟩ := subb_spec r1 t1 (subb r0 t0 0).2 b0
  obtain ⟨s2, b2⟩ := subb_spec r2 0 (subb r1 t1 (subb r0 t0 0).2).2 b1
  simp only [UInt64.toNat_zero, Nat.add_zero, Nat.zero_add] at s0 s2
  have := (subb r0 t0 0).1.toNat_lt; have := (subb r1 t1 (subb r0 t0 0).2).1.toNat_lt
  have := (subb r2 0 (subb r1 t1 (subb r0 t0 0).2).2).1.toNat_lt
  by_cases hg : ((subb r2 0 (subb r1 t1 (subb r0 t0 0).2).2).2 == 0) = true
  · have hge := (u64_beq0 _).mp hg
    simp only [hg, ↓reduceIte, Bool.true_and] at hbad ⊢
    obtain ⟨w0s, w0b⟩ := subb_spec (subb r0 t0 0).1 t0 0 (by simp)
    obtain ⟨w1s, w1b⟩ := subb_spec (subb r1 t1 (subb r0 t0 0).2).1 t1
      (subb (subb r0 t0 0).1 t0 0).2 w0b
    have hw := fun h => (Bool.eq_false_iff.mp hbad) ((u64_beq0 _).mpr h)
    simp only [UInt64.toNat_zero, Nat.add_zero] at w0s
    constructor <;> lia
  · have hge : (subb r2 0 (subb r1 t1 (subb r0 t0 0).2).2).2.toNat ≠ 0 :=
      fun h => hg ((u64_beq0 _).mpr h)
    simp only [hg, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    constructor <;> lia

public theorem reduce3_spec (r3 r2 r1 r0 t2 t1 t0 : UInt64)
    (hr : r3.toNat * 2 ^ 192 + r2.toNat * 2 ^ 128 + r1.toNat * 2 ^ 64 + r0.toNat ≤
      2 * (t2.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat))
    (hbad : (reduce3 r3 r2 r1 r0 t2 t1 t0).bad = false) :
    (reduce3 r3 r2 r1 r0 t2 t1 t0).b2.toNat * 2 ^ 128 +
        (reduce3 r3 r2 r1 r0 t2 t1 t0).b1.toNat * 2 ^ 64 +
        (reduce3 r3 r2 r1 r0 t2 t1 t0).b0.toNat <
        t2.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat ∧
      r3.toNat * 2 ^ 192 + r2.toNat * 2 ^ 128 + r1.toNat * 2 ^ 64 + r0.toNat =
        (if (reduce3 r3 r2 r1 r0 t2 t1 t0).ge = true then
          t2.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat else 0) +
          ((reduce3 r3 r2 r1 r0 t2 t1 t0).b2.toNat * 2 ^ 128 +
            (reduce3 r3 r2 r1 r0 t2 t1 t0).b1.toNat * 2 ^ 64 +
            (reduce3 r3 r2 r1 r0 t2 t1 t0).b0.toNat) := by
  have := r0.toNat_lt; have := r1.toNat_lt; have := r2.toNat_lt; have := r3.toNat_lt
  have := t0.toNat_lt; have := t1.toNat_lt; have := t2.toNat_lt
  unfold reduce3 at hbad ⊢
  dsimp only at hbad ⊢
  obtain ⟨s0, b0⟩ := subb_spec r0 t0 0 (by simp)
  obtain ⟨s1, b1⟩ := subb_spec r1 t1 (subb r0 t0 0).2 b0
  obtain ⟨s2, b2⟩ := subb_spec r2 t2 (subb r1 t1 (subb r0 t0 0).2).2 b1
  obtain ⟨s3, b3⟩ := subb_spec r3 0 (subb r2 t2 (subb r1 t1 (subb r0 t0 0).2).2).2 b2
  simp only [UInt64.toNat_zero, Nat.add_zero, Nat.zero_add] at s0 s3
  have := (subb r0 t0 0).1.toNat_lt; have := (subb r1 t1 (subb r0 t0 0).2).1.toNat_lt
  have := (subb r2 t2 (subb r1 t1 (subb r0 t0 0).2).2).1.toNat_lt
  have := (subb r3 0 (subb r2 t2 (subb r1 t1 (subb r0 t0 0).2).2).2).1.toNat_lt
  by_cases hg : ((subb r3 0 (subb r2 t2 (subb r1 t1 (subb r0 t0 0).2).2).2).2 == 0) = true
  · have hge := (u64_beq0 _).mp hg
    simp only [hg, ↓reduceIte, Bool.true_and] at hbad ⊢
    obtain ⟨w0s, w0b⟩ := subb_spec (subb r0 t0 0).1 t0 0 (by simp)
    obtain ⟨w1s, w1b⟩ := subb_spec (subb r1 t1 (subb r0 t0 0).2).1 t1
      (subb (subb r0 t0 0).1 t0 0).2 w0b
    obtain ⟨w2s, w2b⟩ := subb_spec (subb r2 t2 (subb r1 t1 (subb r0 t0 0).2).2).1 t2
      (subb (subb r1 t1 (subb r0 t0 0).2).1 t1 (subb (subb r0 t0 0).1 t0 0).2).2 w1b
    have hw := fun h => (Bool.eq_false_iff.mp hbad) ((u64_beq0 _).mpr h)
    simp only [UInt64.toNat_zero, Nat.add_zero] at w0s
    constructor <;> lia
  · have hge : (subb r3 0 (subb r2 t2 (subb r1 t1 (subb r0 t0 0).2).2).2).2.toNat ≠ 0 :=
      fun h => hg ((u64_beq0 _).mpr h)
    simp only [hg, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    constructor <;> lia

public theorem toNat_topBit_or (g : Bool) (x : UInt64) :
    (topBit g ||| (x >>> 1)).toNat = (if g then 2 ^ 63 else 0) + x.toNat / 2 := by
  cases g <;> simp only [topBit] <;> rw [or_shift63 _ _ (by decide)] <;> simp

public theorem toNat_and1 (x : UInt64) : (x &&& 1).toNat = x.toNat % 2 := by
  rw [UInt64.toNat_and]; exact Nat.and_one_is_mod _

public theorem toNat_low_or (x y : UInt64) :
    (((x &&& 1) <<< 63) ||| (y >>> 1)).toNat = x.toNat % 2 * 2 ^ 63 + y.toNat / 2 := by
  rw [or_shift63 _ _ (UInt64.le_iff_toNat_le.mpr (by rw [toNat_and1]; simp; lia)), toNat_and1]

/--
The quotient and remainder by `2 t` of Zimmermann's step from those by `t`: for `r = g t + b` with
`g ∈ {0, 1}` and `b < t`, and `b B + a₁ = Q t + c` with `c < t`.
-/
public theorem zstep_arith {N' t B H a₁ b Q c : Nat} (g : Bool) (htpos : 0 < t) (hB : B = 2 * H)
    (hrb : N' - t * t = (if g then t else 0) + b) (hdiv : Q * t + c = b * B + a₁) (hc : c < t) :
    ((N' - t * t) * B + a₁) / (2 * t) = (if g then H else 0) + Q / 2 ∧
      ((N' - t * t) * B + a₁) % (2 * t) = c + Q % 2 * t := by
  have hX : (N' - t * t) * B + a₁ = ((if g then B else 0) + Q) * t + c := by
    rw [hrb]; cases g <;> simp only [↓reduceIte, Bool.false_eq_true] <;> grind
  obtain ⟨hd, hm⟩ := div_mod_of_eq htpos hX hc
  obtain ⟨d1, d2⟩ := divmod_two_mul _ t htpos
  rw [d1, d2, hd, hm]
  have e1 : ((if g then B else 0) + Q) / 2 = (if g then H else 0) + Q / 2 := by
    cases g <;> simp only [↓reduceIte, Bool.false_eq_true] <;> lia
  have e2 : ((if g then B else 0) + Q) % 2 = Q % 2 := by
    cases g <;> simp only [↓reduceIte, Bool.false_eq_true] <;> lia
  rw [e1, e2]; exact ⟨rfl, rfl⟩

theorem sqrtRem6_eq (n5 n4 n3 n2 n1 n0 : UInt64) {p : SqrtRem4Result}
    {b : Reduce2Result} {d : UInt64 × UInt64 × UInt64} {q : UInt64} {odd : Bool}
    {u0' u1' qq e0 e1 e2 e3 : UInt64 × UInt64} {u0 u1 u2 : UInt64}
    (hp : sqrtRem4 n5 n4 n3 n2 = p) (hb : reduce2 p.r2 p.r1 p.r0 p.s1 p.s0 = b)
    (hd : div3by2 b.b1 b.b0 n1 p.s1 p.s0 = d) (hq : topBit b.ge ||| (d.1 >>> 1) = q)
    (hodd : (d.1 &&& 1 == 1) = odd) (hu0' : addc d.2.2 p.s0 0 = u0')
    (hu1' : addc d.2.1 p.s1 u0'.2 = u1') (hu0 : (if odd then u0'.1 else d.2.2) = u0)
    (hu1 : (if odd then u1'.1 else d.2.1) = u1) (hu2 : (if odd then u1'.2 else 0) = u2)
    (hqq : mulAdd q q 0 0 = qq) (he0 : subb n0 qq.1 0 = e0) (he1 : subb u0 qq.2 e0.2 = e1)
    (he2 : subb u1 0 e1.2 = e2) (he3 : subb u2 0 e2.2 = e3) :
    sqrtRem6 n5 n4 n3 n2 n1 n0 = ⟨!b.bad && e3.2 == 0, p.s1, p.s0, q, e3.1, e2.1, e1.1, e0.1⟩ := by
  subst_vars; rfl

public theorem sqrtRem6_spec (n5 n4 n3 n2 n1 n0 : UInt64) (h : 2 ^ 62 ≤ n5.toNat)
    (hok : (sqrtRem6 n5 n4 n3 n2 n1 n0).ok = true) {N : Nat}
    (hN : (n5.toNat * 2 ^ 192 + n4.toNat * 2 ^ 128 + n3.toNat * 2 ^ 64 + n2.toNat) * 2 ^ 128 +
      n1.toNat * 2 ^ 64 + n0.toNat = N) :
    (sqrtRem6 n5 n4 n3 n2 n1 n0).s2.toNat * 2 ^ 128 +
        (sqrtRem6 n5 n4 n3 n2 n1 n0).s1.toNat * 2 ^ 64 +
        (sqrtRem6 n5 n4 n3 n2 n1 n0).s0.toNat = Nat.sqrt N ∧
    (sqrtRem6 n5 n4 n3 n2 n1 n0).r3.toNat * 2 ^ 192 +
        (sqrtRem6 n5 n4 n3 n2 n1 n0).r2.toNat * 2 ^ 128 +
        (sqrtRem6 n5 n4 n3 n2 n1 n0).r1.toNat * 2 ^ 64 +
        (sqrtRem6 n5 n4 n3 n2 n1 n0).r0.toNat = N - Nat.sqrt N * Nat.sqrt N := by
  have hn5 := n5.toNat_lt; have hn4 := n4.toNat_lt; have hn3 := n3.toNat_lt
  have hn2 := n2.toNat_lt; have hn1 := n1.toNat_lt; have hn0 := n0.toNat_lt
  obtain ⟨N', hN'⟩ : ∃ N', n5.toNat * 2 ^ 192 + n4.toNat * 2 ^ 128 + n3.toNat * 2 ^ 64 +
      n2.toNat = N' := ⟨_, rfl⟩
  have hsplit : N = N' * 2 ^ 64 * 2 ^ 64 + n1.toNat * 2 ^ 64 + n0.toNat := by
    rw [← hN, hN', Nat.mul_assoc N']
  obtain ⟨p, hp⟩ : ∃ p, sqrtRem4 n5 n4 n3 n2 = p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, reduce2 p.r2 p.r1 p.r0 p.s1 p.s0 = b := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, div3by2 b.b1 b.b0 n1 p.s1 p.s0 = d := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, topBit b.ge ||| (d.1 >>> 1) = q := ⟨_, rfl⟩
  obtain ⟨odd, hodd⟩ : ∃ odd, (d.1 &&& 1 == 1) = odd := ⟨_, rfl⟩
  obtain ⟨u0', hu0'⟩ : ∃ u, addc d.2.2 p.s0 0 = u := ⟨_, rfl⟩
  obtain ⟨u1', hu1'⟩ : ∃ u, addc d.2.1 p.s1 u0'.2 = u := ⟨_, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ u, (if odd then u0'.1 else d.2.2) = u := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u, (if odd then u1'.1 else d.2.1) = u := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u, (if odd then u1'.2 else 0) = u := ⟨_, rfl⟩
  obtain ⟨qq, hqq⟩ : ∃ x, mulAdd q q 0 0 = x := ⟨_, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ x, subb n0 qq.1 0 = x := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ x, subb u0 qq.2 e0.2 = x := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ x, subb u1 0 e1.2 = x := ⟨_, rfl⟩
  obtain ⟨e3, he3⟩ : ∃ x, subb u2 0 e2.2 = x := ⟨_, rfl⟩
  rw [sqrtRem6_eq n5 n4 n3 n2 n1 n0 hp hb hd hq hodd hu0' hu1' hu0 hu1 hu2 hqq he0 he1 he2 he3]
    at hok ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨hbad, he3z⟩ := hok
  have he3z := (u64_beq0 _).mp he3z
  dsimp only
  -- the top half
  obtain ⟨hs4, hr4⟩ := sqrtRem4_spec n5 n4 n3 n2 h hN'
  rw [hp] at hs4 hr4
  obtain ⟨T, hT⟩ : ∃ T, p.s1.toNat * 2 ^ 64 + p.s0.toNat = T := ⟨_, rfl⟩
  rw [hT] at hs4
  have hTlo : 2 ^ 127 ≤ T := by rw [hs4]; exact le_sqrt_of (by lia)
  have hThi : T < 2 ^ 128 := by rw [hs4]; exact sqrt_lt_of (by lia)
  have hRT := sqrt_rem_le N'
  rw [← hr4, ← hs4] at hRT
  rw [← hs4] at hr4
  have hp1 := p.s1.toNat_lt; have hp0 := p.s0.toNat_lt
  have ht1 : 2 ^ 63 ≤ p.s1.toNat := by lia
  -- the remainder reduced below `T`
  obtain ⟨hb1, hb2⟩ := reduce2_spec p.r2 p.r1 p.r0 p.s1 p.s0 (by lia)
    (by rw [hb]; exact hbad)
  rw [hb] at hb1 hb2
  -- the division by `T`
  obtain ⟨hd1, hd2⟩ := div3by2_spec b.b1 b.b0 n1 p.s1 p.s0 ht1 (by lia)
  rw [hd] at hd1 hd2
  obtain ⟨hz1, hz2⟩ := zstep_arith (N' := N') (t := T) (B := 2 ^ 64) (H := 2 ^ 63)
    (a₁ := n1.toNat) (b := b.b1.toNat * 2 ^ 64 + b.b0.toNat) (Q := d.1.toNat)
    (c := d.2.1.toNat * 2 ^ 64 + d.2.2.toNat) b.ge (by lia) (by decide) (by lia) (by lia) (by lia)
  have hqv := toNat_topBit_or b.ge d.1
  rw [hq] at hqv
  rw [← hqv] at hz1
  -- the remainder by `2 T`
  obtain ⟨U, hU⟩ : ∃ U, u2.toNat * 2 ^ 128 + u1.toNat * 2 ^ 64 + u0.toNat = U := ⟨_, rfl⟩
  have hUv : U = d.2.1.toNat * 2 ^ 64 + d.2.2.toNat + d.1.toNat % 2 * T := by
    obtain ⟨a0, a0b⟩ := addc_spec d.2.2 p.s0 0 (by simp)
    rw [hu0'] at a0 a0b
    obtain ⟨a1, -⟩ := addc_spec d.2.1 p.s1 u0'.2 (by rw [hu0'] at *; exact a0b)
    rw [hu1'] at a1
    simp only [UInt64.toNat_zero, Nat.add_zero] at a0
    cases hodd' : odd
    · have : d.1.toNat % 2 = 0 := by
        have h2 := Nat.mod_lt d.1.toNat (show 0 < 2 by decide)
        refine Nat.lt_one_iff.mp (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2) fun h' => ?_)
        have := (and1_eq_one d.1).mpr h'
        rw [hodd, hodd'] at this; exact Bool.false_ne_true this
      simp only [hodd', Bool.false_eq_true, ↓reduceIte] at hu0 hu1 hu2
      subst hu0 hu1 hu2
      rw [this]; simp only [UInt64.toNat_zero] at hU; lia
    · have : d.1.toNat % 2 = 1 := (and1_eq_one d.1).mp (by rw [hodd, hodd'])
      simp only [hodd', ↓reduceIte] at hu0 hu1 hu2
      subst hu0 hu1 hu2
      rw [this]; lia
  have hn1' := n1.toNat_lt
  obtain ⟨-, -, k1, -⟩ := karatsuba_sqrt (B := 2 ^ 64) (N' := N') (a₁ := n1.toNat)
    (a₀ := n0.toNat) (t := T) (q := q.toNat) (u := U) hs4 hn1' hn0 (by lia) hz1.symm
    (by rw [hz2, hUv])
  -- the test `q² ≤ U 2^64 + n0` and the final remainder
  have hqq' := mulAdd_eq q q 0 0
  rw [hqq] at hqq'
  simp only [UInt64.toNat_zero, Nat.add_zero] at hqq'
  obtain ⟨f0, f0b⟩ := subb_spec n0 qq.1 0 (by simp)
  rw [he0] at f0 f0b
  obtain ⟨f1, f1b⟩ := subb_spec u0 qq.2 e0.2 f0b
  rw [he1] at f1 f1b
  obtain ⟨f2, f2b⟩ := subb_spec u1 0 e1.2 f1b
  rw [he2] at f2 f2b
  obtain ⟨f3, -⟩ := subb_spec u2 0 e2.2 f2b
  rw [he3] at f3
  simp only [UInt64.toNat_zero, Nat.add_zero, Nat.zero_add] at f0 f2 f3
  rw [he3z] at f3
  have hle : q.toNat * q.toNat ≤ U * 2 ^ 64 + n0.toNat := by lia
  obtain ⟨k1a, k1b⟩ := k1 hle
  rw [← hsplit] at k1a k1b
  rw [k1a, k1b]
  constructor <;> lia

/--
The root `T` of the top six words and the remainder `N' - T²` reduced below `T`, the first half
of the eight- and ten-word roots.
-/
public theorem sqrtRem6_reduce3_spec (n5 n4 n3 n2 n1 n0 : UInt64) (h : 2 ^ 62 ≤ n5.toNat)
    {p : SqrtRem6Result} {b : Reduce3Result} (hp : sqrtRem6 n5 n4 n3 n2 n1 n0 = p)
    (hpok : p.ok = true) (hb : reduce3 p.r3 p.r2 p.r1 p.r0 p.s2 p.s1 p.s0 = b)
    (hbad : b.bad = false) {N' T : Nat}
    (hN' : (n5.toNat * 2 ^ 192 + n4.toNat * 2 ^ 128 + n3.toNat * 2 ^ 64 + n2.toNat) * 2 ^ 128 +
      n1.toNat * 2 ^ 64 + n0.toNat = N')
    (hT : p.s2.toNat * 2 ^ 128 + p.s1.toNat * 2 ^ 64 + p.s0.toNat = T) :
    T = Nat.sqrt N' ∧ 2 ^ 191 ≤ T ∧ T < 2 ^ 192 ∧ 2 ^ 63 ≤ p.s2.toNat ∧
      b.b2.toNat * 2 ^ 128 + b.b1.toNat * 2 ^ 64 + b.b0.toNat < T ∧
      N' - T * T = (if b.ge = true then T else 0) +
        (b.b2.toNat * 2 ^ 128 + b.b1.toNat * 2 ^ 64 + b.b0.toNat) := by
  have hN'lo : 2 ^ 191 * 2 ^ 191 ≤ N' := by have := n4.toNat_lt; rw [← hN']; lia
  have hN'hi : N' < 2 ^ 192 * 2 ^ 192 := by
    have := n5.toNat_lt; have := n4.toNat_lt; have := n3.toNat_lt; have := n2.toNat_lt
    have := n1.toNat_lt; have := n0.toNat_lt; rw [← hN']; lia
  obtain ⟨hs6, hr6⟩ := sqrtRem6_spec n5 n4 n3 n2 n1 n0 h (by rw [hp]; exact hpok) hN'
  rw [hp] at hs6 hr6
  rw [hT] at hs6
  have hTlo : 2 ^ 191 ≤ T := by rw [hs6]; exact le_sqrt_of hN'lo
  have hThi : T < 2 ^ 192 := by rw [hs6]; exact sqrt_lt_of hN'hi
  have hRT := sqrt_rem_le N'
  rw [← hr6, ← hs6] at hRT
  rw [← hs6] at hr6
  have hp2 := p.s2.toNat_lt; have hp1 := p.s1.toNat_lt; have hp0 := p.s0.toNat_lt
  have ht2 : 2 ^ 63 ≤ p.s2.toNat := by lia
  obtain ⟨hb1, hb2⟩ := reduce3_spec p.r3 p.r2 p.r1 p.r0
    p.s2 p.s1 p.s0 (by lia) (by rw [hb]; exact hbad)
  rw [hb] at hb1 hb2
  refine ⟨hs6, hTlo, hThi, ht2, by lia, ?_⟩
  rw [← hr6, hb2, hT]

public theorem mod_two_of_and1 {x : UInt64} {odd : Bool} (h : (x &&& 1 == 1) = odd) :
    x.toNat % 2 = if odd then 1 else 0 := by
  have := and1_eq_one x
  rw [h] at this
  cases odd
  · simp only [Bool.false_eq_true, false_iff, ↓reduceIte] at this ⊢; lia
  · simp only [true_iff, ↓reduceIte] at this ⊢; exact this

/--
The remainder by `2 T` from the remainder `r` by `T` and the quotient `x`: the words `u3 u2 u1 u0`
of `r + (x % 2) T`, with `T` added back only for odd `x`.
-/
public theorem addBack3_spec {r2 r1 r0 s2 s1 s0 x : UInt64} {odd : Bool}
    {u0' u1' u2' : UInt64 × UInt64} {u0 u1 u2 u3 : UInt64} {T : Nat}
    (hT : s2.toNat * 2 ^ 128 + s1.toNat * 2 ^ 64 + s0.toNat = T) (hodd : (x &&& 1 == 1) = odd)
    (hu0' : addc r0 s0 0 = u0') (hu1' : addc r1 s1 u0'.2 = u1') (hu2' : addc r2 s2 u1'.2 = u2')
    (hu0 : (if odd then u0'.1 else r0) = u0) (hu1 : (if odd then u1'.1 else r1) = u1)
    (hu2 : (if odd then u2'.1 else r2) = u2) (hu3 : (if odd then u2'.2 else 0) = u3) :
    u3.toNat * 2 ^ 192 + u2.toNat * 2 ^ 128 + u1.toNat * 2 ^ 64 + u0.toNat =
      r2.toNat * 2 ^ 128 + r1.toNat * 2 ^ 64 + r0.toNat + x.toNat % 2 * T := by
  obtain ⟨a0, a0b⟩ := addc_spec r0 s0 0 (by simp)
  rw [hu0'] at a0 a0b
  obtain ⟨a1, a1b⟩ := addc_spec r1 s1 u0'.2 a0b
  rw [hu1'] at a1 a1b
  obtain ⟨a2, -⟩ := addc_spec r2 s2 u1'.2 a1b
  rw [hu2'] at a2
  simp only [UInt64.toNat_zero, Nat.add_zero] at a0
  have hx := mod_two_of_and1 hodd
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hu0 hu1 hu2 hu3 hx
    subst hu0 hu1 hu2 hu3
    rw [hx]; simp only [UInt64.toNat_zero]; lia
  · simp only [↓reduceIte] at hu0 hu1 hu2 hu3 hx
    subst hu0 hu1 hu2 hu3
    rw [hx]; lia

/--
The remainder `U` by `2 T` as `sqrt8` uses it: `big` tells whether `U` has more than one word,
and otherwise `U` is the word `u0`.
-/
public theorem addBack3_big_spec {r2 r1 r0 s2 s1 s0 x : UInt64} {odd big : Bool}
    {u0' u1' u2' : UInt64 × UInt64} {u0 : UInt64} {T U : Nat}
    (hT : s2.toNat * 2 ^ 128 + s1.toNat * 2 ^ 64 + s0.toNat = T) (hodd : (x &&& 1 == 1) = odd)
    (hu0' : addc r0 s0 0 = u0') (hu1' : addc r1 s1 u0'.2 = u1') (hu2' : addc r2 s2 u1'.2 = u2')
    (hbig : (if odd then u2'.2 != 0 || u2'.1 != 0 || u1'.1 != 0 else r2 != 0 || r1 != 0) = big)
    (hu0 : (if odd then u0'.1 else r0) = u0)
    (hU : r2.toNat * 2 ^ 128 + r1.toNat * 2 ^ 64 + r0.toNat + x.toNat % 2 * T = U) :
    (big = true → 2 ^ 64 ≤ U) ∧ (big = false → U = u0.toNat) := by
  have hv := addBack3_spec hT hodd hu0' hu1' hu2' hu0 rfl rfl rfl
  rw [hU] at hv
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero] at hbig hu0 hv
    subst hu0 hbig
    simp only [Bool.or_eq_true, u64_bne0, Bool.or_eq_false_iff, bne_eq_false_iff_eq,
      ← UInt64.toNat_inj, UInt64.toNat_zero]
    constructor
    · intro h; rcases h with h | h <;> lia
    · intro h; lia
  · simp only [↓reduceIte] at hbig hu0 hv
    subst hu0 hbig
    simp only [Bool.or_eq_true, u64_bne0, Bool.or_eq_false_iff, bne_eq_false_iff_eq,
      ← UInt64.toNat_inj, UInt64.toNat_zero]
    constructor
    · intro h; rcases h with (h | h) | h <;> lia
    · intro h; lia

theorem sqrt8_eq (n7 n6 n5 n4 n3 n2 n1 n0 : UInt64)
    {p : SqrtRem6Result} {b : Reduce3Result} {d : Div4by3Result}
    {q : UInt64} {odd big : Bool} {u0' u1' u2' qq f0 f1 : UInt64 × UInt64} {u0 : UInt64}
    (hp : sqrtRem6 n7 n6 n5 n4 n3 n2 = p)
    (hb : reduce3 p.r3 p.r2 p.r1 p.r0 p.s2 p.s1 p.s0 = b)
    (hd : div4by3 b.b2 b.b1 b.b0 n1 p.s2 p.s1 p.s0 = d)
    (hq : topBit b.ge ||| (d.q >>> 1) = q) (hodd : (d.q &&& 1 == 1) = odd)
    (hu0' : addc d.r0 p.s0 0 = u0') (hu1' : addc d.r1 p.s1 u0'.2 = u1')
    (hu2' : addc d.r2 p.s2 u1'.2 = u2')
    (hbig : (if odd then u2'.2 != 0 || u2'.1 != 0 || u1'.1 != 0 else d.r2 != 0 || d.r1 != 0) = big)
    (hu0 : (if odd then u0'.1 else d.r0) = u0)
    (hqq : mulAdd q q 0 0 = qq) (hf0 : subb n0 qq.1 0 = f0) (hf1 : subb u0 qq.2 f0.2 = f1) :
    sqrt8 n7 n6 n5 n4 n3 n2 n1 n0 =
      ⟨p.ok && !b.bad, p.s2, p.s1, p.s0, if !big && f1.2 != 0 then q - 1 else q⟩ := by
  subst_vars; rfl

public theorem sqrt8_spec (n7 n6 n5 n4 n3 n2 n1 n0 : UInt64) (h : 2 ^ 62 ≤ n7.toNat)
    (hok : (sqrt8 n7 n6 n5 n4 n3 n2 n1 n0).ok = true) {N : Nat}
    (hN : ((n7.toNat * 2 ^ 192 + n6.toNat * 2 ^ 128 + n5.toNat * 2 ^ 64 + n4.toNat) * 2 ^ 128 +
      n3.toNat * 2 ^ 64 + n2.toNat) * 2 ^ 128 + n1.toNat * 2 ^ 64 + n0.toNat = N) :
    (sqrt8 n7 n6 n5 n4 n3 n2 n1 n0).s3.toNat * 2 ^ 192 +
        (sqrt8 n7 n6 n5 n4 n3 n2 n1 n0).s2.toNat * 2 ^ 128 +
        (sqrt8 n7 n6 n5 n4 n3 n2 n1 n0).s1.toNat * 2 ^ 64 +
        (sqrt8 n7 n6 n5 n4 n3 n2 n1 n0).s0.toNat = Nat.sqrt N := by
  have hn1 := n1.toNat_lt; have hn0 := n0.toNat_lt
  obtain ⟨N', hN'⟩ : ∃ N', (n7.toNat * 2 ^ 192 + n6.toNat * 2 ^ 128 + n5.toNat * 2 ^ 64 +
      n4.toNat) * 2 ^ 128 + n3.toNat * 2 ^ 64 + n2.toNat = N' := ⟨_, rfl⟩
  have hsplit : N = N' * 2 ^ 64 * 2 ^ 64 + n1.toNat * 2 ^ 64 + n0.toNat := by
    rw [← hN, hN', Nat.mul_assoc N']
  obtain ⟨p, hp⟩ : ∃ p, sqrtRem6 n7 n6 n5 n4 n3 n2 = p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, reduce3 p.r3 p.r2 p.r1 p.r0
    p.s2 p.s1 p.s0 = b := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, div4by3 b.b2 b.b1 b.b0 n1 p.s2 p.s1 p.s0 = d :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, topBit b.ge ||| (d.q >>> 1) = q := ⟨_, rfl⟩
  obtain ⟨odd, hodd⟩ : ∃ odd, (d.q &&& 1 == 1) = odd := ⟨_, rfl⟩
  obtain ⟨u0', hu0'⟩ : ∃ u, addc d.r0 p.s0 0 = u := ⟨_, rfl⟩
  obtain ⟨u1', hu1'⟩ : ∃ u, addc d.r1 p.s1 u0'.2 = u := ⟨_, rfl⟩
  obtain ⟨u2', hu2'⟩ : ∃ u, addc d.r2 p.s2 u1'.2 = u := ⟨_, rfl⟩
  obtain ⟨big, hbig⟩ : ∃ x, (if odd then u2'.2 != 0 || u2'.1 != 0 || u1'.1 != 0
    else d.r2 != 0 || d.r1 != 0) = x := ⟨_, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ u, (if odd then u0'.1 else d.r0) = u := ⟨_, rfl⟩
  obtain ⟨qq, hqq⟩ : ∃ x, mulAdd q q 0 0 = x := ⟨_, rfl⟩
  obtain ⟨f0, hf0⟩ : ∃ x, subb n0 qq.1 0 = x := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ x, subb u0 qq.2 f0.2 = x := ⟨_, rfl⟩
  rw [sqrt8_eq n7 n6 n5 n4 n3 n2 n1 n0 hp hb hd hq hodd hu0' hu1' hu2' hbig hu0 hqq hf0 hf1]
    at hok ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨hpok, hbad⟩ := hok
  dsimp only
  -- the top half and the remainder reduced below `T`
  obtain ⟨T, hT⟩ : ∃ T, p.s2.toNat * 2 ^ 128 + p.s1.toNat * 2 ^ 64 + p.s0.toNat = T :=
    ⟨_, rfl⟩
  obtain ⟨hs6, hTlo, hThi, ht2, hb1, hb2⟩ :=
    sqrtRem6_reduce3_spec n7 n6 n5 n4 n3 n2 h hp hpok hb hbad hN' hT
  have hp2 := p.s2.toNat_lt; have hp1 := p.s1.toNat_lt; have hp0 := p.s0.toNat_lt
  -- the division by `T`
  obtain ⟨hd1, hd2⟩ := div4by3_spec b.b2 b.b1 b.b0 n1 p.s2 p.s1 p.s0 ht2
    (by lia)
  rw [hd] at hd1 hd2
  obtain ⟨hz1, hz2⟩ := zstep_arith (N' := N') (t := T) (B := 2 ^ 64) (H := 2 ^ 63)
    (a₁ := n1.toNat) (b := b.b2.toNat * 2 ^ 128 + b.b1.toNat * 2 ^ 64 + b.b0.toNat)
    (Q := d.q.toNat) (c := d.r2.toNat * 2 ^ 128 + d.r1.toNat * 2 ^ 64 + d.r0.toNat)
    b.ge (by lia) (by decide) (by lia) (by lia) (by lia)
  have hqv := toNat_topBit_or b.ge d.q
  rw [hq] at hqv
  rw [← hqv] at hz1
  -- the remainder `U` by `2 T`, and whether it has more than one word
  obtain ⟨U, hU⟩ : ∃ U, d.r2.toNat * 2 ^ 128 + d.r1.toNat * 2 ^ 64 + d.r0.toNat +
      d.q.toNat % 2 * T = U := ⟨_, rfl⟩
  have hUb := addBack3_big_spec hT hodd hu0' hu1' hu2' hbig hu0 hU
  obtain ⟨-, -, k1, k2⟩ := karatsuba_sqrt (B := 2 ^ 64) (N' := N') (a₁ := n1.toNat)
    (a₀ := n0.toNat) (t := T) (q := q.toNat) (u := U) hs6 hn1 hn0 (by lia) hz1.symm
    (by rw [hz2, hU])
  rw [← hsplit] at k1 k2
  -- the test `q² ≤ U 2^64 + n0`
  have hqq' := mulAdd_eq q q 0 0
  rw [hqq] at hqq'
  simp only [UInt64.toNat_zero, Nat.add_zero] at hqq'
  obtain ⟨g0, g0b⟩ := subb_spec n0 qq.1 0 (by simp)
  rw [hf0] at g0 g0b
  obtain ⟨g1, g1b⟩ := subb_spec u0 qq.2 f0.2 g0b
  rw [hf1] at g1 g1b
  simp only [UInt64.toNat_zero, Nat.add_zero] at g0
  have hu0l := u0.toNat_lt; have hf0l := f0.1.toNat_lt; have hf1l := f1.1.toNat_lt
  have hql := q.toNat_lt
  have hqsq : q.toNat * q.toNat ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul (by lia) (by lia)
  by_cases hc : (!big && f1.2 != 0) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', u64_bne0] at hc
    have hlt : U * 2 ^ 64 + n0.toNat < q.toNat * q.toNat := by
      rw [hUb.2 hc.1]; lia
    obtain ⟨k2a, -, k2c, -⟩ := k2 hlt
    rw [k2a, toNat_sub_of_le' _ _ (by simp; lia)]
    simp only [UInt64.toNat_one]
    lia
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hle : q.toNat * q.toNat ≤ U * 2 ^ 64 + n0.toNat := by
      cases hbig' : big
      · have : f1.2.toNat = 0 := by
          simp only [hbig', Bool.not_false, Bool.true_and, bne_eq_false_iff_eq, ← UInt64.toNat_inj,
            UInt64.toNat_zero] at hc; lia
        rw [hUb.2 hbig']; lia
      · have := hUb.1 hbig'; lia
    rw [(k1 hle).1]
    lia

/-- The square of the two words `q1, q0` as in `sqrtRem10`. -/
public theorem sq2_spec {q1 q0 : UInt64} {a0 m x0 x1 a2 x2 : UInt64 × UInt64}
    (ha0 : mulAdd q0 q0 0 0 = a0) (hm : mulAdd q0 q1 0 0 = m) (hx0 : addc a0.2 m.1 0 = x0)
    (hx1 : addc x0.1 m.1 0 = x1) (ha2 : mulAdd q1 q1 m.2 (x0.2 + x1.2) = a2)
    (hx2 : addc a2.1 m.2 0 = x2) :
    (a2.2 + x2.2).toNat * 2 ^ 192 + x2.1.toNat * 2 ^ 128 + x1.1.toNat * 2 ^ 64 + a0.1.toNat =
      (q1.toNat * 2 ^ 64 + q0.toNat) * (q1.toNat * 2 ^ 64 + q0.toNat) := by
  have e0 := mulAdd_eq q0 q0 0 0; rw [ha0] at e0
  have e1 := mulAdd_eq q0 q1 0 0; rw [hm] at e1
  obtain ⟨c0, c0b⟩ := addc_spec a0.2 m.1 0 (by simp); rw [hx0] at c0 c0b
  obtain ⟨c1, c1b⟩ := addc_spec x0.1 m.1 0 (by simp); rw [hx1] at c1 c1b
  have hs : (x0.2 + x1.2).toNat = x0.2.toNat + x1.2.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by lia)
  have e2 := mulAdd_eq q1 q1 m.2 (x0.2 + x1.2); rw [ha2, hs] at e2
  obtain ⟨c2, -⟩ := addc_spec a2.1 m.2 0 (by simp); rw [hx2] at c2
  simp only [UInt64.toNat_zero, Nat.add_zero] at e0 e1 c0 c1 c2
  have hq0 := q0.toNat_lt; have hq1 := q1.toNat_lt
  have hsq : (q1.toNat * 2 ^ 64 + q0.toNat) * (q1.toNat * 2 ^ 64 + q0.toNat) =
      q1.toNat * q1.toNat * 2 ^ 128 + 2 * (q0.toNat * q1.toNat) * 2 ^ 64 + q0.toNat * q0.toNat := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    rw [Nat.mul_comm (q1.toNat * 2 ^ 64) q0.toNat]; lia
  have hlt : (q1.toNat * 2 ^ 64 + q0.toNat) * (q1.toNat * 2 ^ 64 + q0.toNat) < 2 ^ 128 * 2 ^ 128 :=
    Nat.mul_lt_mul'' (by lia) (by lia)
  have hw : (a2.2 + x2.2).toNat = a2.2.toNat + x2.2.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by lia)
  rw [hw]; lia

/-- Subtracting four words `y` from six words `x` with no final borrow. -/
public theorem sub6by4_spec {x5 x4 x3 x2 x1 x0 y3 y2 y1 y0 : UInt64}
    {f0 f1 f2 f3 f4 f5 : UInt64 × UInt64}
    (hf0 : subb x0 y0 0 = f0) (hf1 : subb x1 y1 f0.2 = f1) (hf2 : subb x2 y2 f1.2 = f2)
    (hf3 : subb x3 y3 f2.2 = f3) (hf4 : subb x4 0 f3.2 = f4) (hf5 : subb x5 0 f4.2 = f5)
    (hz : f5.2.toNat = 0) :
    (f5.1.toNat * 2 ^ 192 + f4.1.toNat * 2 ^ 128 + f3.1.toNat * 2 ^ 64 + f2.1.toNat) * 2 ^ 128 +
        f1.1.toNat * 2 ^ 64 + f0.1.toNat +
        (y3.toNat * 2 ^ 192 + y2.toNat * 2 ^ 128 + y1.toNat * 2 ^ 64 + y0.toNat) =
      (x5.toNat * 2 ^ 192 + x4.toNat * 2 ^ 128 + x3.toNat * 2 ^ 64 + x2.toNat) * 2 ^ 128 +
        x1.toNat * 2 ^ 64 + x0.toNat := by
  obtain ⟨g0, g0b⟩ := subb_spec x0 y0 0 (by simp)
  rw [hf0] at g0 g0b
  obtain ⟨g1, g1b⟩ := subb_spec x1 y1 f0.2 g0b
  rw [hf1] at g1 g1b
  obtain ⟨g2, g2b⟩ := subb_spec x2 y2 f1.2 g1b
  rw [hf2] at g2 g2b
  obtain ⟨g3, g3b⟩ := subb_spec x3 y3 f2.2 g2b
  rw [hf3] at g3 g3b
  obtain ⟨g4, g4b⟩ := subb_spec x4 0 f3.2 g3b
  rw [hf4] at g4 g4b
  obtain ⟨g5, -⟩ := subb_spec x5 0 f4.2 g4b
  rw [hf5] at g5
  simp only [UInt64.toNat_zero, Nat.add_zero, Nat.zero_add] at g0 g4 g5
  rw [hz] at g5
  lia

theorem sqrtRem10_eq (n9 n8 n7 n6 n5 n4 n3 n2 n1 n0 : UInt64)
    {p : SqrtRem6Result} {b : Reduce3Result} {d e : Div4by3Result}
    {q1 q0 : UInt64} {odd : Bool}
    {u0' u1' u2' a0 m x0 x1 a2 x2 f0 f1 f2 f3 f4 f5 : UInt64 × UInt64} {u0 u1 u2 u3 : UInt64}
    (hp : sqrtRem6 n9 n8 n7 n6 n5 n4 = p)
    (hb : reduce3 p.r3 p.r2 p.r1 p.r0 p.s2 p.s1 p.s0 = b)
    (hd : div4by3 b.b2 b.b1 b.b0 n3 p.s2 p.s1 p.s0 = d)
    (he : div4by3 d.r2 d.r1 d.r0 n2 p.s2 p.s1 p.s0 = e)
    (hq1 : topBit b.ge ||| (d.q >>> 1) = q1) (hq0 : ((d.q &&& 1) <<< 63) ||| (e.q >>> 1) = q0)
    (hodd : (e.q &&& 1 == 1) = odd)
    (hu0' : addc e.r0 p.s0 0 = u0') (hu1' : addc e.r1 p.s1 u0'.2 = u1')
    (hu2' : addc e.r2 p.s2 u1'.2 = u2')
    (hu0 : (if odd then u0'.1 else e.r0) = u0) (hu1 : (if odd then u1'.1 else e.r1) = u1)
    (hu2 : (if odd then u2'.1 else e.r2) = u2) (hu3 : (if odd then u2'.2 else 0) = u3)
    (ha0 : mulAdd q0 q0 0 0 = a0) (hm : mulAdd q0 q1 0 0 = m) (hx0 : addc a0.2 m.1 0 = x0)
    (hx1 : addc x0.1 m.1 0 = x1) (ha2 : mulAdd q1 q1 m.2 (x0.2 + x1.2) = a2)
    (hx2 : addc a2.1 m.2 0 = x2)
    (hf0 : subb n0 a0.1 0 = f0) (hf1 : subb n1 x1.1 f0.2 = f1) (hf2 : subb u0 x2.1 f1.2 = f2)
    (hf3 : subb u1 (a2.2 + x2.2) f2.2 = f3) (hf4 : subb u2 0 f3.2 = f4)
    (hf5 : subb u3 0 f4.2 = f5) :
    sqrtRem10 n9 n8 n7 n6 n5 n4 n3 n2 n1 n0 =
      ⟨p.ok && !b.bad && f5.2 == 0, p.s2, p.s1, p.s0, q1, q0,
        f5.1, f4.1, f3.1, f2.1, f1.1, f0.1⟩ := by
  subst_vars; rfl

public theorem sqrtRem10_spec (n9 n8 n7 n6 n5 n4 n3 n2 n1 n0 : UInt64) (h : 2 ^ 62 ≤ n9.toNat)
    (hok : (sqrtRem10 n9 n8 n7 n6 n5 n4 n3 n2 n1 n0).ok = true) {N : Nat}
    (hN : (((n9.toNat * 2 ^ 192 + n8.toNat * 2 ^ 128 + n7.toNat * 2 ^ 64 + n6.toNat) * 2 ^ 128 +
      n5.toNat * 2 ^ 64 + n4.toNat) * 2 ^ 128 + n3.toNat * 2 ^ 64 + n2.toNat) * 2 ^ 128 +
      n1.toNat * 2 ^ 64 + n0.toNat = N) :
    ((sqrtRem10 n9 n8 n7 n6 n5 n4 n3 n2 n1 n0).s4.toNat * 2 ^ 128 +
        (sqrtRem10 n9 n8 n7 n6 n5 n4 n3 n2 n1 n0).s3.toNat * 2 ^ 64 +
        (sqrtRem10 n9 n8 n7 n6 n5 n4 n3 n2 n1 n0).s2.toNat) * 2 ^ 128 +
        (sqrtRem10 n9 n8 n7 n6 n5 n4 n3 n2 n1 n0).s1.toNat * 2 ^ 64 +
        (sqrtRem10 n9 n8 n7 n6 n5 n4 n3 n2 n1 n0).s0.toNat = Nat.sqrt N ∧
    ((sqrtRem10 n9 n8 n7 n6 n5 n4 n3 n2 n1 n0).r5.toNat * 2 ^ 192 +
        (sqrtRem10 n9 n8 n7 n6 n5 n4 n3 n2 n1 n0).r4.toNat * 2 ^ 128 +
        (sqrtRem10 n9 n8 n7 n6 n5 n4 n3 n2 n1 n0).r3.toNat * 2 ^ 64 +
        (sqrtRem10 n9 n8 n7 n6 n5 n4 n3 n2 n1 n0).r2.toNat) * 2 ^ 128 +
        (sqrtRem10 n9 n8 n7 n6 n5 n4 n3 n2 n1 n0).r1.toNat * 2 ^ 64 +
        (sqrtRem10 n9 n8 n7 n6 n5 n4 n3 n2 n1 n0).r0.toNat =
      N - Nat.sqrt N * Nat.sqrt N := by
  have hn3 := n3.toNat_lt; have hn2 := n2.toNat_lt; have hn1 := n1.toNat_lt; have hn0 := n0.toNat_lt
  obtain ⟨N', hN'⟩ : ∃ N', (n9.toNat * 2 ^ 192 + n8.toNat * 2 ^ 128 + n7.toNat * 2 ^ 64 +
      n6.toNat) * 2 ^ 128 + n5.toNat * 2 ^ 64 + n4.toNat = N' := ⟨_, rfl⟩
  have hsplit : N = N' * 2 ^ 128 * 2 ^ 128 + (n3.toNat * 2 ^ 64 + n2.toNat) * 2 ^ 128 +
      (n1.toNat * 2 ^ 64 + n0.toNat) := by
    rw [← hN, hN']; lia
  obtain ⟨p, hp⟩ : ∃ p, sqrtRem6 n9 n8 n7 n6 n5 n4 = p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, reduce3 p.r3 p.r2 p.r1 p.r0
    p.s2 p.s1 p.s0 = b := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, div4by3 b.b2 b.b1 b.b0 n3 p.s2 p.s1 p.s0 = d :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, div4by3 d.r2 d.r1 d.r0 n2 p.s2 p.s1 p.s0 = e := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ q, topBit b.ge ||| (d.q >>> 1) = q := ⟨_, rfl⟩
  obtain ⟨q0, hq0⟩ : ∃ q, ((d.q &&& 1) <<< 63) ||| (e.q >>> 1) = q := ⟨_, rfl⟩
  obtain ⟨odd, hodd⟩ : ∃ odd, (e.q &&& 1 == 1) = odd := ⟨_, rfl⟩
  obtain ⟨u0', hu0'⟩ : ∃ u, addc e.r0 p.s0 0 = u := ⟨_, rfl⟩
  obtain ⟨u1', hu1'⟩ : ∃ u, addc e.r1 p.s1 u0'.2 = u := ⟨_, rfl⟩
  obtain ⟨u2', hu2'⟩ : ∃ u, addc e.r2 p.s2 u1'.2 = u := ⟨_, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ u, (if odd then u0'.1 else e.r0) = u := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u, (if odd then u1'.1 else e.r1) = u := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u, (if odd then u2'.1 else e.r2) = u := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ u, (if odd then u2'.2 else 0) = u := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ x, mulAdd q0 q0 0 0 = x := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ x, mulAdd q0 q1 0 0 = x := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x, addc a0.2 m.1 0 = x := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x, addc x0.1 m.1 0 = x := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ x, mulAdd q1 q1 m.2 (x0.2 + x1.2) = x := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x, addc a2.1 m.2 0 = x := ⟨_, rfl⟩
  obtain ⟨f0, hf0⟩ : ∃ x, subb n0 a0.1 0 = x := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ x, subb n1 x1.1 f0.2 = x := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ x, subb u0 x2.1 f1.2 = x := ⟨_, rfl⟩
  obtain ⟨f3, hf3⟩ : ∃ x, subb u1 (a2.2 + x2.2) f2.2 = x := ⟨_, rfl⟩
  obtain ⟨f4, hf4⟩ : ∃ x, subb u2 0 f3.2 = x := ⟨_, rfl⟩
  obtain ⟨f5, hf5⟩ : ∃ x, subb u3 0 f4.2 = x := ⟨_, rfl⟩
  have hsq := sq2_spec ha0 hm hx0 hx1 ha2 hx2
  rw [sqrtRem10_eq n9 n8 n7 n6 n5 n4 n3 n2 n1 n0 hp hb hd he hq1 hq0 hodd hu0' hu1' hu2' hu0 hu1
    hu2 hu3 ha0 hm hx0 hx1 ha2 hx2 hf0 hf1 hf2 hf3 hf4 hf5] at hok ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨hpok, hbad⟩, hf5z⟩ := hok
  have hf5z := (u64_beq0 _).mp hf5z
  dsimp only
  -- the top half and the remainder reduced below `T`
  obtain ⟨T, hT⟩ : ∃ T, p.s2.toNat * 2 ^ 128 + p.s1.toNat * 2 ^ 64 + p.s0.toNat = T :=
    ⟨_, rfl⟩
  obtain ⟨hs6, hTlo, hThi, ht2, hb1, hb2⟩ :=
    sqrtRem6_reduce3_spec n9 n8 n7 n6 n5 n4 h hp hpok hb hbad hN' hT
  have hp2 := p.s2.toNat_lt; have hp1 := p.s1.toNat_lt; have hp0 := p.s0.toNat_lt
  -- two divisions by `T`
  obtain ⟨hd1, hd2⟩ := div4by3_spec b.b2 b.b1 b.b0 n3 p.s2 p.s1 p.s0 ht2
    (by lia)
  rw [hd] at hd1 hd2
  obtain ⟨he1, he2⟩ := div4by3_spec d.r2 d.r1 d.r0 n2 p.s2 p.s1 p.s0 ht2
    (by lia)
  rw [he] at he1 he2
  rw [hT] at hd1 hd2 he1 he2
  have hd0 := d.q.toNat_lt; have he0 := e.q.toNat_lt
  have hQT : (d.q.toNat * 2 ^ 64 + e.q.toNat) * T = d.q.toNat * T * 2 ^ 64 + e.q.toNat * T := by
    rw [Nat.add_mul, Nat.mul_right_comm]
  obtain ⟨hz1, hz2⟩ := zstep_arith (N' := N') (t := T) (B := 2 ^ 128) (H := 2 ^ 127)
    (a₁ := n3.toNat * 2 ^ 64 + n2.toNat)
    (b := b.b2.toNat * 2 ^ 128 + b.b1.toNat * 2 ^ 64 + b.b0.toNat)
    (Q := d.q.toNat * 2 ^ 64 + e.q.toNat)
    (c := e.r2.toNat * 2 ^ 128 + e.r1.toNat * 2 ^ 64 + e.r0.toNat)
    b.ge (by lia) (by decide) (by lia) (by rw [hQT]; lia) (by lia)
  have hq1v := toNat_topBit_or b.ge d.q
  rw [hq1] at hq1v
  have hq0v := toNat_low_or d.q e.q
  rw [hq0] at hq0v
  have hQ : q1.toNat * 2 ^ 64 + q0.toNat =
      (if b.ge = true then 2 ^ 127 else 0) + (d.q.toNat * 2 ^ 64 + e.q.toNat) / 2 := by
    rw [hq1v, hq0v]; cases b.ge <;> simp only [↓reduceIte, Bool.false_eq_true] <;> lia
  rw [← hQ] at hz1
  have hQ2 : (d.q.toNat * 2 ^ 64 + e.q.toNat) % 2 = e.q.toNat % 2 := by lia
  rw [hQ2] at hz2
  -- the remainder `U` by `2 T`
  obtain ⟨U, hU⟩ : ∃ U, u3.toNat * 2 ^ 192 + u2.toNat * 2 ^ 128 + u1.toNat * 2 ^ 64 + u0.toNat = U :=
    ⟨_, rfl⟩
  have hUv : U = e.r2.toNat * 2 ^ 128 + e.r1.toNat * 2 ^ 64 + e.r0.toNat +
      e.q.toNat % 2 * T := by
    rw [← hU]; exact addBack3_spec hT hodd hu0' hu1' hu2' hu0 hu1 hu2 hu3
  obtain ⟨-, -, k1, -⟩ := karatsuba_sqrt (B := 2 ^ 128) (N' := N')
    (a₁ := n3.toNat * 2 ^ 64 + n2.toNat) (a₀ := n1.toNat * 2 ^ 64 + n0.toNat) (t := T)
    (q := q1.toNat * 2 ^ 64 + q0.toNat) (u := U) hs6 (by lia) (by lia) (by lia) hz1.symm
    (by rw [hz2, hUv])
  rw [← hsplit] at k1
  -- the test `q² ≤ U 2^128 + a₀` and the final remainder
  have hsub := sub6by4_spec hf0 hf1 hf2 hf3 hf4 hf5 hf5z
  rw [hU] at hsub
  have hle : (q1.toNat * 2 ^ 64 + q0.toNat) * (q1.toNat * 2 ^ 64 + q0.toNat) ≤
      U * 2 ^ 128 + (n1.toNat * 2 ^ 64 + n0.toNat) := by lia
  obtain ⟨k1a, k1b⟩ := k1 hle
  rw [k1a, k1b]
  constructor <;> lia

public theorem val_ofWords4 (d0 d1 d2 d3 : UInt64) :
    (ofWords4 d0 d1 d2 d3).val = d0.toNat + d1.toNat * 2 ^ 64 + d2.toNat * 2 ^ 128 + d3.toNat * 2 ^ 192 ∧
      (ofWords4 d0 d1 d2 d3).IsNorm := by
  refine ⟨?_, BigNat.isNorm_normalize _⟩
  unfold ofWords4
  rw [BigNat.val_normalize, BigNat.val]
  simp [BigNat.valUpTo, BigNat.digit_set, four_usize_toNat]

set_option exponentiation.threshold 640 in
public theorem val_ofWords5 (d0 d1 d2 d3 d4 : UInt64) :
    (ofWords5 d0 d1 d2 d3 d4).val =
      (d4.toNat * 2 ^ 128 + d3.toNat * 2 ^ 64 + d2.toNat) * 2 ^ 128 + d1.toNat * 2 ^ 64 + d0.toNat ∧
      (ofWords5 d0 d1 d2 d3 d4).IsNorm := by
  refine ⟨?_, BigNat.isNorm_normalize _⟩
  unfold ofWords5
  rw [BigNat.val_normalize, BigNat.val]
  simp [BigNat.valUpTo, BigNat.digit_set, five_usize_toNat]
  lia

set_option exponentiation.threshold 640 in
public theorem val_ofWords6 (d0 d1 d2 d3 d4 d5 : UInt64) :
    (ofWords6 d0 d1 d2 d3 d4 d5).val =
      (d5.toNat * 2 ^ 192 + d4.toNat * 2 ^ 128 + d3.toNat * 2 ^ 64 + d2.toNat) * 2 ^ 128 +
        d1.toNat * 2 ^ 64 + d0.toNat ∧
      (ofWords6 d0 d1 d2 d3 d4 d5).IsNorm := by
  refine ⟨?_, BigNat.isNorm_normalize _⟩
  unfold ofWords6
  rw [BigNat.val_normalize, BigNat.val]
  simp [BigNat.valUpTo, BigNat.digit_set, six_usize_toNat]
  lia

public theorem seven_usize_toNat : (7 : USize).toNat = 7 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]

public theorem eight_usize_toNat : (8 : USize).toNat = 8 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]

public theorem nine_usize_toNat : (9 : USize).toNat = 9 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]

set_option exponentiation.threshold 640 in
public theorem BigNat.val_six (a : BigNat) (h : a.n ≤ 6) :
    a.val = (a.digit 5 * 2 ^ 192 + a.digit 4 * 2 ^ 128 + a.digit 3 * 2 ^ 64 + a.digit 2) * 2 ^ 128 +
      a.digit 1 * 2 ^ 64 + a.digit 0 := by
  rw [← a.valUpTo_of_n_le 6 h]
  simp only [BigNat.valUpTo, Nat.reduceMul]
  lia

set_option exponentiation.threshold 640 in
public theorem BigNat.val_eight (a : BigNat) (h : a.n ≤ 8) :
    a.val = ((a.digit 7 * 2 ^ 192 + a.digit 6 * 2 ^ 128 + a.digit 5 * 2 ^ 64 + a.digit 4) * 2 ^ 128 +
      a.digit 3 * 2 ^ 64 + a.digit 2) * 2 ^ 128 + a.digit 1 * 2 ^ 64 + a.digit 0 := by
  rw [← a.valUpTo_of_n_le 8 h]
  simp only [BigNat.valUpTo, Nat.reduceMul]
  lia

set_option exponentiation.threshold 640 in
public theorem BigNat.val_ten (a : BigNat) (h : a.n ≤ 10) :
    a.val = (((a.digit 9 * 2 ^ 192 + a.digit 8 * 2 ^ 128 + a.digit 7 * 2 ^ 64 + a.digit 6) * 2 ^ 128 +
      a.digit 5 * 2 ^ 64 + a.digit 4) * 2 ^ 128 + a.digit 3 * 2 ^ 64 + a.digit 2) * 2 ^ 128 +
      a.digit 1 * 2 ^ 64 + a.digit 0 := by
  rw [← a.valUpTo_of_n_le 10 h]
  simp only [BigNat.valUpTo, Nat.reduceMul]
  lia

set_option exponentiation.threshold 640 in
public theorem sqrtRemFast_spec (N : BigNat) (n : USize) (hN : N.IsNorm)
    (hlt : N.val < 2 ^ (128 * n.toNat)) (hge : 2 ^ (128 * n.toNat) ≤ 4 * N.val)
    {r : BigNat × BigNat} (h : sqrtRemFast N n = some r) :
    r.1.val = Nat.sqrt N.val ∧ r.2.val = N.val - Nat.sqrt N.val * Nat.sqrt N.val ∧
      r.1.IsNorm ∧ r.2.IsNorm := by
  have hd := N.digit_lt
  unfold sqrtRemFast at h
  split at h
  · next h3 =>
    have hn : n.toNat = 3 := by rw [eq_of_beq h3]; exact three_usize_toNat
    rw [hn] at hlt hge
    have hv := N.val_six (N.n_le_of_val_lt hN 6 hlt)
    have hd4 := hd 4; have hd3 := hd 3; have hd2 := hd 2; have hd1 := hd 1; have hd0 := hd 0
    dsimp only at h
    split at h
    · next hp1 =>
      cases Option.some.inj h
      obtain ⟨s1, s2⟩ := sqrtRem6_spec (getOr0 N 5) (getOr0 N 4) (getOr0 N 3) (getOr0 N 2)
        (getOr0 N 1) (getOr0 N 0) (by simp only [getOr0_toNat, five_usize_toNat]; lia) hp1
        (N := N.val) (by
          simp only [getOr0_toNat, five_usize_toNat, four_usize_toNat, three_usize_toNat,
            two_usize_toNat, USize.toNat_one, USize.toNat_zero]; lia)
      generalize sqrtRem6 (getOr0 N 5) (getOr0 N 4) (getOr0 N 3) (getOr0 N 2) (getOr0 N 1)
        (getOr0 N 0) = p at s1 s2 ⊢
      obtain ⟨v1, n1⟩ := val_ofWords3 p.s0 p.s1 p.s2
      obtain ⟨v2, n2⟩ := val_ofWords4 p.r0 p.r1 p.r2 p.r3
      exact ⟨by rw [v1, ← s1]; lia, by rw [v2, ← s2]; lia, n1, n2⟩
    · cases h
  · split at h
    · next h5 =>
      have hn : n.toNat = 5 := by rw [eq_of_beq h5]; exact five_usize_toNat
      rw [hn] at hlt hge
      have hv := N.val_ten (N.n_le_of_val_lt hN 10 hlt)
      have hd8 := hd 8; have hd7 := hd 7; have hd6 := hd 6; have hd5 := hd 5
      have hd4 := hd 4; have hd3 := hd 3; have hd2 := hd 2; have hd1 := hd 1; have hd0 := hd 0
      dsimp only at h
      split at h
      · next hp1 =>
        cases Option.some.inj h
        obtain ⟨s1, s2⟩ := sqrtRem10_spec (getOr0 N 9) (getOr0 N 8) (getOr0 N 7) (getOr0 N 6)
          (getOr0 N 5) (getOr0 N 4) (getOr0 N 3) (getOr0 N 2) (getOr0 N 1) (getOr0 N 0)
          (by simp only [getOr0_toNat, nine_usize_toNat]; lia) hp1 (N := N.val) (by
            simp only [getOr0_toNat, nine_usize_toNat, eight_usize_toNat, seven_usize_toNat,
              six_usize_toNat, five_usize_toNat, four_usize_toNat, three_usize_toNat,
              two_usize_toNat, USize.toNat_one, USize.toNat_zero]; lia)
        generalize sqrtRem10 (getOr0 N 9) (getOr0 N 8) (getOr0 N 7) (getOr0 N 6) (getOr0 N 5)
          (getOr0 N 4) (getOr0 N 3) (getOr0 N 2) (getOr0 N 1) (getOr0 N 0) = p at s1 s2 ⊢
        obtain ⟨v1, n1⟩ := val_ofWords5 p.s0 p.s1 p.s2 p.s3 p.s4
        obtain ⟨v2, n2⟩ := val_ofWords6 p.r0 p.r1 p.r2 p.r3 p.r4 p.r5
        exact ⟨by rw [v1, ← s1], by rw [v2, ← s2], n1, n2⟩
      · cases h
    · cases h

set_option exponentiation.threshold 640 in
public theorem sqrtTopFast_spec (N : BigNat) (n : USize) (hN : N.IsNorm)
    (hlt : N.val < 2 ^ (128 * n.toNat)) (hge : 2 ^ (128 * n.toNat) ≤ 4 * N.val)
    {r : BigNat} (h : sqrtTopFast N n = some r) : r.val = Nat.sqrt N.val ∧ r.IsNorm := by
  have hd := N.digit_lt
  unfold sqrtTopFast at h
  split at h
  · next h3 =>
    have hn : n.toNat = 3 := by rw [eq_of_beq h3]; exact three_usize_toNat
    rw [hn] at hlt hge
    have hv := N.val_six (N.n_le_of_val_lt hN 6 hlt)
    have hd4 := hd 4; have hd3 := hd 3; have hd2 := hd 2; have hd1 := hd 1; have hd0 := hd 0
    dsimp only at h
    split at h
    · next hp1 =>
      cases Option.some.inj h
      obtain ⟨s1, -⟩ := sqrtRem6_spec (getOr0 N 5) (getOr0 N 4) (getOr0 N 3) (getOr0 N 2)
        (getOr0 N 1) (getOr0 N 0) (by simp only [getOr0_toNat, five_usize_toNat]; lia) hp1
        (N := N.val) (by
          simp only [getOr0_toNat, five_usize_toNat, four_usize_toNat, three_usize_toNat,
            two_usize_toNat, USize.toNat_one, USize.toNat_zero]; lia)
      generalize sqrtRem6 (getOr0 N 5) (getOr0 N 4) (getOr0 N 3) (getOr0 N 2) (getOr0 N 1)
        (getOr0 N 0) = p at s1 ⊢
      obtain ⟨v1, n1⟩ := val_ofWords3 p.s0 p.s1 p.s2
      exact ⟨by rw [v1, ← s1]; lia, n1⟩
    · cases h
  · split at h
    · next h4 =>
      have hn : n.toNat = 4 := by rw [eq_of_beq h4]; exact four_usize_toNat
      rw [hn] at hlt hge
      have hv := N.val_eight (N.n_le_of_val_lt hN 8 hlt)
      have hd6 := hd 6; have hd5 := hd 5
      have hd4 := hd 4; have hd3 := hd 3; have hd2 := hd 2; have hd1 := hd 1; have hd0 := hd 0
      dsimp only at h
      split at h
      · next hp1 =>
        cases Option.some.inj h
        have s1 := sqrt8_spec (getOr0 N 7) (getOr0 N 6) (getOr0 N 5) (getOr0 N 4)
          (getOr0 N 3) (getOr0 N 2) (getOr0 N 1) (getOr0 N 0)
          (by simp only [getOr0_toNat, seven_usize_toNat]; lia) hp1 (N := N.val) (by
            simp only [getOr0_toNat, seven_usize_toNat, six_usize_toNat, five_usize_toNat,
              four_usize_toNat, three_usize_toNat, two_usize_toNat, USize.toNat_one,
              USize.toNat_zero]; lia)
        generalize sqrt8 (getOr0 N 7) (getOr0 N 6) (getOr0 N 5) (getOr0 N 4) (getOr0 N 3)
          (getOr0 N 2) (getOr0 N 1) (getOr0 N 0) = p at s1 ⊢
        obtain ⟨v1, n1⟩ := val_ofWords4 p.s0 p.s1 p.s2 p.s3
        exact ⟨by rw [v1, ← s1]; lia, n1⟩
      · cases h
    · cases h

end Lean.Runtime.Big

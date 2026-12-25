module

public import Verif.Init.Data.Nat.Big.Basic

/-! Arithmetic modulo the transform primes: Montgomery reduction, the residue map to `Fin p`, and
the constants of the primes. -/

namespace Lean.Runtime.Big

open BigNat

/-! ## The residue map -/

/-- The residue of `x` modulo `p`. -/
@[expose] public def fp (p : Nat) [NeZero p] (x : Nat) : Fin p := Fin.ofNat p x

section
variable {p : Nat} [NeZero p]

@[simp] public theorem fp_val (x : Nat) : (fp p x).val = x % p := by simp [fp, Fin.val_ofNat]

public theorem fp_eq_iff (x y : Nat) : fp p x = fp p y ↔ x % p = y % p := by
  simp [Fin.ext_iff]

public theorem fp_add (x y : Nat) : fp p (x + y) = fp p x + fp p y := by
  apply Fin.ext; simp [Fin.val_add, Nat.add_mod]

public theorem fp_mul (x y : Nat) : fp p (x * y) = fp p x * fp p y := by
  apply Fin.ext; simp [Fin.val_mul, Nat.mul_mod]

public theorem fp_self : fp p p = 0 := by apply Fin.ext; simp

public theorem fp_zero : fp p 0 = 0 := by apply Fin.ext; simp

public theorem fp_one : fp p 1 = 1 := rfl

public theorem fp_sub (x y : Nat) (h : y ≤ x) : fp p (x - y) = fp p x - fp p y := by
  have : fp p x = fp p (x - y) + fp p y := by rw [← fp_add, Nat.sub_add_cancel h]
  rw [this]; grind

public theorem fp_add_mul_self (x k : Nat) : fp p (x + k * p) = fp p x := by
  rw [fp_add, fp_mul, fp_self]; grind

public theorem fp_mod (x : Nat) : fp p (x % p) = fp p x := by
  rw [fp_eq_iff, Nat.mod_mod]

public theorem fp_pow (x e : Nat) : fp p (x ^ e) = fp p x ^ e := by
  induction e with
  | zero => simp [fp_one]
  | succ e ih => rw [Nat.pow_succ, fp_mul, ih]; grind

public theorem fp_eq_of_lt {x y : Nat} (hx : x < p) (hy : y < p) (h : fp p x = fp p y) : x = y := by
  rw [fp_eq_iff, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h; exact h

end

/-! ## Word arithmetic -/

public theorem sub_mul_mod (x c p : Nat) (h : c * p ≤ x) : (x - c * p) % p = x % p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right]

public theorem toNat_red (q x : UInt64) :
    (red q x).toNat = if q.toNat ≤ x.toNat then x.toNat - q.toNat else x.toNat := by
  simp only [red]
  split
  · rename_i h
    rw [UInt64.toNat_sub_of_le _ _ h, ite_eq_left (UInt64.le_iff_toNat_le.mp h)]
  · rename_i h
    rw [ite_eq_right (fun h' => h (UInt64.le_iff_toNat_le.mpr h'))]

public theorem red_lt (q x : UInt64) (h : x.toNat < 2 * q.toNat) : (red q x).toNat < q.toNat := by
  rw [toNat_red]; split <;> lia

public theorem red_le (q x : UInt64) : (red q x).toNat ≤ x.toNat := by
  rw [toNat_red]; split <;> lia

public theorem fp_red {p : Nat} [NeZero p] (q x : UInt64) (hq : q.toNat = p) :
    fp p (red q x).toNat = fp p x.toNat := by
  rw [toNat_red]; split
  · rename_i h
    rw [fp_eq_iff, show q.toNat = 1 * p by lia, sub_mul_mod _ _ _ (by lia)]
  · rfl

public theorem fp_red2 {p : Nat} [NeZero p] (q x : UInt64) (hq : q.toNat = 2 * p) :
    fp p (red q x).toNat = fp p x.toNat := by
  rw [toNat_red]; split
  · rename_i h
    rw [fp_eq_iff, hq, sub_mul_mod _ _ _ (by lia)]
  · rfl

/-- Montgomery reduction: `(hi 2^64 + lo) 2^-64` modulo `p`, in `(0, 2p)`. -/
public theorem redc_spec (p pinv hi lo : UInt64) (hp : p.toNat < 2 ^ 62) (hp0 : 0 < p.toNat)
    (hinv : p.toNat * pinv.toNat % 2 ^ 64 = 1) (hhi : hi.toNat < p.toNat) :
    (redc p pinv hi lo).toNat < 2 * p.toNat ∧
      (redc p pinv hi lo).toNat * 2 ^ 64 + (lo * pinv).toNat * p.toNat = hi.toNat * 2 ^ 64 + lo.toNat + p.toNat * 2 ^ 64 := by
  simp only [redc]
  generalize hm : lo * pinv = m
  have hmp : m.toNat * p.toNat % 2 ^ 64 = lo.toNat := by
    rw [← hm, UInt64.toNat_mul, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, Nat.mul_comm pinv.toNat,
      hinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt lo.toNat_lt]
  have hmh := UInt64.toNat_mulHi m p
  have hml : m.toNat * p.toNat = (m.toNat * p.toNat / 2 ^ 64) * 2 ^ 64 + lo.toNat := by
    rw [← hmp]; have := Nat.div_add_mod (m.toNat * p.toNat) (2 ^ 64); lia
  have hmlt : m.toNat * p.toNat / 2 ^ 64 < p.toNat := by
    have := m.toNat_lt
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this hp0) (Nat.le_of_eq (Nat.mul_comm _ _))
  generalize m.toNat * p.toNat / 2 ^ 64 = h at hmh hml hmlt
  have e1 : (hi - m.mulHi p + p).toNat = hi.toNat + p.toNat - h := by
    rw [UInt64.toNat_add, UInt64.toNat_sub, hmh]
    have := hi.toNat_lt
    lia
  rw [e1]
  refine ⟨by lia, ?_⟩
  rw [hml]
  have : h ≤ hi.toNat + p.toNat := by lia
  rw [Nat.sub_mul, Nat.add_mul]
  have : h * 2 ^ 64 ≤ hi.toNat * 2 ^ 64 + p.toNat * 2 ^ 64 := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ this
  lia

/-- The Montgomery product. -/
public theorem mont_eq_redc (p pinv a b : UInt64) : mont p pinv a b = redc p pinv (a.mulHi b) (a * b) := rfl

public theorem mulHi_lt (a b p : UInt64) (h : a.toNat * b.toNat < 2 ^ 64 * p.toNat) :
    (a.mulHi b).toNat < p.toNat := by
  rw [UInt64.toNat_mulHi, Nat.div_lt_iff_lt_mul (by decide)]; lia

public theorem mulHi_lo (a b : UInt64) :
    (a.mulHi b).toNat * 2 ^ 64 + (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mulHi, UInt64.toNat_mul]; have := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64); lia

/-! ## Montgomery arithmetic in `Fin p` -/

/-- The facts about a prime that the transforms use. -/
public structure NttPrime (p pinv : UInt64) : Prop where
  lt : p.toNat < 2 ^ 62
  pos : 2 < p.toNat
  inv : p.toNat * pinv.toNat % 2 ^ 64 = 1

section
variable {p pinv : UInt64} (hP : NttPrime p pinv)
include hP

public theorem NttPrime.redc_lt (hi lo : UInt64) (hhi : hi.toNat < p.toNat) :
    (redc p pinv hi lo).toNat < 2 * p.toNat :=
  (redc_spec p pinv hi lo hP.lt (by have := hP.pos; lia) hP.inv hhi).1

public theorem NttPrime.fp_redc [NeZero p.toNat] (hi lo : UInt64) (hhi : hi.toNat < p.toNat) :
    fp p.toNat (redc p pinv hi lo).toNat * fp p.toNat (2 ^ 64) =
      fp p.toNat (hi.toNat * 2 ^ 64 + lo.toNat) := by
  have := (redc_spec p pinv hi lo hP.lt (by have := hP.pos; lia) hP.inv hhi).2
  have h := congrArg (fp p.toNat) this
  simp only [fp_add, fp_mul, fp_self] at h ⊢
  grind

public theorem NttPrime.mont_lt (a b : UInt64) (hab : a.toNat * b.toNat < 2 ^ 64 * p.toNat) :
    (mont p pinv a b).toNat < 2 * p.toNat := by
  rw [mont_eq_redc]; exact hP.redc_lt _ _ (mulHi_lt a b p hab)

public theorem NttPrime.fp_mont [NeZero p.toNat] (a b : UInt64) (hab : a.toNat * b.toNat < 2 ^ 64 * p.toNat) :
    fp p.toNat (mont p pinv a b).toNat * fp p.toNat (2 ^ 64) = fp p.toNat a.toNat * fp p.toNat b.toNat := by
  rw [mont_eq_redc, hP.fp_redc _ _ (mulHi_lt a b p hab), mulHi_lo, fp_mul]

end

end Lean.Runtime.Big

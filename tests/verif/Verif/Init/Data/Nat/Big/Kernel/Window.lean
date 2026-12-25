module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
public import Verif.Init.Data.Nat.Big.Kernel.Slice

/-! Digit windows: the value `c.valFrom o l` of the digits `c[o, o + l)`, and how `set` and
`copyWin` change it. -/

namespace Lean.Runtime.Big

open BigNat

public theorem BigNat.valFrom_add (a : BigNat) (q i j : Nat) :
    a.valFrom q (i + j) = a.valFrom q i + 2 ^ (64 * i) * a.valFrom (q + i) j := by
  induction j with
  | zero => simp [BigNat.valFrom]
  | succ j ih =>
    rw [show i + (j + 1) = (i + j) + 1 by lia, BigNat.valFrom, ih, BigNat.valFrom,
      show q + (i + j) = q + i + j by lia, show 64 * (i + j) = 64 * i + 64 * j by lia,
      Nat.pow_add]
    generalize (2 : Nat) ^ (64 * i) = Y; generalize (2 : Nat) ^ (64 * j) = Z
    grind

public theorem BigNat.valFrom_succ' (a : BigNat) (q i : Nat) :
    a.valFrom q (i + 1) = a.digit q + 2 ^ 64 * a.valFrom (q + 1) i := by
  rw [Nat.add_comm i 1, a.valFrom_add q 1 i]
  simp [BigNat.valFrom]

public theorem BigNat.valFrom_congr {a b : BigNat} {q r i : Nat}
    (h : ∀ j, j < i → a.digit (q + j) = b.digit (r + j)) : a.valFrom q i = b.valFrom r i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [BigNat.valFrom, BigNat.valFrom, ih (fun j hj => h j (by lia)), h i (by lia)]

public theorem BigNat.valFrom_set_out (c : BigNat) (p : USize) (h) (v : UInt64) (q i : Nat)
    (hp : p.toNat < q ∨ q + i ≤ p.toNat) : (c.set p h v).valFrom q i = c.valFrom q i :=
  BigNat.valFrom_congr fun j hj => by rw [BigNat.digit_set, ite_eq_right (by lia)]

public theorem BigNat.valFrom_set_in (c : BigNat) (p : USize) (h) (v : UInt64) (q i : Nat)
    (hp : q ≤ p.toNat ∧ p.toNat < q + i) :
    (c.set p h v).valFrom q i + c.digit p.toNat * 2 ^ (64 * (p.toNat - q)) =
      c.valFrom q i + v.toNat * 2 ^ (64 * (p.toNat - q)) := by
  obtain ⟨r, hr⟩ : ∃ r, i = (p.toNat - q) + (r + 1) := ⟨i - (p.toNat - q) - 1, by lia⟩
  subst hr
  rw [c.valFrom_add q (p.toNat - q) (r + 1), (c.set p h v).valFrom_add q (p.toNat - q) (r + 1),
    c.valFrom_set_out p h v q (p.toNat - q) (by lia), BigNat.valFrom_succ', BigNat.valFrom_succ',
    c.valFrom_set_out p h v _ r (by lia), BigNat.digit_set,
    show q + (p.toNat - q) = p.toNat by lia, ite_eq_left rfl]
  rw [Nat.mul_add, Nat.mul_add]
  generalize (2 : Nat) ^ (64 * (p.toNat - q)) = Y
  grind

/-- Writing the digit just above a window extends it. -/
public theorem BigNat.valFrom_set_top (c : BigNat) (p : USize) (h) (v : UInt64) (q i : Nat)
    (hp : p.toNat = q + i) :
    (c.set p h v).valFrom q (i + 1) = c.valFrom q i + v.toNat * 2 ^ (64 * i) := by
  rw [BigNat.valFrom, c.valFrom_set_out p h v q i (by lia), BigNat.digit_set,
    ite_eq_left (by lia)]

public theorem BigNat.valFrom_zeros (k : USize) (h) (q i : Nat) : (zeros k h).valFrom q i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [BigNat.valFrom, ih, BigNat.digit_zeros]; simp

public theorem BigNat.val_eq_valFrom (a : BigNat) : a.val = a.valFrom 0 a.n := by
  rw [BigNat.valFrom_zero]; rfl

public theorem BigNat.valFrom_of_n_le (a : BigNat) (q i : Nat) (h : a.n ≤ q + i) :
    a.valFrom 0 (q + i) = a.val := by
  rw [BigNat.valFrom_zero, BigNat.valUpTo_of_n_le _ _ h]

/-- The digits of `c` outside `[o, o + l)` are those of `c₀`. -/
@[expose] public def Frame (c₀ c : BigNat) (o l : Nat) : Prop :=
  ∀ j, j < o ∨ o + l ≤ j → c.digit j = c₀.digit j

public theorem Frame.refl (c : BigNat) (o l : Nat) : Frame c c o l := fun _ _ => rfl

public theorem Frame.trans {c₀ c₁ c₂ : BigNat} {o l o' l' : Nat} (h1 : Frame c₀ c₁ o l)
    (h2 : Frame c₁ c₂ o' l') (h : o ≤ o' ∧ o' + l' ≤ o + l) : Frame c₀ c₂ o l :=
  fun j hj => (h2 j (by lia)).trans (h1 j hj)

public theorem Frame.mono {c₀ c : BigNat} {o l o' l' : Nat} (h1 : Frame c₀ c o l)
    (h : o' ≤ o ∧ o + l ≤ o' + l') : Frame c₀ c o' l' :=
  fun j hj => h1 j (by lia)

public theorem Frame.set (c : BigNat) (p : USize) (h) (v : UInt64) (o l : Nat)
    (hp : o ≤ p.toNat ∧ p.toNat < o + l) : Frame c (c.set p h v) o l :=
  fun j hj => by rw [BigNat.digit_set, ite_eq_right (by lia)]

/-- A frame leaves the windows outside it unchanged. -/
public theorem Frame.valFrom {c₀ c : BigNat} {o l : Nat} (h : Frame c₀ c o l) (q i : Nat)
    (hq : q + i ≤ o ∨ o + l ≤ q) : c.valFrom q i = c₀.valFrom q i :=
  BigNat.valFrom_congr fun j hj => h (q + j) (by lia)

public theorem digit_copyWin (c : BigNat) (co : USize) (s : BigNat) (so n : USize) (hs hc)
    (j : Nat) : (copyWin c co s so n hs hc).digit j =
      if co.toNat ≤ j ∧ j < co.toNat + n.toNat then s.digit (so.toNat + (j - co.toNat))
      else c.digit j := by
  have := maxBytes_lt; have := s.n_le; have := c.n_le; have := s.n_mul_eight_le
  have := c.n_mul_eight_le
  have e1 := shiftLeft_toNat so (by lia)
  have e2 := shiftLeft_toNat co (by lia)
  have e3 := shiftLeft_toNat n (by lia)
  have hn := n_copyWin c co s so n hs hc
  by_cases hj : j < c.n
  case neg =>
    rw [ite_eq_right (by lia)]
    simp only [BigNat.digit, hn, hj, ↓reduceIte]
  simp only [BigNat.digit, hn, hj, ↓reduceIte]
  simp only [copyWin, ByteArray.readU64]
  simp (disch := first | lia | (rw [e1, e3]; lia) | (rw [e2, e3]; lia)) only
    [ByteArray.getElem!_copySlice, e1, e2, e3]
  by_cases hw : co.toNat ≤ j ∧ j < co.toNat + n.toNat
  · rw [ite_eq_left hw, ite_eq_left (show so.toNat + (j - co.toNat) < s.n by lia)]
    have h8 : ∀ t, t < 8 → (co.toNat * 8 ≤ j * 8 + t ∧ j * 8 + t < co.toNat * 8 + n.toNat * 8) := by
      intro t ht; lia
    have h80 : co.toNat * 8 ≤ j * 8 ∧ j * 8 < co.toNat * 8 + n.toNat * 8 := by lia
    simp only [h80, h8 1 (by lia), h8 2 (by lia), h8 3 (by lia),
      h8 4 (by lia), h8 5 (by lia), h8 6 (by lia), h8 7 (by lia), and_self, ↓reduceIte]
    have h9 : ∀ t, t < 8 → so.toNat * 8 + (j * 8 + t - co.toNat * 8) =
        (so.toNat + (j - co.toNat)) * 8 + t := by intro t ht; lia
    have h0 : so.toNat * 8 + (j * 8 - co.toNat * 8) = (so.toNat + (j - co.toNat)) * 8 := by lia
    rw [h0, h9 1 (by lia), h9 2 (by lia), h9 3 (by lia), h9 4 (by lia), h9 5 (by lia),
      h9 6 (by lia), h9 7 (by lia)]
  · rw [ite_eq_right hw]
    have h8 : ∀ t, t < 8 → ¬ (co.toNat * 8 ≤ j * 8 + t ∧ j * 8 + t < co.toNat * 8 + n.toNat * 8) := by
      intro t ht; lia
    have h80 : ¬ (co.toNat * 8 ≤ j * 8 ∧ j * 8 < co.toNat * 8 + n.toNat * 8) := by lia
    simp only [h80, h8 1 (by lia), h8 2 (by lia), h8 3 (by lia),
      h8 4 (by lia), h8 5 (by lia), h8 6 (by lia), h8 7 (by lia), ↓reduceIte]

public theorem copyWin_spec (c : BigNat) (co : USize) (s : BigNat) (so n : USize) (hs hc) :
    (copyWin c co s so n hs hc).valFrom co.toNat n.toNat = s.valFrom so.toNat n.toNat ∧
      Frame c (copyWin c co s so n hs hc) co.toNat n.toNat := by
  refine ⟨BigNat.valFrom_congr fun j hj => ?_, fun j hj => ?_⟩
  · rw [digit_copyWin, ite_eq_left (by lia), Nat.add_sub_cancel_left]
  · rw [digit_copyWin, ite_eq_right (by lia)]

public theorem zeroWin_spec (c : BigNat) (co n : USize) (hc) :
    (zeroWin c co n hc).valFrom co.toNat n.toNat = 0 ∧ Frame c (zeroWin c co n hc) co.toNat n.toNat := by
  have := copyWin_spec c co (zeros n (by have := c.n_le; lia)) 0 n (by simp) hc
  simp only [zeroWin]
  exact ⟨this.1.trans (BigNat.valFrom_zeros _ _ _ _), this.2⟩

end Lean.Runtime.Big

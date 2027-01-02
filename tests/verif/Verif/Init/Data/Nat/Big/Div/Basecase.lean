module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Basic
public import Verif.Init.Data.Nat.Big.Word

/-! Correctness of long division (Knuth's algorithm D). -/

namespace Lean.Runtime.Big

/-! ## Digit loops -/

/-- One digit of `submul1Loop`: `q y + k + d = x + 2^64 k'` for the stored digit `d` and the new
carry `k'`, which does not wrap. -/
public theorem submul1_step (q y k x : UInt64) :
    q.toNat * y.toNat + k.toNat + (x - (mulAdd q y 0 k).1).toNat =
      x.toNat + ((mulAdd q y 0 k).2 + if x < (mulAdd q y 0 k).1 then 1 else 0).toNat * 2 ^ 64 := by
  have h1 := toNat_mulAdd_fst q y 0 k
  have h2 := toNat_mulAdd_snd q y 0 k
  have hqy : q.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by have := q.toNat_lt; lia) (by have := y.toNat_lt; lia)
  have := x.toNat_lt; have := k.toNat_lt
  generalize (mulAdd q y 0 k).1 = p1 at *
  generalize (mulAdd q y 0 k).2 = p2 at *
  simp only [UInt64.toNat_zero, Nat.add_zero] at h1 h2
  generalize q.toNat * y.toNat = P at *
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_sub, toNat_ite_01, two_pow_64] at *
  split <;> (try simp only [UInt64.toNat_ofNat']) <;> lia

public theorem submul1Loop_spec (q : UInt64) (v : BigNat) (n : USize) (hn) (off i : USize) (k : UInt64)
    (u : BigNat) (hu hi) (Z₀ : Nat)
    (hinv : u.valUpTo (off.toNat + n.toNat + 1) + q.toNat * v.valUpTo i.toNat * 2 ^ (64 * off.toNat) =
      Z₀ + k.toNat * 2 ^ (64 * (off.toNat + i.toNat))) :
    ∃ k' : Nat, k' < 2 ∧
      (submul1Loop q v n hn off i k u hu hi).valUpTo (off.toNat + n.toNat + 1) +
          q.toNat * v.valUpTo n.toNat * 2 ^ (64 * off.toNat) =
        Z₀ + k' * 2 ^ (64 * (off.toNat + n.toNat + 1)) := by
  fun_induction submul1Loop q v n hn off i k u hu hi with
  | case1 i k u hu hi hon h hi' hoi p x ih =>
    have hga : x.toNat = u.digit (off.toNat + i.toNat) := by
      simp only [x]; rw [BigNat.get_toNat, hoi]
    have hgv : (v.get i (by lia)).toNat = v.digit i.toNat := BigNat.get_toNat _ _ _
    have hs := submul1_step q (v.get i (by lia)) k x
    rw [hgv] at hs
    apply ih
    simp only [dite_eq_ite]
    have hset := u.valUpTo_set' (off + i) (by lia) (x - p.1) (off.toNat + n.toNat + 1) _ hoi
      (by lia)
    have hv1 : v.valUpTo (i.toNat + 1) = v.valUpTo i.toNat + v.digit i.toNat * 2 ^ (64 * i.toNat) := rfl
    rw [toNat_succ_of_lt h, hv1, show 64 * (off.toNat + (i.toNat + 1)) =
      64 * off.toNat + 64 * i.toNat + 64 by lia, Nat.pow_add, Nat.pow_add]
    rw [show 64 * (off.toNat + i.toNat) = 64 * off.toNat + 64 * i.toNat by lia, Nat.pow_add]
      at hinv hset
    rw [hga] at hs
    generalize (2 : Nat) ^ (64 * off.toNat) = Y at *
    generalize (2 : Nat) ^ (64 * i.toNat) = X at *
    have h1 := congrArg (· * (Y * X)) hs
    simp only [Nat.add_mul] at h1
    simp only [p] at hset ⊢
    generalize (x - (mulAdd q (v.get i (by lia)) 0 k).1).toNat = nd at *
    generalize ((mulAdd q (v.get i (by lia)) 0 k).2 + if x < (mulAdd q (v.get i (by lia)) 0 k).1 then 1 else 0).toNat = K at *
    generalize u.digit (off.toNat + i.toNat) = D at *
    generalize v.digit i.toNat = d at *
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at *
    lia
  | case2 i k u hu hi hon h =>
    have hle := not_lt_toNat h
    have hx := (u.get (off + n) (by lia)).toNat_lt
    have hga : (u.get (off + n) (by lia)).toNat = u.digit (off.toNat + n.toNat) := by
      rw [BigNat.get_toNat, hon]
    have hset := u.valUpTo_set' (off + n) (by lia) (u.get (off + n) (by lia) - k)
      (off.toNat + n.toNat + 1) _ hon (by lia)
    rw [show i.toNat = n.toNat by lia] at hinv
    have hk := k.toNat_lt
    refine ⟨if (u.get (off + n) (by lia)).toNat < k.toNat then 1 else 0, by split <;> lia, ?_⟩
    rw [show 64 * (off.toNat + n.toNat + 1) = 64 * (off.toNat + n.toNat) + 64 by lia, Nat.pow_add]
    have hsub : (u.get (off + n) (by lia) - k).toNat =
        (u.get (off + n) (by lia)).toNat + (if (u.get (off + n) (by lia)).toNat < k.toNat then 1 else 0)
          * 2 ^ 64 - k.toNat := by
      rw [UInt64.toNat_sub]; split <;> lia
    rw [hsub, hga] at hset
    rw [hga]
    generalize (2 : Nat) ^ (64 * (off.toNat + n.toNat)) = X at *
    generalize u.digit (off.toNat + n.toNat) = D at *
    generalize (u.set (off + n) _ (u.get (off + n) _ - k)).valUpTo (off.toNat + n.toNat + 1) = S at *
    split <;> rename_i hc
    · simp only [hc, ite_true, Nat.one_mul] at hset ⊢
      rw [Nat.sub_mul, Nat.add_mul] at hset
      have : k.toNat * X ≤ D * X + 2 ^ 64 * X := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by lia)
      rw [Nat.mul_comm X]
      lia
    · simp only [hc, ite_false, Nat.zero_mul, Nat.add_zero] at hset ⊢
      rw [Nat.sub_mul] at hset
      have : k.toNat * X ≤ D * X := Nat.mul_le_mul_right _ (by lia)
      lia

public theorem submul1Loop_frame (q : UInt64) (v : BigNat) (n : USize) (hn) (off i : USize) (k : UInt64)
    (u : BigNat) (hu hi) (p : Nat) (hp : p < off.toNat + i.toNat ∨ off.toNat + n.toNat + 1 ≤ p) :
    (submul1Loop q v n hn off i k u hu hi).digit p = u.digit p := by
  fun_induction submul1Loop q v n hn off i k u hu hi with
  | case1 i k u hu hi hon h hi' hoi pr x ih =>
    have := toNat_succ_of_lt h
    simp only [dite_eq_ite] at ih
    rw [ih (by lia), BigNat.digit_set, ite_eq_right (by rw [hoi]; lia)]
  | case2 i k u hu hi hon h =>
    have hle := not_lt_toNat h
    rw [BigNat.digit_set, ite_eq_right (by rw [hon]; lia)]

public theorem addInPlace_spec (v : BigNat) (len off : USize) (i : USize) (k : UInt64) (u : BigNat) (hu hi)
    (hk : k.toNat < 2) (Z₀ L T : Nat) (hL : L = len.toNat) (hT : T = off.toNat + len.toNat)
    (hinv : u.valUpTo T + k.toNat * 2 ^ (64 * (off.toNat + i.toNat)) =
      Z₀ + v.valUpTo i.toNat * 2 ^ (64 * off.toNat)) :
    ∃ k' : Nat, k' < 2 ∧
      (addInPlace v len off i k u hu hi).valUpTo T + k' * 2 ^ (64 * T) =
        Z₀ + v.valUpTo L * 2 ^ (64 * off.toNat) := by
  subst hL hT
  fun_induction addInPlace v len off i k u hu hi with
  | case1 i k u hu hi h hi' hoi p ih =>
    have hga : (u.get (off + i) (by lia)).toNat = u.digit (off.toNat + i.toNat) := by
      rw [BigNat.get_toNat, hoi]
    have hgv : (getOr0 v i).toNat = v.digit i.toNat := getOr0_toNat v i
    obtain ⟨hs1, hs2⟩ := addc_spec (getOr0 v i) (u.get (off + i) (by lia)) k hk
    have hp : addc (getOr0 v i) (u.get (off + i) (by lia)) k = p := rfl
    rw [hp] at hs1 hs2
    simp only [hga, hgv] at hs1
    apply ih hs2
    have hset := u.valUpTo_set' (off + i) (by lia) p.1 (off.toNat + len.toNat) _ hoi
      (by lia)
    rw [toNat_succ_of_lt h, BigNat.valUpTo, show 64 * (off.toNat + (i.toNat + 1)) =
      64 * off.toNat + 64 * i.toNat + 64 by lia, Nat.pow_add, Nat.pow_add]
    rw [show 64 * (off.toNat + i.toNat) = 64 * off.toNat + 64 * i.toNat by lia, Nat.pow_add]
      at hinv hset
    generalize (2 : Nat) ^ (64 * off.toNat) = Y at *
    generalize (2 : Nat) ^ (64 * i.toNat) = X at *
    have h1 := congrArg (· * (Y * X)) hs1
    simp only [Nat.add_mul] at h1
    grind
  | case2 i k u hu hi h =>
    have hle := not_lt_toNat h
    rw [show i.toNat = len.toNat by lia] at hinv
    exact ⟨k.toNat, hk, hinv⟩

public theorem addInPlace_frame (v : BigNat) (len off : USize) (i : USize) (k : UInt64) (u : BigNat) (hu hi)
    (p : Nat) (hp : p < off.toNat + i.toNat ∨ off.toNat + len.toNat ≤ p) :
    (addInPlace v len off i k u hu hi).digit p = u.digit p := by
  fun_induction addInPlace v len off i k u hu hi with
  | case1 i k u hu hi h hi' hoi pr ih =>
    have := toNat_succ_of_lt h
    rw [ih (by lia), BigNat.digit_set, ite_eq_right (by rw [hoi]; lia)]
  | case2 => rfl

/-! ## The main loop -/

public theorem base_pow (k : Nat) : base ^ k = 2 ^ (64 * k) := by rw [Nat.pow_mul]

public theorem BigNat.valUpTo_succ_div (a : BigNat) (m : Nat) : a.valUpTo (m + 1) / 2 ^ (64 * m) = a.digit m := by
  rw [BigNat.valUpTo, Nat.add_comm, Nat.mul_comm (a.digit m), Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (a.valUpTo_lt m), Nat.add_zero]

/--
After subtracting `qh * V` from the window `W` (with `W / V ≤ qh ≤ W / V + 1`), either nothing
borrowed and `qh` is exact, or the subtraction borrowed, `qh` is one too big, and the top digit of
the window is nonzero. `P = 2^(64 j)` scales the window, `Bn = 2^(64 n)`.
-/
public theorem divN_arith (Lo P W V qh k Z1 Bn : Nat) (hP : 0 < P) (hLo : Lo < P) (hV : 0 < V)
    (hVB : V < Bn) (hq1 : W / V ≤ qh) (hq2 : qh ≤ W / V + 1) (hk : k < 2)
    (h6 : Z1 + qh * V * P = Lo + P * W + k * (P * Bn * 2 ^ 64)) (hZ1 : Z1 < P * Bn * 2 ^ 64) :
    (k = 0 ∧ qh = W / V ∧ Z1 = Lo + P * (W % V) ∧ Z1 < P * Bn) ∨
      (k = 1 ∧ qh = W / V + 1 ∧ Z1 + V * P = Lo + P * (W % V) + P * Bn * 2 ^ 64 ∧ P * Bn ≤ Z1) := by
  have hW := Nat.div_add_mod W V
  have hr := Nat.mod_lt W hV
  have hPr : P * (W % V) + P ≤ P * V := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr
  have hPV : P * V + P ≤ P * Bn := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hVB
  have hBig : P * Bn * 2 ^ 64 = P * Bn + P * Bn * (2 ^ 64 - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    have : P * Bn ≤ P * Bn * 2 ^ 64 := Nat.le_mul_of_pos_right _ (by simp)
    lia
  have hBig2 : P * Bn ≤ P * Bn * (2 ^ 64 - 1) := Nat.le_mul_of_pos_right _ (by simp)
  have e1 : P * W = W / V * V * P + P * (W % V) := by
    conv => lhs; rw [← hW]
    rw [Nat.mul_add, Nat.mul_comm V, Nat.mul_comm P (W / V * V)]
  have hVP : V * P = P * V := Nat.mul_comm _ _
  rw [e1] at h6
  rcases (show qh = W / V ∨ qh = W / V + 1 by lia) with hq | hq <;> subst hq
  · left
    have hk0 : k = 0 := by
      rcases (show k = 0 ∨ k = 1 by lia) with h | h
      · exact h
      · subst h; lia
    subst hk0
    refine ⟨rfl, rfl, by lia, by lia⟩
  · have e2 : (W / V + 1) * V * P = W / V * V * P + V * P := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    rw [e2] at h6
    right
    have hk1 : k = 1 := by
      rcases (show k = 0 ∨ k = 1 by lia) with h | h
      · subst h; lia
      · exact h
    subst hk1
    refine ⟨rfl, rfl, by lia, by lia⟩

/-- The value of the `N ≥ 2` low digits of `v` by its top two digits; positive if the top one is. -/
public theorem valUpTo_top2_spec (v : BigNat) (N : Nat) (hN : 2 ≤ N) (d1 d2 : UInt64)
    (hd1 : d1.toNat = v.digit (N - 1)) (hd2 : d2.toNat = v.digit (N - 2)) (hv1 : 0 < d1.toNat) :
    v.valUpTo N = (d1.toNat * base + d2.toNat) * base ^ (N - 2) + v.valUpTo (N - 2) ∧
      0 < v.valUpTo N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by lia⟩
  rw [show m + 2 - 1 = m + 1 by lia] at hd1
  rw [Nat.add_sub_cancel] at hd2 ⊢
  have hdec : v.valUpTo (m + 2) = (d1.toNat * base + d2.toNat) * base ^ m + v.valUpTo m := by
    simp only [BigNat.valUpTo, ← base_pow, Nat.pow_succ, hd1, hd2]
    generalize base ^ m = X
    grind
  refine ⟨hdec, ?_⟩
  rw [hdec]
  have h1 : 0 < d1.toNat * base + d2.toNat :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hv1 (show 0 < base by decide)) (Nat.le_add_right _ _)
  exact Nat.lt_of_lt_of_le (Nat.mul_pos h1 (Nat.pow_pos (show 0 < base by decide)))
    (Nat.le_add_right _ _)

public theorem BigNat.valFrom_top3 (a : BigNat) (q r : Nat) (hr : 2 ≤ r) :
    a.valFrom q (r + 1) = (a.digit (q + r) * base + a.digit (q + r - 1)) * base ^ (r - 2 + 1) +
      a.digit (q + r - 2) * base ^ (r - 2) + a.valFrom q (r - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by lia⟩
  rw [show q + (m + 2) - 1 = q + m + 1 by lia, show q + (m + 2) - 2 = q + m by lia,
    show q + (m + 2) = q + m + 2 by lia, Nat.add_sub_cancel, show m + 2 + 1 = m + 1 + 1 + 1 by lia]
  simp only [BigNat.valFrom, ← base_pow, Nat.pow_succ]
  rw [show q + (m + 1 + 1) = q + m + 2 by lia, show q + (m + 1) = q + m + 1 by lia]
  generalize base ^ m = X
  grind

/--
Subtracting `qh V` from the window `W` of `n + 1` digits of `u` at `j`, for
`W / V ≤ qh ≤ W / V + 1`: the top digit and the cases of `divN_arith` for the result `u1`.
-/
public theorem submul1_window (qh : UInt64) (v : BigNat) (n : USize) (hnv : n.toNat ≤ v.n)
    (j : USize) (u u1 : BigNat) (hu : j.toNat + n.toNat < u.n)
    (hu1 : u1 = submul1Loop qh v n hnv j 0 0 u hu (by simp)) (V W : Nat)
    (hV : V = v.valUpTo n.toNat) (hVpos : 0 < V) (hVlt : V < 2 ^ (64 * n.toNat))
    (hsplit : u.valUpTo (j.toNat + n.toNat + 1) = u.valUpTo j.toNat + 2 ^ (64 * j.toNat) * W)
    (hq1 : W / V ≤ qh.toNat) (hq2 : qh.toNat ≤ W / V + 1)
    (huz : ∀ p, j.toNat + n.toNat + 1 ≤ p → u.digit p = 0) :
    (∀ p, j.toNat + n.toNat + 1 ≤ p → u1.digit p = 0) ∧
      u1.digit (j.toNat + n.toNat) =
        u1.valUpTo (j.toNat + n.toNat + 1) / (2 ^ (64 * j.toNat) * 2 ^ (64 * n.toNat)) ∧
      ((qh.toNat = W / V ∧
          u1.valUpTo (j.toNat + n.toNat + 1) = u.valUpTo j.toNat + 2 ^ (64 * j.toNat) * (W % V) ∧
          u1.valUpTo (j.toNat + n.toNat + 1) < 2 ^ (64 * j.toNat) * 2 ^ (64 * n.toNat)) ∨
        (qh.toNat = W / V + 1 ∧
          u1.valUpTo (j.toNat + n.toNat + 1) + V * 2 ^ (64 * j.toNat) = u.valUpTo j.toNat +
            2 ^ (64 * j.toNat) * (W % V) + 2 ^ (64 * j.toNat) * 2 ^ (64 * n.toNat) * 2 ^ 64 ∧
          2 ^ (64 * j.toNat) * 2 ^ (64 * n.toNat) ≤ u1.valUpTo (j.toNat + n.toNat + 1))) := by
  have hsub : ∃ k' : Nat, k' < 2 ∧
      u1.valUpTo (j.toNat + n.toNat + 1) + qh.toNat * V * 2 ^ (64 * j.toNat) =
        u.valUpTo (j.toNat + n.toNat + 1) + k' * 2 ^ (64 * (j.toNat + n.toNat + 1)) := by
    rw [hV, hu1]
    exact submul1Loop_spec qh v n hnv j 0 0 u _ _ _ (by simp [BigNat.valUpTo])
  obtain ⟨k, hk, hsub⟩ := hsub
  have hZ1lt := u1.valUpTo_lt (j.toNat + n.toNat + 1)
  rw [show 64 * (j.toNat + n.toNat + 1) = 64 * j.toNat + 64 * n.toNat + 64 by lia, Nat.pow_add,
    Nat.pow_add] at hZ1lt hsub
  refine ⟨fun p hp => ?_, by rw [← Nat.pow_add, ← Nat.mul_add, BigNat.valUpTo_succ_div], ?_⟩
  · rw [hu1, submul1Loop_frame qh v n hnv j 0 0 u _ _ p (Or.inr (by lia))]
    exact huz p (by lia)
  · rcases divN_arith (u.valUpTo j.toNat) (2 ^ (64 * j.toNat)) W V qh.toNat k _ (2 ^ (64 * n.toNat))
        (Nat.two_pow_pos _) (u.valUpTo_lt _) hVpos hVlt hq1 hq2 hk (by rw [← hsplit]; exact hsub)
        hZ1lt with ⟨-, h1, h2, h3⟩ | ⟨-, h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩

/-- Adding `V` back to the window of `n + 1` digits at `j` after `divNLoop` borrowed. -/
public theorem addBack1_spec (v : BigNat) (n j : USize) (u1 : BigNat)
    (hn1 : (n + 1).toNat = n.toNat + 1) (hu1 : j.toNat + (n + 1).toNat ≤ u1.n) (V R : Nat)
    (hV : V = v.valUpTo n.toNat) (hvz : v.digit n.toNat = 0)
    (hZ1 : u1.valUpTo (j.toNat + n.toNat + 1) + V * 2 ^ (64 * j.toNat) =
      R + 2 ^ (64 * j.toNat) * 2 ^ (64 * n.toNat) * 2 ^ 64) :
    (addInPlace v (n + 1) j 0 0 u1 hu1 (by simp)).valUpTo (j.toNat + n.toNat + 1) = R ∧
      ∀ p, j.toNat + n.toNat + 1 ≤ p →
        (addInPlace v (n + 1) j 0 0 u1 hu1 (by simp)).digit p = u1.digit p := by
  have hadd : ∃ k' : Nat, k' < 2 ∧
      (addInPlace v (n + 1) j 0 0 u1 hu1 (by simp)).valUpTo
          (j.toNat + n.toNat + 1) + k' * 2 ^ (64 * (j.toNat + n.toNat + 1)) =
        u1.valUpTo (j.toNat + n.toNat + 1) + v.valUpTo (n.toNat + 1) * 2 ^ (64 * j.toNat) :=
    addInPlace_spec v (n + 1) j 0 0 u1 _ _ (by simp) _ _ _ (by rw [hn1]) (by rw [hn1]; lia)
      (by simp [BigNat.valUpTo])
  obtain ⟨k', hk', hadd⟩ := hadd
  have hv1 : v.valUpTo (n.toNat + 1) = V := by
    rw [BigNat.valUpTo, hvz, Nat.zero_mul, Nat.add_zero, hV]
  rw [hv1, show 64 * (j.toNat + n.toNat + 1) = 64 * j.toNat + 64 * n.toNat + 64 by lia,
    Nat.pow_add, Nat.pow_add] at hadd
  have hZ2lt := (addInPlace v (n + 1) j 0 0 u1 hu1 (by simp)).valUpTo_lt (j.toNat + n.toNat + 1)
  rw [show 64 * (j.toNat + n.toNat + 1) = 64 * j.toNat + 64 * n.toNat + 64 by lia, Nat.pow_add,
    Nat.pow_add] at hZ2lt
  have hk'1 : k' = 1 := by
    rcases (show k' = 0 ∨ k' = 1 by lia) with h | h
    · subst h; lia
    · exact h
  subst hk'1
  exact ⟨by lia, fun p hp => addInPlace_frame v (n + 1) j 0 0 u1 _ _ p (Or.inr (by rw [hn1]; lia))⟩

/-- The next state of `divNLoop` after an exact one-digit step at `j`. -/
public theorem next1_spec (q u u' : BigNat) (j : USize) (hq : j.toNat < q.n) (N V W U₀ : Nat)
    (d : UInt64) (hVpos : 0 < V) (hVlt : V < 2 ^ (64 * N))
    (hinv : U₀ = q.val * V + u.val) (hZ : u.val = u.valUpTo j.toNat + 2 ^ (64 * j.toNat) * W)
    (hqz : ∀ p, p < j.toNat + 1 → q.digit p = 0) (hd : d.toNat = W / V)
    (hu'n : j.toNat + N + 1 ≤ u'.n) (hz' : ∀ p, j.toNat + N + 1 ≤ p → u'.digit p = 0)
    (hZ' : u'.valUpTo (j.toNat + N + 1) = u.valUpTo j.toNat + 2 ^ (64 * j.toNat) * (W % V)) :
    U₀ = (q.set j hq d).val * V + u'.val ∧ u'.val < V * 2 ^ (64 * j.toNat) ∧
      (∀ p, j.toNat + N ≤ p → u'.digit p = 0) ∧ (∀ p, p < j.toNat → (q.set j hq d).digit p = 0) := by
  have hval : u'.val = u'.valUpTo (j.toNat + N + 1) := by
    rw [BigNat.val, BigNat.valUpTo_eq_of_zero u' (j.toNat + N + 1) u'.n hu'n (fun p hp _ => hz' p hp)]
  have hLo := u.valUpTo_lt j.toNat
  have hPr : 2 ^ (64 * j.toNat) * (W % V) + 2 ^ (64 * j.toNat) ≤ 2 ^ (64 * j.toNat) * V := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.mod_lt W hVpos)
  have hPV : 2 ^ (64 * j.toNat) * V ≤ 2 ^ (64 * j.toNat) * 2 ^ (64 * N) :=
    Nat.mul_le_mul_left _ (Nat.le_of_lt hVlt)
  rw [hval, hZ', BigNat.val_set_of_zero q j hq d (hqz _ (by lia)), hd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hinv, hZ]
    have hdm := Nat.div_add_mod W V
    generalize W / V = Wq at *
    generalize W % V = Wr at *
    subst hdm
    grind
  · rw [Nat.mul_comm V]; lia
  · intro p hp
    rcases Nat.lt_or_ge p (j.toNat + N + 1) with h | h
    · have hpe : p = j.toNat + N := by lia
      subst hpe
      have := u'.valUpTo_succ_div (j.toNat + N)
      rw [hZ', show 64 * (j.toNat + N) = 64 * j.toNat + 64 * N by lia, Nat.pow_add,
        Nat.div_eq_of_lt (by lia)] at this
      exact this.symm
    · exact hz' p h
  · intro p hp
    rw [BigNat.digit_set, ite_eq_right (by lia), hqz p (by lia)]

/-- `divNLoop` keeps the invariant of algorithm D from `j1` down to `lo`. -/
public theorem divNLoopTo_spec (v : BigNat) (n : USize) (hn2 hnv) (vtop vsec dinv : UInt64)
    (lo j1 : USize) (q u : BigNat) (hq hu) (dn1 dn2 : UInt64) (V U₀ : Nat)
    (hV : V = v.valUpTo n.toNat) (hvz : v.digit n.toNat = 0)
    (hd1 : dn1.toNat = v.digit (n.toNat - 1)) (hd2 : dn2.toNat = v.digit (n.toNat - 2))
    (hvtop : vtop = dn1) (hvsec : vsec = dn2) (hnorm : base ≤ 2 * dn1.toNat)
    (hlo : lo.toNat ≤ j1.toNat)
    (hinv : U₀ = q.val * V + u.val) (hlt : u.val < V * 2 ^ (64 * j1.toNat))
    (huz : ∀ p, j1.toNat + n.toNat ≤ p → u.digit p = 0)
    (hqz : ∀ p, p < j1.toNat → q.digit p = 0) :
    U₀ = (divNLoop v n hn2 hnv vtop vsec dinv lo j1 q u hq hu).1.val * V +
        (divNLoop v n hn2 hnv vtop vsec dinv lo j1 q u hq hu).2.val ∧
      (divNLoop v n hn2 hnv vtop vsec dinv lo j1 q u hq hu).2.val < V * 2 ^ (64 * lo.toNat) ∧
      (∀ p, lo.toNat + n.toNat ≤ p → (divNLoop v n hn2 hnv vtop vsec dinv lo j1 q u hq hu).2.digit p = 0) ∧
      (∀ p, p < lo.toNat → (divNLoop v n hn2 hnv vtop vsec dinv lo j1 q u hq hu).1.digit p = 0) := by
  subst vtop vsec
  have hVlt : V < 2 ^ (64 * n.toNat) := by rw [hV]; exact v.valUpTo_lt _
  have hdn1 : dn1.toNat < base := dn1.toNat_lt_size
  obtain ⟨hVdec, hVpos⟩ := valUpTo_top2_spec v n.toNat hn2 dn1 dn2 hd1 hd2
    (by simp only [base_eq] at hnorm; lia)
  rw [← hV] at hVdec hVpos
  fun_induction divNLoop v n hn2 hnv dn1 dn2 dinv lo j1 q u hq hu
  · rename_i j1 q u hq hu hle
    have he : j1.toNat = lo.toNat := by have := USize.le_iff_toNat_le.mp hle; lia
    rw [← he]
    exact ⟨hinv, hlt, huz, hqz⟩
  all_goals
    rename_i j1 q u hq hu hnle hj1 j hj hjn hjn1 hjn2 qh u1 hu1 hn1 hcond ih
    have hjv : j.toNat + 1 = j1.toNat := by lia
    have hlj : lo.toNat ≤ j.toNat := by
      have : ¬ j1.toNat ≤ lo.toNat := fun h' => hnle (USize.le_iff_toNat_le.mpr h')
      lia
    have hx : (u.get (j + n) (by rw [hjn]; lia)).toNat = u.digit (j.toNat + n.toNat) := by
      rw [BigNat.get_toNat, hjn]
    have hy : (u.get (j + n - 1) (by rw [hjn1]; lia)).toNat =
        u.digit (j.toNat + n.toNat - 1) := by rw [BigNat.get_toNat, hjn1]
    have hnu : (u.get (j + n - 2) (by rw [hjn2]; lia)).toNat =
        u.digit (j.toNat + n.toNat - 2) := by rw [BigNat.get_toNat, hjn2]
    -- the window `W` of `n + 1` digits at `j`
    have hZ : u.val = u.valUpTo (j.toNat + n.toNat + 1) := by
      rw [BigNat.val, BigNat.valUpTo_eq_of_zero u (j.toNat + n.toNat + 1) u.n (by lia)
        (fun p hp _ => huz p (by lia))]
    have hsplit := u.valUpTo_add j.toNat (n.toNat + 1)
    rw [show j.toNat + (n.toNat + 1) = j.toNat + n.toNat + 1 by lia] at hsplit
    have hWdec : u.valFrom j.toNat (n.toNat + 1) =
        ((u.get (j + n) (by rw [hjn]; lia)).toNat * base +
          (u.get (j + n - 1) (by rw [hjn1]; lia)).toNat) * base ^ (n.toNat - 2 + 1) +
        (u.get (j + n - 2) (by rw [hjn2]; lia)).toNat * base ^ (n.toNat - 2) +
        u.valFrom j.toNat (n.toNat - 2) := by
      rw [hx, hy, hnu]
      exact u.valFrom_top3 _ _ hn2
    have hulow := u.valFrom_lt j.toNat (n.toNat - 2)
    have hvrest := v.valUpTo_lt (n.toNat - 2)
    rw [← base_pow] at hulow hvrest
    have hP : 2 ^ (64 * j1.toNat) = 2 ^ (64 * j.toNat) * base := by
      rw [← hjv, show 64 * (j.toNat + 1) = 64 * j.toNat + 64 by lia, Nat.pow_add]
    have hWV : u.valFrom j.toNat (n.toNat + 1) < V * base := by
      rw [hZ, hsplit, hP] at hlt
      have : 2 ^ (64 * j.toNat) * u.valFrom j.toNat (n.toNat + 1) <
          2 ^ (64 * j.toNat) * (V * base) := by
        rw [show 2 ^ (64 * j.toNat) * (V * base) = V * (2 ^ (64 * j.toNat) * base) from
          Nat.mul_left_comm _ _ _]
        lia
      exact Nat.lt_of_mul_lt_mul_left this
    have hqh : qh.toNat < base ∧ u.valFrom j.toNat (n.toNat + 1) / V ≤ qh.toNat ∧
        qh.toNat ≤ u.valFrom j.toNat (n.toNat + 1) / V + 1 :=
      estimate_spec dinv dn1 dn2 _ _ _ (n.toNat - 2) (v.valUpTo (n.toNat - 2))
        (u.valFrom j.toNat (n.toNat - 2)) V _ hVdec hvrest hWdec hulow hnorm hWV
    obtain ⟨hu1z, htop1, harith⟩ := submul1_window qh v n hnv j u u1 (by lia) rfl V _ hV hVpos
      hVlt hsplit hqh.2.1 hqh.2.2 (fun p hp => huz p (by lia))
    have hget1 : (u1.get (j + n) (by rw [hjn]; lia)).toNat = u1.digit (j.toNat + n.toNat) := by
      rw [BigNat.get_toNat, hjn]
  · -- the subtraction borrowed: add back once
    have hne : u1.digit (j.toNat + n.toNat) ≠ 0 := by
      have hc : u1.get (j + n) (by rw [hjn]; lia) ≠ 0 := by simpa using hcond
      rw [← hget1]; intro h0; exact hc (UInt64.toNat_inj.mp (by rw [h0]; rfl))
    rcases harith with ⟨-, -, hlt0⟩ | ⟨hqv', hZ1, -⟩
    · exact absurd (by rw [htop1]; exact Nat.div_eq_of_lt hlt0) hne
    · obtain ⟨hZ2, hfr⟩ := addBack1_spec v n j u1 hn1 (by rw [hn1]; lia) V _ hV hvz hZ1
      have hqpos : 0 < qh.toNat := by rw [hqv']; exact Nat.succ_pos _
      have hd : (qh - 1).toNat = u.valFrom j.toNat (n.toNat + 1) / V := by
        rw [toNat_pred32 hqpos, hqv', Nat.add_sub_cancel]
      obtain ⟨e1, e2, e3, e4⟩ := next1_spec q u _ j (by lia) n.toNat V _ U₀ _ hVpos hVlt hinv
        (hZ.trans hsplit) (fun p hp => hqz p (by lia)) hd (by simp; lia)
        (fun p hp => by rw [hfr p hp]; exact hu1z p hp) hZ2
      exact ih hlj e1 e2 e3 e4
  · -- no borrow: the trial digit was exact
    have he : u1.digit (j.toNat + n.toNat) = 0 := by
      have hc : u1.get (j + n) (by rw [hjn]; lia) = 0 := by simpa using hcond
      rw [← hget1, hc]; rfl
    rcases harith with ⟨hqv', hZ1, -⟩ | ⟨-, -, hge⟩
    · obtain ⟨e1, e2, e3, e4⟩ := next1_spec q u u1 j (by lia) n.toNat V _ U₀ qh hVpos hVlt hinv
        (hZ.trans hsplit) (fun p hp => hqz p (by lia)) hqv' (by lia) hu1z hZ1
      exact ih hlj e1 e2 e3 e4
    · rw [htop1] at he
      have := (Nat.div_eq_zero_iff_lt (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))).mp he
      lia

public theorem divNLoop_spec (v : BigNat) (n : USize) (hn2 hnv) (vtop vsec dinv : UInt64) (j1 : USize)
    (q u : BigNat) (hq hu) (dn1 dn2 : UInt64) (V U₀ : Nat)
    (hV : V = v.valUpTo n.toNat) (hvz : v.digit n.toNat = 0)
    (hd1 : dn1.toNat = v.digit (n.toNat - 1)) (hd2 : dn2.toNat = v.digit (n.toNat - 2))
    (hvtop : vtop = dn1) (hvsec : vsec = dn2) (hnorm : base ≤ 2 * dn1.toNat)
    (hinv : U₀ = q.val * V + u.val) (hlt : u.val < V * 2 ^ (64 * j1.toNat))
    (huz : ∀ p, j1.toNat + n.toNat ≤ p → u.digit p = 0)
    (hqz : ∀ p, p < j1.toNat → q.digit p = 0) :
    U₀ = (divNLoop v n hn2 hnv vtop vsec dinv 0 j1 q u hq hu).1.val * V +
        (divNLoop v n hn2 hnv vtop vsec dinv 0 j1 q u hq hu).2.val ∧
      (divNLoop v n hn2 hnv vtop vsec dinv 0 j1 q u hq hu).2.val < V ∧
      (∀ p, n.toNat ≤ p → (divNLoop v n hn2 hnv vtop vsec dinv 0 j1 q u hq hu).2.digit p = 0) := by
  obtain ⟨e1, e2, e3, -⟩ := divNLoopTo_spec v n hn2 hnv vtop vsec dinv 0 j1 q u hq hu dn1 dn2 V U₀
    hV hvz hd1 hd2 hvtop hvsec hnorm (by simp) hinv hlt huz hqz
  simp only [USize.toNat_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add] at e2 e3
  exact ⟨e1, e2, e3⟩

/-! ## Two quotient digits per pass -/

/-- One digit of `submul2Loop`: `y * Q + c + s = z + c' * 2^64` for the stored digit `s` and the new
carry `c'`. -/
public theorem submul2_digit (y z q0 q1 c0 c1 : UInt64) :
    y.toNat * (q0.toNat + q1.toNat * 2 ^ 64) + (c0.toNat + c1.toNat * 2 ^ 64) +
        (z - y * q0 - c0).toNat =
      z.toNat + ((y.mulHi q0 + (if z < y * q0 then 1 else 0) + y * q1 + c1 +
          (if z - y * q0 < c0 then 1 else 0)).toNat +
        (y.mulHi q1 + (if y.mulHi q0 + (if z < y * q0 then 1 else 0) + y * q1 < y * q1 then 1 else 0) +
          (if y.mulHi q0 + (if z < y * q0 then 1 else 0) + y * q1 + c1 < c1 then 1 else 0) +
          (if y.mulHi q0 + (if z < y * q0 then 1 else 0) + y * q1 + c1 +
              (if z - y * q0 < c0 then 1 else 0) < (if z - y * q0 < c0 then 1 else 0) then 1 else 0)).toNat *
          2 ^ 64) * 2 ^ 64 := by
  have hm0 := UInt64.toNat_mulHi_mul_add y q0
  have hm1 := UInt64.toNat_mulHi_mul_add y q1
  have hp0 : y.toNat * q0.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by have := y.toNat_lt; lia) (by have := q0.toNat_lt; lia)
  have hp1 : y.toNat * q1.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by have := y.toNat_lt; lia) (by have := q1.toNat_lt; lia)
  have hd := sub_borrow z (y * q0)
  have hs := sub_borrow (z - y * q0) c0
  have hf := add_carry_right (y.mulHi q0 + (if z < y * q0 then 1 else 0)) (y * q1)
  have hg := add_carry_right (y.mulHi q0 + (if z < y * q0 then 1 else 0) + y * q1) c1
  have hk := add_carry_right (y.mulHi q0 + (if z < y * q0 then 1 else 0) + y * q1 + c1)
    (if z - y * q0 < c0 then 1 else 0)
  have he : (y.mulHi q0 + (if z < y * q0 then (1 : UInt64) else 0)).toNat =
      (y.mulHi q0).toNat + (if z < y * q0 then (1 : UInt64) else 0).toNat := by
    have := ite01_lt (z < y * q0)
    rw [UInt64.toNat_add]; rw [two_pow_64] at hm0 hp0; apply Nat.mod_eq_of_lt; lia
  rw [Nat.mul_add, ← Nat.mul_assoc]
  generalize y.toNat * q0.toNat = P0 at *
  generalize y.toNat * q1.toNat = P1 at *
  generalize hb : (if z - y * q0 < c0 then (1 : UInt64) else 0) = b at *
  have hb2 : b.toNat < 2 := hb ▸ ite01_lt _
  generalize (if z < y * q0 then (1 : UInt64) else 0) = bz at *
  generalize y.mulHi q0 + bz = e at *
  generalize e + y * q1 = f at *
  generalize f + c1 = g at *
  generalize g + b = k at *
  generalize hc1 : (if f < y * q1 then (1 : UInt64) else 0) = cf at *
  generalize hc2 : (if g < c1 then (1 : UInt64) else 0) = cg at *
  generalize hc3 : (if k < b then (1 : UInt64) else 0) = ck at *
  have h1 := hc1 ▸ ite01_lt (f < y * q1)
  have h2 := hc2 ▸ ite01_lt (g < c1)
  have h3 := hc3 ▸ ite01_lt (k < b)
  have := z.toNat_lt; have := c0.toNat_lt; have := c1.toNat_lt; have := k.toNat_lt
  have := (z - y * q0 - c0).toNat_lt; have := (y.mulHi q1).toNat_lt
  simp only [UInt64.toNat_add]
  rw [two_pow_64] at *
  lia

public theorem submul2Loop_spec (q0 q1 : UInt64) (v : BigNat) (n : USize) (hn) (off i : USize)
    (c0 c1 : UInt64) (u : BigNat) (hu hi) (Z₀ : Nat)
    (hinv : u.valUpTo (off.toNat + n.toNat + 2) +
        (q0.toNat + q1.toNat * 2 ^ 64) * v.valUpTo i.toNat * 2 ^ (64 * off.toNat) =
      Z₀ + (c0.toNat + c1.toNat * 2 ^ 64) * 2 ^ (64 * (off.toNat + i.toNat))) :
    ∃ k : Nat, k < 2 ∧ (submul2Loop q0 q1 v n hn off i c0 c1 u hu hi).valUpTo (off.toNat + n.toNat + 2) +
        (q0.toNat + q1.toNat * 2 ^ 64) * v.valUpTo n.toNat * 2 ^ (64 * off.toNat) =
      Z₀ + k * 2 ^ (64 * (off.toNat + n.toNat + 2)) := by
  fun_induction submul2Loop q0 q1 v n hn off i c0 c1 u hu hi with
  | case1 i c0 c1 u hu hi hon h hi' hoi y z lo0 lo1 d e f b g k ih =>
    have hgz : z.toNat = u.digit (off.toNat + i.toNat) := by
      simp only [z]; rw [BigNat.get_toNat, hoi]
    have hgy : y.toNat = v.digit i.toNat := by simp only [y]; rw [BigNat.get_toNat]
    have hdig : y.toNat * (q0.toNat + q1.toNat * 2 ^ 64) + (c0.toNat + c1.toNat * 2 ^ 64) +
        (d - c0).toNat = z.toNat + (k.toNat + (y.mulHi q1 + (if f < lo1 then 1 else 0) +
          (if g < c1 then 1 else 0) + (if k < b then 1 else 0)).toNat * 2 ^ 64) * 2 ^ 64 :=
      submul2_digit y z q0 q1 c0 c1
    apply ih
    have hset := u.valUpTo_set' (off + i) (by lia) (d - c0) (off.toNat + n.toNat + 2) _ hoi
      (by lia)
    have hv1 : v.valUpTo (i.toNat + 1) = v.valUpTo i.toNat + v.digit i.toNat * 2 ^ (64 * i.toNat) := by
      rw [BigNat.valUpTo]
    rw [toNat_succ_of_lt h, hv1, show 64 * (off.toNat + (i.toNat + 1)) =
      64 * off.toNat + 64 * i.toNat + 64 by lia, Nat.pow_add, Nat.pow_add]
    rw [show 64 * (off.toNat + i.toNat) = 64 * off.toNat + 64 * i.toNat by lia, Nat.pow_add]
      at hinv hset
    rw [hgz, hgy] at hdig
    generalize (2 : Nat) ^ (64 * off.toNat) = Y at *
    generalize (2 : Nat) ^ (64 * i.toNat) = X at *
    have h1 := congrArg (· * (Y * X)) hdig
    simp only [Nat.add_mul] at h1
    grind
  | case2 i c0 c1 u hu hi hon h hon1 t0 t1 =>
    have hle := not_lt_toNat h
    rw [show i.toNat = n.toNat by lia] at hinv
    have ht0 : t0.toNat = u.digit (off.toNat + n.toNat) := by
      simp only [t0]; rw [BigNat.get_toNat, hon]
    have ht1 : t1.toNat = u.digit (off.toNat + n.toNat + 1) := by
      simp only [t1]; rw [BigNat.get_toNat, hon1]
    have hset1 := u.valUpTo_set' (off + n) (by lia) (t0 - c0) (off.toNat + n.toNat + 2) _ hon
      (by lia)
    have hset2 := (u.set (off + n) (by lia) (t0 - c0)).valUpTo_set' (off + n + 1)
      (by rw [BigNat.n_set, hon1]; lia) (t1 - c1 - (if t0 < c0 then 1 else 0))
      (off.toNat + n.toNat + 2) _ hon1 (by lia)
    rw [BigNat.digit_set, ite_eq_right (show ¬(off.toNat + n.toNat + 1 = (off + n).toNat) by rw [hon]; lia)] at hset2
    have sb0 := sub_borrow t0 c0
    have sb1 := sub_borrow t1 c1
    have sb2 := sub_borrow (t1 - c1) (if t0 < c0 then 1 else 0)
    have hb0 := ite01_lt (t0 < c0)
    have hb1 := ite01_lt (t1 < c1)
    have hb2 := ite01_lt (t1 - c1 < if t0 < c0 then 1 else 0)
    refine ⟨(if t1 < c1 then (1 : UInt64) else 0).toNat +
      (if t1 - c1 < (if t0 < c0 then 1 else 0) then (1 : UInt64) else 0).toNat, ?_, ?_⟩
    · have := (t1 - c1 - (if t0 < c0 then 1 else 0)).toNat_lt
      have := c1.toNat_lt; have := t1.toNat_lt
      rw [two_pow_64] at *
      lia
    · rw [← ht0] at hset1
      rw [← ht1] at hset2
      rw [show 64 * (off.toNat + n.toNat + 2) = 64 * (off.toNat + n.toNat) + 64 + 64 by lia,
        Nat.pow_add, Nat.pow_add]
      rw [show 64 * (off.toNat + n.toNat + 1) = 64 * (off.toNat + n.toNat) + 64 by lia,
        Nat.pow_add] at hset2
      generalize (2 : Nat) ^ (64 * (off.toNat + n.toNat)) = Y at *
      generalize (if t0 < c0 then (1 : UInt64) else 0) = b0 at *
      generalize (if t1 < c1 then (1 : UInt64) else 0).toNat = b1 at *
      generalize (if t1 - c1 < b0 then (1 : UInt64) else 0).toNat = b2 at *
      have e0 := congrArg (· * Y) sb0
      have e1 := congrArg (· * (Y * 2 ^ 64)) sb1
      have e2 := congrArg (· * (Y * 2 ^ 64)) sb2
      simp only [Nat.add_mul] at e0 e1 e2
      grind

public theorem submul2Loop_frame (q0 q1 : UInt64) (v : BigNat) (n : USize) (hn) (off i : USize)
    (c0 c1 : UInt64) (u : BigNat) (hu hi) (p : Nat)
    (hp : p < off.toNat + i.toNat ∨ off.toNat + n.toNat + 2 ≤ p) :
    (submul2Loop q0 q1 v n hn off i c0 c1 u hu hi).digit p = u.digit p := by
  fun_induction submul2Loop q0 q1 v n hn off i c0 c1 u hu hi with
  | case1 i c0 c1 u hu hi hon h hi' hoi y z lo0 lo1 d e f b g k ih =>
    have := toNat_succ_of_lt h
    refine (ih (by lia)).trans ?_
    rw [BigNat.digit_set, ite_eq_right (by rw [hoi]; lia)]
  | case2 i c0 c1 u hu hi hon h hon1 t0 t1 =>
    have hle := not_lt_toNat h
    rw [BigNat.digit_set, ite_eq_right (by rw [hon1]; lia), BigNat.digit_set,
      ite_eq_right (by rw [hon]; lia)]

/-! ## The two-digit estimate -/

/--
After subtracting `Q * V` from the window `W` with `W / V ≤ Q < 2^128`, either `Q` is exact and nothing
borrowed, or `Q` is too big, the subtraction borrowed, and the top two digits of the window are not
both zero. `P = 2^(64 j)` scales the window and `Bn = 2^(64 n)`.
-/
public theorem div2_arith (Lo P W V Q k Z Bn : Nat) (hLo : Lo < P) (hV : 0 < V)
    (hVB : V < Bn) (hQ : W / V ≤ Q) (hQB : Q < 2 ^ 128) (hk : k < 2)
    (h : Z + Q * V * P = Lo + P * W + k * (P * Bn * 2 ^ 128)) (hZ : Z < P * Bn * 2 ^ 128) :
    (Q = W / V ∧ k = 0 ∧ Z = Lo + P * (W % V)) ∨ (W / V < Q ∧ k = 1 ∧ P * Bn ≤ Z) := by
  have hW := Nat.div_add_mod W V
  have hr := Nat.mod_lt W hV
  have e1 : P * W = W / V * V * P + P * (W % V) := by
    conv => lhs; rw [← hW]
    rw [Nat.mul_add, Nat.mul_comm V, Nat.mul_comm P (W / V * V)]
  have hPr : P * (W % V) + P ≤ P * V := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr
  have hPV : P * V ≤ P * Bn := Nat.mul_le_mul_left _ (Nat.le_of_lt hVB)
  have hC : 0 < 2 ^ 128 := Nat.two_pow_pos _
  generalize (2 : Nat) ^ 128 = C at *
  have hM : P * Bn ≤ P * Bn * C := Nat.le_mul_of_pos_right _ hC
  have h3 : Q * V * P + P * Bn ≤ P * Bn * C := by
    have a1 : Q * V ≤ (C - 1) * V := Nat.mul_le_mul_right _ (by lia)
    have a2 : Bn - V ≤ C * (Bn - V) := Nat.le_mul_of_pos_left _ hC
    have a3 : V ≤ C * V := Nat.le_mul_of_pos_left _ hC
    rw [Nat.mul_sub] at a2
    rw [Nat.sub_mul, Nat.one_mul] at a1
    have a4 : C * V ≤ C * Bn := Nat.mul_le_mul_left _ (Nat.le_of_lt hVB)
    have a5 : Q * V + Bn ≤ Bn * C := by rw [Nat.mul_comm Bn]; lia
    have := Nat.mul_le_mul_right P a5
    rw [Nat.add_mul, Nat.mul_comm Bn P, Nat.mul_comm (Bn * C) P, ← Nat.mul_assoc] at this
    exact this
  generalize P * Bn * C = M at *
  rcases Nat.eq_or_lt_of_le hQ with hq | hq
  · subst hq
    left
    rw [e1] at h
    generalize W / V * V * P = X at *
    rcases (show k = 0 ∨ k = 1 by lia) with h0 | h0 <;> subst h0
    · exact ⟨rfl, rfl, by lia⟩
    · lia
  · right
    have h1 : W + 1 ≤ Q * V := by
      have : (W / V + 1) * V ≤ Q * V := Nat.mul_le_mul_right _ hq
      rw [Nat.add_mul, Nat.one_mul] at this
      have := Nat.div_add_mod' W V
      lia
    have h2 : P * W + P ≤ Q * V * P := by
      have := Nat.mul_le_mul_left P h1
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm P W, Nat.mul_comm P (Q * V)] at this
      rw [Nat.mul_comm P W]; exact this
    generalize Q * V * P = X at *
    rcases (show k = 0 ∨ k = 1 by lia) with h0 | h0 <;> subst h0
    · lia
    · exact ⟨hq, rfl, by lia⟩

public theorem BigNat.valUpTo_two (u : BigNat) (T : Nat) :
    u.valUpTo (T + 2) = u.valUpTo T + u.digit T * 2 ^ (64 * T) + u.digit (T + 1) * 2 ^ (64 * (T + 1)) :=
  rfl

/-- The top two digits of `u.valUpTo (T + 2)` are zero exactly when it is below `2^(64 T)`. -/
public theorem BigNat.top2_zero_iff (u : BigNat) (T : Nat) :
    (u.digit T = 0 ∧ u.digit (T + 1) = 0) ↔ u.valUpTo (T + 2) < 2 ^ (64 * T) := by
  rw [u.valUpTo_two]
  have hp : 2 ^ (64 * T) ≤ 2 ^ (64 * (T + 1)) := Nat.pow_le_pow_right (by lia) (by lia)
  have := u.valUpTo_lt T
  constructor
  · rintro ⟨h0, h1⟩; rw [h0, h1]; simpa using this
  · intro h
    constructor
    · rcases Nat.eq_zero_or_pos (u.digit T) with h0 | h0
      · exact h0
      · have := Nat.le_mul_of_pos_left (2 ^ (64 * T)) h0; lia
    · rcases Nat.eq_zero_or_pos (u.digit (T + 1)) with h0 | h0
      · exact h0
      · have := Nat.le_mul_of_pos_left (2 ^ (64 * (T + 1))) h0; lia

/--
`fixup2` adds `V` back until the two-digit quotient is exact, given a quotient that is not too small
and enough fuel.
-/
public theorem fixup2_spec (v : BigNat) (n j : USize) (V W Lo : Nat)
    (hV : v.valUpTo (n.toNat + 2) = V) (hVpos : 0 < V) (hVlt : V < 2 ^ (64 * n.toNat))
    (hLo : Lo < 2 ^ (64 * j.toNat)) (fuel : Nat) :
    ∀ (q0 q1 : UInt64) (u : BigNat) (hu) (k : Nat), k < 2 →
    W / V ≤ q0.toNat + q1.toNat * 2 ^ 64 → q0.toNat + q1.toNat * 2 ^ 64 ≤ W / V + fuel →
    u.valUpTo (j.toNat + n.toNat + 2) + (q0.toNat + q1.toNat * 2 ^ 64) * V * 2 ^ (64 * j.toNat) =
      Lo + 2 ^ (64 * j.toNat) * W + k * (2 ^ (64 * j.toNat) * 2 ^ (64 * n.toNat) * 2 ^ 128) →
    (fixup2 v n j q0 q1 u hu fuel).2.1.toNat + (fixup2 v n j q0 q1 u hu fuel).2.2.toNat * 2 ^ 64 =
        W / V ∧
      (fixup2 v n j q0 q1 u hu fuel).1.valUpTo (j.toNat + n.toNat + 2) =
        Lo + 2 ^ (64 * j.toNat) * (W % V) ∧
      ∀ p, j.toNat + n.toNat + 2 ≤ p → (fixup2 v n j q0 q1 u hu fuel).1.digit p = u.digit p := by
  have hT : 2 ^ (64 * (j.toNat + n.toNat + 2)) =
      2 ^ (64 * j.toNat) * 2 ^ (64 * n.toNat) * 2 ^ 128 := by
    rw [show 64 * (j.toNat + n.toNat + 2) = 64 * j.toNat + 64 * n.toNat + 128 by lia, Nat.pow_add,
      Nat.pow_add]
  have hTn : 2 ^ (64 * (j.toNat + n.toNat)) = 2 ^ (64 * j.toNat) * 2 ^ (64 * n.toNat) := by
    rw [Nat.mul_add, Nat.pow_add]
  have hQB : ∀ q0 q1 : UInt64, q0.toNat + q1.toNat * 2 ^ 64 < 2 ^ 128 := fun q0 q1 => by
    have := q0.toNat_lt; have := q1.toNat_lt
    have : q1.toNat * 2 ^ 64 ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by lia)
    rw [two_pow_64] at *
    have : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := rfl
    rw [this]; lia
  have hPr : 2 ^ (64 * j.toNat) * (W % V) + 2 ^ (64 * j.toNat) ≤ 2 ^ (64 * j.toNat) * V := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.mod_lt W hVpos)
  have hPV : 2 ^ (64 * j.toNat) * V ≤ 2 ^ (64 * j.toNat) * 2 ^ (64 * n.toNat) :=
    Nat.mul_le_mul_left _ (Nat.le_of_lt hVlt)
  induction fuel with
  | zero =>
    intro q0 q1 u hu k hk hq hf hinv
    have hZ := u.valUpTo_lt (j.toNat + n.toNat + 2)
    rw [hT] at hZ
    rcases div2_arith Lo _ W V _ k _ _ hLo hVpos hVlt hq (hQB q0 q1) hk hinv hZ with
      ⟨e1, -, e3⟩ | ⟨e1, -, -⟩
    · exact ⟨e1, e3, fun _ _ => rfl⟩
    · lia
  | succ fuel ih =>
    intro q0 q1 u hu k hk hq hf hinv
    have hZ := u.valUpTo_lt (j.toNat + n.toNat + 2)
    rw [hT] at hZ
    have ha := div2_arith Lo _ W V _ k _ _ hLo hVpos hVlt hq (hQB q0 q1) hk hinv hZ
    have hjn : (j + n).toNat = j.toNat + n.toNat := toNat_add_of_lt_size (by have := u.n_lt_size; lia)
    have hjn1 : (j + n + 1).toNat = j.toNat + n.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := u.n_lt_size; lia), hjn]
    have hiff := (u.top2_zero_iff (j.toNat + n.toNat)).trans (by rw [hTn])
    simp only [fixup2]
    split
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hlt := hiff.mp ⟨by rw [← hjn, ← BigNat.get_toNat _ _ (by lia), hc.1]; rfl,
        by rw [← hjn1, ← BigNat.get_toNat _ _ (by lia), hc.2]; rfl⟩
      rcases ha with ⟨e1, -, e3⟩ | ⟨-, -, e3⟩
      · exact ⟨e1, e3, fun _ _ => rfl⟩
      · lia
    · next hc =>
      have hge : 2 ^ (64 * j.toNat) * 2 ^ (64 * n.toNat) ≤ u.valUpTo (j.toNat + n.toNat + 2) := by
        refine Nat.le_of_not_lt fun hlt => hc ?_
        obtain ⟨h0, h1⟩ := hiff.mpr hlt
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · apply UInt64.toNat_inj.mp; rw [BigNat.get_toNat, hjn, h0]; rfl
        · apply UInt64.toNat_inj.mp; rw [BigNat.get_toNat, hjn1, h1]; rfl
      rcases ha with ⟨-, -, e3⟩ | ⟨hq', hk1, -⟩
      · lia
      · subst hk1
        have hn2 : (n + 2).toNat = n.toNat + 2 := by
          rw [USize.toNat_add, two_usize_toNat, ← USize.size_eq_two_pow,
            Nat.mod_eq_of_lt (by have := u.n_lt_size; lia)]
        obtain ⟨k', hk', hadd⟩ := addInPlace_spec v (n + 2) j 0 0 u (by rw [hn2]; lia) (by simp)
          (by simp) (u.valUpTo (j.toNat + n.toNat + 2)) _ (j.toNat + n.toNat + 2) rfl
          (by rw [hn2]; lia) (by simp [BigNat.valUpTo])
        have hv2 : v.valUpTo (n + 2).toNat = V := by rw [hn2, hV]
        rw [hv2, hT] at hadd
        have hQ1 : 1 ≤ q0.toNat + q1.toNat * 2 ^ 64 := by lia
        have hdec : (q0 - 1).toNat + (if q0 == 0 then q1 - 1 else q1).toNat * 2 ^ 64 =
            q0.toNat + q1.toNat * 2 ^ 64 - 1 := dec2 q0 q1 hQ1
        obtain ⟨r1, r2, r3⟩ := ih (q0 - 1) (if q0 == 0 then q1 - 1 else q1)
          (addInPlace v (n + 2) j 0 0 u (by rw [hn2]; lia) (by simp)) (by simp; lia) (1 - k')
          (by lia) (by rw [hdec]; lia) (by rw [hdec]; lia) (by
            rw [hdec]
            have e : (q0.toNat + q1.toNat * 2 ^ 64 - 1) * V * 2 ^ (64 * j.toNat) + V * 2 ^ (64 * j.toNat) =
                (q0.toNat + q1.toNat * 2 ^ 64) * V * 2 ^ (64 * j.toNat) := by
              rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one,
                Nat.sub_add_cancel hQ1]
            generalize (q0.toNat + q1.toNat * 2 ^ 64 - 1) * V * 2 ^ (64 * j.toNat) = X at *
            generalize (q0.toNat + q1.toNat * 2 ^ 64) * V * 2 ^ (64 * j.toNat) = Y at *
            rw [Nat.mul_comm V] at hadd
            rcases (show k' = 0 ∨ k' = 1 by lia) with h0 | h0 <;> subst h0 <;> lia)
        refine ⟨r1, r2, fun p hp => ?_⟩
        rw [r3 p hp, addInPlace_frame v (n + 2) j 0 0 u _ _ p (Or.inr (by rw [hn2]; lia))]

public theorem BigNat.valFrom_top5 (a : BigNat) (q r : Nat) :
    a.valFrom q (r + 5) = ((((a.digit (q + r + 4) * base + a.digit (q + r + 3)) * base +
      a.digit (q + r + 2)) * base + a.digit (q + r + 1)) * base + a.digit (q + r)) * base ^ r +
        a.valFrom q r := by
  rw [show r + 5 = r + 1 + 1 + 1 + 1 + 1 by lia]
  simp only [BigNat.valFrom, ← base_pow, Nat.pow_succ]
  rw [show q + (r + 1 + 1 + 1 + 1) = q + r + 4 by lia, show q + (r + 1 + 1 + 1) = q + r + 3 by lia,
    show q + (r + 1 + 1) = q + r + 2 by lia, show q + (r + 1) = q + r + 1 by lia]
  generalize base ^ r = X
  grind

public theorem BigNat.valUpTo_top3 (a : BigNat) (r : Nat) :
    a.valUpTo (r + 3) = ((a.digit (r + 2) * base + a.digit (r + 1)) * base + a.digit r) * base ^ r +
      a.valUpTo r := by
  simp only [BigNat.valUpTo, ← base_pow, Nat.pow_succ]
  generalize base ^ r = X
  grind

public theorem BigNat.val_set2 (q : BigNat) (j : USize) (hq) (a b : UInt64) (h0 : q.digit j.toNat = 0)
    (h1 : q.digit (j.toNat + 1) = 0) :
    (set2 q j hq a b).val = q.val + (a.toNat + b.toNat * 2 ^ 64) * 2 ^ (64 * j.toNat) := by
  have hj1 : (j + 1).toNat = j.toNat + 1 := toNat_succ_of_lt_size (by have := q.n_lt_size; lia)
  unfold set2
  rw [BigNat.val_set_of_zero _ _ _ _ (by rw [BigNat.digit_set, hj1, ite_eq_right (by lia), h1]),
    BigNat.val_set_of_zero _ _ _ _ h0, hj1, show 64 * (j.toNat + 1) = 64 * j.toNat + 64 by lia,
    Nat.pow_add]
  grind

public theorem BigNat.digit_set2 (q : BigNat) (j : USize) (hq) (a b : UInt64) (p : Nat) (hp : p < j.toNat) :
    (set2 q j hq a b).digit p = q.digit p := by
  have hj1 : (j + 1).toNat = j.toNat + 1 := toNat_succ_of_lt_size (by have := q.n_lt_size; lia)
  unfold set2
  rw [BigNat.digit_set, ite_eq_right (by lia), BigNat.digit_set, ite_eq_right (by lia)]

/-- The next state of `divNLoop2` after an exact two-digit step at `j`. -/
public theorem next2_spec (q u u' : BigNat) (j : USize) (hq2 : j.toNat + 1 < q.n) (N V W U₀ : Nat)
    (d0 d1 : UInt64) (hVpos : 0 < V) (hVlt : V < 2 ^ (64 * N))
    (hinv : U₀ = q.val * V + u.val) (hZ : u.val = u.valUpTo j.toNat + 2 ^ (64 * j.toNat) * W)
    (hqz : ∀ p, p < j.toNat + 2 → q.digit p = 0) (hd : d0.toNat + d1.toNat * 2 ^ 64 = W / V)
    (hu'n : j.toNat + N + 2 ≤ u'.n) (hz' : ∀ p, j.toNat + N + 2 ≤ p → u'.digit p = 0)
    (hZ' : u'.valUpTo (j.toNat + N + 2) = u.valUpTo j.toNat + 2 ^ (64 * j.toNat) * (W % V)) :
    U₀ = (set2 q j hq2 d0 d1).val * V + u'.val ∧ u'.val < V * 2 ^ (64 * j.toNat) ∧
      (∀ p, j.toNat + N ≤ p → u'.digit p = 0) ∧ (∀ p, p < j.toNat → (set2 q j hq2 d0 d1).digit p = 0) := by
  have hval : u'.val = u'.valUpTo (j.toNat + N + 2) := by
    rw [BigNat.val, BigNat.valUpTo_eq_of_zero u' (j.toNat + N + 2) u'.n hu'n (fun p hp _ => hz' p hp)]
  have hLo := u.valUpTo_lt j.toNat
  have hPr : 2 ^ (64 * j.toNat) * (W % V) + 2 ^ (64 * j.toNat) ≤ 2 ^ (64 * j.toNat) * V := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.mod_lt W hVpos)
  have hPV : 2 ^ (64 * j.toNat) * V ≤ 2 ^ (64 * j.toNat) * 2 ^ (64 * N) :=
    Nat.mul_le_mul_left _ (Nat.le_of_lt hVlt)
  rw [hval, hZ', BigNat.val_set2 q j hq2 d0 d1 (hqz _ (by lia)) (hqz _ (by lia)), hd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hinv, hZ]
    have hdm := Nat.div_add_mod W V
    generalize W / V = Wq at *
    generalize W % V = Wr at *
    subst hdm
    grind
  · rw [Nat.mul_comm V]; lia
  · intro p hp
    rcases Nat.lt_or_ge p (j.toNat + N + 2) with h | h
    · have := (u'.top2_zero_iff (j.toNat + N)).mpr (by
        rw [show j.toNat + N + 2 = j.toNat + N + 2 from rfl, hZ', Nat.mul_add, Nat.pow_add]; lia)
      rcases (show p = j.toNat + N ∨ p = j.toNat + N + 1 by lia) with e | e <;> subst e
      · exact this.1
      · exact this.2
    · exact hz' p h
  · intro p hp
    rw [BigNat.digit_set2 _ _ _ _ _ _ hp, hqz p (by lia)]

/-- The value of the `N ≥ 3` low digits of `v` by its top three digits; positive if the top one is. -/
public theorem valUpTo_top3_spec (v : BigNat) (N : Nat) (hN : 3 ≤ N) (d1 d2 d3 : UInt64)
    (hd1 : d1.toNat = v.digit (N - 1)) (hd2 : d2.toNat = v.digit (N - 2))
    (hd3 : d3.toNat = v.digit (N - 3)) (hv1 : 0 < d1.toNat) :
    v.valUpTo N = ((d1.toNat * base + d2.toNat) * base + d3.toNat) * base ^ (N - 3) +
      v.valUpTo (N - 3) ∧ 0 < v.valUpTo N := by
  have hdec := v.valUpTo_top3 (N - 3)
  rw [show N - 3 + 3 = N by lia, show N - 3 + 2 = N - 1 by lia, show N - 3 + 1 = N - 2 by lia,
    ← hd1, ← hd2, ← hd3] at hdec
  refine ⟨hdec, ?_⟩
  have h1 : 0 < (d1.toNat * base + d2.toNat) * base + d3.toNat := by
    have := Nat.mul_pos (Nat.mul_pos hv1 (show 0 < base by decide)) (show 0 < base by decide)
    exact Nat.lt_of_lt_of_le this
      (Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  have := Nat.mul_pos h1 (Nat.pow_pos (n := N - 3) (show 0 < base by decide))
  rw [hdec]; exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)

/-- The window of `n + 2` digits of `u` at `j` by its top five digits `g4, …, g0`. -/
public theorem valFrom_window5 (u : BigNat) (j n : Nat) (hn : 3 ≤ n) (g4 g3 g2 g1 g0 : UInt64)
    (h4 : g4.toNat = u.digit (j + n + 1)) (h3 : g3.toNat = u.digit (j + n))
    (h2 : g2.toNat = u.digit (j + n - 1)) (h1 : g1.toNat = u.digit (j + n - 2))
    (h0 : g0.toNat = u.digit (j + n - 3)) :
    u.valFrom j (n + 2) = ((((g4.toNat * base + g3.toNat) * base + g2.toNat) * base + g1.toNat) *
      base + g0.toNat) * base ^ (n - 3) + u.valFrom j (n - 3) := by
  have := u.valFrom_top5 j (n - 3)
  rw [show n - 3 + 5 = n + 2 by lia, show j + (n - 3) + 4 = j + n + 1 by lia,
    show j + (n - 3) + 3 = j + n by lia, show j + (n - 3) + 2 = j + n - 1 by lia,
    show j + (n - 3) + 1 = j + n - 2 by lia, show j + (n - 3) = j + n - 3 by lia] at this
  rw [h4, h3, h2, h1, h0]
  exact this

/--
Subtracting `Q V` for the two-digit estimate `Q = q0 + q1 2^64` from the window `W` of `n + 2`
digits of `u` at `j`: the borrow `k` and the cases of `div2_arith` for the result `u1`.
-/
public theorem submul2_window (q0 q1 : UInt64) (v : BigNat) (n : USize) (hnv : n.toNat ≤ v.n)
    (j : USize) (u u1 : BigNat) (hu : j.toNat + n.toNat + 1 < u.n)
    (hu1 : u1 = submul2Loop q0 q1 v n hnv j 0 0 0 u hu (by simp)) (V W : Nat)
    (hV : V = v.valUpTo n.toNat) (hVpos : 0 < V) (hVlt : V < 2 ^ (64 * n.toNat))
    (hsplit : u.valUpTo (j.toNat + n.toNat + 2) = u.valUpTo j.toNat + 2 ^ (64 * j.toNat) * W)
    (hQ : W / V ≤ q0.toNat + q1.toNat * 2 ^ 64)
    (huz : ∀ p, j.toNat + n.toNat + 2 ≤ p → u.digit p = 0) :
    (∀ p, j.toNat + n.toNat + 2 ≤ p → u1.digit p = 0) ∧ ∃ k, k < 2 ∧
      u1.valUpTo (j.toNat + n.toNat + 2) + (q0.toNat + q1.toNat * 2 ^ 64) * V * 2 ^ (64 * j.toNat) =
        u.valUpTo j.toNat + 2 ^ (64 * j.toNat) * W +
          k * (2 ^ (64 * j.toNat) * 2 ^ (64 * n.toNat) * 2 ^ 128) ∧
      ((q0.toNat + q1.toNat * 2 ^ 64 = W / V ∧ k = 0 ∧
          u1.valUpTo (j.toNat + n.toNat + 2) = u.valUpTo j.toNat + 2 ^ (64 * j.toNat) * (W % V)) ∨
        (W / V < q0.toNat + q1.toNat * 2 ^ 64 ∧ k = 1 ∧
          2 ^ (64 * j.toNat) * 2 ^ (64 * n.toNat) ≤ u1.valUpTo (j.toNat + n.toNat + 2))) := by
  obtain ⟨k, hk, hsub⟩ := submul2Loop_spec q0 q1 v n hnv j 0 0 0 u hu (by simp)
    (u.valUpTo (j.toNat + n.toNat + 2)) (by simp [BigNat.valUpTo])
  rw [← hu1] at hsub
  have hTT : 2 ^ (64 * (j.toNat + n.toNat + 2)) =
      2 ^ (64 * j.toNat) * 2 ^ (64 * n.toNat) * 2 ^ 128 := by
    rw [show 64 * (j.toNat + n.toNat + 2) = 64 * j.toNat + 64 * n.toNat + 128 by lia, Nat.pow_add,
      Nat.pow_add]
  rw [← hV, hsplit, hTT] at hsub
  have hZ1 := u1.valUpTo_lt (j.toNat + n.toNat + 2)
  rw [hTT] at hZ1
  have hQB : q0.toNat + q1.toNat * 2 ^ 64 < 2 ^ 128 := by
    have := q0.toNat_lt; have := q1.toNat_lt
    have : q1.toNat * 2 ^ 64 ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by lia)
    rw [two_pow_64] at *
    have : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := rfl
    rw [this]; lia
  refine ⟨fun p hp => ?_, k, hk, hsub,
    div2_arith _ _ _ V _ k _ _ (u.valUpTo_lt _) hVpos hVlt hQ hQB hk hsub hZ1⟩
  rw [hu1, submul2Loop_frame q0 q1 v n hnv j 0 0 0 u _ _ p (Or.inr (by lia))]
  exact huz p (by lia)

public theorem divNLoop2_spec (v : BigNat) (n : USize) (hn3 hnv) (vtop vsec vthd dinv : UInt64)
    (j1 : USize) (q u : BigNat) (hq hu) (V U₀ : Nat)
    (hV : V = v.valUpTo n.toNat) (hvz : ∀ p, n.toNat ≤ p → v.digit p = 0)
    (hd1 : vtop.toNat = v.digit (n.toNat - 1)) (hd2 : vsec.toNat = v.digit (n.toNat - 2))
    (hd3 : vthd.toNat = v.digit (n.toNat - 3)) (hnorm : base ≤ 2 * vtop.toNat)
    (hinv : U₀ = q.val * V + u.val) (hlt : u.val < V * 2 ^ (64 * j1.toNat))
    (huz : ∀ p, j1.toNat + n.toNat ≤ p → u.digit p = 0)
    (hqz : ∀ p, p < j1.toNat → q.digit p = 0) :
    U₀ = (divNLoop2 v n hn3 hnv vtop vsec vthd dinv j1 q u hq hu).1.val * V +
        (divNLoop2 v n hn3 hnv vtop vsec vthd dinv j1 q u hq hu).2.val ∧
      (divNLoop2 v n hn3 hnv vtop vsec vthd dinv j1 q u hq hu).2.val < V ∧
      (∀ p, n.toNat ≤ p → (divNLoop2 v n hn3 hnv vtop vsec vthd dinv j1 q u hq hu).2.digit p = 0) := by
  have hVlt : V < 2 ^ (64 * n.toNat) := by rw [hV]; exact v.valUpTo_lt _
  have hv1 : 0 < vtop.toNat := by simp only [base_eq] at hnorm; lia
  obtain ⟨hVdec, hVpos⟩ := valUpTo_top3_spec v n.toNat hn3 vtop vsec vthd hd1 hd2 hd3 hv1
  rw [← hV] at hVdec hVpos
  have hv2 : v.valUpTo (n.toNat + 2) = V := by
    rw [hV, BigNat.valUpTo_eq_of_zero v n.toNat (n.toNat + 2) (by lia) (fun p hp _ => hvz p hp)]
  fun_induction divNLoop2 v n hn3 hnv vtop vsec vthd dinv j1 q u hq hu
  case case3 j1 q u hq hu h2 j hj _ _ _ _ _ _ _ _ r hr1 hr2 ih =>
    -- the estimate did not check: two one-digit steps
    obtain ⟨e1, e2, e3, e4⟩ := divNLoopTo_spec v n _ hnv vtop vsec dinv j j1 q u hq hu vtop vsec V U₀
      hV (hvz _ (Nat.le_refl _)) hd1 hd2 rfl rfl hnorm (by lia) hinv hlt huz hqz
    exact ih e1 e2 e3 e4
  case case4 j1 q u hq hu _ =>
    exact divNLoop_spec v n _ hnv vtop vsec dinv j1 q u hq hu vtop vsec V U₀ hV (hvz _ (Nat.le_refl _))
      hd1 hd2 rfl rfl hnorm hinv hlt huz hqz
  case case1 j1 q u hq hu h2 j hj hjn hjn1 hjnm1 hjnm2 hjnm3 hj1 e he u1 hu1 hcond ih =>
    have hj2 : j.toNat + 2 = j1.toNat := by lia
    have hZ : u.val = u.valUpTo (j.toNat + n.toNat + 2) := by
      rw [BigNat.val, BigNat.valUpTo_eq_of_zero u (j.toNat + n.toNat + 2) u.n (by lia)
        (fun p hp _ => huz p (by lia))]
    have hsplit := u.valUpTo_add j.toNat (n.toNat + 2)
    rw [show j.toNat + (n.toNat + 2) = j.toNat + n.toNat + 2 by lia] at hsplit
    have hWdec := valFrom_window5 u j.toNat n.toNat hn3 (u.get (j + n + 1) (by lia))
      (u.get (j + n) (by lia)) (u.get (j + n - 1) (by lia)) (u.get (j + n - 2) (by lia))
      (u.get (j + n - 3) (by lia)) (by rw [BigNat.get_toNat, hjn1]) (by rw [BigNat.get_toNat, hjn])
      (by rw [BigNat.get_toNat, hjnm1]) (by rw [BigNat.get_toNat, hjnm2])
      (by rw [BigNat.get_toNat, hjnm3])
    have hQ : u.valFrom j.toNat (n.toNat + 2) / V ≤ e.2.1.toNat + e.1.toNat * 2 ^ 64 :=
      estimate2_spec dinv _ _ _ _ _ vtop vsec vthd _ _ _ V _ hVdec (by rw [base_pow]; exact v.valUpTo_lt _)
        hWdec (by rw [base_pow]; exact u.valFrom_lt _ _) hv1 he
    obtain ⟨hu1z, k, -, -, ha⟩ := submul2_window e.2.1 e.1 v n hnv j u u1 (by lia) rfl V _ hV hVpos
      hVlt hsplit hQ (fun p hp => huz p (by lia))
    have hiff := (u1.top2_zero_iff (j.toNat + n.toNat)).trans (by rw [Nat.mul_add, Nat.pow_add])
    have hget0 : (u1.get (j + n) (by rw [hu1]; lia)).toNat = u1.digit (j.toNat + n.toNat) := by
      rw [BigNat.get_toNat, hjn]
    have hget1 : (u1.get (j + n + 1) (by rw [hu1]; lia)).toNat = u1.digit (j.toNat + n.toNat + 1) := by
      rw [BigNat.get_toNat, hjn1]
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hlt0 := hiff.mp ⟨by rw [← hget0, hcond.1]; rfl, by rw [← hget1, hcond.2]; rfl⟩
    rcases ha with ⟨e1, -, e3⟩ | ⟨-, -, e3⟩
    · obtain ⟨r1, r2, r3, r4⟩ := next2_spec q u u1 j (by lia) n.toNat V _ U₀ e.2.1 e.1 hVpos hVlt hinv
        (hZ.trans hsplit) (fun p hp => hqz p (by lia)) e1 (by lia) hu1z e3
      exact ih r1 r2 r3 r4
    · lia
  case case2 j1 q u hq hu h2 j hj hjn hjn1 hjnm1 hjnm2 hjnm3 hj1 e he u1 hu1 hcond r hr1 hr2 ih =>
    have hj2 : j.toNat + 2 = j1.toNat := by lia
    have hZ : u.val = u.valUpTo (j.toNat + n.toNat + 2) := by
      rw [BigNat.val, BigNat.valUpTo_eq_of_zero u (j.toNat + n.toNat + 2) u.n (by lia)
        (fun p hp _ => huz p (by lia))]
    have hsplit := u.valUpTo_add j.toNat (n.toNat + 2)
    rw [show j.toNat + (n.toNat + 2) = j.toNat + n.toNat + 2 by lia] at hsplit
    have hWdec := valFrom_window5 u j.toNat n.toNat hn3 (u.get (j + n + 1) (by lia))
      (u.get (j + n) (by lia)) (u.get (j + n - 1) (by lia)) (u.get (j + n - 2) (by lia))
      (u.get (j + n - 3) (by lia)) (by rw [BigNat.get_toNat, hjn1]) (by rw [BigNat.get_toNat, hjn])
      (by rw [BigNat.get_toNat, hjnm1]) (by rw [BigNat.get_toNat, hjnm2])
      (by rw [BigNat.get_toNat, hjnm3])
    have hQ : u.valFrom j.toNat (n.toNat + 2) / V ≤ e.2.1.toNat + e.1.toNat * 2 ^ 64 :=
      estimate2_spec dinv _ _ _ _ _ vtop vsec vthd _ _ _ V _ hVdec (by rw [base_pow]; exact v.valUpTo_lt _)
        hWdec (by rw [base_pow]; exact u.valFrom_lt _ _) hv1 he
    obtain ⟨hu1z, k, hk, hsub, -⟩ := submul2_window e.2.1 e.1 v n hnv j u u1 (by lia) rfl V _ hV
      hVpos hVlt hsplit hQ (fun p hp => huz p (by lia))
    -- the window is below `V base²`, so the estimate is at most two too big
    have hWV : u.valFrom j.toNat (n.toNat + 2) < V * (base * base) := by
      have e : V * 2 ^ (64 * j1.toNat) = 2 ^ (64 * j.toNat) * (V * (base * base)) := by
        rw [← hj2, show 64 * (j.toNat + 2) = 64 * j.toNat + 64 + 64 by lia, Nat.pow_add, Nat.pow_add]
        grind
      refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (64 * j.toNat)) ?_
      rw [← e]
      have := u.valUpTo_lt j.toNat
      lia
    have hQ2 : e.2.1.toNat + e.1.toNat * 2 ^ 64 ≤ u.valFrom j.toNat (n.toNat + 2) / V + 2 :=
      estimate2_le dinv _ _ _ _ _ vtop vsec vthd _ _ _ V _ hVdec (by rw [base_pow]; exact v.valUpTo_lt _)
        hWdec hnorm hWV he
    obtain ⟨f1, f2, f3⟩ := fixup2_spec v n j V _ _ hv2 hVpos hVlt (u.valUpTo_lt j.toNat) 2
      e.2.1 e.1 u1 (by rw [hu1]; lia) k hk hQ hQ2 hsub
    obtain ⟨r1, r2, r3, r4⟩ := next2_spec q u _ j (by lia) n.toNat V _ U₀ _ _ hVpos hVlt hinv
      (hZ.trans hsplit) (fun p hp => hqz p (by lia)) f1 (by simp; lia)
      (fun p hp => by rw [f3 p hp]; exact hu1z p hp) f2
    exact ih r1 r2 r3 r4

/-- `knuthLoop` runs algorithm D with one or two quotient digits per pass. -/
public theorem knuthLoop_spec (v : BigNat) (n : USize) (hn2 hnv) (j1 : USize) (q u : BigNat) (hq hu)
    (V U₀ : Nat) (hV : V = v.valUpTo n.toNat) (hvz : ∀ p, n.toNat ≤ p → v.digit p = 0)
    (hnorm : base ≤ 2 * v.digit (n.toNat - 1))
    (hinv : U₀ = q.val * V + u.val) (hlt : u.val < V * 2 ^ (64 * j1.toNat))
    (huz : ∀ p, j1.toNat + n.toNat ≤ p → u.digit p = 0)
    (hqz : ∀ p, p < j1.toNat → q.digit p = 0) :
    U₀ = (knuthLoop v n hn2 hnv j1 q u hq hu).1.val * V + (knuthLoop v n hn2 hnv j1 q u hq hu).2.val ∧
      (knuthLoop v n hn2 hnv j1 q u hq hu).2.val < V ∧
      (∀ p, n.toNat ≤ p → (knuthLoop v n hn2 hnv j1 q u hq hu).2.digit p = 0) := by
  have hn1 : (n - 1).toNat = n.toNat - 1 := toNat_pred (by lia)
  have hn2' : (n - 2).toNat = n.toNat - 2 := toNat_sub_two (by lia)
  have hd1 : (v.get (n - 1) (by lia)).toNat = v.digit (n.toNat - 1) := by rw [BigNat.get_toNat, hn1]
  have hd2 : (v.get (n - 2) (by lia)).toNat = v.digit (n.toNat - 2) := by rw [BigNat.get_toNat, hn2']
  unfold knuthLoop
  split
  · next h3 =>
    have hn3 : (n - 3).toNat = n.toNat - 3 := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by
        rcases System.Platform.numBits_eq with e | e <;> simp [USize.toNat_ofNat, e] <;> lia))]
      rcases System.Platform.numBits_eq with e | e <;> simp [USize.toNat_ofNat, e]
    exact divNLoop2_spec v n _ hnv _ _ _ _ j1 q u hq hu V U₀ hV hvz hd1 hd2
      (by rw [BigNat.get_toNat, hn3]) (by rw [hd1]; exact hnorm) hinv hlt huz hqz
  · exact divNLoop_spec v n _ hnv _ _ _ j1 q u hq hu _ _ V U₀ hV (hvz _ (Nat.le_refl _)) hd1 hd2 rfl rfl
      (by rw [hd1]; exact hnorm) hinv hlt huz hqz

/-! ## Normalization and the top level -/

public theorem BigNat.digit_eq_zero_of_val_lt (v : BigNat) (p : Nat) (h : v.val < 2 ^ (64 * p)) :
    v.digit p = 0 := by
  rw [← v.val_div_mod p, Nat.div_eq_of_lt h]

public theorem BigNat.valUpTo_of_zero (a : BigNat) (h : ∀ p, a.digit p = 0) (k : Nat) : a.valUpTo k = 0 := by
  rw [BigNat.valUpTo_eq_of_zero a 0 k (Nat.zero_le _) (fun p _ _ => h p)]; rfl

public theorem BigNat.val_of_zero (a : BigNat) (h : ∀ p, a.digit p = 0) : a.val = 0 := a.valUpTo_of_zero h _

/-- Shifting the divisor by `63 - log2 top` sets the high bit of its top digit without growing it. -/
public theorem knuth_norm (b v : BigNat) (hb : b.IsNorm) (hb2 : 2 ≤ b.n)
    (hv : v.val = b.val * 2 ^ (63 - Nat.log2 (b.digit (b.n - 1)))) (hvn : b.n ≤ v.n) :
    v.valUpTo b.n = v.val ∧ v.digit b.n = 0 ∧ 2 ^ 63 ≤ v.digit (b.n - 1) ∧
      v.val < 2 ^ (64 * b.n) := by
  have htop : b.digit (b.n - 1) ≠ 0 := by
    rcases hb with h | h
    · lia
    · exact h
  have htl := b.digit_lt (b.n - 1)
  have hbv : b.val = b.valUpTo (b.n - 1) + b.digit (b.n - 1) * 2 ^ (64 * (b.n - 1)) := by
    have h : b.valUpTo (b.n - 1 + 1) =
        b.valUpTo (b.n - 1) + b.digit (b.n - 1) * 2 ^ (64 * (b.n - 1)) := by rw [BigNat.valUpTo]
    rw [show b.n - 1 + 1 = b.n by lia] at h
    exact h
  have hlo := b.valUpTo_lt (b.n - 1)
  generalize b.digit (b.n - 1) = top at htop htl hv hbv
  generalize b.valUpTo (b.n - 1) = lo at hbv hlo
  have hL1 := Nat.log2_self_le htop
  have hL2 := Nat.lt_log2_self (n := top)
  have hL3 : Nat.log2 top < 64 := (Nat.log2_lt htop).mpr htl
  generalize hL : Nat.log2 top = L at hL1 hL2 hL3 hv
  generalize hX : 2 ^ (64 * (b.n - 1)) = X at hbv hlo
  have hXpos : 0 < X := by rw [← hX]; exact Nat.two_pow_pos _
  have hEpos : 0 < 2 ^ (63 - L) := Nat.two_pow_pos _
  have hBn : 2 ^ (64 * b.n) = X * 2 ^ 64 := by
    rw [← hX, ← Nat.pow_add, show 64 * (b.n - 1) + 64 = 64 * b.n by lia]
  have h4 : 2 ^ (L + 1) * X * 2 ^ (63 - L) = X * 2 ^ 64 := by
    rw [Nat.mul_comm (2 ^ (L + 1)) X, Nat.mul_assoc, ← Nat.pow_add, show L + 1 + (63 - L) = 64 by lia]
  have h6 : 2 ^ L * X * 2 ^ (63 - L) = X * 2 ^ 63 := by
    rw [Nat.mul_comm (2 ^ L) X, Nat.mul_assoc, ← Nat.pow_add, show L + (63 - L) = 63 by lia]
  have hup : v.val < X * 2 ^ 64 := by
    have h1 : lo + top * X < (top + 1) * X := by rw [Nat.add_mul, Nat.one_mul]; lia
    have h2 : (top + 1) * X ≤ 2 ^ (L + 1) * X := Nat.mul_le_mul_right _ hL2
    rw [hv, hbv, ← h4]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le h1 h2) hEpos
  have hdown : X * 2 ^ 63 ≤ v.val := by
    rw [hv, hbv, ← h6]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right X hL1) (Nat.le_add_left _ _))
  have hlt : v.val < 2 ^ (64 * b.n) := by rw [hBn]; exact hup
  have hzero : ∀ p, b.n ≤ p → v.digit p = 0 := fun p hp =>
    v.digit_eq_zero_of_val_lt p (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by lia) (by lia)))
  refine ⟨?_, hzero _ (Nat.le_refl _), ?_, hlt⟩
  · rw [BigNat.val, BigNat.valUpTo_eq_of_zero v b.n v.n hvn (fun p hp _ => hzero p hp)]
  · rw [← v.val_div_mod (b.n - 1), hX]
    have hq1 : 2 ^ 63 ≤ v.val / X := (Nat.le_div_iff_mul_le hXpos).mpr (by rw [Nat.mul_comm]; exact hdown)
    have hq2 : v.val / X < 2 ^ 64 := (Nat.div_lt_iff_lt_mul hXpos).mpr (by rw [Nat.mul_comm]; exact hup)
    rw [Nat.mod_eq_of_lt hq2]
    exact hq1

/-- The shifted dividend is below the shifted divisor times `2^(64 (a.n - b.n + 1))`. -/
public theorem knuth_lt (a b v u : BigNat) (hb : b.IsNorm) (hb2 : 2 ≤ b.n) (hba : b.n ≤ a.n) (s : Nat)
    (hv : v.val = b.val * 2 ^ s) (hu : u.val = a.val * 2 ^ s) :
    u.val < v.val * 2 ^ (64 * (a.n - b.n + 1)) := by
  rw [hu, hv]
  -- `a < b * B^(a.n - b.n + 1)` since `a < B^a.n` and `B^(b.n - 1) ≤ b`
  have h1 := a.val_lt
  have h2 := b.pow_le_val hb (by lia)
  have h3 : 2 ^ (64 * a.n) ≤ b.val * 2 ^ (64 * (a.n - b.n + 1)) := by
    rw [show 64 * a.n = 64 * (b.n - 1) + 64 * (a.n - b.n + 1) by lia, Nat.pow_add]
    exact Nat.mul_le_mul_right _ h2
  rw [Nat.mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le h1 h3) (Nat.two_pow_pos _)

/-- Quotient and remainder of the unshifted operands from the result `r` of the main loop. -/
public theorem knuth_core (a b v u : BigNat) (hb : b.IsNorm) (hb2 : 2 ≤ b.n) (s : Nat)
    (hv : v.val = b.val * 2 ^ s) (hu : u.val = a.val * 2 ^ s) (r : BigNat × BigNat)
    (h1 : u.val = r.1.val * v.val + r.2.val) (h2 : r.2.val < v.val) :
    r.1.val = a.val / b.val ∧ r.2.val = a.val % b.val * 2 ^ s := by
  have hbpos : 0 < b.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (b.pow_le_val hb (by lia))
  have hEpos : 0 < 2 ^ s := Nat.two_pow_pos _
  rw [hu, hv] at h1
  rw [hv] at h2
  have hdiv : a.val * 2 ^ s / (b.val * 2 ^ s) = r.1.val := by
    rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.mul_pos hbpos hEpos), Nat.div_eq_of_lt h2,
      Nat.zero_add]
  have hmod : a.val * 2 ^ s % (b.val * 2 ^ s) = r.2.val := by
    rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
  rw [Nat.mul_div_mul_right _ _ hEpos] at hdiv
  rw [Nat.mul_mod_mul_right] at hmod
  exact ⟨hdiv.symm, hmod.symm⟩

public theorem val_shiftDivisor (b : BigNat) (s : UInt64) (h) (hs : s.toNat < 64) :
    (shiftDivisor b b.usize b.usize_toNat s h).1.val = b.val * 2 ^ s.toNat := by
  unfold shiftDivisor
  split
  · next h0 =>
    have : s.toNat = 0 := by simpa [← UInt64.toNat_inj] using h0
    simp [this]
  · next h0 =>
    have hs0 : 0 < s.toNat := by
      have : s.toNat ≠ 0 := fun h' => h0 (by simpa [← UInt64.toNat_inj] using h')
      lia
    dsimp only
    rw [shlLoop_val _ _ _ hs0 hs _ _ _ (fun p => BigNat.digit_zeros _ _ _)
      (by rw [BigNat.n_zeros, b.usize_succ_toNat]; simp)]
    simp

public theorem val_shiftDividend (a : BigNat) (s : UInt64) (h) (hs : s.toNat < 64) :
    (shiftDividend a a.usize a.usize_toNat s h).1.val = a.val * 2 ^ s.toNat := by
  unfold shiftDividend
  split
  · next h0 =>
    have : s.toNat = 0 := by simpa [← UInt64.toNat_inj] using h0
    dsimp only
    rw [copyLoop_val _ _ _ _ _ (fun p => BigNat.digit_zeros _ _ _)
      (by rw [BigNat.n_zeros, a.usize_succ_toNat]; simp)]
    simp [this]
  · next h0 =>
    have hs0 : 0 < s.toNat := by
      have : s.toNat ≠ 0 := fun h' => h0 (by simpa [← UInt64.toNat_inj] using h')
      lia
    dsimp only
    rw [shlLoop_val _ _ _ hs0 hs _ _ _ (fun p => BigNat.digit_zeros _ _ _)
      (by rw [BigNat.n_zeros, a.usize_succ_toNat]; simp)]
    simp

public theorem val_knuthRem (u : BigNat) (lb : USize) (hlb) (s : UInt64) (h) (hs : s.toNat < 64)
    (hz : ∀ p, lb.toNat ≤ p → u.digit p = 0) :
    (knuthRem u lb hlb s h).val = u.val / 2 ^ s.toNat := by
  have ht : (u.take lb hlb).val = u.val := by
    rw [BigNat.val_take, BigNat.val, BigNat.valUpTo_eq_of_zero u lb.toNat u.n hlb (fun p hp _ => hz p hp)]
  unfold knuthRem
  split
  · next h0 =>
    have : s.toNat = 0 := by simpa [← UInt64.toNat_inj] using h0
    rw [ht, this]; simp
  · next h0 =>
    have hs0 : 0 < s.toNat := by
      have : s.toNat ≠ 0 := fun h' => h0 (by simpa [← UInt64.toNat_inj] using h')
      lia
    rw [shrLoop_val' _ _ _ _ hs0 hs _ _ _ _ (by simp), ← ht]
    congr 1
    have := (u.take lb hlb).valUpTo_add 0 lb.toNat
    rw [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.one_mul] at this
    rw [BigNat.val, BigNat.n_take, this]
    simp [BigNat.valUpTo]

public theorem knuthCore_spec (a b : BigNat) (h) (s : UInt64) (v u) (_ha : a.IsNorm) (hb : b.IsNorm)
    (hs32 : s.toNat < 64) (hsS : s.toNat = 63 - Nat.log2 (b.digit (b.n - 1)))
    (hv : v.1.val = b.val * 2 ^ s.toNat) (hu : u.1.val = a.val * 2 ^ s.toNat) :
    (knuthCore a b h s v u).1.val = a.val / b.val ∧ (knuthCore a b h s v u).2.val = a.val % b.val ∧
      (knuthCore a b h s v u).1.IsNorm ∧ (knuthCore a b h s v u).2.IsNorm := by
  have hla := a.usize_toNat
  have hlb := b.usize_toNat
  have hb2 := h.1
  have hba := h.2.1
  have hfit := h.2.2
  have hlb1 : (b.usize - 1).toNat = b.n - 1 := by rw [toNat_pred (by lia), hlb]
  have hlb2 : (b.usize - 2).toNat = b.n - 2 := by rw [toNat_sub_two (by lia), hlb]
  have hm : (a.usize - b.usize).toNat = a.n - b.n := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by lia)), hla, hlb]
  have hm1 : (a.usize - b.usize + 1).toNat = a.n - b.n + 1 := by
    rw [toNat_succ_of_lt_size (by have := maxBytes_lt; lia), hm]
  obtain ⟨hvV, hvz, hvtop, hvlt⟩ := knuth_norm b v.1 hb hb2 (hsS ▸ hv) (by have := v.2; lia)
  have hvz' : ∀ p, b.n ≤ p → v.1.digit p = 0 := fun p hp =>
    v.1.digit_eq_zero_of_val_lt p (Nat.lt_of_lt_of_le hvlt (Nat.pow_le_pow_right (by lia) (by lia)))
  have hlt := knuth_lt a b v.1 u.1 hb hb2 hba _ hv hu
  have hvV' : v.1.valUpTo b.usize.toNat = v.1.val := by have := hvV; rwa [← hlb] at this
  have hvz'' : v.1.digit b.usize.toNat = 0 := by have := hvz; rwa [← hlb] at this
  have hq0 : ∀ p, (BigNat.zeros (a.usize - b.usize + 1) (by lia)).digit p = 0 :=
    fun p => BigNat.digit_zeros _ _ _
  have hnorm : base ≤ 2 * v.1.digit (b.usize.toNat - 1) := by
    have e : b.usize.toNat - 1 = b.n - 1 := by lia
    rw [e]; simp only [base_eq]; lia
  obtain ⟨e1, e2, e3⟩ := knuthLoop_spec v.1 b.usize (by lia) v.2 (a.usize - b.usize + 1)
    (BigNat.zeros (a.usize - b.usize + 1) (by lia)) u.1 (by simp) (by have := u.2; lia) v.1.val
    u.1.val hvV'.symm (fun p hp => hvz' p (by lia)) hnorm (by rw [BigNat.val_of_zero _ hq0]; simp)
    (by rw [hm1]; exact hlt) (fun p hp => u.1.digit_of_n_le p (by have := u.2; lia)) (fun p _ => hq0 p)
  unfold knuthCore
  dsimp only
  obtain ⟨k1, k2⟩ := knuth_core a b v.1 u.1 hb hb2 _ hv hu _ e1 e2
  refine ⟨?_, ?_, BigNat.isNorm_normalize _, BigNat.isNorm_normalize _⟩
  · rw [BigNat.val_normalize]; exact k1
  · rw [BigNat.val_normalize, val_knuthRem _ _ _ _ _ hs32 e3, k2, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- Knuth's algorithm D computes quotient and remainder. -/
public theorem knuth_spec (a b : BigNat) (h) (ha : a.IsNorm) (hb : b.IsNorm) :
    (knuth a b h).1.val = a.val / b.val ∧ (knuth a b h).2.val = a.val % b.val ∧
      (knuth a b h).1.IsNorm ∧ (knuth a b h).2.IsNorm := by
  have hlb := b.usize_toNat
  have hb2 := h.1
  have hfit := h.2.2
  have hlb1 : (b.usize - 1).toNat = b.n - 1 := by rw [toNat_pred (by lia), hlb]
  have hS32 : (63 - (b.get (b.usize - 1) (by lia)).log2).toNat < 64 := by
    rw [toNat_shift31]; lia
  have hsS : (63 - (b.get (b.usize - 1) (by lia)).log2).toNat =
      63 - Nat.log2 (b.digit (b.n - 1)) := by
    rw [toNat_shift31, BigNat.get_toNat, hlb1]
  unfold knuth
  exact knuthCore_spec a b h _ _ _ ha hb hS32 hsS (val_shiftDivisor b _ _ hS32)
    (val_shiftDividend a _ _ hS32)

public theorem val_ofUInt64 (x : UInt64) : (ofUInt64 x).val = x.toNat ∧ (ofUInt64 x).IsNorm := by
  refine ⟨?_, BigNat.isNorm_normalize _⟩
  unfold ofUInt64
  dsimp only
  rw [BigNat.val_normalize, BigNat.val]
  simp [BigNat.valUpTo, BigNat.digit_set]

/-- Long division does not run out of memory if the dividend has room for one more digit. -/
public theorem divModBasecase_ok (a b : BigNat) (hfit : (a.n + 1) * 8 ≤ maxBytes) :
    (divModBasecase a b).ok := by
  unfold divModBasecase
  split
  · trivial
  split
  · trivial
  split
  · trivial
  · trivial

/--
Long division computes quotient and remainder (with `a / 0 = 0` and `a % 0 = a`) unless it runs out
of memory.
-/
public theorem divModBasecase_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hok : (divModBasecase a b).ok) :
    (divModBasecase a b).get.1.val = a.val / b.val ∧
      (divModBasecase a b).get.2.val = a.val % b.val ∧
      (divModBasecase a b).get.1.IsNorm ∧ (divModBasecase a b).get.2.IsNorm := by
  have hcmp := cmp_spec a b ha hb
  revert hok
  unfold divModBasecase
  split
  · next hlt =>
    intro _
    simp only [Res.pure_get]
    rw [hcmp] at hlt
    have hlt' : a.val < b.val := Nat.compare_eq_lt.mp (by simpa using hlt)
    exact ⟨by rw [BigNat.val_empty, Nat.div_eq_of_lt hlt'], by rw [Nat.mod_eq_of_lt hlt'],
      BigNat.isNorm_empty, ha⟩
  · next hnlt =>
    split
    · next h1 =>
      intro _
      have hn1 : b.n = 1 := by have := b.usize_toNat; rw [h1] at this; simpa using this.symm
      have hbv : b.val = b.digit 0 := by rw [BigNat.val, hn1]; simp [BigNat.valUpTo]
      have hd : (b.get 0 (by rw [USize.toNat_zero]; lia)).toNat = b.digit 0 := by rw [BigNat.get_toNat]; rfl
      have hd0 : 0 < (b.get 0 (by rw [USize.toNat_zero]; lia)).toNat := by
        rw [hd]
        rcases hb with h | h
        · lia
        · rw [hn1] at h; exact Nat.pos_of_ne_zero h
      obtain ⟨hq, hr, hqn⟩ := val_divModSmall a _ hd0
      dsimp only
      simp only [Res.pure_get]
      rw [hd] at hq hr
      obtain ⟨hv, hvn⟩ := val_ofUInt64 (divModSmall a (b.get 0 (by rw [USize.toNat_zero]; lia))).2
      refine ⟨by rw [hq, hbv], ?_, hqn, hvn⟩
      rw [hv, hr, hbv]
    · next h1 =>
      split
      · next h2 =>
        split
        · intro _
          exact knuth_spec a b ⟨h2.1, h2.2, ‹_›⟩ ha hb
        · exact False.elim
      · next h2 =>
        intro _
        simp only [Res.pure_get]
        -- only `b = 0` remains: a nonzero `b` longer than `a` would compare greater
        have hb0 : b.n = 0 := by
          have hn1 : b.n ≠ 1 := fun h' => h1 (by
            apply USize.toNat_inj.mp; rw [b.usize_toNat, h']; simp)
          rcases Nat.lt_or_ge b.n 2 with h | h
          · lia
          · exfalso
            have hgt : a.n < b.n := by lia
            have h3 := a.val_lt
            have h4 := b.pow_le_val hb (by lia)
            have h5 : 2 ^ (64 * a.n) ≤ 2 ^ (64 * (b.n - 1)) := Nat.pow_le_pow_right (by lia) (by lia)
            have hlt : a.val < b.val := by lia
            apply hnlt
            rw [hcmp]
            simp [Nat.compare_eq_lt.mpr hlt]
        have hbv : b.val = 0 := by rw [BigNat.val, hb0]; rfl
        exact ⟨by rw [hbv, BigNat.val_empty, Nat.div_zero], by rw [hbv, Nat.mod_zero], BigNat.isNorm_empty, ha⟩

end Lean.Runtime.Big

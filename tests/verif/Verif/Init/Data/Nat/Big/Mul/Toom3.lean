module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
public import Verif.Init.Data.Nat.Big.Kernel.Window

public import Verif.Init.Data.Nat.Big.Kernel.Add

/-! Correctness of the Toom-3 evaluation, interpolation and recomposition. -/

namespace Lean.Runtime.Big

open BigNat

public theorem toom3Eval_spec (x0 x1 x2 : BigNat) (h1 : x1.IsNorm)
    {k : Nat} (hk0 : x0.n ≤ k) (hk1 : x1.n ≤ k) (hk2 : x2.n ≤ k) (hk : (k + 5) * 8 ≤ maxBytes) :
    (toom3Eval x0 x1 x2).v1.val = x0.val + x1.val + x2.val ∧ (toom3Eval x0 x1 x2).v1.IsNorm ∧
      (if (toom3Eval x0 x1 x2).neg then -1 else 1) * ((toom3Eval x0 x1 x2).vm.val : Int) =
        (x0.val : Int) - x1.val + x2.val ∧ (toom3Eval x0 x1 x2).vm.IsNorm ∧
      (toom3Eval x0 x1 x2).v2.val = x0.val + 2 * x1.val + 4 * x2.val ∧
        (toom3Eval x0 x1 x2).v2.IsNorm := by
  have hs := n_get_add_le x0 x2 hk0 hk2
  obtain ⟨vs, ns⟩ := add_spec x0 x2 (add_ok x0 x2 (by lia))
  have hp := n_get_add_le (add x0 x2).get x1 (k := k + 1) hs (by lia)
  obtain ⟨vp, np⟩ := add_spec (add x0 x2).get x1 (add_ok _ _ (by lia))
  have ht1 := n_get_add_le x2 x2 hk2 hk2
  obtain ⟨vt1, nt1⟩ := add_spec x2 x2 (add_ok _ _ (by lia))
  have ht2 := n_get_add_le (add x2 x2).get x1 (k := k + 1) ht1 (by lia)
  obtain ⟨vt2, nt2⟩ := add_spec (add x2 x2).get x1 (add_ok _ _ (by lia))
  have ht3 := n_get_add_le (add (add x2 x2).get x1).get (add (add x2 x2).get x1).get ht2 ht2
  obtain ⟨vt3, nt3⟩ := add_spec (add (add x2 x2).get x1).get (add (add x2 x2).get x1).get
    (add_ok _ _ (by lia))
  obtain ⟨vp2, np2⟩ := add_spec (add (add (add x2 x2).get x1).get (add (add x2 x2).get x1).get).get x0
    (add_ok _ _ (by lia))
  simp only [toom3Eval]
  simp only [cmp_spec _ _ ns h1]
  refine ⟨by rw [vp, vs]; lia, np, ?_, ?_, by rw [vp2, vt3, vt2, vt1]; lia, np2⟩
  · by_cases hlt : (add x0 x2).get.val < x1.val
    · have e : (compare (add x0 x2).get.val x1.val == .lt) = true := by
        simp [Nat.compare_eq_lt, hlt]
      simp only [e]
      obtain ⟨vm, _⟩ := sub_spec x1 (add x0 x2).get h1 ns
      simp only [ite_true, vm]
      lia
    · have e : (compare (add x0 x2).get.val x1.val == .lt) = false := by
        simp [Nat.compare_eq_lt, hlt]
      simp only [e]
      obtain ⟨vm, _⟩ := sub_spec (add x0 x2).get x1 ns h1
      simp only [Bool.false_eq_true, ite_false, vm]
      lia
  · split
    · exact (sub_spec _ _ h1 ns).2
    · exact (sub_spec _ _ ns h1).2

public theorem toom3Interp_spec (r0 r1 rm : BigNat) (neg : Bool) (r2 ri : BigNat)
    (n0 : r0.IsNorm) (n1 : r1.IsNorm) (nm : rm.IsNorm) (n2 : r2.IsNorm) (ni : ri.IsNorm)
    (c0 c1 c2 c3 c4 : Nat) (e0 : r0.val = c0) (e1 : r1.val = c0 + c1 + c2 + c3 + c4)
    (em : (if neg then -1 else 1) * (rm.val : Int) = (c0 : Int) - c1 + c2 - c3 + c4)
    (e2 : r2.val = c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4) (ei : ri.val = c4) {L : Nat}
    (hL : L * 8 ≤ maxBytes) (s1 : r1.n + 2 ≤ L) (sm : rm.n + 2 ≤ L) (si : ri.n + 2 ≤ L) :
    (toom3Interp r0 r1 rm neg r2 ri).1.val = c1 ∧ (toom3Interp r0 r1 rm neg r2 ri).2.1.val = c2 ∧
      (toom3Interp r0 r1 rm neg r2 ri).2.2.val = c3 := by
  simp only [toom3Interp]
  have one : (1 : USize).toNat = 1 := usize_lit_toNat 1 (by decide)
  have two : (2 : USize).toNat = 2 := usize_lit_toNat 2 (by decide)
  have four : (4 : USize).toNat = 4 := usize_lit_toNat 4 (by decide)
  have three : (3 : UInt64).toNat = 3 := by decide
  have hr1 := r1.val_lt
  -- the even and odd parts
  have hrm : rm.val ≤ r1.val := by
    cases neg <;> simp at em <;> lia
  obtain ⟨vs, ns⟩ := add_spec r1 rm (add_ok r1 rm (by lia))
  obtain ⟨vd, nd⟩ := sub_spec r1 rm n1 nm
  generalize hS : (add r1 rm).get = S at vs ns
  generalize hD : sub r1 rm = D at vd nd
  have ht : (shiftRight (if neg then D else S) 1).val = c0 + c2 + c4 ∧
      (shiftRight (if neg then D else S) 1).IsNorm ∧
      (shiftRight (if neg then S else D) 1).val = c1 + c3 ∧
      (shiftRight (if neg then S else D) 1).IsNorm := by
    have a1 := val_shiftRight D 1
    have a2 := val_shiftRight S 1
    rw [one, Nat.pow_one] at a1 a2
    cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] at em ⊢ <;>
      refine ⟨?_, by simp [a1.2, a2.2], ?_, by simp [a1.2, a2.2]⟩ <;> simp only [a1.1, a2.1] <;>
      lia
  obtain ⟨vt1, nt1, vt2, nt2⟩ := ht
  generalize shiftRight (if neg then D else S) 1 = T1 at vt1 nt1
  generalize shiftRight (if neg then S else D) 1 = T2 at vt2 nt2
  obtain ⟨va, na⟩ := sub_spec T1 r0 nt1 n0
  obtain ⟨ve2, ne2⟩ := sub_spec (sub T1 r0) ri na ni
  have ve2' : (sub (sub T1 r0) ri).val = c2 := by rw [ve2, va]; lia
  have he2n : (sub (sub T1 r0) ri).n ≤ r1.n :=
    BigNat.n_le_of_val_lt _ ne2 _ (by rw [ve2']; lia)
  obtain ⟨vl4, nl4⟩ := val_shiftLeft ri 4 (shiftLeft_ok ri 4 (by rw [four]; lia))
  obtain ⟨vl2, nl2⟩ := val_shiftLeft (sub (sub T1 r0) ri) 2 (shiftLeft_ok _ 2 (by rw [two]; lia))
  rw [four] at vl4
  rw [two] at vl2
  obtain ⟨vb1, nb1⟩ := sub_spec r2 r0 n2 n0
  obtain ⟨vb2, nb2⟩ := sub_spec (sub r2 r0) (shiftLeft ri 4).get nb1 nl4
  obtain ⟨vb3, nb3⟩ := sub_spec (sub (sub r2 r0) (shiftLeft ri 4).get)
    (shiftLeft (sub (sub T1 r0) ri) 2).get nb2 nl2
  obtain ⟨vu, nu⟩ := val_shiftRight (sub (sub (sub r2 r0) (shiftLeft ri 4).get)
    (shiftLeft (sub (sub T1 r0) ri) 2).get) 1
  rw [one, Nat.pow_one] at vu
  have vu' : (shiftRight (sub (sub (sub r2 r0) (shiftLeft ri 4).get)
      (shiftLeft (sub (sub T1 r0) ri) 2).get) 1).val = c1 + 4 * c3 := by
    rw [vu, vb3, vb2, vb1, vl4, vl2, ve2']; lia
  obtain ⟨vw, nw⟩ := sub_spec _ T2 nu nt2
  obtain ⟨vq', nq⟩ := val_divExact (sub (shiftRight (sub (sub (sub r2 r0)
    (shiftLeft ri 4).get) (shiftLeft (sub (sub T1 r0) ri) 2).get) 1) T2) 3 12297829382473034411
    (by decide) (by decide) c3 (by rw [three, vw, vu', vt2]; lia)
  obtain ⟨vr, -⟩ := sub_spec T2 _ nt2 nq
  refine ⟨?_, ve2', vq'⟩
  rw [vr, vq', vt2]; lia

public theorem addClamp_spec (c : BigNat) (co len : USize) (hc) (s : BigNat) :
    (addClamp c co len hc s).valFrom co.toNat len.toNat =
        (c.valFrom co.toNat len.toNat + s.val) % 2 ^ (64 * len.toNat) ∧
      Frame c (addClamp c co len hc s) co.toNat len.toNat := by
  unfold addClamp
  split
  · next h =>
    have := addWin_spec c co len hc s 0 s.usize (by rw [usize_toNat]; simp)
      (USize.le_iff_toNat_le.mp h) 0 (by simp) 0 (by simp)
    simp only [USize.toNat_zero, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
      Nat.sub_zero, usize_toNat, Nat.add_zero] at this
    rw [BigNat.val_eq_valFrom s]
    exact this
  · next h =>
    have hl := not_le_toNat h
    rw [usize_toNat] at hl
    have := addWin_spec c co len hc s 0 len (by simp; lia) (by lia) 0 (by simp) 0 (by simp)
    simp only [USize.toNat_zero, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
      Nat.sub_zero, Nat.add_zero, UInt64.toNat_zero] at this
    refine ⟨?_, this.2⟩
    rw [this.1]
    have hs := s.valUpTo_add len.toNat (s.n - len.toNat)
    rw [show len.toNat + (s.n - len.toNat) = s.n by lia] at hs
    have e : s.val % 2 ^ (64 * len.toNat) = s.valFrom 0 len.toNat := by
      rw [BigNat.valFrom_zero, BigNat.val, hs, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (s.valUpTo_lt _)]
    rw [← e, Nat.add_mod_mod]

/-- Replacing the digits `[o, o + l)` inside a window `[q, q + L)`. -/
theorem toom3_frame_valFrom {c c' : BigNat} {o l : Nat} (hf : Frame c c' o l) (q L : Nat)
    (h : q ≤ o ∧ o + l ≤ q + L) :
    c'.valFrom q L + 2 ^ (64 * (o - q)) * c.valFrom o l =
      c.valFrom q L + 2 ^ (64 * (o - q)) * c'.valFrom o l := by
  obtain ⟨r, hr⟩ : ∃ r, L = (o - q) + (l + r) := ⟨q + L - o - l, by lia⟩
  subst hr
  rw [c.valFrom_add q (o - q) (l + r), c'.valFrom_add q (o - q) (l + r),
    show q + (o - q) = o by lia, c.valFrom_add o l r, c'.valFrom_add o l r,
    hf.valFrom q (o - q) (Or.inl (by lia)), hf.valFrom (o + l) r (Or.inr (by lia))]
  generalize (2 : Nat) ^ (64 * (o - q)) = Y
  generalize (2 : Nat) ^ (64 * l) = Z
  grind

/-- A window holding a value below `2^(64 m)` splits into that value and zeros. -/
theorem toom3_split_lt (c : BigNat) (o l m V : Nat) (h : c.valFrom o l = V)
    (hV : V < 2 ^ (64 * m)) (hm : m ≤ l) :
    c.valFrom o m = V ∧ c.valFrom (o + m) (l - m) = 0 := by
  have e := c.valFrom_add o m (l - m)
  rw [show m + (l - m) = l by lia, h] at e
  have hlo := c.valFrom_lt o m
  have hz : c.valFrom (o + m) (l - m) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    have : 2 ^ (64 * m) ≤ 2 ^ (64 * m) * c.valFrom (o + m) (l - m) :=
      Nat.le_mul_of_pos_right _ hp
    lia
  rw [hz, Nat.mul_zero, Nat.add_zero] at e
  exact ⟨e.symm, hz⟩

theorem toom3_mod_aux (L Y D M : Nat) (hL : L < D) :
    L + D * (Y % M) = (L + D * Y) % (D * M) := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp
  have hd := Nat.div_add_mod Y M
  have hr := Nat.mod_lt Y hM
  have e : L + D * Y = (L + D * (Y % M)) + (D * M) * (Y / M) := by
    rw [Nat.mul_assoc]
    conv => lhs; rw [← hd]
    rw [Nat.mul_add]; lia
  have : D * (Y % M + 1) ≤ D * M := Nat.mul_le_mul_left _ hr
  rw [Nat.mul_add, Nat.mul_one] at this
  have hlt : L + D * (Y % M) < D * M := by lia
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Adding into the top part `[o + d, o + l)` of a window adds `2^(64 d)` times as much. -/
theorem toom3_shift_add {c c' : BigNat} {o l d x : Nat} (hd : d ≤ l)
    (hv : c'.valFrom (o + d) (l - d) = (c.valFrom (o + d) (l - d) + x) % 2 ^ (64 * (l - d)))
    (hf : Frame c c' (o + d) (l - d)) :
    c'.valFrom o l = (c.valFrom o l + 2 ^ (64 * d) * x) % 2 ^ (64 * l) := by
  have e := c.valFrom_add o d (l - d)
  have e' := c'.valFrom_add o d (l - d)
  rw [show d + (l - d) = l by lia] at e e'
  rw [e', e, hf.valFrom o d (Or.inl (by lia)), hv,
    show 64 * l = 64 * d + 64 * (l - d) by lia, Nat.pow_add,
    toom3_mod_aux _ _ _ _ (c.valFrom_lt o d)]
  congr 1
  rw [Nat.mul_add]; lia

theorem toom3_compose_aux {c C1 C2 C3 C4 C5 C6 : BigNat} {o : USize} {n k : Nat} {r0 ri : BigNat}
    {x1 x2 x3 : Nat} {L0 z2 q2 p3 z3 q3 p4 q4 p5 q5 p6 q6 : USize}
    (hk : 4 * k ≤ 2 * n) (h0 : r0.n ≤ 2 * k) (hi : ri.n + 4 * k ≤ 2 * n)
    (z : C1.valFrom o.toNat L0.toNat = 0 ∧ Frame c C1 o.toNat L0.toNat) (hL0 : L0.toNat = 2 * n)
    (s2 : C2.valFrom o.toNat q2.toNat = r0.valFrom z2.toNat q2.toNat ∧ Frame C1 C2 o.toNat q2.toNat)
    (hz2 : z2.toNat = 0) (hq2 : q2.toNat = r0.n)
    (s3 : C3.valFrom p3.toNat q3.toNat = ri.valFrom z3.toNat q3.toNat ∧
      Frame C2 C3 p3.toNat q3.toNat)
    (hp3 : p3.toNat = o.toNat + 4 * k) (hz3 : z3.toNat = 0) (hq3 : q3.toNat = ri.n)
    (s4 : C4.valFrom p4.toNat q4.toNat = (C3.valFrom p4.toNat q4.toNat + x1) % 2 ^ (64 * q4.toNat) ∧
      Frame C3 C4 p4.toNat q4.toNat)
    (hp4 : p4.toNat = o.toNat + k) (hq4 : q4.toNat = 2 * n - k)
    (s5 : C5.valFrom p5.toNat q5.toNat = (C4.valFrom p5.toNat q5.toNat + x2) % 2 ^ (64 * q5.toNat) ∧
      Frame C4 C5 p5.toNat q5.toNat)
    (hp5 : p5.toNat = o.toNat + 2 * k) (hq5 : q5.toNat = 2 * n - 2 * k)
    (s6 : C6.valFrom p6.toNat q6.toNat = (C5.valFrom p6.toNat q6.toNat + x3) % 2 ^ (64 * q6.toNat) ∧
      Frame C5 C6 p6.toNat q6.toNat)
    (hp6 : p6.toNat = o.toNat + 3 * k) (hq6 : q6.toNat = 2 * n - 3 * k) :
    C6.valFrom o.toNat (2 * n) =
        (r0.val + x1 * 2 ^ (64 * k) + x2 * 2 ^ (64 * (2 * k)) + x3 * 2 ^ (64 * (3 * k)) +
          ri.val * 2 ^ (64 * (4 * k))) % 2 ^ (64 * (2 * n)) ∧
      Frame c C6 o.toNat (2 * n) := by
  rw [hL0] at z
  rw [hz2, hq2, ← BigNat.val_eq_valFrom] at s2
  rw [hz3, hq3, hp3, ← BigNat.val_eq_valFrom] at s3
  rw [hp4, hq4] at s4
  rw [hp5, hq5] at s5
  rw [hp6, hq6] at s6
  have hr0 : r0.val < 2 ^ (64 * (4 * k)) :=
    Nat.lt_of_lt_of_le r0.val_lt (Nat.pow_le_pow_right (by lia) (by lia))
  have v2 : C2.valFrom o.toNat (2 * n) = r0.val := by
    have f := toom3_frame_valFrom s2.2 o.toNat (2 * n) (by lia)
    have := (toom3_split_lt C1 o.toNat (2 * n) r0.n 0 z.1 (Nat.two_pow_pos _) (by lia)).1
    rw [this, s2.1, z.1] at f
    simpa using f
  have v2' : C2.valFrom (o.toNat + 4 * k) ri.n = 0 := by
    have a := (toom3_split_lt C2 o.toNat (2 * n) (4 * k) r0.val v2 hr0 (by lia)).2
    exact (toom3_split_lt C2 _ _ ri.n 0 a (Nat.two_pow_pos _) (by lia)).1
  have v3 : C3.valFrom o.toNat (2 * n) = r0.val + 2 ^ (64 * (4 * k)) * ri.val := by
    have f := toom3_frame_valFrom s3.2 o.toNat (2 * n) (by lia)
    rw [v2', s3.1, v2, show o.toNat + 4 * k - o.toNat = 4 * k by lia] at f
    simpa using f
  have v4 := toom3_shift_add (o := o.toNat) (l := 2 * n) (d := k) (by lia)
    (by rw [show 2 * n - k = 2 * n - k by rfl]; exact s4.1) s4.2
  have v5 := toom3_shift_add (o := o.toNat) (l := 2 * n) (d := 2 * k) (by lia) s5.1 s5.2
  have v6 := toom3_shift_add (o := o.toNat) (l := 2 * n) (d := 3 * k) (by lia) s6.1 s6.2
  refine ⟨?_, ?_⟩
  · rw [v6, v5, v4, v3, Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod]
    congr 1
    grind
  · exact ((((z.2.trans s2.2 (by lia)).trans s3.2 (by lia)).trans s4.2 (by lia)).trans
      s5.2 (by lia)).trans s6.2 (by lia)

public theorem toom3Compose_spec (c : BigNat) (co n k : USize) (hc hk) (r0 e1 e2 e3 ri : BigNat)
    (h0 hi) :
    (toom3Compose c co n k hc hk r0 e1 e2 e3 ri h0 hi).valFrom co.toNat (2 * n.toNat) =
        (r0.val + e1.val * 2 ^ (64 * k.toNat) + e2.val * 2 ^ (64 * (2 * k.toNat)) +
          e3.val * 2 ^ (64 * (3 * k.toNat)) + ri.val * 2 ^ (64 * (4 * k.toNat))) %
            2 ^ (64 * (2 * n.toNat)) ∧
      Frame c (toom3Compose c co n k hc hk r0 e1 e2 e3 ri h0 hi) co.toNat (2 * n.toNat) := by
  have en : (n + n).toNat = 2 * n.toNat := (c.add_toNat (by lia)).trans (by lia)
  have e2k : (k + k).toNat = 2 * k.toNat := (c.add_toNat (by lia)).trans (by lia)
  have e3k : (k + k + k).toNat = 3 * k.toNat := by rw [c.add_toNat (by rw [e2k]; lia), e2k]; lia
  have e4k : (k + k + k + k).toNat = 4 * k.toNat := by
    rw [c.add_toNat (by rw [e3k]; lia), e3k]; lia
  have l1 : (n + n - k).toNat = 2 * n.toNat - k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en]; lia)), en]
  have l2 : (n + n - (k + k)).toNat = 2 * n.toNat - 2 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, e2k]; lia)), en, e2k]
  have l3 : (n + n - (k + k + k)).toNat = 2 * n.toNat - 3 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, e3k]; lia)), en, e3k]
  have ec1 : (co + k).toNat = co.toNat + k.toNat := c.add_toNat (by lia)
  have ec2 : (co + (k + k)).toNat = co.toNat + 2 * k.toNat := by
    rw [c.add_toNat (by rw [e2k]; lia), e2k]
  have ec3 : (co + (k + k + k)).toNat = co.toNat + 3 * k.toNat := by
    rw [c.add_toNat (by rw [e3k]; lia), e3k]
  have ec4 : (co + (k + k + k + k)).toNat = co.toNat + 4 * k.toNat := by
    rw [c.add_toNat (by rw [e4k]; lia), e4k]
  dsimp only [toom3Compose]
  apply toom3_compose_aux hk h0 hi
  case s6 => exact addClamp_spec _ _ _ _ _
  case s5 => exact addClamp_spec _ _ _ _ _
  case s4 => exact addClamp_spec _ _ _ _ _
  case s3 => exact copyWin_spec _ _ _ _ _ _ _
  case s2 => exact copyWin_spec _ _ _ _ _ _ _
  case z => exact zeroWin_spec _ _ _ _
  all_goals first | assumption | simp [usize_toNat]

end Lean.Runtime.Big

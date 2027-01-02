module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
public import Verif.Init.Data.Nat.Big.Mul.Toom3

/-! Correctness of the Toom-4 evaluation and interpolation. -/

namespace Lean.Runtime.Big

open BigNat

theorem toom4_shl (x : BigNat) (s : USize) (m : Nat) (hm : 2 ^ s.toNat = m) (hs : s.toNat < 64)
    (hsz : (x.n + 1) * 8 ≤ maxBytes) :
    (shl x s).val = x.val * m ∧ (shl x s).IsNorm ∧ (shl x s).n ≤ x.n + 1 := by
  have hok := shiftLeft_ok x s (by rw [Nat.div_eq_of_lt hs]; lia)
  obtain ⟨v, nn⟩ := val_shiftLeft x s hok
  exact ⟨by simp only [shl]; rw [v, hm], nn, n_shl_le x s hs (Nat.le_refl _)⟩

theorem toom4_add (x y : BigNat) {m : Nat} (hx : x.n ≤ m) (hy : y.n ≤ m)
    (h : (m + 1) * 8 ≤ maxBytes) :
    (add x y).get.val = x.val + y.val ∧ (add x y).get.IsNorm ∧ (add x y).get.n ≤ m + 1 :=
  ⟨(add_spec x y (add_ok x y (by lia))).1, (add_spec x y (add_ok x y (by lia))).2,
    n_get_add_le x y hx hy⟩

theorem toom4_absSub (x y : BigNat) (hx : x.IsNorm) (hy : y.IsNorm) :
    (if (absSub x y).2 then -1 else 1) * ((absSub x y).1.val : Int) = (x.val : Int) - y.val ∧
      (absSub x y).1.IsNorm := by
  unfold absSub
  rw [cmp_spec _ _ hx hy]
  by_cases hlt : x.val < y.val
  · have e : (compare x.val y.val == .lt) = true := by simp [Nat.compare_eq_lt, hlt]
    simp only [e, ite_true]
    obtain ⟨v, nn⟩ := sub_spec y x hy hx
    exact ⟨by rw [v]; lia, nn⟩
  · have e : (compare x.val y.val == .lt) = false := by simp [Nat.compare_eq_lt, hlt]
    simp only [e, Bool.false_eq_true, ite_false]
    obtain ⟨v, nn⟩ := sub_spec x y hx hy
    exact ⟨by rw [v]; lia, nn⟩

public theorem toom4Eval_spec (x0 x1 x2 x3 : BigNat) {k : Nat} (hk0 : x0.n ≤ k) (hk1 : x1.n ≤ k)
    (hk2 : x2.n ≤ k) (hk3 : x3.n ≤ k) (hk : (k + 8) * 8 ≤ maxBytes) :
    (toom4Eval x0 x1 x2 x3).v1.val = x0.val + x1.val + x2.val + x3.val ∧
      (toom4Eval x0 x1 x2 x3).v1.IsNorm ∧
    (if (toom4Eval x0 x1 x2 x3).vm1.2 then -1 else 1) * ((toom4Eval x0 x1 x2 x3).vm1.1.val : Int) =
        (x0.val : Int) - x1.val + x2.val - x3.val ∧ (toom4Eval x0 x1 x2 x3).vm1.1.IsNorm ∧
    (toom4Eval x0 x1 x2 x3).v2.val = x0.val + 2 * x1.val + 4 * x2.val + 8 * x3.val ∧
      (toom4Eval x0 x1 x2 x3).v2.IsNorm ∧
    (if (toom4Eval x0 x1 x2 x3).vm2.2 then -1 else 1) *
        ((toom4Eval x0 x1 x2 x3).vm2.1.val : Int) =
        (x0.val : Int) - 2 * x1.val + 4 * x2.val - 8 * x3.val ∧
      (toom4Eval x0 x1 x2 x3).vm2.1.IsNorm ∧
    (toom4Eval x0 x1 x2 x3).vh.val = 8 * x0.val + 4 * x1.val + 2 * x2.val + x3.val ∧
      (toom4Eval x0 x1 x2 x3).vh.IsNorm := by
  have one : (1 : USize).toNat = 1 := usize_lit_toNat 1 (by decide)
  have two : (2 : USize).toNat = 2 := usize_lit_toNat 2 (by decide)
  have three : (3 : USize).toNat = 3 := usize_lit_toNat 3 (by decide)
  obtain ⟨vs2, -, ns2⟩ := toom4_shl x2 2 4 (by rw [two]) (by rw [two]; decide) (by lia)
  obtain ⟨vs1, -, ns1⟩ := toom4_shl x1 1 2 (by rw [one]) (by rw [one]; decide) (by lia)
  obtain ⟨vs3, -, ns3⟩ := toom4_shl x3 3 8 (by rw [three]) (by rw [three]; decide) (by lia)
  obtain ⟨vt0, -, nt0⟩ := toom4_shl x0 3 8 (by rw [three]) (by rw [three]; decide) (by lia)
  obtain ⟨vt1, -, nt1⟩ := toom4_shl x1 2 4 (by rw [two]) (by rw [two]; decide) (by lia)
  obtain ⟨vt2, -, nt2⟩ := toom4_shl x2 1 2 (by rw [one]) (by rw [one]; decide) (by lia)
  obtain ⟨ve, nve, sve⟩ := toom4_add x0 x2 hk0 hk2 (by lia)
  obtain ⟨vo, nvo, svo⟩ := toom4_add x1 x3 hk1 hk3 (by lia)
  obtain ⟨ve2, nve2, sve2⟩ := toom4_add x0 (shl x2 2) (m := k + 1) (by lia) (by lia) (by lia)
  obtain ⟨vo2, nvo2, svo2⟩ := toom4_add (shl x1 1) (shl x3 3) (m := k + 1) (by lia) (by lia) (by lia)
  obtain ⟨vp1, np1, -⟩ := toom4_add (add x0 x2).get (add x1 x3).get (m := k + 1) sve svo (by lia)
  obtain ⟨vp2, np2, -⟩ := toom4_add (add x0 (shl x2 2)).get (add (shl x1 1) (shl x3 3)).get
    (m := k + 2) sve2 svo2 (by lia)
  obtain ⟨vh1, -, sh1⟩ := toom4_add (shl x0 3) (shl x1 2) (m := k + 1) (by lia) (by lia) (by lia)
  obtain ⟨vh2, -, sh2⟩ := toom4_add (shl x2 1) x3 (m := k + 1) (by lia) (by lia) (by lia)
  obtain ⟨vh, nh, -⟩ := toom4_add (add (shl x0 3) (shl x1 2)).get (add (shl x2 1) x3).get
    (m := k + 2) sh1 sh2 (by lia)
  obtain ⟨am1, nm1⟩ := toom4_absSub (add x0 x2).get (add x1 x3).get nve nvo
  obtain ⟨am2, nm2⟩ := toom4_absSub (add x0 (shl x2 2)).get (add (shl x1 1) (shl x3 3)).get nve2 nvo2
  simp only [toom4Eval]
  refine ⟨by rw [vp1, ve, vo]; lia, np1, am1.trans (by rw [ve, vo]; push_cast; lia), nm1,
    by rw [vp2, ve2, vo2, vs2, vs1, vs3]; lia, np2,
    am2.trans (by rw [ve2, vo2, vs2, vs1, vs3]; push_cast; lia), nm2,
    by rw [vh, vh1, vh2, vt0, vt1, vt2]; lia, nh⟩

theorem toom4_hh_arith (c0 c1 c2 c3 c4 c5 c6 : Nat) :
    (64 * c0 + 32 * c1 + 16 * c2 + 8 * c3 + 4 * c4 + 2 * c5 + c6 - c0 * 64 - c2 * 16 - c4 * 4 -
      c6) / 2 = 16 * c1 + 4 * c3 + c5 := by
  lia

theorem toom4_parts1 (r1 rm1 S1 D1 : BigNat) (neg1 : Bool) (c0 c1 c2 c3 c4 c5 c6 : Nat)
    (e1 : r1.val = c0 + c1 + c2 + c3 + c4 + c5 + c6)
    (em1 : (if neg1 then -1 else 1) * (rm1.val : Int) =
      (c0 : Int) - c1 + c2 - c3 + c4 - c5 + c6)
    (vs1 : S1.val = r1.val + rm1.val) (vd1 : D1.val = r1.val - rm1.val) :
    (shiftRight (if neg1 then D1 else S1) 1).val = c0 + c2 + c4 + c6 ∧
      (shiftRight (if neg1 then D1 else S1) 1).IsNorm ∧
      (shiftRight (if neg1 then S1 else D1) 1).val = c1 + c3 + c5 ∧
      (shiftRight (if neg1 then S1 else D1) 1).IsNorm := by
  have one : (1 : USize).toNat = 1 := usize_lit_toNat 1 (by decide)
  have a1 := val_shiftRight D1 1
  have a2 := val_shiftRight S1 1
  rw [one, Nat.pow_one] at a1 a2
  cases neg1 <;> simp only [Bool.false_eq_true, ite_false, ite_true] at em1 ⊢ <;>
    refine ⟨?_, by simp [a1.2, a2.2], ?_, by simp [a1.2, a2.2]⟩ <;> simp only [a1.1, a2.1] <;>
    lia

theorem toom4_parts2 (r2 rm2 S2 D2 : BigNat) (neg2 : Bool) (c0 c1 c2 c3 c4 c5 c6 : Nat)
    (e2 : r2.val = c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6)
    (em2 : (if neg2 then -1 else 1) * (rm2.val : Int) =
      (c0 : Int) - 2 * c1 + 4 * c2 - 8 * c3 + 16 * c4 - 32 * c5 + 64 * c6)
    (vs2 : S2.val = r2.val + rm2.val) (vd2 : D2.val = r2.val - rm2.val) :
    (shiftRight (if neg2 then D2 else S2) 1).val = c0 + 4 * c2 + 16 * c4 + 64 * c6 ∧
      (shiftRight (if neg2 then D2 else S2) 1).IsNorm ∧
      (shiftRight (if neg2 then S2 else D2) 2).val = c1 + 4 * c3 + 16 * c5 ∧
      (shiftRight (if neg2 then S2 else D2) 2).IsNorm := by
  have one : (1 : USize).toNat = 1 := usize_lit_toNat 1 (by decide)
  have two : (2 : USize).toNat = 2 := usize_lit_toNat 2 (by decide)
  have a1 := val_shiftRight D2 1
  have a2 := val_shiftRight S2 1
  have a3 := val_shiftRight D2 2
  have a4 := val_shiftRight S2 2
  rw [one, Nat.pow_one] at a1 a2
  rw [two, show (2 : Nat) ^ 2 = 4 from rfl] at a3 a4
  cases neg2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] at em2 ⊢ <;>
    refine ⟨?_, by simp [a1.2, a2.2], ?_, by simp [a3.2, a4.2]⟩ <;>
    simp only [a1.1, a2.1, a3.1, a4.1] <;> lia

theorem toom4_hh (rh r0 C2 C4 ri : BigNat) (nh : rh.IsNorm) (ni : ri.IsNorm) (c0 c1 c2 c3 c4 c5 c6 : Nat)
    (eh : rh.val = 64 * c0 + 32 * c1 + 16 * c2 + 8 * c3 + 4 * c4 + 2 * c5 + c6)
    (e0 : r0.val = c0) (ei : ri.val = c6) (v2 : C2.val = c2) (v4 : C4.val = c4) {L : Nat}
    (hL : L * 8 ≤ maxBytes) (s0 : r0.n + 3 ≤ L) (s2 : C2.n + 3 ≤ L) (s4 : C4.n + 3 ≤ L) :
    (shiftRight (sub (sub (sub (sub rh (shl r0 6)) (shl C2 4)) (shl C4 2)) ri) 1).val =
        16 * c1 + 4 * c3 + c5 ∧
      (shiftRight (sub (sub (sub (sub rh (shl r0 6)) (shl C2 4)) (shl C4 2)) ri) 1).IsNorm := by
  have one : (1 : USize).toNat = 1 := usize_lit_toNat 1 (by decide)
  have two : (2 : USize).toNat = 2 := usize_lit_toNat 2 (by decide)
  have four : (4 : USize).toNat = 4 := usize_lit_toNat 4 (by decide)
  have six : (6 : USize).toNat = 6 := usize_lit_toNat 6 (by decide)
  obtain ⟨vq0, nq0, -⟩ := toom4_shl r0 6 64 (by rw [six]) (by rw [six]; decide) (by lia)
  obtain ⟨vq2, nq2, -⟩ := toom4_shl C2 4 16 (by rw [four]) (by rw [four]; decide) (by lia)
  obtain ⟨vq4, nq4, -⟩ := toom4_shl C4 2 4 (by rw [two]) (by rw [two]; decide) (by lia)
  obtain ⟨va, na⟩ := sub_spec rh (shl r0 6) nh nq0
  obtain ⟨vb, nb⟩ := sub_spec _ (shl C2 4) na nq2
  obtain ⟨vc, nc⟩ := sub_spec _ (shl C4 2) nb nq4
  obtain ⟨vd, nd⟩ := sub_spec _ ri nc ni
  have := val_shiftRight (sub (sub (sub (sub rh (shl r0 6)) (shl C2 4)) (shl C4 2)) ri) 1
  rw [one, Nat.pow_one] at this
  refine ⟨?_, this.2⟩
  rw [this.1, vd, vc, vb, va, vq0, vq2, vq4, v2, v4, eh, e0, ei]
  exact toom4_hh_arith c0 c1 c2 c3 c4 c5 c6

public theorem toom4Interp_spec (r0 r1 rm1 : BigNat) (neg1 : Bool) (r2 rm2 : BigNat) (neg2 : Bool)
    (rh ri : BigNat) (n0 : r0.IsNorm) (n1 : r1.IsNorm) (nm1 : rm1.IsNorm) (n2 : r2.IsNorm)
    (nm2 : rm2.IsNorm) (nh : rh.IsNorm) (ni : ri.IsNorm) (c0 c1 c2 c3 c4 c5 c6 : Nat)
    (e0 : r0.val = c0) (e1 : r1.val = c0 + c1 + c2 + c3 + c4 + c5 + c6)
    (em1 : (if neg1 then -1 else 1) * (rm1.val : Int) =
      (c0 : Int) - c1 + c2 - c3 + c4 - c5 + c6)
    (e2 : r2.val = c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6)
    (em2 : (if neg2 then -1 else 1) * (rm2.val : Int) =
      (c0 : Int) - 2 * c1 + 4 * c2 - 8 * c3 + 16 * c4 - 32 * c5 + 64 * c6)
    (eh : rh.val = 64 * c0 + 32 * c1 + 16 * c2 + 8 * c3 + 4 * c4 + 2 * c5 + c6) (ei : ri.val = c6)
    {L : Nat} (hL : L * 8 ≤ maxBytes) (s0 : r0.n + 3 ≤ L) (s1 : r1.n + 3 ≤ L) (sm1 : rm1.n + 3 ≤ L)
    (s2 : r2.n + 3 ≤ L) (sm2 : rm2.n + 3 ≤ L) (sh : rh.n + 3 ≤ L) (si : ri.n + 3 ≤ L) :
    (toom4Interp r0 r1 rm1 neg1 r2 rm2 neg2 rh ri).c1.val = c1 ∧
      (toom4Interp r0 r1 rm1 neg1 r2 rm2 neg2 rh ri).c2.val = c2 ∧
      (toom4Interp r0 r1 rm1 neg1 r2 rm2 neg2 rh ri).c3.val = c3 ∧
      (toom4Interp r0 r1 rm1 neg1 r2 rm2 neg2 rh ri).c4.val = c4 ∧
      (toom4Interp r0 r1 rm1 neg1 r2 rm2 neg2 rh ri).c5.val = c5 := by
  have _ := sh  -- `rh` needs no size bound: only its value is used
  simp only [toom4Interp]
  have one : (1 : USize).toNat = 1 := usize_lit_toNat 1 (by decide)
  have two : (2 : USize).toNat = 2 := usize_lit_toNat 2 (by decide)
  have three : (3 : USize).toNat = 3 := usize_lit_toNat 3 (by decide)
  have four : (4 : USize).toNat = 4 := usize_lit_toNat 4 (by decide)
  have six : (6 : USize).toNat = 6 := usize_lit_toNat 6 (by decide)
  have d3 : (3 : UInt64).toNat = 3 := by decide
  have d45 : (45 : UInt64).toNat = 45 := by decide
  -- even and odd parts
  have hrm1 : rm1.val ≤ r1.val := by cases neg1 <;> simp at em1 <;> lia
  have hrm2 : rm2.val ≤ r2.val := by cases neg2 <;> simp at em2 <;> lia
  obtain ⟨vs1, ns1⟩ := add_spec r1 rm1 (add_ok r1 rm1 (by lia))
  obtain ⟨vd1, nd1⟩ := sub_spec r1 rm1 n1 nm1
  obtain ⟨vs2, ns2⟩ := add_spec r2 rm2 (add_ok r2 rm2 (by lia))
  obtain ⟨vd2, nd2⟩ := sub_spec r2 rm2 n2 nm2
  generalize (add r1 rm1).get = S1 at vs1 ns1 ⊢
  generalize sub r1 rm1 = D1 at vd1 nd1 ⊢
  generalize (add r2 rm2).get = S2 at vs2 ns2 ⊢
  generalize sub r2 rm2 = D2 at vd2 nd2 ⊢
  have h1 := toom4_parts1 r1 rm1 S1 D1 neg1 c0 c1 c2 c3 c4 c5 c6 e1 em1 vs1 vd1
  have h2 := toom4_parts2 r2 rm2 S2 D2 neg2 c0 c1 c2 c3 c4 c5 c6 e2 em2 vs2 vd2
  obtain ⟨vev1, nev1, vod1, nod1⟩ := h1
  obtain ⟨vev2, nev2, vod2, nod2⟩ := h2
  clear em1 em2
  generalize shiftRight (if neg1 then D1 else S1) 1 = EV1 at vev1 nev1 ⊢
  generalize shiftRight (if neg1 then S1 else D1) 1 = O1 at vod1 nod1 ⊢
  generalize shiftRight (if neg2 then D2 else S2) 1 = EV2 at vev2 nev2 ⊢
  generalize shiftRight (if neg2 then S2 else D2) 2 = O2 at vod2 nod2 ⊢
  -- `e1 = c2 + c4`, `e2 = 4 c2 + 16 c4`
  have e1v : (sub (sub EV1 r0) ri).val = c2 + c4 ∧ (sub (sub EV1 r0) ri).IsNorm := by
    obtain ⟨va, na⟩ := sub_spec EV1 r0 nev1 n0
    obtain ⟨vb, nb⟩ := sub_spec (sub EV1 r0) ri na ni
    exact ⟨by simp only [vb, va] <;> lia, nb⟩
  obtain ⟨vr6, nr6, -⟩ := toom4_shl ri 6 64 (by rw [six]) (by rw [six]; decide) (by lia)
  have e2v : (sub (sub EV2 r0) (shl ri 6)).val = 4 * c2 + 16 * c4 ∧
      (sub (sub EV2 r0) (shl ri 6)).IsNorm := by
    obtain ⟨va, na⟩ := sub_spec EV2 r0 nev2 n0
    obtain ⟨vb, nb⟩ := sub_spec (sub EV2 r0) (shl ri 6) na nr6
    exact ⟨by simp only [vb, va, vr6] <;> lia, nb⟩
  generalize sub (sub EV1 r0) ri = E1 at e1v ⊢
  generalize sub (sub EV2 r0) (shl ri 6) = E2 at e2v ⊢
  have sE1 : E1.n ≤ r1.n := BigNat.n_le_of_val_le r1 E1 e1v.2 (by lia)
  obtain ⟨vl1, nl1, -⟩ := toom4_shl E1 2 4 (by rw [two]) (by rw [two]; decide) (by lia)
  have c4v : (divExact (shiftRight (sub E2 (shl E1 2)) 2) 3 12297829382473034411).val = c4 ∧
      (divExact (shiftRight (sub E2 (shl E1 2)) 2) 3 12297829382473034411).IsNorm := by
    obtain ⟨va, -⟩ := sub_spec E2 (shl E1 2) e2v.2 nl1
    have vs := (val_shiftRight (sub E2 (shl E1 2)) 2).1
    rw [two, show (2 : Nat) ^ 2 = 4 from rfl] at vs
    exact val_divExact _ 3 12297829382473034411 (by decide) (by decide) c4
      (by rw [d3, vs, va, vl1, e2v.1, e1v.1]; lia)
  generalize divExact (shiftRight (sub E2 (shl E1 2)) 2) 3 12297829382473034411 = C4 at c4v ⊢
  have c2v : (sub E1 C4).val = c2 ∧ (sub E1 C4).IsNorm := by
    obtain ⟨va, na⟩ := sub_spec E1 C4 e1v.2 c4v.2
    exact ⟨by simp only [va, e1v.1, c4v.1] <;> lia, na⟩
  generalize sub E1 C4 = C2 at c2v ⊢
  -- `hh = 16 c1 + 4 c3 + c5`
  have sC2 : C2.n ≤ r1.n := BigNat.n_le_of_val_le r1 C2 c2v.2 (by lia)
  have sC4 : C4.n ≤ r1.n := BigNat.n_le_of_val_le r1 C4 c4v.2 (by lia)
  have hhv := toom4_hh rh r0 C2 C4 ri nh ni c0 c1 c2 c3 c4 c5 c6 eh e0 ei c2v.1
    c4v.1 hL s0 (by lia) (by lia)
  generalize shiftRight (sub (sub (sub (sub rh (shl r0 6)) (shl C2 4)) (shl C4 2)) ri) 1 = HH
    at hhv ⊢
  -- `u = c3 + 5 c5`, `v = 12 c3 + 15 c5`
  have uv : (divExact (sub O2 O1) 3 12297829382473034411).val = c3 + 5 * c5 ∧
      (divExact (sub O2 O1) 3 12297829382473034411).IsNorm := by
    obtain ⟨va, -⟩ := sub_spec O2 O1 nod2 nod1
    exact val_divExact _ 3 12297829382473034411 (by decide) (by decide) (c3 + 5 * c5)
      (by rw [d3, va, vod2, vod1]; lia)
  generalize divExact (sub O2 O1) 3 12297829382473034411 = U at uv ⊢
  have sO1 : O1.n ≤ r1.n := BigNat.n_le_of_val_le r1 O1 nod1 (by lia)
  obtain ⟨vo4, no4, -⟩ := toom4_shl O1 4 16 (by rw [four]) (by rw [four]; decide) (by lia)
  have vv : (sub (shl O1 4) HH).val = 12 * c3 + 15 * c5 ∧ (sub (shl O1 4) HH).IsNorm := by
    obtain ⟨va, na⟩ := sub_spec (shl O1 4) HH no4 hhv.2
    exact ⟨by simp only [va, vo4, vod1, hhv.1] <;> lia, na⟩
  generalize sub (shl O1 4) HH = V at vv ⊢
  have sU : U.n ≤ r2.n := BigNat.n_le_of_val_le r2 U uv.2 (by lia)
  obtain ⟨vu3, -, su3⟩ := toom4_shl U 3 8 (by rw [three]) (by rw [three]; decide) (by lia)
  obtain ⟨vu2, -, su2⟩ := toom4_shl U 2 4 (by rw [two]) (by rw [two]; decide) (by lia)
  obtain ⟨vu, nu, -⟩ := toom4_add (shl U 3) (shl U 2) (m := r2.n + 1) (by lia) (by lia)
    (by lia)
  have c5v : (divExact (sub (add (shl U 3) (shl U 2)).get V) 45 5738987045154082725).val = c5 ∧
      (divExact (sub (add (shl U 3) (shl U 2)).get V) 45 5738987045154082725).IsNorm := by
    obtain ⟨va, -⟩ := sub_spec (add (shl U 3) (shl U 2)).get V nu vv.2
    exact val_divExact _ 45 5738987045154082725 (by decide) (by decide) c5
      (by rw [d45, va, vu, vu3, vu2, uv.1, vv.1]; lia)
  generalize divExact (sub (add (shl U 3) (shl U 2)).get V) 45 5738987045154082725 = C5 at c5v ⊢
  have sC5 : C5.n ≤ r1.n := BigNat.n_le_of_val_le r1 C5 c5v.2 (by lia)
  obtain ⟨vc52, -, sc52⟩ := toom4_shl C5 2 4 (by rw [two]) (by rw [two]; decide) (by lia)
  obtain ⟨vc5, nc5, -⟩ := toom4_add (shl C5 2) C5 (m := r1.n + 1) (by lia) (by lia) (by lia)
  have c3v : (sub U (add (shl C5 2) C5).get).val = c3 ∧ (sub U (add (shl C5 2) C5).get).IsNorm := by
    obtain ⟨va, na⟩ := sub_spec U (add (shl C5 2) C5).get uv.2 nc5
    exact ⟨by simp only [va, vc5, vc52, uv.1, c5v.1] <;> lia, na⟩
  generalize sub U (add (shl C5 2) C5).get = C3 at c3v ⊢
  refine ⟨?_, c2v.1, c3v.1, c4v.1, c5v.1⟩
  obtain ⟨va, na⟩ := sub_spec O1 C3 nod1 c3v.2
  obtain ⟨vb, -⟩ := sub_spec (sub O1 C3) C5 na c5v.2
  simp only [vb, va, vod1, c3v.1, c5v.1] <;> lia

end Lean.Runtime.Big

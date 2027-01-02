module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Div.DC
public import Verif.Init.Data.Nat.Big.Ntt.Cyc
public import Verif.Init.Data.Nat.Big.Div.BarrettBound

/-! Correctness of Barrett division, and of `divMod` and `div`. -/

namespace Lean.Runtime.Big

open BigNat

/-! ## Sizes and residues -/

public theorem usize_of_fit {s : Nat} (h : s * 8 ≤ maxBytes) : 64 * s < USize.size := by
  have := maxBytes_mul_lt; lia

public theorem BigNat.n_le_of_lt (x : BigNat) (hx : x.IsNorm) (k : Nat) (h : x.val < 2 ^ (64 * k)) :
    x.n ≤ k := x.n_le_of_val_lt hx k h

/-- Folding the digits from `M` onto the low ones keeps the residue modulo `M - 1`. -/
public theorem fold_mod (a M : Nat) : (a % M + a / M) % (M - 1) = a % (M - 1) := by
  rcases Nat.eq_zero_or_pos M with h | h
  · subst h; simp
  · conv => rhs; rw [← Nat.mod_add_div a M]
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by lia⟩
    rw [Nat.add_sub_cancel, Nat.mul_comm,
      show a % (m + 1) + a / (m + 1) * (m + 1) = a % (m + 1) + a / (m + 1) + a / (m + 1) * m
        by rw [Nat.mul_add, Nat.mul_one]; lia, Nat.add_mul_mod_self_right]

public theorem foldW_spec (N : Nat) (hN : 0 < N) (F : Prop) :
    ∀ fuel (x : BigNat), x.IsNorm → (F → (x.n + 1) * 8 ≤ maxBytes) →
      (foldW x N fuel).ok ∨ F → (foldW x N fuel).ok ∧
        ((foldW x N fuel).get.val % (2 ^ (64 * N) - 1) = x.val % (2 ^ (64 * N) - 1) ∧
          (foldW x N fuel).get.IsNorm ∧ (foldW x N fuel).get.n ≤ x.n) := by
  intro fuel
  induction fuel with
  | zero => intro x hx _ _; exact ⟨trivial, rfl, hx, Nat.le_refl _⟩
  | succ fuel ih =>
    intro x hx hF hok
    unfold foldW at hok ⊢
    split
    · exact ⟨trivial, rfl, hx, Nat.le_refl _⟩
    · next hxN =>
      simp only [hxN, ite_false] at hok
      have hxs := x.n_lt_size
      obtain ⟨lv, ln⟩ := val_digitsBetween x 0 N (by lia) (by lia)
      obtain ⟨hv, hn⟩ := val_digitsBetween_top x N (by lia)
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.sub_zero] at lv
      have hlo : (digitsBetween x 0 N).n ≤ N :=
        BigNat.n_le_of_lt _ ln N (by rw [lv]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
      have hhi : (digitsBetween x N x.n).n ≤ x.n - N := BigNat.n_le_of_lt _ hn _ (by
        rw [hv, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
          show 64 * (x.n - N) + 64 * N = 64 * x.n by lia]
        exact x.val_lt)
      refine Res.bind_spec (P := fun y : BigNat =>
        y.val % (2 ^ (64 * N) - 1) = x.val % (2 ^ (64 * N) - 1) ∧ y.IsNorm ∧ y.n ≤ x.n)
        (Q := fun y : BigNat =>
          y.val % (2 ^ (64 * N) - 1) = x.val % (2 ^ (64 * N) - 1) ∧ y.IsNorm ∧ y.n ≤ x.n) ?_ ?_ hok
      · refine Res.spec_of (P := fun y : BigNat =>
          y.val % (2 ^ (64 * N) - 1) = x.val % (2 ^ (64 * N) - 1) ∧ y.IsNorm ∧ y.n ≤ x.n)
          (fun h => add_ok (digitsBetween x 0 N) (digitsBetween x N x.n)
          (by have := hF h; have := Nat.max_le.mpr ⟨Nat.le_trans hlo (by lia : N ≤ x.n), Nat.le_trans hhi (Nat.sub_le _ _)⟩; lia)) fun hok' => ?_
        obtain ⟨av, an⟩ := add_spec _ _ hok'
        refine ⟨by rw [av, lv, hv, fold_mod], an, ?_⟩
        refine BigNat.n_le_of_lt _ an _ ?_
        rw [av, lv, hv]
        have h1 := Nat.mod_lt x.val (Nat.two_pow_pos (64 * N))
        have h2 : x.val / 2 ^ (64 * N) < 2 ^ (64 * (x.n - N)) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
            show 64 * (x.n - N) + 64 * N = 64 * x.n by lia]
          exact x.val_lt
        have h3 : 2 ^ (64 * N) ≤ 2 ^ (64 * (x.n - 1)) := Nat.pow_le_pow_right (by decide) (by lia)
        have h4 : 2 ^ (64 * (x.n - N)) ≤ 2 ^ (64 * (x.n - 1)) := Nat.pow_le_pow_right (by decide) (by lia)
        have h5 : 2 ^ (64 * x.n) = 2 ^ (64 * (x.n - 1)) * 2 ^ 64 := by
          rw [← Nat.pow_add]; congr 1; lia
        rw [h5]
        generalize 2 ^ (64 * (x.n - 1)) = P at h3 h4
        have h6 : 2 * P ≤ P * 2 ^ 64 := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left P (by decide : 2 ≤ 2 ^ 64)
        lia
      · intro y ⟨yv, yn, ys⟩ hok'
        obtain ⟨o, v', n', s'⟩ := ih y yn (fun h => by have := hF h; lia) hok'
        exact ⟨o, by rw [v', yv], n', by lia⟩

/-! ## Products modulo `2^(64 N) - 1` -/

public theorem nttMulCyc_some {x y : BigNat} {r k bits : Nat} {c : BigNat}
    (h : nttMulCyc x y r k bits = some c) :
    nttCycFits r k bits = true ∧ c.n ≤ bits * 2 ^ k / 64 + 4 := by
  unfold nttMulCyc at h
  dsimp only at h
  split at h
  · next hc =>
    injection h with h
    subst h
    refine ⟨hc.1, ?_⟩
    obtain ⟨-, -, -, hk, -, hb, -⟩ := nttCycFits_spec hc.1
    have hwm := (cycWordsFit_iff k bits hk hb).mp hc.2.2.2.2.2.2
    have ecw := cycWords_toNat k bits hk hb
    refine Nat.le_trans (n_normalize_le _) ?_
    rw [n_hornerAll, n_zeros, toNat_toUSize_of_lt' _ (by have := maxBytes_lt; lia), ecw]
    exact Nat.le_refl _
  · contradiction

/-- What `mulW a b N0` computes. -/
@[expose] public def MulWSpec (a b : BigNat) (N0 : Nat) (w : Nat × BigNat) : Prop :=
  N0 ≤ w.1 ∧ w.1 ≤ max (2 * N0 + 64) (a.n + b.n) ∧ w.2.n ≤ w.1 ∧ w.2.IsNorm ∧
    w.2.val % (2 ^ (64 * w.1) - 1) = a.val * b.val % (2 ^ (64 * w.1) - 1)

public theorem mulWExact_spec (a b : BigNat) (N0 : Nat) (ha : a.IsNorm) (hb : b.IsNorm) (F : Prop)
    (hF : F → (a.n + b.n + 1) * 8 ≤ maxBytes) :
    (mulWExact a b N0).ok ∨ F → (mulWExact a b N0).ok ∧ MulWSpec a b N0 (mulWExact a b N0).get := by
  unfold mulWExact
  refine Res.bind_spec (P := fun c : BigNat => c.val = a.val * b.val ∧ c.IsNorm)
    (Q := MulWSpec a b N0) (Res.spec_of (P := fun c : BigNat => c.val = a.val * b.val ∧ c.IsNorm)
      (fun h => mul_ok a b ha hb (hF h)) (mul_spec a b ha hb)) ?_
  intro c ⟨cv, cn⟩ _
  refine ⟨trivial, ?_⟩
  simp only [Res.pure_get, MulWSpec]
  refine ⟨Nat.le_max_left _ _, by lia, ?_, cn, by rw [cv]⟩
  refine BigNat.n_le_of_lt _ cn _ (Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left 64 (Nat.le_max_right N0 (a.n + b.n)))))
  rw [cv, Nat.mul_add, Nat.pow_add]
  exact Nat.mul_lt_mul'' a.val_lt b.val_lt

/-- `nttCycWords` is `bits 2^k / 64` for the parameters of a cyclic product. -/
public theorem nttCycWords_eq {r k bits : Nat} (h : nttCycFits r k bits = true) :
    nttCycWords bits k = bits * 2 ^ k / 64 := by
  obtain ⟨-, -, -, hk, -, hb, -⟩ := nttCycFits_spec h
  unfold nttCycWords
  have h1 : bits * 2 ^ k < 2 ^ 64 := by
    have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
    have := Nat.mul_le_mul (show bits ≤ 124 from hb) this
    have : (124 : Nat) * 2 ^ 32 < 2 ^ 64 := by decide
    lia
  simp only [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := bits) (by lia), Nat.mod_eq_of_lt (a := k) (by lia),
    Nat.mod_eq_of_lt (a := k) (by lia), Nat.mod_eq_of_lt h1]
  rfl

public theorem mulW_spec (a b : BigNat) (N0 : Nat) (ha : a.IsNorm) (hb : b.IsNorm) (hN0 : 1 ≤ N0)
    (F : Prop)
    (hF : F → (a.n + b.n + 1) * 8 ≤ maxBytes ∧ (2 * N0 + 69) * 8 ≤ maxBytes) :
    (mulW a b N0).ok ∨ F → (mulW a b N0).ok ∧ MulWSpec a b N0 (mulW a b N0).get := by
  have hex := mulWExact_spec a b N0 ha hb F (fun h => (hF h).1)
  unfold mulW
  generalize nttCycParams N0 = p
  obtain ⟨r, k, bits⟩ := p
  dsimp only
  split
  · next hc =>
    generalize hN : nttCycWords bits k = N at hc
    have hN1 : 1 ≤ N := by lia
    refine Res.bind_spec (P := fun y : BigNat =>
      y.val % (2 ^ (64 * N) - 1) = a.val % (2 ^ (64 * N) - 1) ∧ y.IsNorm ∧ y.n ≤ a.n)
      (Q := MulWSpec a b N0) (foldW_spec N hN1 F foldWFuel a ha (fun h => by have := hF h; lia)) ?_
    intro a' ⟨av, an, as⟩
    refine Res.bind_spec (P := fun y : BigNat =>
      y.val % (2 ^ (64 * N) - 1) = b.val % (2 ^ (64 * N) - 1) ∧ y.IsNorm ∧ y.n ≤ b.n)
      (Q := MulWSpec a b N0) (foldW_spec N hN1 F foldWFuel b hb (fun h => by have := hF h; lia)) ?_
    intro b' ⟨bv, bn, bs⟩
    split
    · next c hcyc =>
      obtain ⟨hfit, hcn⟩ := nttMulCyc_some hcyc
      obtain ⟨cn, cv⟩ := nttMulCyc_spec a' b' r k bits c hcyc
      rw [nttCycFits_dvd hfit, ← nttCycWords_eq hfit, hN] at cv
      rw [← nttCycWords_eq hfit, hN] at hcn
      refine Res.bind_spec (P := fun y : BigNat =>
        y.val % (2 ^ (64 * N) - 1) = c.val % (2 ^ (64 * N) - 1) ∧ y.IsNorm ∧ y.n ≤ c.n)
        (Q := MulWSpec a b N0) (foldW_spec N hN1 F foldWFuel c cn (fun h => by have := hF h; lia)) ?_
      intro c' ⟨c'v, c'n, c's⟩
      split
      · next hc' =>
        intro _
        refine ⟨trivial, ?_⟩
        simp only [Res.pure_get, MulWSpec]
        refine ⟨hc.1, by lia, hc', c'n, ?_⟩
        rw [c'v, cv, Nat.mul_mod, av, bv, ← Nat.mul_mod]
      · exact hex
    · exact hex
  · exact hex

/-! ## Differences from residues -/

theorem dvd_cases {W m : Nat} (h : W ∣ m) (hm : m < 2 * W) : m = 0 ∨ m = W := by
  obtain ⟨c, rfl⟩ := h
  rcases c with _ | _ | c
  · simp
  · simp
  · have : W * (c + 1 + 1) = W * c + 2 * W := by rw [Nat.mul_add, Nat.mul_add]; lia
    lia

/-- A small difference `X - Y` from `d ≡ X - Y` modulo `W`, `d ≤ W`. -/
public theorem signed_core (W T X Y d : Nat) (hd : d ≤ W) (hc : (d + Y) % W = X % W) (hT : 0 < T)
    (hTW : 2 * T ≤ W + 1) (h1 : X < Y + T) (h2 : Y < X + T) :
    (d < T → X = Y + d) ∧ (T ≤ d → Y = X + (W - d)) := by
  by_cases hXY : Y ≤ X
  · obtain ⟨D, rfl⟩ : ∃ D, X = Y + D := ⟨X - Y, by lia⟩
    by_cases hdD : D ≤ d
    · have e := Nat.sub_mod_eq_zero_of_mod_eq hc
      rw [show d + Y - (Y + D) = d - D by lia] at e
      rcases dvd_cases (Nat.dvd_of_mod_eq_zero e) (by lia) with e' | e'
      · exact ⟨fun _ => by lia, fun _ => by lia⟩
      · exact ⟨fun _ => by lia, fun _ => by lia⟩
    · have e := Nat.sub_mod_eq_zero_of_mod_eq hc.symm
      rw [show Y + D - (d + Y) = D - d by lia] at e
      rcases dvd_cases (Nat.dvd_of_mod_eq_zero e) (by lia) with e' | e' <;> lia
  · obtain ⟨E, rfl⟩ : ∃ E, Y = X + E := ⟨Y - X, by lia⟩
    have e := Nat.sub_mod_eq_zero_of_mod_eq hc
    rw [show d + (X + E) - X = d + E by lia] at e
    rcases dvd_cases (Nat.dvd_of_mod_eq_zero e) (by lia) with e' | e' <;> constructor <;> intro <;> lia

/-- What `signedDiff A P N` computes. -/
@[expose] public def SignedSpec (A P : BigNat) (N : Nat) (s : Bool × BigNat) : Prop :=
  s.2.IsNorm ∧ s.2.val < 2 ^ (64 * N) ∧
    ∀ X Y : Nat, A.val < 2 ^ (64 * N) → P.val < 2 ^ (64 * N) →
      A.val % (2 ^ (64 * N) - 1) = X % (2 ^ (64 * N) - 1) →
      P.val % (2 ^ (64 * N) - 1) = Y % (2 ^ (64 * N) - 1) →
      X < Y + 2 ^ (64 * (N - 1)) → Y < X + 2 ^ (64 * (N - 1)) →
      (s.1 = false → X = Y + s.2.val) ∧ (s.1 = true → Y = X + s.2.val)

public theorem signedDiff_spec (A P : BigNat) (N : Nat) (hA : A.IsNorm) (hP : P.IsNorm) (hN : 1 ≤ N)
    (F : Prop) (hF : F → (A.n + N + 2) * 8 ≤ maxBytes) (hNs : 64 * N < USize.size) :
    (signedDiff A P N).ok ∨ F → (signedDiff A P N).ok ∧ SignedSpec A P N (signedDiff A P N).get := by
  obtain ⟨v1, n1⟩ := val_one
  have s1 : (ofUInt64 1).n ≤ 1 := (ofUInt64 1).n_le_of_val_lt n1 1 (by rw [v1]; decide)
  have hW1 : 2 * 2 ^ (64 * (N - 1)) ≤ 2 ^ (64 * N) - 1 + 1 := by
    have he : 2 ^ (64 * N) = 2 ^ (64 * (N - 1)) * 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; lia
    have hp := Nat.two_pow_pos (64 * N)
    rw [Nat.sub_add_cancel (by lia), he, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by decide : 2 ≤ 2 ^ 64)
  have hTpos := Nat.two_pow_pos (64 * (N - 1))
  unfold signedDiff
  refine Res.bind_spec (P := fun W : BigNat => W.val = 2 ^ (64 * N) - 1 ∧ W.IsNorm)
    (Q := SignedSpec A P N) (dcOnes_spec N hNs F (fun h => by have := hF h; lia)) ?_
  intro W ⟨Wv, Wn⟩
  have hWn : W.n ≤ N := BigNat.n_le_of_lt W Wn N (by rw [Wv]; have := Nat.two_pow_pos (64 * N); lia)
  refine Res.bind_spec (P := fun d : BigNat => d.IsNorm ∧ d.val ≤ 2 ^ (64 * N) - 1 + A.val ∧
      (A.val < 2 ^ (64 * N) → P.val < 2 ^ (64 * N) → d.val ≤ 2 ^ (64 * N) - 1 ∧
        (d.val + P.val) % (2 ^ (64 * N) - 1) = A.val % (2 ^ (64 * N) - 1)))
    (Q := SignedSpec A P N) ?_ ?_
  · split
    · next hlt =>
      have hlt' := (cmp_eq_lt_iff A P hA hP).mp hlt
      refine Res.bind_spec (P := fun y : BigNat => y.val = A.val + W.val ∧ y.IsNorm)
        (Q := fun d : BigNat => d.IsNorm ∧ d.val ≤ 2 ^ (64 * N) - 1 + A.val ∧
          (A.val < 2 ^ (64 * N) → P.val < 2 ^ (64 * N) → d.val ≤ 2 ^ (64 * N) - 1 ∧
            (d.val + P.val) % (2 ^ (64 * N) - 1) = A.val % (2 ^ (64 * N) - 1)))
        (Res.spec_of (P := fun y : BigNat => y.val = A.val + W.val ∧ y.IsNorm)
          (fun h => add_ok A W (by have := hF h; have : max A.n W.n ≤ A.n + N := Nat.max_le.mpr ⟨by lia, by lia⟩; lia))
          (add_spec A W)) ?_
      intro y ⟨yv, yn⟩ _
      obtain ⟨sv, sn⟩ := sub_spec y P yn hP
      simp only [Res.pure_get]
      refine ⟨trivial, sn, by rw [sv, yv, Wv]; lia, fun _ hP' => ⟨by rw [sv, yv, Wv]; lia, ?_⟩⟩
      rw [sv, yv, Wv, Nat.sub_add_cancel (by lia), Nat.add_comm, Nat.add_mod_left]
    · next hge =>
      have hge' : P.val ≤ A.val :=
        Nat.le_of_not_lt fun h => hge ((cmp_eq_lt_iff A P hA hP).mpr h)
      obtain ⟨sv, sn⟩ := sub_spec A P hA hP
      intro _
      exact ⟨trivial, sn, by rw [Res.pure_get, sv]; lia, fun hA' _ => ⟨by rw [Res.pure_get, sv]; lia,
        by rw [Res.pure_get, sv, Nat.sub_add_cancel hge']⟩⟩
  intro d ⟨dn, dle, dc⟩
  refine Res.bind_spec (P := fun T : BigNat => T.val = 2 ^ (64 * (N - 1)) ∧ T.IsNorm)
    (Q := SignedSpec A P N) ?_ ?_
  · have e : (64 * (N - 1)).toUSize.toNat = 64 * (N - 1) := USize.toNat_ofNat_of_lt' (by lia)
    refine Res.spec_of (P := fun T : BigNat => T.val = 2 ^ (64 * (N - 1)) ∧ T.IsNorm)
      (fun h => shiftLeft_ok _ _ (by have := hF h; rw [e]; lia)) fun hok => ?_
    obtain ⟨hv, hn⟩ := val_shiftLeft _ _ hok
    exact ⟨by rw [hv, v1, e, Nat.one_mul], hn⟩
  intro T ⟨Tv, Tn⟩ _
  refine ⟨trivial, ?_⟩
  simp only [Res.pure_get]
  have hTN : 2 ^ (64 * (N - 1)) < 2 ^ (64 * N) := Nat.pow_lt_pow_right (by decide) (by lia)
  split
  · next hlt =>
    have hlt' := (cmp_eq_lt_iff d T dn Tn).mp hlt
    refine ⟨dn, by lia, fun X Y hA' hP' hX hY h1 h2 => ⟨fun _ => ?_, fun h => by simp at h⟩⟩
    obtain ⟨dW, dc⟩ := dc hA' hP'
    rw [Nat.add_mod, hY, ← Nat.add_mod] at dc
    exact (signed_core _ _ X Y d.val dW (dc.trans hX) hTpos hW1 h1 h2).1 (by lia)
  · next hge =>
    have hge' : T.val ≤ d.val :=
      Nat.le_of_not_lt fun h => hge ((cmp_eq_lt_iff d T dn Tn).mpr h)
    obtain ⟨sv, sn⟩ := sub_spec W d Wn dn
    refine ⟨sn, by rw [sv, Wv]; lia, fun X Y hA' hP' hX hY h1 h2 => ⟨fun h => by simp at h, fun _ => ?_⟩⟩
    obtain ⟨dW, dc⟩ := dc hA' hP'
    rw [Nat.add_mod, hY, ← Nat.add_mod] at dc
    rw [sv, Wv]
    exact (signed_core _ _ X Y d.val dW (dc.trans hX) hTpos hW1 h1 h2).2 (by lia)

/-! ## Blocks -/

/-- `o`, if any, is the quotient and remainder of `X` by `V`. -/
@[expose] public def DivOpt (X V : Nat) (o : Option (BigNat × BigNat)) : Prop :=
  ∀ y, o = some y → DivSpec X V y

public theorem divSpec_of (q r : BigNat) (X V : Nat) (hV : 0 < V) (hq : q.IsNorm) (hr : r.IsNorm)
    (h : q.val * V + r.val = X) (hlt : r.val < V) : DivSpec X V (q, r) := by
  obtain ⟨h1, h2⟩ := div_mod_of_eq hV h.symm hlt
  exact ⟨h1.symm, h2.symm, hq, hr⟩

public theorem muFix_spec (v : BigNat) (hv : v.IsNorm) (hvpos : 0 < v.val) (X : Nat) :
    ∀ fuel (q r : BigNat), q.IsNorm → r.IsNorm → q.val * v.val + r.val = X →
      (q.n + fuel + 1) * 8 ≤ maxBytes →
      (muFix v q r fuel).ok ∧ DivOpt X v.val (muFix v q r fuel).get := by
  intro fuel
  induction fuel with
  | zero =>
    intro q r hq hr hX _
    refine ⟨trivial, fun y hy => ?_⟩
    simp only [muFix, Res.pure_get] at hy
    split at hy
    · next hlt =>
      cases hy
      exact divSpec_of q r X v.val hvpos hq hr hX ((cmp_eq_lt_iff r v hr hv).mp hlt)
    · contradiction
  | succ fuel ih =>
    intro q r hq hr hX hfit
    unfold muFix
    split
    · next hlt =>
      refine ⟨trivial, fun y hy => ?_⟩
      simp only [Res.pure_get, Option.some.injEq] at hy
      subst hy
      exact divSpec_of q r X v.val hvpos hq hr hX ((cmp_eq_lt_iff r v hr hv).mp hlt)
    · next hge =>
      have hge' : v.val ≤ r.val := Nat.le_of_not_lt fun h => hge ((cmp_eq_lt_iff r v hr hv).mpr h)
      obtain ⟨v1, n1⟩ := val_one
      have s1 : (ofUInt64 1).n ≤ 1 := (ofUInt64 1).n_le_of_val_lt n1 1 (by rw [v1]; decide)
      refine Res.bind_spec (F := True) (P := fun q' : BigNat => q'.val = q.val + 1 ∧ q'.IsNorm)
        (Q := fun o => DivOpt X v.val o)
        (Res.spec_of (P := fun q' : BigNat => q'.val = q.val + 1 ∧ q'.IsNorm)
          (fun _ => add_ok _ _ (by have : max q.n (ofUInt64 1).n ≤ q.n + 1 := Nat.max_le.mpr ⟨by lia, by lia⟩; lia))
          (fun hok => by have := add_spec q _ hok; rw [v1] at this; exact this)) ?_ (Or.inr trivial)
      intro q' ⟨qv, qn⟩ _
      have hq'n : q'.n ≤ q.n + 1 := BigNat.n_le_of_lt _ qn _ (by
        rw [qv, Nat.mul_add, Nat.pow_add]
        have := q.val_lt
        have : 2 ≤ 2 ^ (64 * 1) := by decide
        have := Nat.mul_le_mul_left (2 ^ (64 * q.n)) this
        lia)
      obtain ⟨sv, sn⟩ := sub_spec r v hr hv
      exact ih q' (sub r v) qn sn (by rw [qv, sv, Nat.add_mul, Nat.one_mul]; lia) (by lia)

public theorem blk_digits (m a b : Nat) (hm : m < 2 ^ (64 * b)) :
    m / 2 ^ (64 * a) % 2 ^ (64 * (b - a)) = m / 2 ^ (64 * a) := by
  by_cases hab : a ≤ b
  · apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show 64 * (b - a) + 64 * a = 64 * b by lia]
    exact hm
  · rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by lia)))]
    simp

public theorem muBlock_spec (v x blk : BigNat) (n h : Nat) (hv : v.IsNorm) (hx : x.IsNorm)
    (hb : blk.IsNorm) (hh : 1 ≤ h) (hhn : h ≤ n) (hvlo : 2 ^ (64 * n - 1) ≤ v.val)
    (hvhi : v.val < 2 ^ (64 * n))
    (hx1 : x.val * (v.val / 2 ^ (64 * (n - h))) ≤ 2 ^ (128 * h) + 2 * (v.val / 2 ^ (64 * (n - h))))
    (hx2 : 2 ^ (128 * h) < (x.val + 3) * (v.val / 2 ^ (64 * (n - h))))
    (hblk : blk.val < v.val * 2 ^ (64 * h)) (hfit : (4 * n + 80) * 8 ≤ maxBytes) :
    (muBlock v x blk n h).ok ∧ DivOpt blk.val v.val (muBlock v x blk n h).get := by
  have hmb := maxBytes_mul_lt
  have hvpos : 0 < v.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hvlo
  have hvn : v.n ≤ n := BigNat.n_le_of_lt v hv n hvhi
  -- the size of `x`
  have hvh : 2 ^ (64 * h - 1) ≤ v.val / 2 ^ (64 * (n - h)) := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hvlo
  have hxle : x.val < 2 ^ (64 * (h + 1)) := by
    have hvh2 : v.val / 2 ^ (64 * (n - h)) < 2 ^ (64 * h) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hvhi (Nat.pow_le_pow_right (by decide) (by lia))
    have e1 : 2 ^ (64 * h) = 2 * 2 ^ (64 * h - 1) := by
      rw [← Nat.pow_succ']; congr 1; lia
    have e2 : 2 ^ (128 * h) = 2 ^ (64 * h) * 2 ^ (64 * h) := by rw [← Nat.pow_add]; congr 1; lia
    have e3 : 2 ^ (64 * (h + 1)) = 2 ^ (64 * h) * 2 ^ 64 := by
      rw [show 64 * (h + 1) = 64 * h + 64 by lia, Nat.pow_add]
    have := approx_lt (2 ^ (64 * h)) _ x.val (by rw [e1]; have := Nat.two_pow_pos (64 * h - 1); lia)
      (by rw [e1]; lia) hvh2 (by rw [← e2]; exact hx1)
    rw [e3]
    have : 4 * 2 ^ (64 * h) ≤ 2 ^ (64 * h) * 2 ^ 64 := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by decide)
    lia
  have hxn : x.n ≤ h + 1 := BigNat.n_le_of_lt x hx _ hxle
  -- the size of `blk` and its top digits
  have hblk2 : blk.val < 2 ^ (64 * (n + h)) := by
    rw [Nat.mul_add, Nat.pow_add]; exact Nat.lt_of_lt_of_le hblk (Nat.mul_le_mul_right _ (Nat.le_of_lt hvhi))
  have hbn : blk.n ≤ n + h := BigNat.n_le_of_lt blk hb _ hblk2
  unfold muBlock
  dsimp only
  obtain ⟨rtv, rtn⟩ := val_digitsBetween_top blk (n - 1) (by have := blk.n_lt_size; lia)
  generalize digitsBetween blk (n - 1) blk.n = rt at rtv rtn ⊢
  have hrt : rt.val < 2 ^ (64 * (h + 1)) := by
    rw [rtv, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hblk2 (Nat.pow_le_pow_right (by decide) (by lia))
  have hrtn : rt.n ≤ h + 1 := BigNat.n_le_of_lt rt rtn _ hrt
  refine Res.bind_spec (F := True) (P := fun m : BigNat => m.val = rt.val * x.val ∧ m.IsNorm)
    (Q := fun o => DivOpt blk.val v.val o)
    (Res.spec_of (P := fun m : BigNat => m.val = rt.val * x.val ∧ m.IsNorm)
      (fun _ => mul_ok rt x rtn hx (by lia)) (mul_spec rt x rtn hx)) ?_ (Or.inr trivial)
  intro m ⟨mv, mn⟩ _
  have hmlt : m.val < 2 ^ (64 * (rt.n + x.n)) := by
    rw [mv, Nat.mul_add, Nat.pow_add]; exact Nat.mul_lt_mul'' rt.val_lt x.val_lt
  obtain ⟨qv, qn⟩ := val_digitsBetween m (h + 1) (rt.n + x.n) (by lia)
    (by have := rt.n_le; have := x.n_le; lia)
  rw [blk_digits _ _ _ hmlt, mv] at qv
  generalize digitsBetween m (h + 1) (rt.n + x.n) = qq at qv qn ⊢
  have hqq : qq.val < 2 ^ (64 * (h + 1)) := by
    rw [qv, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    exact Nat.mul_lt_mul'' hrt hxle
  have hqqn : qq.n ≤ h + 1 := BigNat.n_le_of_lt qq qn _ hqq
  obtain ⟨bb1, bb2⟩ := barrett_bound blk.val v.val x.val n h hh hhn hvlo hvhi hx1 hx2 hblk
  rw [← rtv, ← qv] at bb1 bb2
  refine Res.bind_spec (F := True) (P := MulWSpec qq v (n + 2))
    (Q := fun o => DivOpt blk.val v.val o)
    (mulW_spec qq v (n + 2) qn hv (by lia) True (fun _ => ⟨by lia, by lia⟩)) ?_ (Or.inr trivial)
  intro w ⟨wN0, wN, wn, wnorm, wv⟩ _
  have hN1 : 1 ≤ w.1 := by lia
  have hNs : 64 * w.1 < USize.size := by
    have : max (2 * (n + 2) + 64) (qq.n + v.n) ≤ 2 * n + 68 := Nat.max_le.mpr ⟨by lia, by lia⟩
    lia
  refine Res.bind_spec (F := True) (P := fun y : BigNat =>
      y.val % (2 ^ (64 * w.1) - 1) = blk.val % (2 ^ (64 * w.1) - 1) ∧ y.IsNorm ∧ y.n ≤ blk.n)
    (Q := fun o => DivOpt blk.val v.val o) (foldW_spec w.1 hN1 True foldWFuel blk hb (fun _ => by lia)) ?_ (Or.inr trivial)
  intro A ⟨Av, An, As⟩ _
  split
  · next hAN =>
    have hNle : w.1 ≤ 2 * n + 68 := by
      have : max (2 * (n + 2) + 64) (qq.n + v.n) ≤ 2 * n + 68 := Nat.max_le.mpr ⟨by lia, by lia⟩
      lia
    refine Res.bind_spec (F := True) (P := SignedSpec A w.2 w.1)
      (Q := fun o => DivOpt blk.val v.val o)
      (signedDiff_spec A w.2 w.1 An wnorm hN1 True (fun _ => by lia) hNs) ?_ (Or.inr trivial)
    intro sd ⟨sn, slt, sc⟩ _
    have hT : 10 * v.val < 2 ^ (64 * (w.1 - 1)) :=
      Nat.lt_of_lt_of_le (by
        have : 10 * v.val < 10 * 2 ^ (64 * n) := by lia
        have h4 : 10 * 2 ^ (64 * n) ≤ 2 ^ (64 * n + 64) := by
          rw [Nat.pow_add, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by decide)
        exact Nat.lt_of_lt_of_le this h4) (Nat.pow_le_pow_right (by decide) (by lia))
    have hAlt : A.val < 2 ^ (64 * w.1) := Nat.lt_of_lt_of_le A.val_lt
      (Nat.pow_le_pow_right (by decide) (by lia))
    have hPlt : w.2.val < 2 ^ (64 * w.1) := Nat.lt_of_lt_of_le w.2.val_lt
      (Nat.pow_le_pow_right (by decide) (by lia))
    obtain ⟨sf, st⟩ := sc blk.val (qq.val * v.val) hAlt hPlt Av wv (by lia) (by lia)
    split
    · next hs1 =>
      have e := st hs1
      have hsdn : sd.2.n ≤ w.1 := BigNat.n_le_of_lt _ sn _ slt
      refine Res.bind_spec (F := True) (P := fun o : Option (BigNat × BigNat) => ∀ y, o = some y →
          y.1.val = blk.val / v.val ∧ y.2.val = blk.val % v.val + sd.2.val ∧ y.1.IsNorm ∧ y.2.IsNorm)
        (Q := fun o => DivOpt blk.val v.val o) ?_ ?_ (Or.inr trivial)
      · have hd := dcFix_spec v sd.2 hv sn hvpos blk.val w.1 True (fun _ => ⟨slt, by lia, by lia⟩) muFixFuel
          qq BigNat.empty qn BigNat.isNorm_empty (by rw [BigNat.val_empty, Nat.zero_add]; lia)
          ((Nat.div_le_iff_le_mul_add_pred hvpos).mpr (by lia)) (Or.inr trivial)
        exact fun _ => hd
      intro o ho _
      refine ⟨by split <;> trivial, fun y hy => ?_⟩
      split at hy
      · next _ q t _ =>
        simp only [Res.pure_get, Option.some.injEq] at hy
        subst hy
        obtain ⟨h1, h2, h3, h4⟩ := ho _ rfl
        obtain ⟨tv, tn⟩ := sub_spec t sd.2 h4 sn
        exact ⟨h1, by rw [tv, h2]; lia, h3, tn⟩
      · simp at hy
    · next hs1 =>
      have e := sf (by simpa using hs1)
      have := muFixFuel_le
      exact muFix_spec v hv hvpos blk.val muFixFuel qq sd.2 qn sn (by lia) (by lia)
  · exact ⟨trivial, fun y hy => by simp at hy⟩

/-! ## The reciprocal -/

public theorem isNorm_sub (a b : BigNat) : (sub a b).IsNorm := by
  unfold sub
  split
  · exact BigNat.isNorm_empty
  · split
    · exact BigNat.isNorm_normalize _
    · exact BigNat.isNorm_empty

public theorem n_digitsBetween_le (a : BigNat) (lo hi : Nat) (hlo : lo < USize.size)
    (hhi : hi < USize.size) : (digitsBetween a lo hi).n ≤ a.n := by
  obtain ⟨dv, dn⟩ := val_digitsBetween a lo hi hlo hhi
  exact BigNat.n_le_of_val_le a _ dn
    (by rw [dv]; exact Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _))

public theorem n_mul_le_add (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hok : (mul a b).ok) :
    (mul a b).get.n ≤ a.n + b.n := by
  obtain ⟨mv, mn⟩ := mul_spec a b ha hb hok
  apply BigNat.n_le_of_lt _ mn
  rw [mv, Nat.mul_add, Nat.pow_add]
  exact Nat.mul_lt_mul'' a.val_lt b.val_lt

/-- What `muRecip v n` computes: within `2` of `2^(128 n) / v` for `v` with its top bit set. -/
@[expose] public def RecipSpec (n : Nat) (v x : BigNat) : Prop :=
  x.IsNorm ∧ x.n ≤ 2 * n + 2 ∧ (2 ^ (64 * n - 1) ≤ v.val →
    x.val * v.val ≤ 2 ^ (128 * n) + 2 * v.val ∧ 2 ^ (128 * n) < (x.val + 3) * v.val)

public theorem mod_pow_sub_one (a N : Nat) :
    a * 2 ^ (64 * N) % (2 ^ (64 * N) - 1) = a % (2 ^ (64 * N) - 1) := by
  have h := Nat.two_pow_pos (64 * N)
  have e : a * 2 ^ (64 * N) = (2 ^ (64 * N) - 1) * a + a := by
    have : 2 ^ (64 * N) = (2 ^ (64 * N) - 1) + 1 := by lia
    conv => lhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
  rw [e, Nat.mul_add_mod]

/-- `muRecip` for at most `muRecipDigits` digits: the quotient of `2^(128 n)` by `v`. -/
public theorem muRecip_small_spec (n : Nat) (v : BigNat) (hv : v.IsNorm) (hvn : v.n ≤ n)
    (hfit : (4 * n + 64) * 8 ≤ maxBytes) (hsmall : n ≤ muRecipDigits) :
    (muRecip v n).ok ∧ RecipSpec n v (muRecip v n).get := by
  have hmb := maxBytes_mul_lt
  obtain ⟨v1, n1⟩ := val_one
  have s1 : (ofUInt64 1).n ≤ 1 := (ofUInt64 1).n_le_of_val_lt n1 1 (by rw [v1]; decide)
  rw [muRecip, dite_eq_left hsmall]
  split
  · next hv0 =>
    have e128 : (128 * n).toUSize.toNat = 128 * n := USize.toNat_ofNat_of_lt' (by lia)
    refine Res.bind_spec (F := True) (P := fun a : BigNat => a.val = 2 ^ (128 * n) ∧ a.IsNorm)
      (Q := RecipSpec n v)
      (Res.spec_of (P := fun a : BigNat => a.val = 2 ^ (128 * n) ∧ a.IsNorm)
        (fun _ => shiftLeft_ok _ _ (by rw [e128]; lia))
        (fun hok => by
          have := val_shiftLeft _ _ hok
          rw [e128, v1, Nat.one_mul] at this
          exact this)) ?_ (Or.inr trivial)
    intro a ⟨av, an⟩ _
    have hlt := a.val_lt
    rw [av] at hlt
    have hlt' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    have han : a.n ≤ 2 * n + 1 :=
      BigNat.n_le_of_lt a an _ (by rw [av]; exact Nat.pow_lt_pow_right (by decide) (by lia))
    refine Res.bind_spec (F := True) (P := DivSpec a.val v.val)
      (Q := RecipSpec n v)
      (divModDC_spec a v hv0 an hv True (fun _ => ⟨by lia, by lia⟩)) ?_ (Or.inr trivial)
    intro r ⟨rq, _, rqn, _⟩ _
    refine ⟨trivial, ?_⟩
    simp only [Res.pure_get]
    refine ⟨rqn, Nat.le_trans (BigNat.n_le_of_lt _ rqn (2 * n + 1) ?_) (by lia), fun hv1 => ?_⟩
    · rw [rq]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
        (by rw [av]; exact Nat.pow_lt_pow_right (by decide) (by lia))
    · have hvpos : 0 < v.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hv1
      have h1 := Nat.div_mul_le_self a.val v.val
      have h2 := Nat.lt_mul_div_succ a.val hvpos
      rw [rq, ← av]
      constructor
      · lia
      · rw [Nat.mul_comm] at h2
        have : (a.val / v.val + 1) * v.val ≤ (a.val / v.val + 3) * v.val :=
          Nat.mul_le_mul_right _ (by lia)
        lia
  · refine ⟨trivial, BigNat.isNorm_empty, by simp only [Res.pure_get, BigNat.n_empty]; lia,
      fun hv1 => ?_⟩
    have : v.val = 0 := by
      have := v.val_lt
      rw [show v.n = 0 by lia, Nat.mul_zero, Nat.pow_zero] at this
      lia
    have := Nat.two_pow_pos (64 * n - 1)
    lia

/-- The arithmetic of a Newton step of `muRecip`: the corrected value is within `2` of
`2^(128 n) / V`. -/
public theorem muRecip_step_arith (n h N V VH XH A P D E C X0 : Nat) (s : Bool) (hn : 15 ≤ n)
    (hh : n / 2 + 1 = h) (hN : n + 2 ≤ N)
    (dv : VH = V / 2 ^ (64 * (n - h))) (hvhlt : VH < 2 ^ (64 * h))
    (xha : 2 ^ (64 * h - 1) ≤ VH →
      XH * VH ≤ 2 ^ (128 * h) + 2 * VH ∧ 2 ^ (128 * h) < (XH + 3) * VH)
    (hA : A % (2 ^ (64 * N) - 1) = 2 ^ (64 * (n + h)) % (2 ^ (64 * N) - 1))
    (wv : P % (2 ^ (64 * N) - 1) = V * XH % (2 ^ (64 * N) - 1))
    (sc : ∀ X Y : Nat, A % (2 ^ (64 * N) - 1) = X % (2 ^ (64 * N) - 1) →
      P % (2 ^ (64 * N) - 1) = Y % (2 ^ (64 * N) - 1) →
      X < Y + 2 ^ (64 * (N - 1)) → Y < X + 2 ^ (64 * (N - 1)) →
      (s = false → X = Y + D) ∧ (s = true → Y = X + D))
    (ev : E = D / 2 ^ (64 * (h - 2))) (cv : C = XH * E / 2 ^ (64 * (h + 2)))
    (x0v : X0 = XH * 2 ^ (64 * (n - h))) :
    2 ^ (64 * n - 1) ≤ V →
      (s = false → (X0 + C) * V ≤ 2 ^ (128 * n) + 2 * V ∧ 2 ^ (128 * n) < (X0 + C + 3) * V) ∧
      (s = true → C + 1 ≤ X0 ∧ (X0 - (C + 1)) * V ≤ 2 ^ (128 * n) + 2 * V ∧
        2 ^ (128 * n) < (X0 - (C + 1) + 3) * V) := by
  have hh1 : 8 ≤ h := by lia
  have hhn : h < n := by lia
  have hnh : n - h < h := by lia
  intro hv1
  generalize hS : 2 ^ (64 * (n - h)) = S at dv x0v
  generalize hHh : 2 ^ (64 * h) = Hh at hvhlt
  have hG : 2 ^ (64 * n) = Hh * S := by
    rw [← hS, ← hHh, ← Nat.pow_add]; congr 1; lia
  have hβ : 2 ^ (128 * n) = (Hh * S) * (Hh * S) := by
    rw [← hG, ← Nat.pow_add]; congr 1; lia
  have hB : 2 ^ (64 * (n + h)) = Hh * Hh * S := by
    rw [← hS, ← hHh, ← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
  have hH2 : 2 ^ (128 * h) = Hh * Hh := by rw [← hHh, ← Nat.pow_add]; congr 1; lia
  have hS1 : 0 < S := by rw [← hS]; exact Nat.two_pow_pos _
  have h128 : 128 * S ≤ Hh := by
    rw [← hS, ← hHh, show 64 * h = (64 * (n - h) + 7) + (64 * h - 64 * (n - h) - 7) by lia,
      Nat.pow_add, Nat.pow_add]
    have := Nat.two_pow_pos (64 * h - 64 * (n - h) - 7)
    have : 128 ≤ 2 ^ 7 * 2 ^ (64 * h - 64 * (n - h) - 7) := by
      have : 1 ≤ 2 ^ (64 * h - 64 * (n - h) - 7) := this
      have : (2 : Nat) ^ 7 = 128 := rfl
      lia
    calc 128 * 2 ^ (64 * (n - h)) ≤ 2 ^ 7 * 2 ^ (64 * h - 64 * (n - h) - 7) * 2 ^ (64 * (n - h)) :=
          Nat.mul_le_mul_right _ this
      _ = 2 ^ (64 * (n - h)) * 2 ^ 7 * 2 ^ (64 * h - 64 * (n - h) - 7) := by
          rw [Nat.mul_comm (2 ^ 7 * _), Nat.mul_assoc]
  -- the top digits
  have hvd := Nat.div_add_mod V S
  rw [← dv] at hvd
  have hvl := Nat.mod_lt V hS1
  have hvh1 : Hh ≤ 2 * VH := by
    have hlo : 2 ^ (64 * n - 1) * 2 = Hh * S := by rw [← hG, ← Nat.pow_succ]; congr 1; lia
    have : Hh * S ≤ 2 * VH * S + 2 * (V % S) := by
      have : 2 * VH * S = 2 * (S * VH) := by grind
      lia
    have : Hh * S < (2 * VH + 2) * S := by
      have : (2 * VH + 2) * S = 2 * VH * S + 2 * S := by grind
      lia
    have := Nat.lt_of_mul_lt_mul_right this
    -- `Hh` and `2 vh` are both even
    have hHe : Hh = 2 * (Hh / 2) := by
      rw [← hHh, show 64 * h = (64 * h - 1) + 1 by lia, Nat.pow_succ]; lia
    lia
  have hvh2 : 2 ^ (64 * h - 1) ≤ VH := by
    have : Hh = 2 * 2 ^ (64 * h - 1) := by
      rw [← hHh, ← Nat.pow_succ']; congr 1; lia
    lia
  rw [hH2] at xha
  obtain ⟨ih1, ih2⟩ := xha hvh2
  have hv' : V = VH * S + V % S := by rw [Nat.mul_comm]; lia
  obtain ⟨b1, b2, b3, b4⟩ := newton_bounds Hh S V VH (V % S) XH hv' hvl hvh1
    hvhlt h128 ih1 ih2
  -- the signed difference
  have hT : 5 * (Hh * S) ≤ 2 ^ (64 * (N - 1)) := by
    rw [← hG]
    calc 5 * 2 ^ (64 * n) ≤ 2 ^ 64 * 2 ^ (64 * n) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (64 * (n + 1)) := by rw [← Nat.pow_add]; congr 1; lia
      _ ≤ 2 ^ (64 * (N - 1)) := Nat.pow_le_pow_right (by decide) (by lia)
  obtain ⟨sf, st⟩ := sc (Hh * Hh * S) (V * XH) (by rw [hA, hB]) wv (by lia) (by lia)
  -- the correction
  have hD : 2 ^ (64 * (h - 2)) * 2 ^ (64 * (h + 2)) = Hh * Hh := by
    rw [← hH2, ← Nat.pow_add]; congr 1; lia
  have he1 : E * 2 ^ (64 * (h - 2)) ≤ D := by rw [ev]; exact Nat.div_mul_le_self _ _
  have he2 : D < (E + 1) * 2 ^ (64 * (h - 2)) := by
    rw [ev, Nat.mul_comm]; exact Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)
  have hc1 : C * 2 ^ (64 * (h + 2)) ≤ XH * E := by
    rw [cv]; exact Nat.div_mul_le_self _ _
  have hc2 : XH * E < (C + 1) * 2 ^ (64 * (h + 2)) := by
    rw [cv, Nat.mul_comm _ (2 ^ (64 * (h + 2)))]
    exact Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)
  obtain ⟨k1, k2⟩ := newton_core (Hh * Hh) (2 ^ (64 * (h - 2))) (2 ^ (64 * (h + 2))) XH
    D E C hD he1 he2 hc1 hc2
  have hxD : XH * 2 ^ (64 * (h - 2)) ≤ Hh * Hh := by
    rw [← hD, Nat.mul_comm (2 ^ (64 * (h - 2)))]
    refine Nat.mul_le_mul_right _ (Nat.le_trans b1 ?_)
    rw [show 64 * (h + 2) = 64 * h + 128 by lia, Nat.pow_add, hHh]
    have h4 : 4 ≤ 2 ^ 128 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by decide))
    have : 1 ≤ Hh := by lia
    have : Hh * 4 ≤ Hh * 2 ^ 128 := Nat.mul_le_mul_left _ h4
    lia
  have hvpos : 0 < V := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hv1
  have hH0 : 0 < Hh * Hh := Nat.mul_pos (by lia) (by lia)
  have hSH : S * (Hh * Hh) = Hh * Hh * S := Nat.mul_comm _ _
  have hBB : Hh * Hh * S * (Hh * Hh * S) = (Hh * S) * (Hh * S) * (Hh * Hh) := by grind
  rw [hβ, x0v]
  constructor
  · intro hs1
    have hs := sf hs1
    have hss := newton_sq Hh S V VH (V % S) D hv' hvh1 h128 (by lia)
    exact newton_pos _ _ _ S _ _ XH _ D C hBB hSH rfl hs k1 k2 hss hxD hH0 hvpos
  · intro hs1
    have hs := st hs1
    have hss := newton_sq Hh S V VH (V % S) D hv' hvh1 h128 (by lia)
    have hc := newton_c Hh S XH D C h128 hS1 b2 (by lia) k1
    exact ⟨hc, newton_neg _ _ _ S _ _ XH _ D C hBB hSH rfl hs k1 k2 hss hxD hH0
      hvpos hc⟩

/-- A number whose value is that of a normalized `x` shifted by `k` digits, with at most `x.n + k`
digits, is normalized. -/
public theorem isNorm_of_val_shift (x y : BigNat) (k : Nat) (hx : x.IsNorm)
    (hy : y.val = x.val * 2 ^ (64 * k)) (hyn : y.n ≤ x.n + k) (hpos : 0 < y.val) : y.IsNorm := by
  refine BigNat.isNorm_of_pow_le _ fun _ => ?_
  have hxpos : 0 < x.val := by
    rw [hy] at hpos
    exact Nat.pos_of_mul_pos_right hpos
  have hxn := x.pow_le_val hx (BigNat.n_pos_of_val_pos x hxpos)
  rw [hy]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ hxn)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by lia)

/-- The correction of a Newton step of `muRecip`: `x0 - (c + 1)` or `x0 + c`. -/
public theorem muRecip_fix_spec (n V N k : Nat) (s : Bool) (xh x0 c : BigNat) (hxh : xh.IsNorm)
    (x0v : x0.val = xh.val * 2 ^ (64 * k)) (hx0 : x0.n ≤ xh.n + k) (hx0N : x0.n ≤ N)
    (hcN : c.n ≤ N) (hfit : (N + 2) * 8 ≤ maxBytes)
    (hstep : 2 ^ (64 * n - 1) ≤ V →
      (s = false → (x0.val + c.val) * V ≤ 2 ^ (128 * n) + 2 * V ∧
        2 ^ (128 * n) < (x0.val + c.val + 3) * V) ∧
      (s = true → c.val + 1 ≤ x0.val ∧ (x0.val - (c.val + 1)) * V ≤ 2 ^ (128 * n) + 2 * V ∧
        2 ^ (128 * n) < (x0.val - (c.val + 1) + 3) * V)) :
    (if s then do return sub x0 (← add c (ofUInt64 1)) else add x0 c : Res BigNat).ok ∧
      (fun x : BigNat => x.IsNorm ∧ (2 ^ (64 * n - 1) ≤ V →
        x.val * V ≤ 2 ^ (128 * n) + 2 * V ∧ 2 ^ (128 * n) < (x.val + 3) * V))
      (if s then do return sub x0 (← add c (ofUInt64 1)) else add x0 c : Res BigNat).get := by
  obtain ⟨v1, n1⟩ := val_one
  have s1 : (ofUInt64 1).n ≤ 1 := (ofUInt64 1).n_le_of_val_lt n1 1 (by rw [v1]; decide)
  split
  · next hs1 =>
    refine Res.bind_spec (F := True) (P := fun y : BigNat => y.val = c.val + 1 ∧ y.IsNorm)
      (Q := fun x : BigNat => x.IsNorm ∧ (2 ^ (64 * n - 1) ≤ V →
        x.val * V ≤ 2 ^ (128 * n) + 2 * V ∧ 2 ^ (128 * n) < (x.val + 3) * V))
      (fun _ => by
        have hok := add_ok c (ofUInt64 1) (by
          have : max c.n (ofUInt64 1).n ≤ N + 1 := Nat.max_le.mpr ⟨by lia, by lia⟩
          lia)
        obtain ⟨yv, yn⟩ := add_spec _ _ hok
        exact ⟨hok, by rw [yv, v1], yn⟩)
      (fun y ⟨yv, yn⟩ _ => ⟨trivial, isNorm_sub _ _, fun hv1 => ?_⟩) (Or.inr trivial)
    obtain ⟨hc, a1, a2⟩ := (hstep hv1).2 hs1
    have hx0n := isNorm_of_val_shift xh x0 k hxh x0v hx0 (by lia)
    simp only [Res.pure_get]
    rw [(sub_spec x0 y hx0n yn).1, yv]
    exact ⟨a1, a2⟩
  · next hs1 =>
    have hok := add_ok x0 c (by
      have : max x0.n c.n ≤ N := Nat.max_le.mpr ⟨by lia, by lia⟩
      lia)
    obtain ⟨av, an⟩ := add_spec _ _ hok
    refine ⟨hok, an, fun hv1 => ?_⟩
    rw [av]
    exact (hstep hv1).1 (by simpa using hs1)

/-- An approximation `x` of `2^(128 n) / V` with `x V ≤ 2^(128 n) + 2 V` has at most `n + 2`
digits. -/
public theorem n_le_of_recip (n V : Nat) (x : BigNat) (hx : x.IsNorm) (hn : 1 ≤ n)
    (hv1 : 2 ^ (64 * n - 1) ≤ V) (hvlt : V < 2 ^ (64 * n))
    (a1 : x.val * V ≤ 2 ^ (128 * n) + 2 * V) : x.n ≤ n + 2 := by
  have hG2 : 2 ^ (64 * n) = 2 * 2 ^ (64 * n - 1) := by
    rw [← Nat.pow_succ']; congr 1; lia
  have hβ : 2 ^ (128 * n) = 2 ^ (64 * n) * 2 ^ (64 * n) := by rw [← Nat.pow_add]; congr 1; lia
  have := approx_lt (2 ^ (64 * n)) V x.val (by have := Nat.two_pow_pos (64 * n - 1); lia)
    (by lia) hvlt (by rw [← hβ]; exact a1)
  have : x.val < 2 ^ (64 * (n + 2)) := by
    rw [show 64 * (n + 2) = 64 * n + 128 by lia, Nat.pow_add]
    have : 4 ≤ 2 ^ 128 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by decide))
    have : 2 ^ (64 * n) * 4 ≤ 2 ^ (64 * n) * 2 ^ 128 := Nat.mul_le_mul_left _ this
    lia
  exact BigNat.n_le_of_lt x hx _ this


public theorem muRecip_spec : ∀ (n : Nat) (v : BigNat), v.IsNorm → v.n ≤ n →
    (4 * n + 64) * 8 ≤ maxBytes → (muRecip v n).ok ∧ RecipSpec n v (muRecip v n).get := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro v hv hvn hfit
  have hmb := maxBytes_mul_lt
  obtain ⟨v1, n1⟩ := val_one
  have s1 : (ofUInt64 1).n ≤ 1 := (ofUInt64 1).n_le_of_val_lt n1 1 (by rw [v1]; decide)
  have hvlt : v.val < 2 ^ (64 * n) :=
    Nat.lt_of_lt_of_le v.val_lt (Nat.pow_le_pow_right (by decide) (by lia))
  by_cases hsmall : n ≤ muRecipDigits
  · exact muRecip_small_spec n v hv hvn hfit hsmall
  rw [muRecip, dite_eq_right hsmall]
  have hmr := muRecipDigits_le
  have hn : 15 ≤ n := by lia
  dsimp only
  generalize hh : n / 2 + 1 = h
  have hh1 : 8 ≤ h := by lia
  have hhn : h < n := by lia
  have hnh : n - h < h := by lia
  obtain ⟨dv, dn⟩ := val_digitsBetween v (n - h) n (by lia) (by lia)
  rw [blk_digits _ _ _ hvlt] at dv
  have hvhlt : (digitsBetween v (n - h) n).val < 2 ^ (64 * h) := by
    rw [dv, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hvlt (Nat.pow_le_pow_right (by decide) (by lia))
  have hdn : (digitsBetween v (n - h) n).n ≤ h := BigNat.n_le_of_lt _ dn _ hvhlt
  obtain ⟨ihok, ihs⟩ := ih h (by lia) _ dn hdn (by lia)
  generalize digitsBetween v (n - h) n = vh at dv dn hvhlt hdn ihok ihs
  refine Res.bind_spec (F := True) (P := RecipSpec h vh) (Q := RecipSpec n v)
    (fun _ => ⟨ihok, ihs⟩) ?_ (Or.inr trivial)
  intro xh ⟨xhn, xhs, xha⟩ _
  refine Res.bind_spec (F := True) (P := MulWSpec v xh (n + 2)) (Q := RecipSpec n v)
    (mulW_spec v xh (n + 2) hv xhn (by lia) True (fun _ => ⟨by lia, by lia⟩)) ?_ (Or.inr trivial)
  intro w ⟨wN0, wN, wn, wnorm, wv⟩ _
  have hwN : w.1 ≤ 2 * n + 68 := by
    have : max (2 * (n + 2) + 64) (v.n + xh.n) ≤ 2 * n + 68 := Nat.max_le.mpr ⟨by lia, by lia⟩
    lia
  generalize hE : (if w.1 ≤ n + h then n + h - w.1 else n + h) = E
  have hE' : E ≤ n + h := by rw [← hE]; split <;> lia
  have hEN : E < w.1 := by rw [← hE]; split <;> lia
  -- `2^(64 E) ≡ 2^(64 (n + h))` modulo `2^(64 N) - 1`
  have hEmod : 2 ^ (64 * E) % (2 ^ (64 * w.1) - 1) = 2 ^ (64 * (n + h)) % (2 ^ (64 * w.1) - 1) := by
    rw [← hE]
    split
    · rw [show n + h = (n + h - w.1) + w.1 by lia, Nat.mul_add, Nat.pow_add, mod_pow_sub_one]
      congr 3; lia
    · rfl
  have e64 : (64 * E).toUSize.toNat = 64 * E := USize.toNat_ofNat_of_lt' (by lia)
  refine Res.bind_spec (F := True) (P := fun a : BigNat => a.val = 2 ^ (64 * E) ∧ a.IsNorm)
    (Q := RecipSpec n v)
    (Res.spec_of (P := fun a : BigNat => a.val = 2 ^ (64 * E) ∧ a.IsNorm)
      (fun _ => shiftLeft_ok _ _ (by rw [e64]; lia))
      (fun hok => by
        have := val_shiftLeft _ _ hok
        rw [e64, v1, Nat.one_mul] at this
        exact this)) ?_ (Or.inr trivial)
  intro one ⟨onev, onen⟩ _
  have hone : one.n ≤ E + 1 :=
    BigNat.n_le_of_lt one onen _ (by rw [onev]; exact Nat.pow_lt_pow_right (by decide) (by lia))
  refine Res.bind_spec (F := True) (P := SignedSpec one w.2 w.1) (Q := RecipSpec n v)
    (signedDiff_spec one w.2 w.1 onen wnorm (by lia) True (fun _ => by lia) (by lia)) ?_
    (Or.inr trivial)
  intro sd ⟨sn, slt, sc⟩ _
  have hsdn : sd.2.n ≤ w.1 := BigNat.n_le_of_lt _ sn _ slt
  have en : (n - h).toUSize.toNat = n - h := USize.toNat_ofNat_of_lt' (by lia)
  refine Res.bind_spec (F := True)
    (P := fun x0 : BigNat => x0.val = xh.val * 2 ^ (64 * (n - h)) ∧ x0.n ≤ xh.n + (n - h))
    (Q := RecipSpec n v)
    (Res.spec_of (P := fun x0 : BigNat => x0.val = xh.val * 2 ^ (64 * (n - h)) ∧
        x0.n ≤ xh.n + (n - h))
      (fun _ => shiftDigits_ok _ _ (by rw [en]; lia))
      (fun hok => by
        have := val_shiftDigits _ _ hok
        rw [en] at this
        exact this)) ?_ (Or.inr trivial)
  intro x0 ⟨x0v, hx0⟩ _
  obtain ⟨ev, edn⟩ := val_digitsBetween_top sd.2 (h - 2) (by lia)
  have hen := n_digitsBetween_le sd.2 (h - 2) sd.2.n (by lia) (by lia)
  generalize digitsBetween sd.2 (h - 2) sd.2.n = e at ev edn hen ⊢
  refine Res.bind_spec (F := True)
    (P := fun m : BigNat => m.val = xh.val * e.val ∧ m.IsNorm ∧ m.n ≤ xh.n + e.n)
    (Q := RecipSpec n v)
    (fun _ => by
      have hok := mul_ok xh e xhn edn (by lia)
      obtain ⟨mv, mn⟩ := mul_spec xh e xhn edn hok
      exact ⟨hok, mv, mn, n_mul_le_add xh e xhn edn hok⟩) ?_ (Or.inr trivial)
  intro m ⟨mv, mn, ms⟩ _
  have hmlt : m.val < 2 ^ (64 * (xh.n + e.n)) := by
    rw [mv, Nat.mul_add, Nat.pow_add]; exact Nat.mul_lt_mul'' xh.val_lt e.val_lt
  obtain ⟨cv, cn⟩ := val_digitsBetween m (h + 2) (xh.n + e.n) (by lia)
    (by have := xh.n_le; have := e.n_le; lia)
  rw [blk_digits _ _ _ hmlt] at cv
  have hcn := n_digitsBetween_le m (h + 2) (xh.n + e.n) (by lia)
    (by have := xh.n_le; have := e.n_le; lia)
  generalize digitsBetween m (h + 2) (xh.n + e.n) = c at cv cn hcn ⊢
  have hAlt : one.val < 2 ^ (64 * w.1) := by
    rw [onev]; exact Nat.pow_lt_pow_right (by decide) (by lia)
  have hPlt : w.2.val < 2 ^ (64 * w.1) := Nat.lt_of_lt_of_le w.2.val_lt
    (Nat.pow_le_pow_right (by decide) (by lia))
  have hstep := muRecip_step_arith n h w.1 v.val vh.val xh.val one.val w.2.val sd.2.val e.val
    c.val x0.val sd.1 hn hh wN0 dv hvhlt xha (by rw [onev, hEmod]) wv
    (fun X Y => sc X Y hAlt hPlt) ev (by rw [cv, mv]) x0v
  refine Res.bind_spec (F := True) (P := fun x : BigNat => x.IsNorm ∧ (2 ^ (64 * n - 1) ≤ v.val →
      x.val * v.val ≤ 2 ^ (128 * n) + 2 * v.val ∧ 2 ^ (128 * n) < (x.val + 3) * v.val))
    (Q := RecipSpec n v)
    (fun _ => muRecip_fix_spec n v.val (3 * n + 72) (n - h) sd.1 xh x0 c xhn x0v hx0
      (by lia) (by lia) (by lia) hstep) ?_ (Or.inr trivial)
  intro x ⟨hx, hxa⟩ _
  refine ⟨trivial, ?_⟩
  simp only [Res.pure_get]
  split
  · exact ⟨hx, by lia, hxa⟩
  · next hxn =>
    refine ⟨BigNat.isNorm_empty, by rw [BigNat.n_empty]; lia, fun hv1 => ?_⟩
    exact absurd (n_le_of_recip n v.val x hx (by lia) hv1 hvlt (hxa hv1).1) hxn

/-! ## Barrett's division -/

public theorem muLoop_spec (u v x : BigNat) (n h M : Nat) (hv : v.IsNorm) (hx : x.IsNorm)
    (hh : 1 ≤ h) (hhn : h ≤ n) (hvlo : 2 ^ (64 * n - 1) ≤ v.val) (hvhi : v.val < 2 ^ (64 * n))
    (hx1 : x.val * (v.val / 2 ^ (64 * (n - h))) ≤ 2 ^ (128 * h) + 2 * (v.val / 2 ^ (64 * (n - h))))
    (hx2 : 2 ^ (128 * h) < (x.val + 3) * (v.val / 2 ^ (64 * (n - h))))
    (hM : 64 * M < USize.size) (hfit : (4 * n + 80) * 8 ≤ maxBytes)
    (hfu : (h + u.n) * 8 ≤ maxBytes) :
    ∀ j (q r : BigNat), j * h ≤ M → q.IsNorm → r.IsNorm → r.val < v.val →
      q.val * v.val + r.val = u.val / 2 ^ (64 * (h * j)) →
      (muLoop u v x n h j q r).ok ∧ DivOpt u.val v.val (muLoop u v x n h j q r).get := by
  have hvpos : 0 < v.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hvlo
  intro j
  induction j with
  | zero =>
    intro q r _ hq hr hrv hqr
    refine ⟨trivial, fun y hy => ?_⟩
    simp only [muLoop, Res.pure_get, Option.some.injEq] at hy
    subst hy
    rw [Nat.mul_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at hqr
    exact divSpec_of q r _ _ hvpos hq hr hqr hrv
  | succ j ih =>
    intro q r hj hq hr hrv hqr
    have hjs := Nat.succ_mul j h
    rw [muLoop]
    have hrn : r.n ≤ n := BigNat.n_le_of_lt r hr n (Nat.lt_trans hrv hvhi)
    have hqn : q.n ≤ u.n := BigNat.n_le_of_val_le u q hq (by
      have h1 := Nat.le_mul_of_pos_right q.val hvpos
      have : q.val ≤ u.val / 2 ^ (64 * (h * (j + 1))) := by lia
      exact Nat.le_trans this (Nat.div_le_self _ _))
    generalize hY : u.val / 2 ^ (64 * (h * j)) = Y
    have hYZ : Y / 2 ^ (64 * h) = u.val / 2 ^ (64 * (h * (j + 1))) := by
      rw [← hY, Nat.div_div_eq_div_mul, ← Nat.pow_add,
        show 64 * (h * j) + 64 * h = 64 * (h * (j + 1)) by rw [Nat.mul_succ]; lia]
    obtain ⟨dv, dn⟩ := val_digitsBetween u (j * h) (j * h + h) (by lia) (by lia)
    have hdv : (digitsBetween u (j * h) (j * h + h)).val = Y % 2 ^ (64 * h) := by
      rw [dv, ← hY, show j * h + h - j * h = h by lia, Nat.mul_comm h j]
    generalize digitsBetween u (j * h) (j * h + h) = d at hdv dn ⊢
    refine Res.bind_spec (F := True)
      (P := fun b : BigNat => b.val = Y % 2 ^ (64 * h) + r.val * 2 ^ (64 * h) ∧ b.IsNorm)
      (Q := DivOpt u.val v.val)
      (fun _ => by
        have hok := concatDigits_ok d r h (by lia)
        obtain ⟨bv, bn⟩ := val_concatDigits d r h hok
        exact ⟨hok, by rw [bv, hdv, Nat.mod_mod], bn⟩) ?_ (Or.inr trivial)
    intro blk ⟨bv, bn⟩ _
    have hblk : blk.val < v.val * 2 ^ (64 * h) := by
      rw [bv]
      have := Nat.mod_lt Y (Nat.two_pow_pos (64 * h))
      have : r.val * 2 ^ (64 * h) + 2 ^ (64 * h) ≤ v.val * 2 ^ (64 * h) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hrv
      lia
    refine Res.bind_spec (F := True) (P := DivOpt blk.val v.val) (Q := DivOpt u.val v.val)
      (fun _ => muBlock_spec v x blk n h hv hx bn hh hhn hvlo hvhi hx1 hx2 hblk hfit) ?_
      (Or.inr trivial)
    intro o ho _
    rcases o with _ | ⟨qq, rr⟩
    · exact ⟨trivial, fun y hy => by simp at hy⟩
    · obtain ⟨qqv, rrv, qqn, rrn⟩ := ho _ rfl
      have hqq : qq.val < 2 ^ (64 * h) := by
        rw [qqv, Nat.div_lt_iff_lt_mul hvpos, Nat.mul_comm]; exact hblk
      refine Res.bind_spec (F := True)
        (P := fun q' : BigNat => q'.val = qq.val + q.val * 2 ^ (64 * h) ∧ q'.IsNorm)
        (Q := DivOpt u.val v.val)
        (fun _ => by
          have hok := concatDigits_ok qq q h (by lia)
          obtain ⟨cv, cn⟩ := val_concatDigits qq q h hok
          exact ⟨hok, by rw [cv, Nat.mod_eq_of_lt hqq], cn⟩) ?_ (Or.inr trivial)
      intro q' ⟨q'v, q'n⟩ _
      refine ih q' rr (by lia) q'n rrn (by rw [rrv]; exact Nat.mod_lt _ hvpos) ?_
      rw [hY, q'v, rrv, qqv]
      have e1 := Nat.div_add_mod blk.val v.val
      have e2 := Nat.mod_add_div Y (2 ^ (64 * h))
      rw [← hYZ] at hqr
      grind

public theorem muDivMod_spec (u v : BigNat) (n k : Nat) (hu : u.IsNorm) (hv : v.IsNorm)
    (hn : 1 ≤ n) (hvlo : 2 ^ (64 * n - 1) ≤ v.val) (hvhi : v.val < 2 ^ (64 * n))
    (huv : u.val < v.val * 2 ^ (64 * k)) (hk : k ≤ u.n)
    (hfit : (4 * n + u.n + 80) * 8 ≤ maxBytes) :
    (muDivMod u v n k).ok ∧ DivSpec u.val v.val (muDivMod u v n k).get := by
  have hmb := maxBytes_mul_lt
  have hvpos : 0 < v.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hvlo
  have hvlo' : 2 ^ (64 * (n - 1)) ≤ v.val :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hvlo
  have hdc : (divDC u v n k).ok ∧ DivSpec u.val v.val (divDC u v n k).get :=
    divDC_spec n k u v hu hv hvlo' hvhi huv (by lia) (Or.inr (by lia))
  obtain ⟨v1, n1⟩ := val_one
  have hh1 : 1 ≤ muBlockDigits n k := by
    unfold muBlockDigits; dsimp only; exact Nat.le_max_left _ _
  have hhn : muBlockDigits n k ≤ n := by
    unfold muBlockDigits; dsimp only; exact Nat.max_le.mpr ⟨hn, Nat.min_le_left _ _⟩
  unfold muDivMod
  dsimp only
  generalize muBlockDigits n k = h at hh1 hhn ⊢
  obtain ⟨vhv, vhn⟩ := val_digitsBetween v (n - h) n (by lia) (by lia)
  rw [blk_digits _ _ _ hvhi] at vhv
  generalize digitsBetween v (n - h) n = vh at vhv vhn ⊢
  have hvh_lo : 2 ^ (64 * h - 1) ≤ vh.val := by
    rw [vhv, Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hvlo
  have hvh_hi : vh.val < 2 ^ (64 * h) := by
    rw [vhv, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hvhi (Nat.pow_le_pow_right (by decide) (by lia))
  have hvhn : vh.n ≤ h := BigNat.n_le_of_lt vh vhn h hvh_hi
  have hvhpos : 0 < vh.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hvh_lo
  obtain ⟨rok, rs⟩ := muRecip_spec h vh vhn hvhn (by lia)
  refine Res.bind_spec (F := True) (P := RecipSpec h vh) (Q := DivSpec u.val v.val)
    (fun _ => ⟨rok, rs⟩) ?_ (Or.inr trivial)
  intro x ⟨xn, _, xa⟩ _
  obtain ⟨hx1, hx2⟩ := xa hvh_lo
  rw [vhv] at hx1 hx2
  have hdm := Nat.div_add_mod (k + h - 1) h
  have hml := Nat.mod_lt (k + h - 1) (by lia : 0 < h)
  generalize (k + h - 1) / h = nb at hdm ⊢
  have hnb1 : k ≤ nb * h := by rw [Nat.mul_comm]; lia
  have hnb2 : nb * h ≤ k + h := by rw [Nat.mul_comm]; lia
  obtain ⟨rv, rn'⟩ := val_digitsBetween_top u (nb * h) (by lia)
  have hrlt : (digitsBetween u (nb * h) u.n).val < v.val := by
    rw [rv, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    exact Nat.lt_of_lt_of_le huv (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by lia)))
  refine Res.bind_spec (F := True) (P := DivOpt u.val v.val) (Q := DivSpec u.val v.val)
    (fun _ => muLoop_spec u v x n h (k + h) hv xn hh1 hhn hvlo hvhi hx1 hx2 (by lia) (by lia)
      (by lia) nb BigNat.empty _ hnb2 BigNat.isNorm_empty rn' hrlt
      (by rw [BigNat.val_empty, Nat.zero_mul, Nat.zero_add, rv, Nat.mul_comm h nb])) ?_
    (Or.inr trivial)
  intro o2 ho2 _
  rcases o2 with _ | r
  · exact hdc
  · exact ⟨trivial, ho2 r rfl⟩

public theorem divModMu_spec (a b : BigNat) (hb0 : 0 < b.n) (ha : a.IsNorm) (hb : b.IsNorm)
    (hb2 : 2 ≤ b.n) (hab : 4 * b.n + 17 ≤ 3 * a.n) (hfit : (4 * a.n + 64) * 8 ≤ maxBytes) :
    (divModMu a b hb0).ok ∧ DivSpec a.val b.val (divModMu a b hb0).get := by
  have hbpos : 0 < b.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (b.pow_le_val hb hb0)
  have hlast : (b.usize - 1).toNat < b.n := by
    rw [toNat_pred (by rw [b.usize_toNat]; lia), b.usize_toNat]; lia
  have hlb1 : (b.usize - 1).toNat = b.n - 1 := by rw [toNat_pred (by rw [b.usize_toNat]; lia), b.usize_toNat]
  have h64 : 64 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have hshS : (63 - (b.get (b.usize - 1) hlast).log2).toUSize.toNat =
      63 - Nat.log2 (b.digit (b.n - 1)) := by
    have h63 : (63 - (b.get (b.usize - 1) hlast).log2).toNat < 64 := by rw [toNat_shift31]; lia
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by lia), toNat_shift31, BigNat.get_toNat, hlb1]
  have hsh : (63 - (b.get (b.usize - 1) hlast).log2).toUSize.toNat < 64 := by rw [hshS]; lia
  unfold divModMu
  dsimp only
  generalize (63 - (b.get (b.usize - 1) hlast).log2).toUSize = sh at *
  have hsh64 : sh.toNat / 64 = 0 := by lia
  have hmb := maxBytes_mul_lt
  have han := a.n_le
  refine Res.bind_spec (F := True) (P := fun v : BigNat => v.val = b.val * 2 ^ sh.toNat ∧ v.IsNorm)
    (Q := DivSpec a.val b.val) ?_ ?_ (Or.inr trivial)
  · exact Res.spec_of (P := fun v : BigNat => v.val = b.val * 2 ^ sh.toNat ∧ v.IsNorm)
      (fun _ => shiftLeft_ok b sh (by lia)) (val_shiftLeft b sh)
  intro v ⟨vv, vn⟩ _
  refine Res.bind_spec (F := True) (P := fun u : BigNat => u.val = a.val * 2 ^ sh.toNat ∧ u.IsNorm)
    (Q := DivSpec a.val b.val) ?_ ?_ (Or.inr trivial)
  · exact Res.spec_of (P := fun u : BigNat => u.val = a.val * 2 ^ sh.toNat ∧ u.IsNorm)
      (fun _ => shiftLeft_ok a sh (by lia)) (val_shiftLeft a sh)
  intro u ⟨uv, un⟩ _
  have hP := Nat.two_pow_pos sh.toNat
  have hPle : 2 ^ sh.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hsh
  have hun : u.n ≤ a.n + 1 := u.n_le_of_val_lt un (a.n + 1) (by
    rw [uv, pow64_split (a.n + 1) a.n 1 rfl, Nat.mul_one]
    exact Nat.mul_lt_mul'' a.val_lt hPle)
  have hbv : b.n ≤ v.n := BigNat.n_le_of_val_le v b hb (by rw [vv]; exact Nat.le_mul_of_pos_right _ hP)
  obtain ⟨_, _, hvtop, hvlt⟩ := knuth_norm b v hb hb2 (by rw [vv, hshS]) hbv
  have hvn : v.n = b.n := Nat.le_antisymm (BigNat.n_le_of_lt v vn _ hvlt) hbv
  have hvpos : 0 < v.val := by rw [vv]; exact Nat.mul_pos hbpos hP
  have hvlo : 2 ^ (64 * v.n - 1) ≤ v.val := by
    have hd := v.val_div_mod (b.n - 1)
    have h1 : 2 ^ 63 ≤ v.val / 2 ^ (64 * (b.n - 1)) := Nat.le_trans hvtop (hd ▸ Nat.mod_le _ _)
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add] at h1
    rw [hvn, show 64 * b.n - 1 = 63 + 64 * (b.n - 1) by lia]
    exact h1
  have hvlo' := v.pow_le_val vn (by lia)
  obtain ⟨vt, nt⟩ := val_digitsBetween_top u (u.n - v.n) (by have := u.n_le; lia)
  have hkspec : u.val < v.val * 2 ^ (64 * (if cmp (digitsBetween u (u.n - v.n) u.n) v == .lt
      then u.n - v.n else u.n - v.n + 1)) ∧
      (if cmp (digitsBetween u (u.n - v.n) u.n) v == .lt then u.n - v.n else u.n - v.n + 1) ≤
        u.n - v.n + 1 := by
    split
    · next hc =>
      have := (cmp_eq_lt_iff _ _ nt vn).mp hc
      rw [vt] at this
      exact ⟨(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp this, by lia⟩
    · refine ⟨?_, Nat.le_refl _⟩
      calc u.val < 2 ^ (64 * u.n) := u.val_lt
        _ ≤ 2 ^ (64 * (v.n - 1)) * 2 ^ (64 * (u.n - v.n + 1)) := by
          rw [← pow64_split _ _ _ rfl]; exact Nat.pow_le_pow_right (by decide) (by lia)
        _ ≤ v.val * 2 ^ (64 * (u.n - v.n + 1)) := Nat.mul_le_mul_right _ hvlo'
  generalize (if cmp (digitsBetween u (u.n - v.n) u.n) v == .lt then u.n - v.n else u.n - v.n + 1)
    = k at hkspec ⊢
  refine Res.bind_spec (F := True) (P := DivSpec u.val v.val) (Q := DivSpec a.val b.val)
    (fun _ => muDivMod_spec u v v.n k un vn (by lia) hvlo v.val_lt hkspec.1 (by
      have := hkspec.2
      have : a.n ≤ u.n := BigNat.n_le_of_val_le u a ha (by rw [uv]; exact Nat.le_mul_of_pos_right _ hP)
      lia) (by
      rw [hvn]
      have e : 4 * b.n + u.n + 80 ≤ 4 * a.n + 64 := by lia
      exact Nat.le_trans (Nat.mul_le_mul_right 8 e) hfit)) ?_
    (Or.inr trivial)
  intro r ⟨rq, rr, rqn, rrn⟩ _
  refine ⟨trivial, ?_⟩
  simp only [Res.pure_get, DivSpec]
  obtain ⟨sv, sn⟩ := val_shiftRight r.2 sh
  refine ⟨?_, ?_, BigNat.isNorm_normalize _, sn⟩
  · rw [BigNat.val_normalize, rq, uv, vv, Nat.mul_div_mul_right _ _ hP]
  · rw [sv, rr, uv, vv, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ hP]

/-! ## Quotient and remainder -/

/--
`divMod` computes quotient and remainder (with `a / 0 = 0` and `a % 0 = a`) unless it runs out of
memory.
-/
public theorem divMod_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hok : (divMod a b).ok) :
    (divMod a b).get.1.val = a.val / b.val ∧ (divMod a b).get.2.val = a.val % b.val ∧
      (divMod a b).get.1.IsNorm ∧ (divMod a b).get.2.IsNorm := by
  have hmu := muDigits_le
  revert hok
  unfold divMod
  split
  · next h => exact fun _ => (divModMu_spec a b _ ha hb (by lia) (by lia) h.2.2).2
  split
  · exact fun hok => (divModDC_spec a b _ ha hb False False.elim (Or.inl hok)).2
  · exact divModBasecase_spec a b ha hb

/-- `divMod` does not run out of memory if twice the dividend fits into `maxBytes`. -/
public theorem divMod_ok (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hfit : (2 * a.n + 8) * 8 ≤ maxBytes) : (divMod a b).ok := by
  have hmu := muDigits_le
  unfold divMod
  split
  · next h => exact (divModMu_spec a b _ ha hb (by lia) (by lia) h.2.2).1
  split
  · next h => exact (divModDC_spec a b _ ha hb True (fun _ => ⟨by lia, by lia⟩) (Or.inr trivial)).1
  · exact divModBasecase_ok a b (by lia)

open Std.WP in
public theorem divMod_triple (x y : BigNat) (E : Unit → Prop) :
    ⦃ x.IsNorm ∧ y.IsNorm ∧ (¬(divMod x y).ok → E ()) ⦄ divMod x y
    ⦃ fun r => r.1.val = x.val / y.val ∧ r.2.val = x.val % y.val ∧ r.1.IsNorm ∧ r.2.IsNorm;
      E ⦄ :=
  ⟨fun ⟨hx, hy, hE⟩ => (Res.wp_apply_eq ..).mpr ⟨divMod_spec x y hx hy, hE⟩⟩

/-! ## Quotients -/

/-- `div` computes the quotient (with `a / 0 = 0`) unless it runs out of memory. -/
public theorem div_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hok : (div a b).ok) :
    (div a b).get.val = a.val / b.val ∧ (div a b).get.IsNorm := by
  have hmu := muDigits_le
  revert hok
  unfold div
  split
  · next h =>
    intro _
    simp only [Res.map_get]
    obtain ⟨-, q, -, qn, -⟩ := divModMu_spec a b _ ha hb (by lia) (by lia) h.2.2
    exact ⟨q, qn⟩
  split
  · exact fun hok => (divQ_spec a b _ ha hb False False.elim (Or.inl hok)).2
  · intro hok
    simp only [Res.map_ok, Res.map_get] at hok ⊢
    obtain ⟨q, -, qn, -⟩ := divMod_spec a b ha hb hok
    exact ⟨q, qn⟩

/-- `div` does not run out of memory if twice the dividend fits into `maxBytes`. -/
public theorem div_ok (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hfit : (2 * a.n + 8) * 8 ≤ maxBytes) : (div a b).ok := by
  have hmu := muDigits_le
  unfold div
  split
  · next h =>
    simp only [Res.map_ok]
    exact (divModMu_spec a b _ ha hb (by lia) (by lia) h.2.2).1
  split
  · next h => exact (divQ_spec a b _ ha hb True (fun _ => ⟨by lia, by lia⟩) (Or.inr trivial)).1
  · simp only [Res.map_ok]; exact divMod_ok a b ha hb hfit

/-- `div` does not run out of memory when `divMod` does not. -/
public theorem div_ok_of_divMod_ok (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hok : (divMod a b).ok) : (div a b).ok := by
  have hmu := muDigits_le
  unfold div
  split
  · next h =>
    simp only [Res.map_ok]
    exact (divModMu_spec a b _ ha hb (by lia) (by lia) h.2.2).1
  split
  · next h =>
    exact (divQ_spec a b _ ha hb True (fun _ => ⟨by lia, by lia⟩) (Or.inr trivial)).1
  · simp only [Res.map_ok]; exact hok

end Lean.Runtime.Big

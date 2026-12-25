module

public import Verif.Init.Data.Nat.Big.Ntt.Conv

/-! Garner's algorithm: the residues become the mixed-radix digits. -/

namespace Lean.Runtime.Big

open BigNat

public theorem get_eq_ofNat (a : BigNat) (i : USize) (h : i.toNat < a.n) :
    a.get i h = UInt64.ofNat (a.digit i.toNat) := by
  apply UInt64.toNat_inj.mp
  rw [get_toNat, UInt64.toNat_ofNat_of_lt' (a.digit_lt _)]

public theorem reduceLoop_digit (p : UInt64) (a : BigNat) (o L : USize) (h) (t : USize) :
    ∀ y, (reduceLoop p a o L h t).digit y =
      if o.toNat + t.toNat ≤ y ∧ y < o.toNat + L.toNat then
        (red p (red (p + p) (UInt64.ofNat (a.digit y)))).toNat else a.digit y := by
  fun_induction reduceLoop p a o L h t with
  | case1 a h t ht ht' e ih =>
    intro y
    have hs := toNat_succ_of_lt ht
    rw [ih y, hs, digit_set]; simp only [get_eq_ofNat, e]
    by_cases y0 : y = o.toNat + t.toNat
    · subst y0; simp [ht']; lia
    · simp only [y0, ite_false]
      by_cases hy : o.toNat + t.toNat ≤ y ∧ y < o.toNat + L.toNat
      · rw [ite_eq_left (by lia), ite_eq_left hy]
      · rw [ite_eq_right (by lia), ite_eq_right hy]
  | case2 a h t ht =>
    intro y
    have := not_lt_toNat ht
    rw [ite_eq_right (by lia)]

public theorem garnerScale_digit (p pinv Q : UInt64) (a : BigNat) (d L : USize) (hd) (t : USize) :
    ∀ y, (garnerScale p pinv Q a d L hd t).digit y =
      if d.toNat + t.toNat ≤ y ∧ y < d.toNat + L.toNat then
        (red p (mont p pinv (UInt64.ofNat (a.digit y)) Q)).toNat else a.digit y := by
  fun_induction garnerScale p pinv Q a d L hd t with
  | case1 a hd t ht ht' e ih =>
    intro y
    have hs := toNat_succ_of_lt ht
    rw [ih y, hs, digit_set]; simp only [get_eq_ofNat, e]
    by_cases y0 : y = d.toNat + t.toNat
    · subst y0; simp [ht']; lia
    · simp only [y0, ite_false]
      by_cases hy : d.toNat + t.toNat ≤ y ∧ y < d.toNat + L.toNat
      · rw [ite_eq_left (by lia), ite_eq_left hy]
      · rw [ite_eq_right (by lia), ite_eq_right hy]
  | case2 a hd t ht =>
    intro y
    have := not_lt_toNat ht
    rw [ite_eq_right (by lia)]

public theorem garnerSub_digit (p pinv M : UInt64) (a : BigNat) (d s L : USize) (hd hs) (t : USize)
    (hds : d.toNat + L.toNat ≤ s.toNat ∨ s.toNat + L.toNat ≤ d.toNat) :
    ∀ y, (garnerSub p pinv M a d s L hd hs t).digit y =
      if d.toNat + t.toNat ≤ y ∧ y < d.toNat + L.toNat then
        (red p (UInt64.ofNat (a.digit y) + p -
          red p (mont p pinv (UInt64.ofNat (a.digit (y - d.toNat + s.toNat))) M))).toNat
      else a.digit y := by
  fun_induction garnerSub p pinv M a d s L hd hs t with
  | case1 a hd hs t ht ht' e e' x y' ih =>
    intro y
    have hsu := toNat_succ_of_lt ht
    rw [ih y, hsu, digit_set]; simp only [x, y', get_eq_ofNat, e, e']
    by_cases y0 : y = d.toNat + t.toNat
    · subst y0
      simp only [ite_true, show ¬ (d.toNat + (t.toNat + 1) ≤ d.toNat + t.toNat) by lia, false_and,
        ite_false, show d.toNat + t.toNat ≤ d.toNat + t.toNat by lia, true_and,
        show d.toNat + t.toNat < d.toNat + L.toNat by lia]
      rw [show d.toNat + t.toNat - d.toNat + s.toNat = s.toNat + t.toNat by lia]
    · simp only [y0, ite_false]
      by_cases hy : d.toNat + t.toNat ≤ y ∧ y < d.toNat + L.toNat
      · rw [ite_eq_left (by lia), ite_eq_left hy, digit_set, ite_eq_right (by lia)]
      · rw [ite_eq_right (by lia), ite_eq_right hy]
  | case2 a hd hs t ht =>
    intro y
    have := not_lt_toNat ht
    rw [ite_eq_right (by lia)]

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem NttPrime.reduce_val (x : Nat) (hx : x < 2 * p.toNat) :
    (red p (red (p + p) (UInt64.ofNat x))).toNat = x % p.toNat := by
  have hlt := hP.lt
  have hsz : UInt64.size = 18446744073709551616 := rfl
  have hx' : (UInt64.ofNat x).toNat = x := UInt64.toNat_ofNat_of_lt' (by lia)
  rw [toNat_red, toNat_red, hP.p2_toNat, hx']
  simp only [show ¬ 2 * p.toNat ≤ x by lia, ite_false]
  split
  · rw [Nat.mod_eq_sub_mod (by lia), Nat.mod_eq_of_lt (by lia)]
  · rw [Nat.mod_eq_of_lt (by lia)]

public theorem NttPrime.sub_val (x v : Nat) (M : UInt64) (hx : x < p.toNat) (hv : v < 2 ^ 62)
    (hM : M.toNat < p.toNat) :
    (red p (UInt64.ofNat x + p - red p (mont p pinv (UInt64.ofNat v) M))).toNat < p.toNat ∧
      fp p.toNat (red p (UInt64.ofNat x + p - red p (mont p pinv (UInt64.ofNat v) M))).toNat =
        fp p.toNat x - fp p.toNat v * mv p pinv M.toNat := by
  have hlt := hP.lt
  have hsz : UInt64.size = 18446744073709551616 := rfl
  have hx' : (UInt64.ofNat x).toNat = x := UInt64.toNat_ofNat_of_lt' (by lia)
  have hv' : (UInt64.ofNat v).toNat = v := UInt64.toNat_ofNat_of_lt' (by lia)
  have hb : (UInt64.ofNat v).toNat * M.toNat < 2 ^ 64 * p.toNat := by
    rw [hv']
    have : v * M.toNat ≤ v * p.toNat := Nat.mul_le_mul_left _ (by lia)
    have : v * p.toNat < 2 ^ 64 * p.toNat := Nat.mul_lt_mul_of_pos_right (by lia) (by lia)
    lia
  have h1 := hP.redp_lt _ (hP.mont_lt _ _ hb)
  have e : (UInt64.ofNat x + p - red p (mont p pinv (UInt64.ofNat v) M)).toNat =
      x + p.toNat - (red p (mont p pinv (UInt64.ofNat v) M)).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add, hx']; lia)),
      UInt64.toNat_add, hx']; lia
  refine ⟨hP.redp_lt _ (by rw [e]; lia), ?_⟩
  rw [hP.fp_redp, e, fp_sub _ _ (by lia), fp_add, fp_self, hP.fp_redp, hP.mv_mont _ _ hb, hv']
  grind

public theorem NttPrime.scale_val (x : Nat) (Q : UInt64) (hx : x < p.toNat) (hQ : Q.toNat < p.toNat) :
    (red p (mont p pinv (UInt64.ofNat x) Q)).toNat < p.toNat ∧
      fp p.toNat (red p (mont p pinv (UInt64.ofNat x) Q)).toNat = fp p.toNat x * mv p pinv Q.toNat := by
  have hlt := hP.lt
  have hsz : UInt64.size = 18446744073709551616 := rfl
  have hx' : (UInt64.ofNat x).toNat = x := UInt64.toNat_ofNat_of_lt' (by lia)
  have hb := hP.mont_lt_p (UInt64.ofNat x) Q (by rw [hx']; exact hx) hQ
  refine ⟨hP.redp_lt _ (hP.mont_lt _ _ hb), ?_⟩
  rw [hP.fp_redp, hP.mv_mont _ _ hb, hx']

end

public instance nttP_neZero (i : Nat) : NeZero (nttP i).toNat :=
  ⟨by unfold nttP nttSel; split <;> decide⟩

/-- The Garner digit `i` of `C`. -/
@[expose] public def gv (C i : Nat) : Nat := C / nttPP i % (nttP i).toNat

/-- `Σ_{l < j} P_l v_l`. -/
@[expose] public def gS (C : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => gS C j + nttPP j * gv C j

public theorem gS_eq (C j : Nat) : gS C j = C % nttPP j := by
  induction j with
  | zero => simp [gS, nttPP, Nat.mod_one]
  | succ j ih => rw [gS, ih, nttPP, Nat.mod_mul, gv]

public theorem usize_ofNat_mul (i : Nat) (L : USize) (h : i * L.toNat < USize.size) :
    (USize.ofNat i * L).toNat = i * L.toNat := by
  rcases Nat.eq_zero_or_pos L.toNat with h0 | h0
  · rw [USize.toNat_mul, h0]; simp
  · have hi : i < USize.size := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h0) h
    rw [USize.toNat_mul, USize.toNat_ofNat_of_lt' hi, Nat.mod_eq_of_lt h]

public theorem mv_garnerM (i j : Nat) (hi : i < 4) (hj : j < i) :
    mv (nttP i) (nttPinv i) (nttGarnerM i j).toNat = fp (nttP i).toNat (nttPP j) := by
  have hc := nttConsts i hi
  rw [mv, hc.m_eq j hj, fp_mod, fp_mul, Lean.Grind.Semiring.mul_assoc, hc.prime.r_rinv]
  grind

public theorem mv_garnerQ (i : Nat) (hi : i < 4) (h0 : 0 < i) :
    mv (nttP i) (nttPinv i) (nttGarnerQ i).toNat * fp (nttP i).toNat (nttPP i) = 1 := by
  have hc := nttConsts i hi
  have := congrArg (fp (nttP i).toNat) (hc.q_inv h0)
  rw [fp_mod, fp_mod, fp_mul] at this
  rw [mv, ← hc.prime.r_rinv, ← this]
  grind

public theorem garnerPrime_spec (C : Nat → Nat) (L : USize) (i : Nat) (hi : i < 4) (h0 : 0 < i)
    (a : BigNat) (j : Nat) :
    (i + 1) * L.toNat ≤ a.n → j ≤ i →
      (∀ l < i, ∀ t < L.toNat, a.digit (l * L.toNat + t) = gv (C t) l) →
      (∀ t < L.toNat, a.digit (i * L.toNat + t) < (nttP i).toNat ∧
        fp (nttP i).toNat (a.digit (i * L.toNat + t)) =
          fp (nttP i).toNat (C t) - fp (nttP i).toNat (gS (C t) j)) →
      (∀ y, (y < i * L.toNat ∨ (i + 1) * L.toNat ≤ y) → (garnerPrime a L i j).digit y = a.digit y) ∧
      ∀ t < L.toNat, (garnerPrime a L i j).digit (i * L.toNat + t) = gv (C t) i := by
  fun_induction garnerPrime a L i j with
  | case1 a j hj d s h ih =>
    intro hn _ hlo hblk
    have hsz := a.n_lt_size'
    have hii : (i + 1) * L.toNat = i * L.toNat + L.toNat := Nat.succ_mul _ _
    have hd : d.toNat = i * L.toNat := usize_ofNat_mul _ _ (by lia)
    have hji : (j + 1) * L.toNat ≤ i * L.toNat := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at hji
    have hs : s.toNat = j * L.toNat := usize_ofNat_mul _ _ (by lia)
    have hdig := garnerSub_digit (nttP i) (nttPinv i) (nttGarnerM i j) a d s L h.1 h.2 0 (by rw [hd, hs]; lia)
    simp only [hd, hs, USize.toNat_zero, Nat.add_zero] at hdig
    have hc := nttConsts i hi
    have hcj := nttConsts j (by lia)
    obtain ⟨ih1, ih2⟩ := ih (by simp only [n_garnerSub]; lia) (by lia)
      (by
        intro l hl t ht
        rw [hdig, ite_eq_right (by
          have := Nat.mul_le_mul_right L.toNat (show l + 1 ≤ i by lia); rw [Nat.succ_mul] at this
          lia)]
        exact hlo l hl t ht)
      (by
        intro t ht
        rw [hdig, ite_eq_left (by lia),
          show i * L.toNat + t - i * L.toNat + j * L.toNat = j * L.toNat + t by lia, hlo j hj t ht]
        have hx := hblk t ht
        have hv : gv (C t) j < 2 ^ 62 := Nat.lt_trans (Nat.mod_lt _ (by have := hcj.big; lia))
          hcj.prime.lt
        obtain ⟨h1, h2⟩ := hc.prime.sub_val _ _ (nttGarnerM i j) hx.1 hv (hc.m_lt j hj)
        refine ⟨h1, ?_⟩
        rw [h2, hx.2, mv_garnerM i j hi hj, gS, fp_add, fp_mul]
        grind)
    refine ⟨fun y hy => ?_, ih2⟩
    rw [ih1 y hy, hdig, ite_eq_right (by lia)]
  | case2 a j hj d s h =>
    intro hn _ _ _
    have hsz := a.n_lt_size'
    have hii : (i + 1) * L.toNat = i * L.toNat + L.toNat := Nat.succ_mul _ _
    have hd : d.toNat = i * L.toNat := usize_ofNat_mul _ _ (by lia)
    have hji : (j + 1) * L.toNat ≤ i * L.toNat := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at hji
    have hs : s.toNat = j * L.toNat := usize_ofNat_mul _ _ (by lia)
    exact absurd ⟨by rw [hd]; lia, by rw [hs]; lia⟩ h
  | case3 a j hj d h =>
    intro hn hji _ hblk
    have hsz := a.n_lt_size'
    have hii : (i + 1) * L.toNat = i * L.toNat + L.toNat := Nat.succ_mul _ _
    have hd : d.toNat = i * L.toNat := usize_ofNat_mul _ _ (by lia)
    have hdig := garnerScale_digit (nttP i) (nttPinv i) (nttGarnerQ i) a d L h 0
    simp only [hd, USize.toNat_zero, Nat.add_zero] at hdig
    have hc := nttConsts i hi
    have hj' : j = i := by lia
    rw [hj'] at hblk
    refine ⟨fun y hy => by rw [hdig, ite_eq_right (by lia)], fun t ht => ?_⟩
    rw [hdig, ite_eq_left (by lia)]
    have hx := hblk t ht
    obtain ⟨h1, h2⟩ := hc.prime.scale_val _ (nttGarnerQ i) hx.1 hc.q_lt
    apply fp_eq_of_lt h1 (Nat.mod_lt _ (by have := hc.big; lia))
    rw [h2, hx.2, gS_eq, fp_mod]
    have e := congrArg (fp (nttP i).toNat) (Nat.mod_add_div (C t) (nttPP i))
    rw [fp_add, fp_mul] at e
    have hq := mv_garnerQ i hi h0
    rw [← e]
    grind
  | case4 a j hj d h =>
    intro hn _ _ _
    have hsz := a.n_lt_size'
    have hii : (i + 1) * L.toNat = i * L.toNat + L.toNat := Nat.succ_mul _ _
    have hd : d.toNat = i * L.toNat := usize_ofNat_mul _ _ (by lia)
    exact absurd (by rw [hd]; lia) h

/-- The state of Garner's algorithm before prime `i`. -/
@[expose] public def GarnerInv (C : Nat → Nat) (L : Nat) (r : Nat) (a : BigNat) (i : Nat) : Prop :=
  (∀ l < i, ∀ t < L, a.digit (l * L + t) = gv (C t) l) ∧
  (∀ l, i ≤ l → l < r → ∀ t < L, a.digit (l * L + t) < 2 * (nttP l).toNat ∧
    fp (nttP l).toNat (a.digit (l * L + t)) = fp (nttP l).toNat (C t))

public theorem garnerStep_spec (C : Nat → Nat) (L : USize) (r : Nat) (hr : r ≤ 4) (a : BigNat)
    (i : Nat) (hi : i < r) (hn : r * L.toNat ≤ a.n) (hI : GarnerInv C L.toNat r a i) :
    GarnerInv C L.toNat r (garnerStep a L i) (i + 1) := by
  have hsz := a.n_lt_size'
  have hii : (i + 1) * L.toNat = i * L.toNat + L.toNat := Nat.succ_mul _ _
  have hir : (i + 1) * L.toNat ≤ r * L.toNat := Nat.mul_le_mul_right _ hi
  have hd : (USize.ofNat i * L).toNat = i * L.toNat := usize_ofNat_mul _ _ (by lia)
  have hc := nttConsts i (by lia)
  have hh : (USize.ofNat i * L).toNat + L.toNat ≤ a.n := by lia
  have hdig := reduceLoop_digit (nttP i) a (USize.ofNat i * L) L hh 0
  simp only [hd, USize.toNat_zero, Nat.add_zero] at hdig
  -- the reduced array
  have lo : ∀ l < i, ∀ t < L.toNat, (reduceLoop (nttP i) a (USize.ofNat i * L) L hh 0).digit
      (l * L.toNat + t) = gv (C t) l := by
    intro l hl t ht
    have := Nat.mul_le_mul_right L.toNat (show l + 1 ≤ i by lia); rw [Nat.succ_mul] at this
    rw [hdig, ite_eq_right (by lia)]; exact hI.1 l hl t ht
  have hiL : ∀ l, i + 1 ≤ l → i * L.toNat + L.toNat ≤ l * L.toNat := fun l hl => by
    have := Nat.mul_le_mul_right L.toNat hl; rw [Nat.succ_mul] at this; lia
  have up : ∀ l, i + 1 ≤ l → l < r → ∀ t < L.toNat,
      (reduceLoop (nttP i) a (USize.ofNat i * L) L hh 0).digit (l * L.toNat + t) =
        a.digit (l * L.toNat + t) := by
    intro l hl _ t _
    have := hiL l hl
    rw [hdig, ite_eq_right (by lia)]
  have mid : ∀ t < L.toNat,
      (reduceLoop (nttP i) a (USize.ofNat i * L) L hh 0).digit (i * L.toNat + t) =
        C t % (nttP i).toNat := by
    intro t ht
    rw [hdig, ite_eq_left (by lia)]
    have hx := hI.2 i (by lia) hi t ht
    rw [hc.prime.reduce_val _ hx.1, ← (fp_eq_iff _ _).mp hx.2]
  simp only [garnerStep, dite_eq_left hh]
  split
  · rename_i h0
    subst h0
    refine ⟨fun l hl t ht => ?_, fun l hl hlr t ht => ?_⟩
    · have : l = 0 := by lia
      subst this
      have := mid t ht
      simp only [Nat.zero_mul, Nat.zero_add] at this ⊢
      rw [this, gv, nttPP, Nat.div_one]
    · rw [up l hl hlr t ht]; exact hI.2 l (by lia) hlr t ht
  · rename_i h0
    have hinv : ∀ t < L.toNat,
        (reduceLoop (nttP i) a (USize.ofNat i * L) L hh 0).digit (i * L.toNat + t) < (nttP i).toNat ∧
        fp (nttP i).toNat ((reduceLoop (nttP i) a (USize.ofNat i * L) L hh 0).digit (i * L.toNat + t)) =
          fp (nttP i).toNat (C t) - fp (nttP i).toNat (gS (C t) 0) := by
      intro t ht
      rw [mid t ht]
      refine ⟨Nat.mod_lt _ (by have := hc.big; lia), ?_⟩
      rw [fp_mod, gS, fp_zero]; grind
    obtain ⟨g1, g2⟩ := garnerPrime_spec C L i (by lia) (by lia) _ 0 (by simp only [n_reduceLoop]; lia)
      (by lia) lo hinv
    refine ⟨fun l hl t ht => ?_, fun l hl hlr t ht => ?_⟩
    · rcases Nat.lt_or_ge l i with hl' | hl'
      · have := Nat.mul_le_mul_right L.toNat (show l + 1 ≤ i by lia); rw [Nat.succ_mul] at this
        rw [g1 _ (Or.inl (by lia))]; exact lo l hl' t ht
      · have : l = i := by lia
        subst this; exact g2 t ht
    · have := hiL l hl
      rw [g1 _ (Or.inr (by lia)), up l hl hlr t ht]; exact hI.2 l (by lia) hlr t ht

public theorem garnerAll_spec (C : Nat → Nat) (L : USize) (r : Nat) (hr : r ≤ 4) (a : BigNat)
    (i : Nat) : r * L.toNat ≤ a.n → GarnerInv C L.toNat r a i →
      ∀ l < r, ∀ t < L.toNat, (garnerAll a L r i).digit (l * L.toNat + t) = gv (C t) l := by
  fun_induction garnerAll a L r i with
  | case1 a i hi ih =>
    intro hn hI
    exact ih (by simp only [n_garnerStep]; lia) (garnerStep_spec C L r hr a i hi hn hI)
  | case2 a i hi =>
    intro _ hI l hl t ht
    exact hI.1 l (by lia) t ht

public theorem copyInto_digit (res s : BigNat) (o t : USize) (ho : o.toNat + s.n ≤ res.n) :
    ∀ y, (copyInto res s o t).digit y =
      if o.toNat + t.toNat ≤ y ∧ y < o.toNat + s.n then s.digit (y - o.toNat) else res.digit y := by
  fun_induction copyInto res s o t with
  | case1 res t h ht ho' ih =>
    intro y
    have hsz := res.n_lt_size'
    have e : (o + t).toNat = o.toNat + t.toNat := toNat_add_of_lt_size (by lia)
    have hs := toNat_succ_of_lt_size (show t.toNat + 1 < USize.size by lia)
    rw [ih (by simp only [n_set]; exact ho) y, hs, digit_set, get_toNat, e]
    by_cases y0 : y = o.toNat + t.toNat
    · subst y0; simp [ht]
    · simp only [y0, ite_false]
      by_cases hy : o.toNat + t.toNat ≤ y ∧ y < o.toNat + s.n
      · rw [ite_eq_left (by lia), ite_eq_left hy]
      · rw [ite_eq_right (by lia), ite_eq_right hy]
  | case2 res t h =>
    intro y
    have hsz := res.n_lt_size'
    rw [ite_eq_right]
    intro ⟨h1, h2⟩
    apply h
    have e : (o + t).toNat = o.toNat + t.toNat := toNat_add_of_lt_size (by lia)
    constructor
    · rw [USize.lt_iff_toNat_lt, usize_toNat]; lia
    · rw [USize.lt_iff_toNat_lt, usize_toNat]; lia

public theorem convAll_digit (x : BigNat) (xo nx : USize) (hx) (y : BigNat) (yo ny : USize) (hy)
    (sq : Bool) (bits : UInt64) (bw cx cy : USize) (k : Nat) (half : USize) (hL h1) (r : Nat)
    (hcn : ∀ i < r, (convPrime i x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1).n =
      2 * half.toNat) (m : Nat) :
    ∀ res, m ≤ r → r * (2 * half.toNat) ≤ res.n → ∀ z,
      (convAll x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1 r res m).digit z =
        if (r - m) * (2 * half.toNat) ≤ z ∧ z < r * (2 * half.toNat) then
          (convPrime (z / (2 * half.toNat)) x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1).digit
            (z % (2 * half.toNat))
        else res.digit z := by
  induction m with
  | zero =>
    intro res _ _ z
    simp only [convAll, Nat.sub_zero]
    rw [ite_eq_right (by lia)]
  | succ m ih =>
    intro res hm hn z
    have hsz := res.n_lt_size'
    have e2 : (half + half).toNat = 2 * half.toNat := by
      rw [toNat_add_of_lt_size (by have := maxBytes_lt; lia)]; lia
    have hL0 : 0 < 2 * half.toNat := by lia
    generalize hLd : 2 * half.toNat = L at *
    have hq : (r - (m + 1) + 1) * L = (r - (m + 1)) * L + L := Nat.succ_mul _ _
    rw [show r - (m + 1) + 1 = r - m by lia] at hq
    have hrq : (r - m) * L ≤ r * L := Nat.mul_le_mul_right _ (by lia)
    have ho : (USize.ofNat (r - (m + 1)) * (half + half)).toNat = (r - (m + 1)) * L := by
      rw [usize_ofNat_mul _ _ (by rw [e2]; lia), e2]
    have hcp := hcn (r - (m + 1)) (by lia)
    simp only [convAll]
    rw [ih _ (by lia) (by simp only [n_copyInto]; lia) z,
      copyInto_digit _ _ _ _ (by rw [ho, hcp]; lia), ho, hcp, USize.toNat_zero, Nat.add_zero]
    by_cases h1 : (r - m) * L ≤ z ∧ z < r * L
    · rw [ite_eq_left h1, ite_eq_left (by lia)]
    · rw [ite_eq_right h1]
      by_cases h2 : (r - (m + 1)) * L ≤ z ∧ z < (r - (m + 1)) * L + L
      · rw [ite_eq_left h2, ite_eq_left (by lia)]
        have hd : z / L = r - (m + 1) := by
          apply Nat.div_eq_of_lt_le h2.1; rw [Nat.succ_mul]; exact h2.2
        rw [hd, Nat.mod_def, hd, Nat.mul_comm]
      · rw [ite_eq_right h2, ite_eq_right (by lia)]

end Lean.Runtime.Big

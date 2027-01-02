module

public import Verif.Init.Data.Nat.Big.Ntt.Arith
public import Verif.Init.Data.Nat.Big.Ntt.Alg

/-! The butterflies on words and the residue model of arrays. -/

namespace Lean.Runtime.Big

open BigNat

/-- `2^-64` modulo `p`. -/
@[expose] public def rinv (p pinv : UInt64) [NeZero p.toNat] : Fin p.toNat :=
  - fp p.toNat (p.toNat * pinv.toNat / 2 ^ 64)

/-- The value of a word in Montgomery form. -/
@[expose] public def mv (p pinv : UInt64) [NeZero p.toNat] (x : Nat) : Fin p.toNat :=
  fp p.toNat x * rinv p pinv

/-- Function update. -/
@[expose] public def upd {α : Type} (f : Nat → α) (i : Nat) (c : α) (y : Nat) : α :=
  if y = i then c else f y

/-- The digits of `a` below `a.n` are below `B` and have residues `f`. -/
@[expose] public def Sem (q : Nat) [NeZero q] (B : Nat) (a : BigNat) (f : Nat → Fin q) : Prop :=
  ∀ y, y < a.n → a.digit y < B ∧ fp q (a.digit y) = f y

public theorem Sem.congr {q : Nat} [NeZero q] {B : Nat} {a : BigNat} {f g : Nat → Fin q}
    (h : Sem q B a f) (hfg : ∀ y, y < a.n → f y = g y) : Sem q B a g :=
  fun y hy => ⟨(h y hy).1, (h y hy).2.trans (hfg y hy)⟩

public theorem Sem.mono {q : Nat} [NeZero q] {B B' : Nat} {a : BigNat} {f : Nat → Fin q}
    (h : Sem q B a f) (hB : B ≤ B') : Sem q B' a f :=
  fun y hy => ⟨Nat.lt_of_lt_of_le (h y hy).1 hB, (h y hy).2⟩

public theorem Sem.set {q : Nat} [NeZero q] {B : Nat} {a : BigNat} {f : Nat → Fin q}
    (h : Sem q B a f) (i : USize) (hi : i.toNat < a.n) (v : UInt64) (c : Fin q)
    (hv : v.toNat < B) (hc : fp q v.toNat = c) : Sem q B (a.set i hi v) (upd f i.toNat c) := by
  intro y hy
  rw [n_set] at hy
  rw [digit_set]; simp only [upd]
  split
  · exact ⟨hv, hc⟩
  · exact h y hy

public theorem Sem.digit_lt {q : Nat} [NeZero q] {B : Nat} {a : BigNat} {f : Nat → Fin q}
    (h : Sem q B a f) (i : USize) (hi : i.toNat < a.n) : (a.get i hi).toNat < B := by
  rw [get_toNat]; exact (h _ hi).1

public theorem Sem.fp_get {q : Nat} [NeZero q] {B : Nat} {a : BigNat} {f : Nat → Fin q}
    (h : Sem q B a f) (i : USize) (hi : i.toNat < a.n) : fp q (a.get i hi).toNat = f i.toNat := by
  rw [get_toNat]; exact (h _ hi).2

public theorem Sem.fp_get' {q : Nat} [NeZero q] {B : Nat} {a : BigNat} {f : Nat → Fin q}
    (h : Sem q B a f) (i : USize) (hi : i.toNat < a.n) (x : Nat) (hx : i.toNat = x) :
    fp q (a.get i hi).toNat = f x := by
  rw [get_toNat]; subst hx; exact (h _ hi).2

public theorem Sem.zeros (q : Nat) [NeZero q] (B : Nat) (hB : 0 < B) (k : USize) (h) :
    Sem q B (BigNat.zeros k h) (fun _ => 0) := by
  intro y _
  rw [digit_zeros]; exact ⟨hB, fp_zero⟩

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem NttPrime.r_rinv : fp p.toNat (2 ^ 64) * rinv p pinv = 1 := by
  have h := Nat.div_add_mod (p.toNat * pinv.toNat) (2 ^ 64)
  rw [hP.inv] at h
  have h2 := congrArg (fp p.toNat) h
  simp only [fp_add, fp_mul, fp_one] at h2
  have h0 : fp p.toNat p.toNat = 0 := fp_self
  rw [h0] at h2
  simp only [rinv]
  grind

public theorem NttPrime.mv_mont (a b : UInt64) (hab : a.toNat * b.toNat < 2 ^ 64 * p.toNat) :
    fp p.toNat (mont p pinv a b).toNat = fp p.toNat a.toNat * mv p pinv b.toNat := by
  have h := hP.fp_mont a b hab
  have hr := hP.r_rinv
  simp only [mv]
  have : fp p.toNat (mont p pinv a b).toNat =
      fp p.toNat (mont p pinv a b).toNat * fp p.toNat (2 ^ 64) * rinv p pinv := by
    rw [Lean.Grind.Semiring.mul_assoc, hr]; grind
  rw [this, h]; grind

public theorem NttPrime.mv_redc (hi lo : UInt64) (hhi : hi.toNat < p.toNat) :
    fp p.toNat (redc p pinv hi lo).toNat = mv p pinv (hi.toNat * 2 ^ 64 + lo.toNat) := by
  have h := hP.fp_redc hi lo hhi
  have hr := hP.r_rinv
  simp only [mv]
  rw [← h]
  rw [Lean.Grind.Semiring.mul_assoc, hr]; grind

public theorem NttPrime.p2_toNat : (p + p).toNat = 2 * p.toNat := by
  have := hP.lt; rw [UInt64.toNat_add]; lia

public theorem NttPrime.red2_lt (x : UInt64) (hx : x.toNat < 4 * p.toNat) :
    (red (p + p) x).toNat < 2 * p.toNat := by
  have := red_lt (p + p) x (by rw [hP.p2_toNat]; lia); rwa [hP.p2_toNat] at this

public theorem NttPrime.fp_red2' (x : UInt64) : fp p.toNat (red (p + p) x).toNat = fp p.toNat x.toNat :=
  fp_red2 _ _ hP.p2_toNat

public theorem NttPrime.redp_lt (x : UInt64) (hx : x.toNat < 2 * p.toNat) :
    (red p x).toNat < p.toNat := red_lt p x hx

public theorem NttPrime.fp_redp (x : UInt64) : fp p.toNat (red p x).toNat = fp p.toNat x.toNat :=
  fp_red _ _ rfl

/-! ### Forward butterflies, on residues below `4p`, with twiddles below `p` -/

public theorem NttPrime.bfLo (u v z : UInt64) (hu : u.toNat < 4 * p.toNat) (hv : v.toNat < 4 * p.toNat)
    (hz : z.toNat < p.toNat) :
    (red (p + p) u + mont p pinv v z).toNat < 4 * p.toNat ∧
      fp p.toNat (red (p + p) u + mont p pinv v z).toNat =
        fp p.toNat u.toNat + mv p pinv z.toNat * fp p.toNat v.toNat := by
  have hlt := hP.lt
  have hb : v.toNat * z.toNat < 2 ^ 64 * p.toNat := by
    have : v.toNat * z.toNat ≤ v.toNat * p.toNat := Nat.mul_le_mul_left _ (by lia)
    have : v.toNat * p.toNat < 2 ^ 64 * p.toNat := Nat.mul_lt_mul_of_pos_right (by lia) (by lia)
    lia
  have h1 := hP.red2_lt u hu
  have h2 := hP.mont_lt v z hb
  have e : (red (p + p) u + mont p pinv v z).toNat = (red (p + p) u).toNat + (mont p pinv v z).toNat := by
    rw [UInt64.toNat_add]; lia
  refine ⟨by lia, ?_⟩
  rw [e, fp_add, hP.fp_red2', hP.mv_mont v z hb]; grind

public theorem NttPrime.bfHi (u v z : UInt64) (hu : u.toNat < 4 * p.toNat) (hv : v.toNat < 4 * p.toNat)
    (hz : z.toNat < p.toNat) :
    (red (p + p) u - mont p pinv v z + (p + p)).toNat < 4 * p.toNat ∧
      fp p.toNat (red (p + p) u - mont p pinv v z + (p + p)).toNat =
        fp p.toNat u.toNat - mv p pinv z.toNat * fp p.toNat v.toNat := by
  have hlt := hP.lt
  have hb : v.toNat * z.toNat < 2 ^ 64 * p.toNat := by
    have : v.toNat * z.toNat ≤ v.toNat * p.toNat := Nat.mul_le_mul_left _ (by lia)
    have : v.toNat * p.toNat < 2 ^ 64 * p.toNat := Nat.mul_lt_mul_of_pos_right (by lia) (by lia)
    lia
  have h1 := hP.red2_lt u hu
  have h2 := hP.mont_lt v z hb
  have e : (red (p + p) u - mont p pinv v z + (p + p)).toNat =
      (red (p + p) u).toNat + 2 * p.toNat - (mont p pinv v z).toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_sub, hP.p2_toNat]; lia
  refine ⟨by lia, ?_⟩
  rw [e, fp_sub _ _ (by lia), fp_add, hP.fp_red2', hP.mv_mont v z hb,
    show 2 * p.toNat = p.toNat + p.toNat by lia, fp_add, fp_self]; grind

/-! ### Inverse butterflies, on residues below `2p` -/

public theorem NttPrime.ibLo (u v : UInt64) (hu : u.toNat < 2 * p.toNat) (hv : v.toNat < 2 * p.toNat) :
    (red (p + p) (u + v)).toNat < 2 * p.toNat ∧
      fp p.toNat (red (p + p) (u + v)).toNat = fp p.toNat u.toNat + fp p.toNat v.toNat := by
  have hlt := hP.lt
  have e : (u + v).toNat = u.toNat + v.toNat := by rw [UInt64.toNat_add]; lia
  refine ⟨hP.red2_lt _ (by lia), ?_⟩
  rw [hP.fp_red2', e, fp_add]

public theorem NttPrime.ibHi (u v z : UInt64) (hu : u.toNat < 2 * p.toNat) (hv : v.toNat < 2 * p.toNat)
    (hz : z.toNat < p.toNat) :
    (mont p pinv (u - v + (p + p)) z).toNat < 2 * p.toNat ∧
      fp p.toNat (mont p pinv (u - v + (p + p)) z).toNat =
        (fp p.toNat u.toNat - fp p.toNat v.toNat) * mv p pinv z.toNat := by
  have hlt := hP.lt
  have e : (u - v + (p + p)).toNat = u.toNat + 2 * p.toNat - v.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_sub, hP.p2_toNat]; lia
  have hb : (u - v + (p + p)).toNat * z.toNat < 2 ^ 64 * p.toNat := by
    rw [e]
    have : (u.toNat + 2 * p.toNat - v.toNat) * z.toNat ≤ (u.toNat + 2 * p.toNat - v.toNat) * p.toNat :=
      Nat.mul_le_mul_left _ (by lia)
    have : (u.toNat + 2 * p.toNat - v.toNat) * p.toNat < 2 ^ 64 * p.toNat :=
      Nat.mul_lt_mul_of_pos_right (by lia) (by lia)
    lia
  refine ⟨hP.mont_lt _ _ hb, ?_⟩
  rw [hP.mv_mont _ _ hb, e, fp_sub _ _ (by lia), fp_add,
    show 2 * p.toNat = p.toNat + p.toNat by lia, fp_add, fp_self]; grind

end

end Lean.Runtime.Big

module

public import Verif.Init.Data.Nat.Big.Ntt.Twiddle

/-! The facts about the four transform primes, checked by evaluation. -/

namespace Lean.Runtime.Big

open BigNat

/-- `p_0 ⋯ p_(i-1)`. -/
@[expose] public def nttPP : Nat → Nat
  | 0 => 1
  | i + 1 => nttPP i * (nttP i).toNat

/-- The facts about prime `i` that the transforms use. -/
public structure NttConsts (i : Nat) : Prop where
  prime : NttPrime (nttP i) (nttPinv i)
  r2 : (nttR2 i).toNat = 2 ^ 128 % (nttP i).toNat
  w_lt : (nttW i).toNat < (nttP i).toNat
  wi_lt : (nttWi i).toNat < (nttP i).toNat
  w_order : ((sqrN (nttP i) (nttPinv i) (nttW i) 31).toNat + 2 ^ 64) % (nttP i).toNat = 0
  w_inv : (nttW i).toNat * (nttWi i).toNat % (nttP i).toNat = 2 ^ 128 % (nttP i).toNat
  dvd : ((nttP i).toNat - 1) % 2 ^ 32 = 0
  q_lt : (nttGarnerQ i).toNat < (nttP i).toNat
  q_inv : 0 < i → (nttGarnerQ i).toNat * nttPP i % (nttP i).toNat = 2 ^ 64 % (nttP i).toNat
  m_lt : ∀ j, j < i → (nttGarnerM i j).toNat < (nttP i).toNat
  m_eq : ∀ j, j < i → (nttGarnerM i j).toNat = nttPP j * 2 ^ 64 % (nttP i).toNat
  big : 2 ^ 60 ≤ (nttP i).toNat

set_option maxRecDepth 100000 in
public theorem nttConsts (i : Nat) (hi : i < 4) : NttConsts i := by
  rcases (by lia : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
  exact ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

public theorem nttPP_bound (r : Nat) (hr : 3 ≤ r) (hr4 : r ≤ 4) : 2 ^ (62 * r - 1) < nttPP r := by
  rcases (by lia : r = 3 ∨ r = 4) with rfl | rfl <;> decide

public theorem nttP_pos (i : Nat) (hi : i < 4) : 2 < (nttP i).toNat := (nttConsts i hi).prime.pos

end Lean.Runtime.Big

module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Pow

/-! Correctness of Euclid's `gcd`. -/

namespace Lean.Runtime.Big

/-! ## Greatest common divisor -/

set_option experimental.vcgen true

open Std.WP in
/-- `gcd` computes `Nat.gcd` unless it runs out of memory. -/
public theorem gcd_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hok : (gcd a b).ok) :
    (gcd a b).get.val = Nat.gcd a.val b.val ∧ (gcd a b).get.IsNorm := by
  refine Res.of_triple (P := fun r => r.val = Nat.gcd a.val b.val ∧ r.IsNorm) ?_ hok
  vcgen [gcd, divMod_triple] invariants
  | inv1 => WhileInvariant.mk fun exit (s : BigNat × BigNat) =>
      if exit then s.1.val = Nat.gcd a.val b.val ∧ s.1.IsNorm
      else s.1.IsNorm ∧ s.2.IsNorm ∧ Nat.gcd s.1.val s.2.val = Nat.gcd a.val b.val
  | inv2 => .ofMeasure fun (s : BigNat × BigNat) => s.2.val
  with finish [usize_bne_zero_iff, Nat.gcd_rec, Nat.gcd_comm, Nat.gcd_zero_right]

open Std.WP in
/-- `gcd` does not run out of memory if twice the larger operand fits into `maxBytes`. -/
public theorem gcd_ok (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hfit : (2 * max a.n b.n + 8) * 8 ≤ maxBytes) : (gcd a b).ok := by
  apply Res.ok_of_triple
  vcgen [gcd, divMod_triple] invariants
  | inv1 => WhileInvariant.mk fun _ (s : BigNat × BigNat) =>
      s.1.IsNorm ∧ s.2.IsNorm ∧ (2 * max s.1.n s.2.n + 8) * 8 ≤ maxBytes
  | inv2 => .ofMeasure fun (s : BigNat × BigNat) => s.2.val
  with finish [divMod_ok]

end Lean.Runtime.Big

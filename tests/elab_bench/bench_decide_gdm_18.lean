/-!
`decide` on a `Bool` checker that splits the range `[0, 1075)` in halves and uses `decide` on `Nat`.

From VerifiedLibraries/RustStd/Proofs/Pure/Float/Flt2DecDragon.lean, `estNatPred_all`.
-/

set_option autoImplicit false

def checkAllRange (fuel lo hi : Nat) (p : Nat → Bool) : Bool :=
  if hi ≤ lo then true
  else if lo + 1 == hi then p lo
  else match fuel with
  | 0 => false
  | f + 1 =>
    let mid := (lo + hi) / 2
    checkAllRange f lo mid p && checkAllRange f mid hi p

def estNatPred (n : Nat) : Bool :=
  let q := (n * 1292913986) / 4294967296
  decide (146 * n ≤ 485 * (q + 1)) &&
  decide (681 * q ≤ 205 * n) &&
  decide (n = 0 ∨ 4294967296 * q < n * 1292913986)

theorem est_nat_pred : checkAllRange 11 0 1075 estNatPred = true := by
  decide

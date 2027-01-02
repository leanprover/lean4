/-!
Computes greatest common divisors of big numbers with a common factor of half their size
(`Init.Data.Nat.Big.Gcd`).
-/

def rand (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- The number with the little-endian digits `ds[lo:lo+n]`, by divide and conquer. -/
def ofDigits (ds : Array UInt64) (lo n : Nat) : Nat :=
  if n ≤ 1 then (ds[lo]?.getD 0).toNat
  else ofDigits ds lo (n / 2) + ofDigits ds (lo + n / 2) (n - n / 2) <<< (64 * (n / 2))
termination_by n
decreasing_by all_goals omega

/-- A random number with `limbs` 64-bit digits. -/
def mkNat (limbs : Nat) (s : UInt64) : Nat × UInt64 := Id.run do
  let mut s := s
  let mut ds := #[]
  for _ in [0:limbs] do
    s := rand s
    ds := ds.push s
  return (ofDigits ds 0 limbs, s)

def main : List String → IO Unit
  | [l, k] => do
    let limbs := l.toNat!
    let mut s : UInt64 := 1
    let mut total := 0
    for _ in [0:k.toNat!] do
      let (g, s') := mkNat (limbs / 2) s
      let (a, s') := mkNat (limbs / 2) s'
      let (b, s') := mkNat (limbs / 2) s'
      s := s'
      total := total + (Nat.gcd (g * a) (g * b)).log2
    IO.println total
  | _ => throw <| IO.userError "give a size in digits and a count"

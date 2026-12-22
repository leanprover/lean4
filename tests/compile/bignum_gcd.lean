/-!
Tests `Nat.gcd` on big numbers (`Init.Data.Nat.Big.Gcd`): random operands of many sizes and size
differences, operands with large common factors, consecutive Fibonacci numbers (where every quotient
of Euclid's algorithm is `1`), numbers near powers of two, and operands large enough for half-gcd.
The expected output was produced with the former GMP-based implementation; each line is a checksum
over the results of one family.
-/

def rand (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A random number with `limbs` 64-bit digits. -/
def mkNat (limbs : Nat) (s : UInt64) : Nat × UInt64 := Id.run do
  let mut s := s
  let mut n := 0
  for _ in [0:limbs] do
    s := rand s
    n := n * 2^64 + s.toNat
  return (n, s)

def P : Nat := 2^61 - 1

def mix (acc g : Nat) : Nat := (acc * 1000003 + g % P + g.log2) % P

def fib (n : Nat) : Nat × Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for _ in [0:n] do
    (a, b) := (b, a + b)
  return (a, b)

def sizes : List Nat := [1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 100, 257]

def main : IO Unit := do
  let mut s : UInt64 := 42
  -- random operands of all pairs of sizes
  let mut acc := 0
  for la in sizes do
    for lb in sizes do
      for _ in [0:2] do
        let (a, s') := mkNat la s
        let (b, s') := mkNat lb s'
        s := s'
        acc := mix acc (Nat.gcd a b)
  IO.println s!"random: {acc}"
  -- a common factor of each size
  acc := 0
  for lg in sizes do
    for la in [1, 2, 5, 40] do
      let (g, s') := mkNat lg s
      let (a, s') := mkNat la s'
      let (b, s') := mkNat (la + (s'.toNat % 3)) s'
      s := s'
      acc := mix acc (Nat.gcd (g * a) (g * b))
      acc := mix acc (Nat.gcd (g * a) g)
      acc := mix acc (Nat.gcd (g * a + 1) (g * b))
  IO.println s!"common factor: {acc}"
  -- consecutive Fibonacci numbers and multiples of them
  acc := 0
  for n in [90, 93, 128, 129, 130, 1000, 4000, 20000] do
    let (a, b) := fib n
    acc := mix acc (Nat.gcd a b)
    acc := mix acc (Nat.gcd b a)
    acc := mix acc (Nat.gcd (a * 12345678901234567) (b * 12345678901234567))
    let (c, d) := fib (n + n / 2)
    acc := mix acc (Nat.gcd c a)
    acc := mix acc (Nat.gcd d (b * a))
  IO.println s!"fibonacci: {acc}"
  -- numbers near powers of two
  acc := 0
  for i in [63, 64, 65, 127, 128, 129, 192, 640, 4096] do
    for j in [1, 3, 32, 64, 65, 100] do
      acc := mix acc (Nat.gcd (2^i - 1) (2^(i + j) - 1))
      acc := mix acc (Nat.gcd (2^i) (2^(i + j) - 2^j))
      acc := mix acc (Nat.gcd (2^i + 1) (2^(2 * i + j) + 1))
      acc := mix acc (Nat.gcd (2^(i + j) - 1) (2^(i + j) - 3))
  IO.println s!"powers of two: {acc}"
  -- zero, equal operands and divisors
  acc := 0
  for l in sizes do
    let (a, s') := mkNat l s
    let (b, s') := mkNat 3 s'
    s := s'
    acc := mix acc (Nat.gcd a 0)
    acc := mix acc (Nat.gcd 0 a)
    acc := mix acc (Nat.gcd a a)
    acc := mix acc (Nat.gcd a (a * b))
    acc := mix acc (Nat.gcd (a * b) b)
    acc := mix acc (Nat.gcd (a + 1) a)
  IO.println s!"edge cases: {acc}"
  -- large operands
  let (g, s') := mkNat 700 s
  let (a, s') := mkNat 2300 s'
  let (b, _) := mkNat 2299 s'
  let r := Nat.gcd (g * a) (g * b)
  IO.println s!"large: {r % P} {r.log2}"
  -- operands above `hgcdThreshold`, reduced by half-gcd
  acc := 0
  for n in [120000, 200000] do
    let (a, b) := fib n
    acc := mix acc (Nat.gcd a b)
    acc := mix acc (Nat.gcd (b * 1000000007) (a * 1000000007))
  for l in [1000, 1500, 4100] do
    let (g, s') := mkNat (l / 3) s
    let (a, s') := mkNat l s'
    let (b, s') := mkNat (l - 1) s'
    s := s'
    acc := mix acc (Nat.gcd a b)
    acc := mix acc (Nat.gcd (g * a) (g * b))
    acc := mix acc (Nat.gcd (g * b) (g * a + g))
  IO.println s!"half-gcd: {acc}"

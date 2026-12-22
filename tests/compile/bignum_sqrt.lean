/-!
Tests `Nat.sqrt` on big numbers (`Lean.Runtime.Big.sqrtBig`): on pseudo-random numbers of many
sizes, on squares and their neighbours, and on powers of two and numbers of all one bits, the result
`r` must satisfy `r * r ≤ n < (r + 1) * (r + 1)`. Prints the number of failures and a checksum over
all results per group.
-/

def rand (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A random number of exactly `bits` bits. -/
def mkNat (bits : Nat) (s : UInt64) : Nat × UInt64 := Id.run do
  let mut s := s
  let mut n := 0
  for _ in [0:(bits + 63) / 64] do
    s := rand s
    n := n * 2^64 + s.toNat
  return (n % 2^bits ||| 2^bits / 2, s)

def P : Nat := 2^61 - 1

def isRoot (n r : Nat) : Bool := r * r ≤ n && n < (r + 1) * (r + 1)

/-- The number of failures and the checksum over the roots of `ns`. -/
def run (ns : Array Nat) : Nat × Nat := Id.run do
  let mut bad := 0
  let mut sum := 0
  for n in ns do
    let r := n.sqrt
    if !isRoot n r then bad := bad + 1
    sum := (sum * 1000003 + r % P) % P
  return (bad, sum)

def sizes : Array Nat :=
  (Array.range 520) ++ #[600, 700, 1000, 1023, 1024, 1025, 2000, 4096, 6000, 8191, 10000, 20000,
    65536, 100000, 270000, 300001]

def main : IO Unit := do
  let mut s : UInt64 := 42
  -- random numbers
  let mut rs := #[]
  for bits in sizes do
    for _ in [0:if bits < 2000 then 4 else 1] do
      let (n, s') := mkNat bits s
      s := s'
      rs := rs.push n
  -- squares of random numbers and their neighbours
  let mut sq := #[]
  for bits in sizes do
    if bits ≤ 150001 then
      let (r, s') := mkNat bits s
      s := s'
      sq := sq.push (r * r - 1) |>.push (r * r) |>.push (r * r + 1) |>.push ((r + 1) * (r + 1) - 1)
  -- powers of two, all-ones numbers and their roots' squares
  let mut pw := #[]
  for k in [0:700] do
    pw := pw.push (2^k) |>.push (2^k - 1) |>.push (2^k + 1) |>.push ((2^k - 1) * (2^k - 1))
  for (name, ns) in [("random", rs), ("squares", sq), ("powers", pw)] do
    let (bad, sum) := run ns
    IO.println s!"{name}: {ns.size} numbers, {bad} failures, checksum {sum}"
  IO.println (Nat.sqrt (10^100))
  IO.println (Nat.sqrt (2 * 10^200))

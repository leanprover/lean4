/-!
Tests the paths of `Init.Data.Nat.BigRuntime`'s glue for small big numbers: `Nat` division of at
most two digits by one digit, and `Nat.gcd` of at most one digit each.
Each result is checked against a reference that does not take the path under test.
-/

def check (name : String) (b : Bool) : IO Unit :=
  unless b do IO.println s!"FAIL {name}"

def rand (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- Euclid's algorithm by `%`, which never takes the one-digit path of `Nat.gcd`. -/
def refGcd : Nat → Nat → Nat
  | 0, b => b
  | a + 1, b => refGcd (b % (a + 1)) (a + 1)
termination_by a => a
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

def main : IO Unit := do
  let mut s : UInt64 := 1
  let edges : List Nat := [1, 2, 3, 2^32 - 1, 2^62, 2^63 - 1, 2^63, 2^63 + 1, 2^64 - 2, 2^64 - 1]
  let mut ds : Array Nat := edges.toArray
  let mut ns : Array Nat := (edges ++ [2^64, 2^64 + 1, 2^127, 2^128 - 1]).toArray
  for _ in [0:300] do
    s := rand s
    let a := s.toNat
    s := rand s
    let b := s.toNat
    ds := ds.push (a ||| 2^63) |>.push (a >>> (b % 64)) |>.push (a * 2^(b % 8) % 2^64)
    ns := ns.push (a * 2^64 + b) |>.push b |>.push (a >>> 7) |>.push (b ||| 2^63)
  -- division and remainder by one digit
  for d in ds do
    if d == 0 then continue
    for n in ns do
      let q := n / d
      let r := n % d
      check s!"div {n} {d}" (q * d + r == n && r < d)
  -- greatest common divisors of one digit
  for a in ds do
    for b in ds.extract 0 40 do
      check s!"gcd {a} {b}" (Nat.gcd a b == refGcd a b && Nat.gcd b a == refGcd a b)
      check s!"gcd0 {a}" (Nat.gcd a 0 == a && Nat.gcd 0 a == a)
      let g := Nat.gcd (a * 4) (b * 6)
      check s!"gcd2 {a} {b}" (g == refGcd (a * 4) (b * 6))
  IO.println "done"

/-!
Takes square roots of big numbers from 2 to 16384 digits of 64 bits, `n` times each, which takes
time `O(M(d))` in the number of digits `d` with Zimmermann's square root.
-/

def rand (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A random number of `d` digits of 64 bits. -/
def mkNat (d : Nat) (s : UInt64) : Nat × UInt64 := Id.run do
  let mut s := s
  let mut n := 0
  for _ in [0:d] do
    s := rand s
    n := n * 2^64 + s.toNat
  return (n ||| 2^(64 * d - 1), s)

def main : List String → IO Unit
  | [k] => do
    let mut s : UInt64 := 1
    let mut ns := #[]
    for i in [1:15] do
      let (n, s') := mkNat (2^i) s
      s := s'
      ns := ns.push n
    let mut sum := 0
    for _ in [0:k.toNat!] do
      sum := 0
      for n in ns do
        sum := sum + n.sqrt % 1000000007
    IO.println sum
  | _ => throw <| IO.userError "give a repetition count"

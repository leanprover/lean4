/-!
Sums `UInt64.log2` and `UInt32.log2` over a stream of pseudo-random numbers of random bit
lengths.
-/

def rand (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def loop : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | k + 1, s, acc =>
    let s := rand s
    let x := s >>> (s &&& 63)
    loop k s (acc + x.log2 + (x.toUInt32).log2.toUInt64)

def main : List String → IO Unit
  | [n] => IO.println (loop n.toNat! 88172645463325252 0)
  | _ => throw <| IO.userError "give an iteration count"

/-!
Checks the compiled `UInt8/16/32/64/USize.log2` and `Nat.log2` against a loop that halves its
argument: on every `UInt8` and `UInt16`, and on `0`, the powers of two, their neighbours, the
maximum and pseudo-random values of the wider types. `Nat.log2` is not a reference, since it is
computed with `UInt64.log2` on small numbers. The inputs are computed at run time so that the
compiler cannot fold the calls.
-/

def refLog2 (x : Nat) : Nat := Id.run do
  let mut x := x
  let mut r := 0
  while x ≥ 2 do
    x := x / 2
    r := r + 1
  return r

def rand (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/--
`0`, and `2^k - 1`, `2^k`, `2^k + 1` for `k ≤ bits`, and 2000 pseudo-random numbers of random bit
lengths, all modulo `2^bits`.
-/
def samples (bits : Nat) (n : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[0]
  for k in [0:bits+1] do
    out := out.push (2 ^ k - 1) |>.push (2 ^ k) |>.push (2 ^ k + 1)
  let mut s : UInt64 := n.toUInt64 + 88172645463325252
  for _ in [0:2000] do
    s := rand s
    let w := (s % (bits.toUInt64 + 1)).toNat
    s := rand s
    out := out.push (s.toNat % 2 ^ w)
  return out.map (· % 2 ^ bits)

def check (name : String) (xs : Array Nat) (f : Nat → Nat) : IO Unit := do
  let mut bad := 0
  for x in xs do
    if f x != refLog2 x then
      bad := bad + 1
      if bad ≤ 5 then IO.println s!"{name}.log2 {x} = {f x}, expected {refLog2 x}"
  IO.println s!"{name}: {xs.size} values, {bad} failures"

def main (args : List String) : IO Unit := do
  let n := args.length
  check "UInt8" ((List.range (256 + n)).toArray) fun x => (UInt8.ofNat x).log2.toNat
  check "UInt16" ((List.range (65536 + n)).toArray) fun x => (UInt16.ofNat x).log2.toNat
  check "UInt32" (samples 32 n) fun x => (UInt32.ofNat x).log2.toNat
  check "UInt64" (samples 64 n) fun x => (UInt64.ofNat x).log2.toNat
  check "USize" ((samples 64 n).map (· % 2 ^ System.Platform.numBits)) fun x => (USize.ofNat x).log2.toNat
  check "Nat" (samples 130 n) Nat.log2

/-!
Tests decimal printing and parsing of `Nat` around the thresholds of the radix conversion code
(`Init.Data.Nat.Big`): 19 and 38 digit blocks, the divide-and-conquer cutoffs, leading zeros,
non-digits at every position of the fast path, and `USize.repr` at its edge values. The expected
output was produced with the former conversion code.
-/

def P : Nat := 2^61 - 1

/-- Reference printing, digit by digit. -/
def refStr (n : Nat) : String := String.ofList (Nat.toDigits 10 n)

/-- Reference parsing, digit by digit. -/
def refParse (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.toList.foldl (fun acc c => acc.bind fun a =>
    if c.isDigit then some (10 * a + (c.toNat - '0'.toNat)) else none) (some 0)

def check (name : String) (b : Bool) : IO Unit :=
  unless b do IO.println s!"FAIL {name}"

def main : IO Unit := do
  -- `USize.repr` edge values, checked on the platform's word size; the printed values are the
  -- same on 32- and 64-bit platforms
  for n in [0, 1, 9, 10, 11, 99, 100, 101, 999, 1000, 12345678901234567890,
      2^32 - 1, 2^32, 2^63 - 1, 2^63, 2^64 - 1] do
    check s!"usize {n}" ((n.toUSize).repr == refStr (n % 2 ^ System.Platform.numBits))
    IO.println (if n < 2^32 then (n.toUSize).repr else refStr (n % 2^64))
  -- printing and parsing of numbers with every digit count up to 800, and some long ones
  let mut x : Nat := 7
  for k in [1:800] do
    x := x * 10 + (k * 7919) % 10
    let s := toString x
    check s!"tostr {k}" (s == refStr x)
    check s!"parse {k}" (s.toNat? == some x)
    check s!"parse! {k}" (s.toNat! == x)
    check s!"powtostr {k}" (toString (10^k) == "1" ++ String.ofList (List.replicate k '0'))
    check s!"pow-1tostr {k}" (toString (10^k - 1) == String.ofList (List.replicate k '9'))
  for e in [3000, 5000, 7000, 12000, 40000] do
    let n := 3^e + e
    let s := toString n
    check s!"big tostr {e}" (s.toNat? == some n)
    check s!"big ref {e}" (s.length ≥ 5000 || s == refStr n)
    IO.println s!"{e} {s.length} {n % P} {(s.toNat!) % P}"
  -- leading zeros
  for k in [1, 18, 19, 20, 37, 38, 39, 100, 3001] do
    let s := String.ofList (List.replicate k '0') ++ "123456789012345678901234567890"
    check s!"zeros {k}" (s.toNat? == some 123456789012345678901234567890)
    check s!"allzeros {k}" ((String.ofList (List.replicate k '0')).toNat? == some 0)
  -- a non-digit at every position of a 60 digit string
  let base := "123456789012345678901234567890123456789012345678901234567890"
  for i in [0:60] do
    for c in ['a', '/', ':', ' ', '_', 'é'] do
      let s := String.ofList (base.toList.set i c)
      check s!"bad {i} {c}" (s.toNat? == refParse s || c == '_')
      IO.println s!"{i} {repr c} {s.toNat?}"
  -- underscores
  for s in ["1_000", "_1", "1_", "1__0", "123_456_789_012_345_678_901_234", "12345678901234567890_1"] do
    IO.println s!"{s} {s.toNat?} {s.toInt?}"
  IO.println "done"

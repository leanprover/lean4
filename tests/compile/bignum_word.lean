/-!
Tests the paths of `Init.Data.Nat.BigRuntime`'s glue for small big numbers and the splits of decimal
parsing: `Nat` division of at most two digits by one digit, `Nat.repr` of one digit, and
`String.toNat?` at lengths around the divide-and-conquer splits.
Each result is checked against a reference that does not take the path under test.
-/

def check (name : String) (b : Bool) : IO Unit :=
  unless b do IO.println s!"FAIL {name}"

def rand (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- Reference parsing, digit by digit. -/
def refParse (s : String) : Nat :=
  s.toList.foldl (fun a c => 10 * a + (c.toNat - '0'.toNat)) 0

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
  -- printing one digit
  for n in ds do
    check s!"repr {n}" ((toString n).toNat? == some n && toString n == String.ofList (Nat.toDigits 10 n))
  -- parsing at lengths around the splits
  for len in [999, 1000, 1001, 1002, 1500, 1999, 2000, 2001, 2003, 2047, 2048, 4093, 4097, 9999, 12345] do
    let mut str := ""
    for i in [0:len] do
      s := rand s
      let c := if i % 97 < 3 then '0' else if i % 89 < 2 then '9' else Char.ofNat (48 + (s >>> 33).toNat % 10)
      str := str.push c
    check s!"parse {len}" (str.toNat? == some (refParse str))
    let nines := String.ofList (List.replicate len '9')
    check s!"nines {len}" (nines.toNat? == some (10 ^ len - 1))
    let zeros := String.ofList (List.replicate (len / 2) '0') ++ String.ofList (List.replicate (len - len / 2) '7')
    check s!"zeros {len}" (zeros.toNat? == some (refParse zeros))
  IO.println "done"

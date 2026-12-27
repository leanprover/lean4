def main (args : List String) : IO Unit := do
  let base := args[0]!.toNat!
  let count := args[1]!.toNat!
  let mut strs := Array.emptyWithCapacity count
  for c in 1...(count + 1) do
    let val := 10^(base * c)
    let t1 ← IO.monoNanosNow
    let str := Nat.repr val
    let t2 ← IO.monoNanosNow
    let time := (t2 - t1)/1_000_000
    IO.println s!"measurement: repr{base * c} {time} ms"
    strs := strs.push str

  let mut nats := Array.emptyWithCapacity count
  for c in 1...(count + 1) do
    let val := strs[c - 1]!
    let t1 ← IO.monoNanosNow
    let nat := String.toNat! val
    let t2 ← IO.monoNanosNow
    let time := (t2 - t1)/1_000_000
    IO.println s!"measurement: toNat{base * c} {time} ms"
    nats := nats.push nat

  for c in 1...(count + 1) do
    assert! nats[c - 1]! == 10^(base * c)

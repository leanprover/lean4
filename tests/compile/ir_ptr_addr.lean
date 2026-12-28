module
import Init

/-! Check direct interpreter address reads on tagged values and shared heap objects before and after decoding. -/

@[noinline] private unsafe def addr (x : @& α) : USize :=
  ptrAddrUnsafe x

@[noinline] private unsafe def same (x y : @& α) : Bool :=
  ptrAddrUnsafe x == ptrAddrUnsafe y

public unsafe def main (args : List String) : IO Unit := do
  let a := Array.replicate 17 (toString args.length)
  let b := a.push "tail"
  for i in [:128] do
    let n := i + args.length
    unless addr n == n.toUSize * 2 + 1 && addr () == 1 do
      throw <| IO.userError "wrong immediate address"
    unless same a a && !same a b && addr a == ptrAddrUnsafe a && addr a % 2 == 0 do
      throw <| IO.userError "incorrect pointer equality"
    unless a.size == 17 && b[17]! == "tail" do
      throw <| IO.userError "borrowed array changed"

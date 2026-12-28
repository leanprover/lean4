module
import Init

/-! Check native scalar copies across pointer fields, machine words and distinct scalar ranges. -/

structure Mix where
  data : Array Nat
  word : USize
  flag : Bool
  x : UInt64
  y : UInt32
  z : UInt16
  a : UInt8
  b : UInt8
  c : UInt8
  deriving BEq

@[noinline] def replaceArray (x : @& Mix) (data : Array Nat) : Mix := { x with data }
@[noinline] def replaceShort (x : @& Mix) (z : UInt16) : Mix := { x with z }
@[noinline] def pick (x y : @& Mix) : Mix := { x with flag := y.flag, a := x.c, b := y.b }

@[noinline] def replaceNested (x : @& Option (Array Nat × Mix)) : Option Mix :=
  x.map fun p => { p.2 with data := p.1 }

structure Owned where
  data : Array Nat
  depth : Nat
  mode : UInt16
  a : UInt8
  b : UInt8
  c : UInt8

structure Packed where
  data : Array Nat
  mode : UInt16
  a : UInt8
  b : UInt8
  c : UInt8
  deriving BEq

@[noinline, export test_scalar_snapshot] def snapshot (x : Owned) : Packed :=
  ⟨x.data.push x.depth, x.mode, x.a, x.b, x.c⟩

public def main : IO Unit := do
  for i in [:1024] do
    let a := i.toUInt8
    let x : Mix := ⟨#[i], i.toUSize, i % 2 == 0, 0xffffffffffffffff - i.toUInt64,
      i.toUInt32 * 70001, i.toUInt16, a, a+1, a+2⟩
    let y : Mix := ⟨#[], 27, !x.flag, 0, 0, 0, 0, 17, 18⟩
    let w := replaceArray x #[i, i+1]
    unless replaceNested (some (#[i,i+1], x)) == some w && replaceNested none == none do
      throw <| IO.userError "nested copy changed scalar data"
    let mode := (i * 191).toUInt16
    let shared : Owned := ⟨#[i], i+1, mode, a, a+1, a+2⟩
    let expected : Packed := ⟨#[i, i+1], mode, a, a+1, a+2⟩
    unless snapshot shared == expected && shared.data == #[i] && snapshot shared == expected do
      throw <| IO.userError "incorrect scalar snapshot"
    let z := replaceShort x 65535
    let p := pick x y
    unless w.data == #[i,i+1] && { w with data := x.data } == x &&
        z.z == 65535 && { z with z := x.z } == x &&
        p.a == x.c && p.b == 17 && p.flag == y.flag &&
        { p with a := x.a, b := x.b, flag := x.flag } == x do
      throw <| IO.userError "incorrect scalar fields"

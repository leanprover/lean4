module

/-! Exercise direct constructor comparisons with erased fields, mixed tags and unboxed enums. -/

inductive Item where
  | word (n : Nat)
  | absent
  | byte (n : UInt8)
  | marker (h : True)

inductive Stop where
  | more (s : String)
  | done

@[noinline] def isAbsent : Item → Bool
  | .absent => true
  | _ => false

@[noinline] def isMarker : Item → Bool
  | .marker _ => true
  | _ => false

@[noinline] def getByte : Item → UInt8
  | .byte n => n
  | _ => 0

@[noinline] def stopSize : Stop → Nat
  | .more s => s.length
  | .done => 0

@[noinline] def lt : Ordering → Bool
  | .lt => true
  | _ => false

inductive Branch where
  | left (n : Nat)
  | right (n : UInt32)
  | both (s : String)

@[noinline] def projected (p : Nat × Branch) : Nat :=
  match p.2 with
  | .left n => n
  | .right n => n.toNat
  | .both s => s.length

@[noinline] def projectedItem (p : Nat × Item) : Nat :=
  match p.2 with
  | .word n => n
  | _ => 0

public def main : IO Unit := do
  for x in [Item.word 0, .absent, .byte 255, .marker trivial] do
    let expected := match x with
      | .word _ => (false, false, (0 : UInt8))
      | .absent => (true, false, 0)
      | .byte n => (false, false, n)
      | .marker _ => (false, true, 0)
    unless (isAbsent x, isMarker x, getByte x) == expected do
      throw <| IO.userError "wrong mixed constructor"
  unless stopSize .done == 0 && stopSize (.more "abc") == 3 do
    throw <| IO.userError "wrong second alternative"
  unless lt .lt && !lt .eq && !lt .gt do
    throw <| IO.userError "wrong enum"
  unless projected (0, .left (2^80)) == 2^80 && projected (0, .right 7) == 7 &&
      projected (0, .both "λx") == 2 do
    throw <| IO.userError "wrong projected heap constructor"
  unless projectedItem (0, .word 3) == 3 && projectedItem (0, .absent) == 0 &&
      projectedItem (0, .byte 4) == 0 && projectedItem (0, .marker trivial) == 0 do
    throw <| IO.userError "wrong projected mixed constructor"

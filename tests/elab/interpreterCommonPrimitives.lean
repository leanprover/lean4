module

/-! Exercise interpreted primitives on borrowed inputs, including boxed naturals. -/

meta section

@[noinline] def checkNat (a b : Nat) : Bool :=
  let c := Nat.add a b
  let d := Nat.mul a b
  Nat.beq (Nat.sub c a) b && Nat.ble a c && decide (a ≤ b) && decide (a < b) &&
    decide (Nat.sub a b = 0) && decide (Nat.sub c b = a) &&
    decide (d / b = a) && decide (d % b = 0)

#guard checkNat 0 3
#guard checkNat 5 7
#guard checkNat (2 ^ 63 - 1) (2 ^ 63)
#guard checkNat (2 ^ 200) (2 ^ 257 + 1)

@[noinline] def checkArray (a : Array String) (n : Nat) : Bool :=
  a.size == n && (a.push "β").size == n + 1 && a.size == n

#guard checkArray #[] 0
#guard checkArray #["γ", "δ"] 2

@[noinline] def checkStrings (s : String) (u : UInt32) : Bool :=
  decide (s = "δ") && s.utf8ByteSize == 2 && decide (u = 0xFFFF_FFFF)

#guard checkStrings "δ" 0xFFFF_FFFF

@[noinline] def checkZeroDivisor (n z : Nat) : Bool :=
  n / z == 0 && n % z == n

#guard checkZeroDivisor (2 ^ 129) 0

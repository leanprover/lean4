/-!
`decide +kernel` on `List.all` over `List.range 16`, twice: two multiplications in `GF(2^16)`, one with `BitVec` and
one with `Nat` bit operations, on the 256 pairs of basis elements.

From LibsignalBinary/Proofs/SpqrV1/Poly/GF16Fast.lean, `basis_256_check`, which uses `decide +kernel`.
-/

set_option autoImplicit false

def POLY : BitVec 32 := 0x1100b#32

namespace reduce

def reduceFromByteLoop : Nat → BitVec 8 → BitVec 32 → BitVec 32
  | 0, _, out => out
  | i + 1, a, out =>
    let mask : BitVec 8 := 1#8 <<< i
    if (mask &&& a) != 0#8 then
      let shiftedPoly : BitVec 32 := POLY <<< i
      let out' := out ^^^ shiftedPoly
      let a' := a ^^^ ((shiftedPoly >>> 16).truncate 8)
      reduceFromByteLoop i a' out'
    else
      reduceFromByteLoop i a out

def reduceFromByte (a : BitVec 8) : BitVec 32 :=
  reduceFromByteLoop 8 a 0#32

def reduceByteEntry (idx : BitVec 8) : BitVec 16 :=
  (reduceFromByte idx).truncate 16

def polyReduce (v : BitVec 32) : BitVec 16 :=
  let i1 : BitVec 8 := (v >>> 24).truncate 8
  let r1 : BitVec 32 := (reduceByteEntry i1).zeroExtend 32
  let v1 : BitVec 32 := v ^^^ (r1 <<< 8)
  let i2 : BitVec 8 := (v1 >>> 16).truncate 8
  let r2 : BitVec 32 := (reduceByteEntry i2).zeroExtend 32
  let v2 : BitVec 32 := v1 ^^^ r2
  v2.truncate 16

end reduce

namespace unaccelerated

def polyMulLoop (me : BitVec 32) (b : BitVec 16) : Nat → Nat → BitVec 32 → BitVec 32
  | 0, _, acc => acc
  | fuel + 1, shift, acc =>
    let acc' :=
      if 0#16 != (b &&& (1#16 <<< shift)) then
        acc ^^^ (me <<< shift)
      else
        acc
    polyMulLoop me b fuel (shift + 1) acc'

def polyMul (a b : BitVec 16) : BitVec 32 :=
  polyMulLoop (a.zeroExtend 32) b 16 0 0#32

def mul (a b : BitVec 16) : BitVec 16 :=
  reduce.polyReduce (polyMul a b)

end unaccelerated

def clmulLoopNat : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, a, b, acc =>
    match Nat.beq b 0 with
    | true => acc
    | false =>
      let acc' :=
        match b.testBit 0 with
        | true => acc ^^^ a
        | false => acc
      clmulLoopNat fuel (a <<< 1) (b >>> 1) acc'

def reduceStepNat (v : Nat) : Nat :=
  let lo := v &&& 65535
  let hi := v >>> 16
  lo ^^^ (hi <<< 12) ^^^ (hi <<< 3) ^^^ (hi <<< 1) ^^^ hi

def reduceFastNat (v : Nat) : Nat :=
  reduceStepNat (reduceStepNat (reduceStepNat (reduceStepNat v)))

def mulFastNat (a b : Nat) : Nat :=
  reduceFastNat (clmulLoopNat 16 a b 0)

def mulFastBV (a b : BitVec 16) : BitVec 16 :=
  BitVec.ofNat 16 (mulFastNat a.toNat b.toNat)

theorem basis_256_check :
    ((List.range 16).all fun i =>
      (List.range 16).all fun j =>
        unaccelerated.mul (1#16 <<< i) (1#16 <<< j) == mulFastBV (1#16 <<< i) (1#16 <<< j)) =
      true := by
  decide +kernel

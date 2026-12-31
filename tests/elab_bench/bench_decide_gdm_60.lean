/-!
`decide +kernel` on `List.all` over `List.range 256`: quotient and remainder of a division of polynomials over `GF(2)`,
with `BitVec 8`, `BitVec 32` and a carryless multiplication on `BitVec 64`.

From LibsignalBinary/Proofs/SpqrV1Sync/GF16Laws.lean, `qByte_spec_all`, which uses `decide +kernel`.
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

end reduce

def clmul64Aux (a b : BitVec 64) : Nat → BitVec 64
  | 0 => 0#64
  | i + 1 =>
    clmul64Aux a b i ^^^ (if b.getLsbD i then a <<< i else 0#64)

def clmul64 (a b : BitVec 64) : BitVec 64 :=
  clmul64Aux a b 64

def POLY64 : BitVec 64 := POLY.zeroExtend 64

def qByteLoop : Nat → BitVec 8 → BitVec 8 → BitVec 8
  | 0, _, q => q
  | i + 1, a, q =>
    let mask : BitVec 8 := 1#8 <<< i
    if (mask &&& a) != 0#8 then
      let shiftedPoly : BitVec 32 := POLY <<< i
      let a' := a ^^^ ((shiftedPoly >>> 16).truncate 8)
      qByteLoop i a' (q ^^^ (1#8 <<< i))
    else
      qByteLoop i a q

def qByte (a : BitVec 8) : BitVec 8 :=
  qByteLoop 8 a 0#8

theorem qByte_spec_all :
    (List.range 256).all (fun n =>
      let a := BitVec.ofNat 8 n
      let q := (qByte a).zeroExtend 64
      let e := (reduce.reduceByteEntry a).zeroExtend 64
      ((a.zeroExtend 64) <<< 16) ^^^ e == clmul64 q POLY64) = true := by
  decide +kernel

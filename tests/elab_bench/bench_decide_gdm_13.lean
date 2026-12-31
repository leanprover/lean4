/-!
`decide +kernel` on `Bool × Bool × BitVec 5 × BitVec 4` (2048 cases), two instruction decoders.

From ProofLib/Arm64/V4/Arm64RawSimd.lean, `simdInsDup_valid_dit`.
-/

set_option autoImplicit false

inductive SimdInsDupKind where
  | dupGpr
  | dupElem
  | insGpr
  | umov
  | smov
  | insElem
  deriving Repr

def simdInsDupEsize (imm5 : BitVec 5) : Nat :=
  if (imm5.extractLsb' 0 1) == 1#1 then 8
  else if (imm5.extractLsb' 0 2) == 2#2 then 16
  else if (imm5.extractLsb' 0 3) == 4#3 then 32
  else 64

def simdInsDupKind? (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) :
    Option SimdInsDupKind :=
  if (imm5.extractLsb' 0 4) == 0#4 then none
  else
    let esize := simdInsDupEsize imm5
    if !op && imm4 == 0b0001#4 && !(esize == 64 && !q) then some .dupGpr
    else if !op && imm4 == 0b0000#4 && !(esize == 64 && !q) then some .dupElem
    else if q && !op && imm4 == 0b0011#4 then some .insGpr
    else if !op && imm4 == 0b0111#4 && ((q && esize == 64) || (!q && esize < 64)) then some .umov
    else if !op && imm4 == 0b0101#4 && ((q && esize < 64) || (!q && esize < 32)) then some .smov
    else if q && op then some .insElem
    else none

def simdInsDupIsValid (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) : Bool :=
  if (imm5.extractLsb' 0 4) == 0#4 then false
  else
    let esize : Nat :=
      if (imm5.extractLsb' 0 1) == 1#1 then 8
      else if (imm5.extractLsb' 0 2) == 2#2 then 16
      else if (imm5.extractLsb' 0 3) == 4#3 then 32
      else 64
    (!op && (imm4 == 0b0001#4 || imm4 == 0b0000#4) && !(esize == 64 && !q)) ||
    (q && !op && imm4 == 0b0011#4) ||
    (!op && imm4 == 0b0111#4 && ((q && esize == 64) || (!q && esize < 64))) ||
    (!op && imm4 == 0b0101#4 && ((q && esize < 64) || (!q && esize < 32))) ||
    (q && op)

theorem simd_ins_dup (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
    (hv : (simdInsDupKind? q op imm5 imm4).isSome = true) :
    simdInsDupIsValid q op imm5 imm4 = true := by
  revert q op imm5 imm4; decide +kernel

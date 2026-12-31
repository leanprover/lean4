/-!
`decide` on `Fin 48 × Fin 31`; each case iterates a `BitVec 32` step function up to 192 times.

From VerifiedLibraries/Mallocng/Proofs/AllocSlotActivateBase.lean, `bumpExits192_fin`.
-/

set_option autoImplicit false

def UNIT : Nat := 16

def sizeClassUnitsList : List Nat :=
  [ 1, 2, 3, 4, 5, 6, 7, 8,
    9, 10, 12, 15, 18, 20, 25, 31,
    36, 42, 50, 63, 72, 84, 102, 127,
    146, 170, 204, 255, 292, 340, 409, 511,
    584, 682, 818, 1023, 1169, 1364, 1637, 2047,
    2340, 2730, 3276, 4095, 4680, 5460, 6552, 8191 ]

def sizeClassUnits (sc : Nat) : Nat :=
  sizeClassUnitsList.getD sc 0

def sizeClassStride (sc : Nat) : Nat :=
  sizeClassUnits sc * UNIT

def bumpChunk (stride : BitVec 32) : Nat → BitVec 32 → Option (BitVec 32)
  | 0, w1 => some w1
  | n + 1, w1 =>
      let w2 := stride + w1
      let w0 := (w2 - 1#32) ^^^ w1
      if w0.sle 0xfff#32 then bumpChunk stride n w2 else none

def bumpChunksExit (stride : BitVec 32) : Nat → BitVec 32 → Bool
  | 0, _ => false
  | c + 1, w1 =>
      match bumpChunk stride 16 w1 with
      | none => true
      | some w1' => bumpChunksExit stride c w1'

def bumpExits192ForPair (s : Fin 48) (oldAct : Fin 31) : Bool :=
  if s.val == 0 then true
  else
    let stride : BitVec 32 := BitVec.ofNat 32 (sizeClassStride s.val)
    bumpChunksExit stride 12 (BitVec.ofNat 32 (oldAct.val + 2) * stride + 0x10#32)

theorem bump_exits (s : Fin 48) (oldAct : Fin 31) :
    bumpExits192ForPair s oldAct = true := by
  revert s oldAct; decide

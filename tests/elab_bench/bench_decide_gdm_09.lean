/-!
`decide` on `Fin 48 × Fin 33`, `BitVec` division, `slt`, and nested `let`.

From VerifiedLibraries/Mallocng/Proofs/AllocSlotNewMmapPrep.lean, `clamp_active_bv`.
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

theorem clamp_active : ∀ (s : Fin 48) (c : Fin 33), 1 ≤ c.val →
    let udiv1 := (4080#64 : BitVec 64) / BitVec.ofNat 64 (sizeClassStride s.val)
    let w1_sub := BitVec.truncate 32 udiv1 - 1#32
    let w20 := BitVec.truncate 32 (BitVec.ofNat 64 c.val)
    let w2 := w20 - 1#32
    let w1_lt := if BitVec.slt w1_sub w20 then w1_sub else w2
    let w1_ge := if !BitVec.slt w1_lt 0#32 then w1_lt else 0#32
    BitVec.zeroExtend 64 w1_ge =
      BitVec.ofNat 64 (Nat.min (c.val - 1) (4080 / sizeClassStride s.val - 1)) := by
  decide

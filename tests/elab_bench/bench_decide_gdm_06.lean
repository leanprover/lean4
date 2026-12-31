/-!
`decide` on `Fin 48 × Fin 6 × Fin 33` (9504 cases) with a `Bool` checker that calls `decide` on `Nat` propositions.

From VerifiedLibraries/Mallocng/Proofs/Pure/SlabPool.lean, `guardedRootMedOk_all`.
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

def medCntTabBytes : List (BitVec 8) :=
  [ 0x1c#8, 0x18#8, 0x14#8, 0x20#8 ]

def medHalve2Pure (stride : Nat) : Nat → Nat → Nat
  | 0, c => c
  | fuel + 1, c =>
    if 0xfffff < c * stride then medHalve2Pure stride fuel (c / 2)
    else c

def iterEvenHalve : Nat → Nat → Nat
  | 0, c => c
  | k + 1, c => if c % 2 == 1 then c else iterEvenHalve k (c / 2)

def medIterCnt (sc k : Nat) : Nat :=
  let base := medHalve2Pure (sizeClassStride sc) 5
    (iterEvenHalve k (medCntTabBytes.getD (sc % 4) 0#8).toNat)
  if base == 1 && decide (sizeClassStride sc + 16 ≤ 2048) then 2 else base

def isGuardedCntOverride (sc cnt c : Nat) : Bool :=
  (c == cnt) ||
  (sc % 4 == 1 && decide (32768 < cnt * sizeClassStride sc) && c == 2) ||
  (sc % 4 == 2 && decide (16384 < cnt * sizeClassStride sc) && c == 3) ||
  (sc % 4 == 0 && decide (32768 < cnt * sizeClassStride sc) && c == 3) ||
  (sc % 4 == 0 && decide (8192 < cnt * sizeClassStride sc) && c == 5)

def MIB64_SLOT_BYTES : Nat := 2 ^ 26

def pageSize : Nat := 4096

def pageAlignUp (n : Nat) : Nat :=
  ((n + (pageSize - 1)) / pageSize) * pageSize

def guardedRootMedOk (s : Fin 48) (k : Fin 6) (c : Fin 33) : Bool :=
  let cnt := medIterCnt s.val k.val
  let pgLen := pageAlignUp (c.val * sizeClassStride s.val + 16)
  !decide (9 ≤ s.val ∧ 2048 < cnt * sizeClassStride s.val + 16) ||
  !isGuardedCntOverride s.val cnt c.val ||
  (decide (1 ≤ c.val ∧ c.val ≤ 32 ∧ 2048 ≤ c.val * sizeClassStride s.val ∧
     pgLen ≤ 2 * (c.val * sizeClassStride s.val) ∧ pgLen < MIB64_SLOT_BYTES) &&
   (!decide (k.val = 0) ||
    decide ((s.val = 9 → 24 ≤ c.val) ∧ (s.val = 10 → 20 ≤ c.val) ∧ (s.val = 16 → 5 ≤ c.val) ∧
      ((s.val = 15 ∨ s.val = 19 ∨ s.val = 23) → c.val = 32) ∧
      (s.val ≠ 9 → s.val ≠ 10 → s.val ≠ 16 → 8192 ≤ pgLen))))

theorem guarded_root (s : Fin 48) (k : Fin 6) (c : Fin 33) :
    guardedRootMedOk s k c = true := by
  revert s k c; decide

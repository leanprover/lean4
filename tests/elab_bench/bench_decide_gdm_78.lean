/-!
`decide` on `Fin 48 × Fin 8` with hypotheses that fail in many cases and an inner `∀` over `Fin 33`: table lookups,
fuel recursion and a De Bruijn bit scan.

From arm64-semantics/VerifiedLibraries/Mallocng/Proofs/Pure/TablePoolInv.lean, `swissSmallChain_lt48_fin`, which uses `decide`.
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

def debruijn32Bytes : List (BitVec 8) :=
  [ 0x00#8, 0x01#8, 0x17#8, 0x02#8, 0x1d#8, 0x18#8, 0x13#8, 0x03#8,
    0x1e#8, 0x1b#8, 0x19#8, 0x0b#8, 0x14#8, 0x08#8, 0x04#8, 0x0d#8,
    0x1f#8, 0x16#8, 0x1c#8, 0x12#8, 0x1a#8, 0x0a#8, 0x07#8, 0x0c#8,
    0x15#8, 0x11#8, 0x09#8, 0x06#8, 0x10#8, 0x05#8, 0x0f#8, 0x0e#8 ]

def medCntTabBytes : List (BitVec 8) :=
  [ 0x1c#8, 0x18#8, 0x14#8, 0x20#8 ]

def smallCntTabBytes : List (BitVec 8) :=
  [ 0x1e#8, 0x1e#8, 0x1e#8,
    0x1f#8, 0x0f#8, 0x0f#8,
    0x14#8, 0x0a#8, 0x0a#8,
    0x1f#8, 0x0f#8, 0x07#8,
    0x19#8, 0x0c#8, 0x06#8,
    0x15#8, 0x0a#8, 0x05#8,
    0x12#8, 0x08#8, 0x04#8,
    0x1f#8, 0x0f#8, 0x07#8,
    0x1c#8, 0x0e#8, 0x06#8 ]

def sizeClassBitSmear (w1 : BitVec 32) : BitVec 32 :=
  let w0 := (w1 >>> 2) ||| (w1 >>> 1)
  let w0 := w0 ||| (w0 >>> 2)
  let w0 := w0 ||| (w0 >>> 4)
  w0 ||| (w0 >>> 8)

def sizeClassBitSmearP2 (w1 : BitVec 32) : BitVec 32 :=
  let w0 := sizeClassBitSmear w1
  (w0 + 1#32) &&& (~~~w0)

def sizeClassDebruijnIdx (w1 : BitVec 32) : Nat :=
  ((sizeClassBitSmearP2 w1 * 0x076be629#32) >>> 27).toNat

def sizeToClassFromQ (q : Nat) : Nat :=
  if q ≤ 9 then
    q
  else
    let uNeed := q + 1
    let w1 : BitVec 32 := BitVec.ofNat 32 uNeed
    let idx := sizeClassDebruijnIdx w1
    let k := (debruijn32Bytes.getD idx 0#8).toNat
    let base := (k - 1) * 4
    let cur := if sizeClassUnits (base + 1) < uNeed then base + 2 else base
    if sizeClassUnits cur < uNeed then cur + 1 else cur

def sizeToClass (n : Nat) : Nat :=
  sizeToClassFromQ ((n + 3) / 16)

def pageSize : Nat := 4096

def pageAlignUp (n : Nat) : Nat :=
  ((n + (pageSize - 1)) / pageSize) * pageSize

def maxSmallRootPhys (sc : Nat) : Nat :=
  if sc < 7 then 0
  else if sc ≤ 8 then 8192
  else if sc % 4 == 0 then pageAlignUp (7 * sizeClassStride sc + 16)
  else if sc % 4 == 1 then pageAlignUp (3 * sizeClassStride sc + 16)
  else if sc % 4 == 2 then pageAlignUp (5 * sizeClassStride sc + 16)
  else if sc ≤ 23 then 4096
  else pageAlignUp (sizeClassStride sc + 16)

def isSwissRetainedRootSc (sc : Nat) : Bool :=
  sc == 16 || sc == 20 || sc == 21 || sc == 23 || sc == 24 ||
  sc == 25 || sc == 28 || sc == 29 || sc == 32 || sc == 36

def isSwissSmallChainSc (sc : Nat) : Bool :=
  sc == 4 || sc == 5 || sc == 9 || sc == 12 || sc == 13 || sc == 15 ||
  sc == 16 || sc == 17 || sc == 19 || sc == 20 || sc == 21 || sc == 23 ||
  sc == 24 || sc == 25 || sc == 28 || sc == 29

def medHalve1Pure (inUse : Nat) : Nat → Nat → Nat
  | 0, c => c
  | fuel + 1, c =>
    if c % 2 == 1 then c
    else if inUse < 4 * c then medHalve1Pure inUse fuel (c / 2)
    else c

def medHalve2Pure (stride : Nat) : Nat → Nat → Nat
  | 0, c => c
  | fuel + 1, c =>
    if 0xfffff < c * stride then medHalve2Pure stride fuel (c / 2)
    else c

def allocSlotBaseCnt (sc inUse : Nat) : Nat :=
  if sc ≤ 8 then
    let j := if inUse == 0 then 0 else if inUse < 8 then 1 else 2
    (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat
  else
    let c0 := (medCntTabBytes.getD (sc % 4) 0#8).toNat
    let c1 := medHalve1Pure inUse 5 c0
    medHalve2Pure (sizeClassStride sc) 5 c1

def allocSlotCnt (sc inUse : Nat) : Nat :=
  let base := allocSlotBaseCnt sc inUse
  if sc ≤ 8 then base
  else if base == 1 && decide (sizeClassStride sc + 16 ≤ 2048) then 2
  else base

def isAllocSlotRootCntChoice (sc inUse cnt' : Nat) : Bool :=
  let cnt := allocSlotCnt sc inUse
  (cnt' == cnt) ||
  (sc % 4 == 1 && cnt' == 2) ||
  (sc % 4 == 2 && cnt' == 3) ||
  (sc % 4 == 0 && (cnt' == 3 || cnt' == 5))

theorem swissSmallChain_lt48_fin : ∀ (s : Fin 48) (u : Fin 8),
    isSwissSmallChainSc s.val = true →
    let cnt := allocSlotCnt s.val u.val
    (cnt * sizeClassStride s.val + 16 ≤ 2048 →
      let pSc := sizeToClass (cnt * sizeClassStride s.val + 12)
      s.val ≤ 19 ∧ s.val < pSc ∧ pSc ≤ 23 ∧ isSwissSmallChainSc pSc = true ∧ 2 ≤ cnt) ∧
    (2048 < cnt * sizeClassStride s.val + 16 →
      isSwissRetainedRootSc s.val = true ∧
      (∀ c : Fin 33, isAllocSlotRootCntChoice s.val u.val c.val = true →
        2 ≤ c.val ∧
        (s.val % 4 = 0 ∨ s.val % 4 = 2 → 3 ≤ c.val) ∧
        pageAlignUp (c.val * sizeClassStride s.val + 16) ≤ maxSmallRootPhys s.val)) := by
  decide

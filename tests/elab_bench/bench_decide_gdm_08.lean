/-!
`decide` on `Fin 48 × Fin 33` with hypotheses that fail in most cases.

From VerifiedLibraries/Mallocng/Proofs/Pure/AllocSlotMask.lean, `allocSlotMaxDepth_rec`.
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

def allocSlotMaxDepth (sc : Nat) : Nat :=
  if sc ≥ 20 then 0
  else if sc ≥ 16 then 1
  else if sc ≥ 12 then 2
  else if sc ≥ 8 then 3
  else if sc ≥ 4 then 4
  else if sc ≥ 1 then 5
  else 6

theorem slot_max_depth : ∀ (s : Fin 48) (c : Fin 33),
    2 ≤ c.val → c.val * sizeClassStride s.val + 16 ≤ 2048 →
    let p := sizeToClass (c.val * sizeClassStride s.val + 12)
    s.val < p ∧ p ≤ 23 ∧ allocSlotMaxDepth p < allocSlotMaxDepth s.val := by
  decide

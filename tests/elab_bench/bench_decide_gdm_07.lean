/-!
`decide` on `Fin 1364`; each case is a table lookup and a De Bruijn bit scan on `BitVec 32`.

From VerifiedLibraries/Mallocng/Proofs/TablePoolBase.lean, `sizeToClassFromQ_lt38_of_lt1364`.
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

set_option maxRecDepth 200000 in
theorem size_to_class : ∀ q : Fin 1364, sizeToClassFromQ q.val < 38 := by
  decide

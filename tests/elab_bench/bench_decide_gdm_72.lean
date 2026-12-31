/-!
`decide` on `Fin 48 × Fin 33`: `BitVec 32` and `BitVec 64` clamping code with signed overflow tests over `Int`,
against its `Nat` version.

From arm64-semantics/VerifiedLibraries/Mallocng/Proofs/AllocSlotNewMmap.lean, `blk64_activeIdx_bv`, which uses `decide`.
-/

set_option autoImplicit false

inductive W where
  | w8
  | w16
  | w32
  | w64

@[reducible] def W.bits : W → Nat
  | .w8 => 8
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64

inductive OvfPred where
  | addU
  | addS
  | subU
  | subS
  | mulU
  | mulS
  | negS

def evalOvfPred (p : OvfPred) (w : W) (a b : BitVec w.bits) : Bool :=
  let half : Int := (2 ^ (w.bits - 1) : Nat)
  match p with
  | .addU => decide (2 ^ w.bits ≤ a.toNat + b.toNat)
  | .addS =>
      let s := a.toInt + b.toInt
      decide (s < -half ∨ half ≤ s)
  | .subU => decide (a.toNat < b.toNat)
  | .subS =>
      let d := a.toInt - b.toInt
      decide (d < -half ∨ half ≤ d)
  | .mulU => decide (2 ^ w.bits ≤ a.toNat * b.toNat)
  | .mulS =>
      let m := a.toInt * b.toInt
      decide (m < -half ∨ half ≤ m)
  | .negS => decide (a.toInt = -half)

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

theorem blk64_activeIdx_bv : ∀ (s : Fin 48) (c : Fin 33), 1 ≤ c.val →
    let d := if ((BitVec.ofNat 64 (sizeClassStride s.val)).toNat == 0) = true then 0#W.w64.bits
      else 4080#64 / BitVec.ofNat 64 (sizeClassStride s.val)
    let dm1 := BitVec.truncate 32 d - 1#32
    let cnt32 := BitVec.truncate 32 (BitVec.ofNat 64 c.val)
    let cm1 := cnt32 - 1#32
    let cmp1 := (dm1 - cnt32).slt 0#32 != evalOvfPred OvfPred.subS W.w32 dm1 cnt32
    let a1 := if cmp1 = true then dm1 else cm1
    let cmp2 := !(a1.slt 0#32 != evalOvfPred OvfPred.subS W.w32 a1 0#32)
    let a2 := if cmp2 = true then a1 else 0#32
    BitVec.zeroExtend 64 a2 = BitVec.ofNat 64 (Nat.min (c.val - 1) (4080 / sizeClassStride s.val - 1)) ∧
    BitVec.zeroExtend 64 cm1 = BitVec.ofNat 64 (c.val - 1) ∧
    BitVec.sshiftRight (BitVec.ofNat 64 c.val <<< 32) 32 =
      BitVec.ofNat 64 ((c.val - 1) + 1) := by
  decide
